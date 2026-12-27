import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s34937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 882806686598266936) (lf 57349)) (node (lf 11879637129) (lf 113259898847256) (lf 11879637129) (lf 11879637129)) (node (lf 8560226109437932765320) (lf 1044951123436044330) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 828740400788733966) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205143286557491204) (lf 3514795) (lf 1153051262549065832) (lf 9740205143286557491204)) (node (lf 855780697633505422) (lf 123157516910646) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1080987069898670280) (lf 130856045379694) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363565) (lf 792727003643379754) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220629) (lf 1080971123154092056) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 9150539929242110165056) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 882780298319200264) (lf 761931) (lf 761931)) (node (lf 66528440393833) (lf 1153014974101405732) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805797013) (lf 1080987066810892384) (lf 10805797013) (lf 10805797013)) (node (lf 9445602264933327044768) (lf 950367283447365652) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1876069) (lf 1153014972490792972) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 855777391849996330) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335435) (lf 3424567) (lf 114361960480828) (lf 1335435)) (node (lf 1044936280432230536) (lf 7600977376260437671960) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12249052438445024641036) (lf 1044951123838697520) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129722662989) (lf 87970862825492) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13624254603) (lf 3244399) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 9150539923744552026166) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109332) (lf 7010393326728413020168) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132506789224625) (lf 1044931881311469616) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14295408773) (lf 1008913531129298998) (lf 14295408773) (lf 14295408773)) (node (lf 1581241) (lf 950360685572194312) (lf 1581241) (lf 1581241)) (node (lf 1663131) (lf 140751448113160) (lf 1663131) (lf 1663131)) (node (lf 9445854497302812229816) (lf 7231979450987862016036) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 105014166282391) (lf 918821190502694928) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681079912863791333380) (lf 14161674400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 8707691942095406694412) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 1062963872678117418) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 1071984262045827132) (lf 11074084997)) (node (lf 3288637453) (lf 9150404802561591132190) (lf 3288637453) (lf 3288637453)) (node (lf 1062963875027697804) (lf 116012436881464) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826438324303) (lf 936845489448812564) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 17043571204107) (lf 3408249) (lf 17043571204107) (lf 17043571204107)) (node (lf 16443187349) (lf 113263120072776) (lf 16443187349) (lf 16443187349)) (node (lf 1728711) (lf 882793497022201864) (lf 1728711) (lf 1728711)) (node (lf 66528306045013) (lf 13959954492) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282159239) (lf 15033172003) (lf 12282159239) (lf 12282159239)) (node (lf 106115691372703) (lf 950350790235832332) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348696) (lf 765699906978791436) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140754267570412) (lf 936842192121839654) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 303139) (lf 15033171984) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 122606552842276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 8707745985290935238668) (lf 16040911047) (lf 16040911047)) (node (lf 3293455) (lf 1153022671488221232) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134560903) (lf 3440975) (lf 8707908142365311565886) (lf 10134560903)) (node (lf 16040468651) (lf 9150449838557864919070) (lf 16040468651) (lf 16040468651)) (node (lf 8781650092566125297806) (lf 134154579509308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 792723705108496420) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9346855575561) (lf 286736) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104703966975552176150) (lf 123159530176596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120967257) (lf 6494019600652427411464) (lf 8120967257) (lf 8120967257)) (node (lf 8121147495) (lf 17181573280) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307817394313) (lf 918841539252813888) (lf 119307817394313) (lf 119307817394313)) (node (lf 1441187619047702576) (lf 1098994316951322636) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 6272640659568023879692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099734106334) (lf 6789194546121779052586) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10847144912192639614982) (lf 7084261376612771282968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101460469257547055112) (lf 1062965521677123622) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13282196226605860028488) (lf 114359947870222) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522841) (lf 1044949474571255856) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548883) (lf 3260715) (lf 1071957873766400056) (lf 548883)) (node (lf 11879620745) (lf 136349643374616) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 140751649718314) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1044913185855340558) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268778629) (lf 3228003) (lf 10268778629) (lf 10268778629)) (node (lf 1071961176731336846) (lf 7527136373262611120182) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1728707) (lf 1099005866588143720) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 882798996190953514) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243039678052057092) (lf 900809546275553310) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1405158271937331224) (lf 9150539933640156676168) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1007699) (lf 1071931485487333384) (lf 1007699) (lf 1007699)) (node (lf 13872496543863466164312) (lf 1153018272636338212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87971266199692) (lf 1144046259834699888) (lf 87971266199692) (lf 87971266199692)) (node (lf 581699) (lf 140751649538068) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 7010555458514021908492) (lf 7047258149) (lf 7047258149)) (node (lf 141303956250849) (lf 1062942977796046890) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1089541) (lf 3277113) (lf 140750239547452) (lf 1089541)) (node (lf 128654337392778) (lf 9150512885654113337368) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912724082885) (lf 140751649767472) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177963) (lf 8781388850795878055956) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624500363) (lf 3375473) (lf 13624500363) (lf 13624500363)) (node (lf 1378164161560985618) (lf 9371954895824997842998) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 974937) (lf 1152998479547695112) (lf 974937) (lf 974937)) (node (lf 9445818464106941382832) (lf 140749300826160) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3691192343) (lf 13423108168) (lf 3691192343) (lf 3691192343)) (node (lf 2039993) (lf 114358336774152) (lf 2039993) (lf 2039993)) (node (lf 6510321741) (lf 6051171644292049518604) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 936856485638996004) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843072142) (lf 12214255632) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 112713432342661) (lf 129753110380639) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 114358605021196) (lf 15369543845) (lf 15369543845)) (node (lf 3449251) (lf 1153049059365027882) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 1099008059235991612) (lf 13221601413)) (node (lf 7315267597) (lf 112160789856286) (lf 7315267597) (lf 7315267597)) (node (lf 61028197556239) (lf 140751649833016) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584176538450182222) (lf 936849887495389204) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 43432789794827) (lf 3506553) (lf 43432789794827) (lf 43432789794827)) (node (lf 134152768077972) (lf 136352864600136) (lf 134152768077972) (lf 134152768077972)) (node (lf 2023647) (lf 140748226887688) (lf 2023647) (lf 2023647)) (node (lf 16712114419) (lf 134151156957244) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759301641) (lf 16107044899) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292319) (lf 1004399483322499084) (lf 12819292319) (lf 12819292319)) (node (lf 141302345441489) (lf 855771899526365196) (lf 141302345441489) (lf 141302345441489)) (node (lf 17181868268) (lf 801731997163995174) (lf 17181868268) (lf 17181868268))) (node (node (lf 1351843) (lf 918839882200645648) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 122609506484260) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 140751448145932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 1044931877553012784) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 1153051259730493502) (lf 11208351879)) (node (lf 12819243151) (lf 9150503881753393463326) (lf 12819243151) (lf 12819243151)) (node (lf 123709085573325) (lf 1044957721847988286) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762366017742) (lf 114360216453156) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1224988445433233416) (lf 107215269134352) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105015642841255) (lf 131956428636256) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901657) (lf 8707628889501600137224) (lf 8120901657) (lf 8120901657)) (node (lf 7986798647) (lf 1071986464424575084) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822190145161576596) (lf 954870336271843392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 141300197744825) (lf 950349690858405902) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 7010510422517748121612) (lf 1876163) (lf 1876163)) (node (lf 9408965512754617893054) (lf 936845490925207594) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1892519) (lf 8264852997332330070040) (lf 1892519) (lf 1892519)) (node (lf 128107132035271) (lf 950356289807319082) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 6272631653468280750094) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 8707908134668730171440) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1062963873617641528) (lf 1204357)) (node (lf 15637717129) (lf 8855301930079440338968) (lf 15637717129) (lf 15637717129)) (node (lf 15772262603) (lf 1004403883784994864) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 936856484162600974) (lf 16040943819) (lf 16040943819))) (node (node (lf 900803497552822404) (lf 3211625) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7583834161) (lf 9150485880549023481910) (lf 7583834161) (lf 7583834161)) (node (lf 51132995510293) (lf 140753327775852) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419347177) (lf 1098971778305130538) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295408787) (lf 12214255651) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 9150593980134220103758) (lf 1515703) (lf 1515703)) (node (lf 1007643) (lf 8707718961494147710984) (lf 1007643) (lf 1007643)) (node (lf 13872496542763149099064) (lf 855774093315112996) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10738630796) (lf 900803493189845008) (lf 10738630796) (lf 10738630796)) (node (lf 1613893) (lf 122606956314666) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 8707655913298387664908) (lf 7852564549) (lf 7852564549)) (node (lf 9482770504547611443392) (lf 7231979454286396899370) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 1071964470836232252) (lf 4630585349)) (node (lf 7315267627) (lf 9150593950447406153752) (lf 7315267627) (lf 7315267627)) (node (lf 112713566560397) (lf 1044951123972915250) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 1153012774004375572) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42332338626571) (lf 3539313) (lf 42332338626571) (lf 42332338626571)) (node (lf 1089971177395601554) (lf 112163071557696) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 581655) (lf 936826796945555464) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 101165807665208) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 13690830915) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184537) (lf 1044951121154342920) (lf 136902151184537) (lf 136902151184537)) (node (lf 1040479) (lf 936826797213990924) (lf 1040479) (lf 1040479)) (node (lf 2056435) (lf 140751448342564) (lf 2056435) (lf 2056435))) (node (node (lf 15100813471) (lf 1008906378532012048) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289221) (lf 950352990869733412) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1098955282677465100) (lf 7047274535) (lf 7047274535)) (node (lf 3227913) (lf 801737494722134064) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3457353) (lf 140753863868476) (lf 1105927)) (node (lf 7315365901) (lf 136350046027806) (lf 7315365901) (lf 7315365901)) (node (lf 12322920488879339913230) (lf 116011630624828) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507192058063) (lf 1044916484390223892) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671480971) (lf 3416479) (lf 10671480971) (lf 10671480971)) (node (lf 34638441930803) (lf 131955086458956) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023575) (lf 7010501413119470108680) (lf 2023575) (lf 2023575)) (node (lf 2040053) (lf 1062953976402378814) (lf 2040053) (lf 2040053))) (node (node (lf 10330573028832560988180) (lf 16643981347) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1144019871287656606) (lf 122604942229516) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1153045214564909264) (lf 738667308729532428) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 14093884496544365527102) (lf 114360349851686) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351717) (lf 1080973869248479248) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 140751649669156) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 1153051256375050252) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195157) (lf 140749300006960) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 140751448604740) (lf 7305658333200028598407)) (node (lf 11476983951) (lf 8855446048566051340318) (lf 11476983951) (lf 11476983951)) (node (lf 132506252353743) (lf 116012436979780) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 140748495519780) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 10200834072) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 139654083887216) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 936845488643506184) (lf 14564368537) (lf 14564368537)) (node (lf 16712130743) (lf 6494019616045590200356) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1080971125838446656) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 1062965520066510862) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892547) (lf 765688906493804556) (lf 1892547) (lf 1892547)) (node (lf 17249067201) (lf 1153018273038991402) (lf 17249067201) (lf 17249067201))) (node (node (lf 12282290311) (lf 7527091320773662916632) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 1004403883382341674) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016101) (lf 1153011674090078222) (lf 16712016101) (lf 16712016101)) (node (lf 3260709) (lf 1153055656837546032) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 1153051259327840312) (lf 1204359)) (node (lf 828759099600830600) (lf 7600959361861928157208) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634004080183119200394) (lf 1004407182319927344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 1153049057485979662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 3195245) (lf 2885804043) (lf 2885804043)) (node (lf 1581233) (lf 7822347328837284118582) (lf 1581233) (lf 1581233)) (node (lf 102762974726248130400632852) (lf 720652915320127496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347121) (lf 96767761154096) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268876933) (lf 900819991971561526) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184567) (lf 9372026969911710318676) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728715) (lf 1044949471886901256) (lf 1728715) (lf 1728715)) (node (lf 141303956283609) (lf 1062939679261163556) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10551960982613777399822) (lf 819741997224149008) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 55531042054213) (lf 122607895838776) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443580645) (lf 936846588423585804) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 936856486041649194) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 129756331606076) (lf 4630683653)) (node (lf 4093992973) (lf 7084369466302363254814) (lf 4093992973) (lf 4093992973)) (node (lf 130306155323533) (lf 116010825252920) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 8707628896098669903892) (lf 1957999) (lf 1957999))) (node (node (lf 13758472331) (lf 3277173) (lf 13758472331) (lf 13758472331)) (node (lf 16443138213) (lf 131954281152576) (lf 16443138213) (lf 16443138213)) (node (lf 1827033) (lf 765699906710355976) (lf 1827033) (lf 1827033)) (node (lf 16846315699) (lf 1062950677867495480) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671546515) (lf 13826023502) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956087) (lf 950337596096102412) (lf 69823350956087) (lf 69823350956087)) (node (lf 2089183) (lf 6493920523659648335884) (lf 2089183) (lf 2089183)) (node (lf 17249034485) (lf 9003074047650059616292) (lf 17249034485) (lf 17249034485))) (node (node (lf 15100813465) (lf 13422362640) (lf 15100813465) (lf 15100813465)) (node (lf 8412670170696942895236) (lf 1004403882979688484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 8707718963693170966540) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 7231952435987167510576) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 1044949475510779966) (lf 2617368583)) (node (lf 11068532865974057336844) (lf 7600923336363444011038) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 131405666967695) (lf 127558314950716) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 1062963871201722388) (lf 16175194319) (lf 16175194319))) (node (node (lf 113810124955783) (lf 3473791) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339772698647) (lf 123159127523406) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385289) (lf 1153011673687425032) (lf 5973385289) (lf 5973385289)) (node (lf 2007253) (lf 1062957274937262148) (lf 2007253) (lf 2007253))) (node (node (lf 88520954929301) (lf 17046683683) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356228145) (lf 116012436520972) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 8560027917512914272268) (lf 843877) (lf 843877)) (node (lf 141304358985967) (lf 1098969576328626214) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1368103) (lf 1117015860944044048) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 116009617293350) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196226605860044900) (lf 792721504877281294) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375385) (lf 936856486444302384) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852209157) (lf 3408225) (lf 1062977069367787624) (lf 40133852209157)) (node (lf 16040419471) (lf 109963377180726) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353737) (lf 140751649931332) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662171696) (lf 855775199403425830) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10403094675) (lf 900809545872900120) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 8855365002464456196160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885001) (lf 936846588155150344) (lf 16711885001) (lf 16711885001)) (node (lf 17114783927) (lf 936842191987621924) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269907) (lf 1008916280780783688) (lf 1269907) (lf 1269907)) (node (lf 869299194036617376) (lf 950352989795991572) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925283) (lf 8560054939110678544396) (lf 1925283) (lf 1925283)) (node (lf 141304358904033) (lf 936849888971784234) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12416508069) (lf 9371765728147973521432) (lf 12416508069) (lf 12416508069)) (node (lf 119311039013001) (lf 1004407181917274154) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175145161) (lf 8707628892800135020558) (lf 16175145161) (lf 16175145161)) (node (lf 3211559) (lf 1062947375842558002) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3162411) (lf 114361557811256) (lf 90119)) (node (lf 15637815463) (lf 116558433779736) (lf 15637815463) (lf 15637815463)) (node (lf 8560262138234951729288) (lf 1062965521945559082) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 855761998687207438) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268778631) (lf 3539297) (lf 1153052362060709992) (lf 10268778631)) (node (lf 1071961176731369638) (lf 131953610063926) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1080987069898653896) (lf 134154580263028) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107217) (lf 801734202898137130) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46730922074131) (lf 13087522846) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023607) (lf 9150666030031676768320) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007709) (lf 114358336585736) (lf 1007709) (lf 1007709)) (node (lf 66528440393785) (lf 792723698397610020) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10805797005) (lf 1080987068958376032) (lf 10805797005) (lf 10805797005)) (node (lf 1153027619828400288) (lf 116012436586516) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7315726437) (lf 6567833600744187363340) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 882798990016872490) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3506487) (lf 1044939574134423612) (lf 1597579)) (node (lf 1044936280432214152) (lf 9371864807339775852568) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12249124496039062568972) (lf 1062965522348212272) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194661) (lf 1062937482922655764) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403045515) (lf 3285391) (lf 10403045515) (lf 10403045515)) (node (lf 1378131176212152338) (lf 9371900852629469298742) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 9002984002601856041108) (lf 7231754255613330292744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419117745) (lf 1062946279820984368) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 116007604027400) (lf 12953526425) (lf 12953526425)) (node (lf 2056347) (lf 1153051256106614792) (lf 2056347) (lf 2056347)) (node (lf 9187586568371679461560) (lf 8560145024297365651492) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8191075032088930599054) (lf 1008893184392282128) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115941660810297348) (lf 14966980768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1153022669072302092) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 1098992669697146922) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 1099005860212703292) (lf 13221568645)) (node (lf 7315267621) (lf 9371765731446508404766) (lf 7315267621) (lf 7315267621)) (node (lf 1062962225558880396) (lf 1044951124375568440) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438291535) (lf 8707655917696434176020) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43431850270731) (lf 3424633) (lf 43431850270731) (lf 43431850270731)) (node (lf 16443023509) (lf 116561655005256) (lf 16443023509) (lf 16443023509)) (node (lf 2023635) (lf 114359947821064) (lf 2023635) (lf 2023635)) (node (lf 1675405039932162148) (lf 127554087092284) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 6715326495144419672198) (lf 15033720928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200686117047) (lf 950352989259120652) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457348696) (lf 792721504743063564) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17181917428) (lf 1153014974235623462) (lf 17181917428) (lf 17181917428))) (node (node (lf 319523) (lf 16107044880) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 950363985986175012) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 1153029266142167052) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 855780690384879664) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 8781695118660283990078) (lf 11208302727)) (node (lf 12819243175) (lf 9371810767442782191646) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125265038) (lf 17181597756) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 828752502127525924) (lf 17114718439) (lf 17114718439))) (node (node (lf 26939175854093) (lf 1335312) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 131955623329876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 765686707470549000) (lf 6510288921) (lf 6510288921)) (node (lf 8121147447) (lf 1062977066146562152) (lf 8121147447) (lf 8121147447))) (node (node (lf 119309428072601) (lf 927847087293972544) (lf 119309428072601) (lf 119309428072601)) (node (lf 1441187619047669808) (lf 140751649472524) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 6494001588452941152268) (lf 1892581) (lf 1892581)) (node (lf 9445881521099733975230) (lf 792726996932493354) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10847144912192639614982) (lf 7379409281792660979736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532535098123534344) (lf 1071972720931880998) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905372803303) (lf 1044923084010487822) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 1062963873080770608) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 140749836877880) (lf 77978150488493595035746308)) (node (lf 15637815461) (lf 139648178307096) (lf 15637815461) (lf 15637815461)) (node (lf 5302231115) (lf 140752455024682) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1062927584633257998) (lf 15906726091) (lf 15906726091))) (node (node (lf 110511187370117) (lf 3309923) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176328683662) (lf 7600923349557583544374) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1990867) (lf 140753059340392) (lf 1990867) (lf 1990867)) (node (lf 141303419363537) (lf 114360619106346) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1243039678253408260) (lf 1008913529518686238) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1405189058732695606) (lf 9372026963314640552008) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 679963) (lf 1098953083654209544) (lf 679963) (lf 679963)) (node (lf 13872496543863466164280) (lf 828752495416639524) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10738679956) (lf 711652306021711888) (lf 10738679956) (lf 10738679956)) (node (lf 1614019) (lf 116009483894820) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 7231916387398939181068) (lf 7852630117) (lf 7852630117)) (node (lf 141303956250817) (lf 1071950177185005610) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 872488965) (lf 3350935) (lf 114362363183164) (lf 872488965)) (node (lf 3288686629) (lf 8265096191712208519192) (lf 3288686629) (lf 3288686629)) (node (lf 130306155323595) (lf 140752455073840) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873101) (lf 747678906030800916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 9372026953419035902006) (lf 12282388627) (lf 12282388627)) (node (lf 729111) (lf 720654014831771656) (lf 729111) (lf 729111)) (node (lf 9445818463007429755056) (lf 97867272781874) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2080563219) (lf 13422362691) (lf 2080563219) (lf 2080563219)) (node (lf 16711622809) (lf 116012436488200) (lf 16711622809) (lf 16711622809)) (node (lf 6241820749) (lf 6272532573176966791180) (lf 6241820749) (lf 6241820749)) (node (lf 8523833459) (lf 1153029267752779812) (lf 8523833459) (lf 8523833459))) (node (node (lf 8191210140077751713934) (lf 864791188308672528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 129757338665068) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 1044912086343712780) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 8781713122063677227050) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 140753326932028) (lf 11074183301)) (node (lf 4093943821) (lf 116558836432926) (lf 4093943821) (lf 4093943821)) (node (lf 12322920488879339946054) (lf 140752455139384) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 140203907735787) (lf 1153022669609173012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961376916589078724614) (lf 3539321) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134152365310100) (lf 139651399532616) (lf 134152365310100) (lf 134152365310100)) (node (lf 1826967) (lf 6272631650169745866760) (lf 1826967) (lf 1826967)) (node (lf 2007283) (lf 17181179964) (lf 2007283) (lf 2007283))) (node (node (lf 31337759285257) (lf 16107462768) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325175) (lf 950357387305697292) (lf 17114325175) (lf 17114325175)) (node (lf 123709622460577) (lf 1062937482385784844) (lf 123709622460577) (lf 123709622460577)) (node (lf 2089087) (lf 828753594928267302) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 1080969471201902608) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 1062965521542905892) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 8707908114877520871436) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 1062946276330930224) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 1153052359242137662) (lf 13355835527)) (node (lf 16040583345) (lf 7822347315643144585246) (lf 16040583345) (lf 16040583345)) (node (lf 132505178595533) (lf 1062972120357503038) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 1044925284241702948) (lf 1974385) (lf 1974385))) (node (node (lf 1225005488064806924) (lf 131954482479120) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 105015642841239) (lf 136354475212896) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 1153014972222357512) (lf 15101272277) (lf 15101272277)) (node (lf 16712130803) (lf 747687702123823140) (lf 16712130803) (lf 16712130803))) (node (node (lf 7969822186296669536392) (lf 1080969471201902627) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691323553) (lf 950352989393338382) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876131) (lf 1153012773467504652) (lf 1876131) (lf 1876131)) (node (lf 17249067257) (lf 8560081977201117233194) (lf 17249067257) (lf 17249067257))) (node (node (lf 12282290311) (lf 9371657641756916432920) (lf 12282290311) (lf 12282290311)) (node (lf 114912455614601) (lf 1004399485335765034) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712016103) (lf 738668408241160206) (lf 16712016103) (lf 16712016103)) (node (lf 3522847) (lf 1153049059767681072) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1098992670636671032) (lf 1335429)) (node (lf 12416589961) (lf 9150449835259330035736) (lf 12416589961) (lf 12416589961)) (node (lf 13758980235) (lf 116010288382000) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1153029266276384782) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 3228009) (lf 1138699) (lf 1138699)) (node (lf 7583703057) (lf 9371846809433940754486) (lf 7583703057) (lf 7583703057)) (node (lf 64327135043605) (lf 140753462091886) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 140748898172970) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268876933) (lf 12215148598) (lf 10268876933) (lf 10268876933)) (node (lf 12416639129) (lf 8855446078252865290324) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608356753915930) (lf 1153025967338799112) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956300021) (lf 882795691481989156) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1302559) (lf 918817891967762448) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 116010289201200) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 9002803818478277361676) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 8560145027595900534826) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 1098986069003108412) (lf 2483134469)) (node (lf 4093992997) (lf 9371954879332323426328) (lf 4093992997) (lf 4093992997)) (node (lf 130305886871693) (lf 1062965522482430002) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177933) (lf 6494019607249497178132) (lf 16175177933) (lf 16175177933))) (node (node (lf 42332338626565) (lf 3178869) (lf 42332338626565) (lf 42332338626565)) (node (lf 12416606373) (lf 113262583201856) (lf 12416606373) (lf 12416606373)) (node (lf 974871) (lf 1152999579059339272) (lf 974871) (lf 974871)) (node (lf 16846332147) (lf 855785095008075832) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671562903) (lf 13691805772) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 1062965519663857672) (lf 16711622809) (lf 16711622809)) (node (lf 778271) (lf 8707502790911056789516) (lf 778271) (lf 778271)) (node (lf 2056427) (lf 8707908128071660404772) (lf 2056427) (lf 2056427))) (node (node (lf 106113677910169) (lf 1116992771199516688) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670172896167502018) (lf 1004396186398179364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 140746884087820) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 8707664940288851722288) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 936856487383826494) (lf 1006706695)) (node (lf 11068316686594471133196) (lf 139648580960286) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 100949364644899552838074382) (lf 14161674300) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 1062930883168141332) (lf 16175194343) (lf 16175194343))) (node (node (lf 113810124955787) (lf 3359103) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796967) (lf 136353133035596) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002143725928598) (lf 7231862342004387381256) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712114405) (lf 1071961175657136190) (lf 16712114405) (lf 16712114405))) (node (node (lf 84628054252196339615170568) (lf 16644333688) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1581121) (lf 950363984375562252) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 7010501415318493364236) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14093884494345342271550) (lf 1044926379994873894) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1315106069256880132) (lf 1117002666804314128) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259987013) (lf 140752454975524) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 1153052355886694412) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277077) (lf 8560145030894435418160) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3440987) (lf 9003074065242245660740) (lf 1122313)) (node (lf 16040419495) (lf 9150593953745941037086) (lf 16040419495) (lf 16040419495)) (node (lf 123709085556937) (lf 1044951125180874820) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695729) (lf 765703206855852070) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1543675923) (lf 10939990040) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 139654620758136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 8707655911099364409352) (lf 15101272265) (lf 15101272265)) (node (lf 17114783987) (lf 6789167521225479897124) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080595987) (lf 1116998271643877440) (lf 2080595987) (lf 2080595987)) (node (lf 141300197695665) (lf 1062972117136277518) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892515) (lf 7010528436916257636364) (lf 1892515) (lf 1892515)) (node (lf 141304358969585) (lf 801734196187250730) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15503646887) (lf 7600878297068635340824) (lf 15503646887) (lf 15503646887)) (node (lf 119310502109321) (lf 116009885728810) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241481) (lf 747675607495917582) (lf 15638241481) (lf 15638241481)) (node (lf 3309861) (lf 882803388063383602) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3277107) (lf 1153052358839484472) (lf 1335431)) (node (lf 1044936280432230564) (lf 7822320290746845429784) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1679437) (lf 950367285326413872) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1153055654555844622) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3244397) (lf 9597722763) (lf 9597722763)) (node (lf 1974449) (lf 9371873831031705026614) (lf 1974449) (lf 1974449)) (node (lf 134704470204565) (lf 6272523563778688778248) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 855780696961564720) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220741) (lf 927841584031383587) (lf 1220741) (lf 1220741)) (node (lf 12416639129) (lf 950350789967396872) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 1062963870396416008) (lf 2056403) (lf 2056403)) (node (lf 141303956283577) (lf 1071946878650122276) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10551960982613777367054) (lf 10603446288) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734143692805) (lf 14161281084) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241477) (lf 1153019370537369612) (lf 15638241477) (lf 15638241477)) (node (lf 3252619) (lf 8707746001783609655338) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 130855843250236) (lf 4630814725)) (node (lf 7315365931) (lf 7527091324072197799966) (lf 7315365931) (lf 7315365931)) (node (lf 130305886822541) (lf 122607895019576) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574827) (lf 8781415872393642328084) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13758472325) (lf 3309941) (lf 13758472325) (lf 13758472325)) (node (lf 16443138197) (lf 136352327729216) (lf 16443138197) (lf 16443138197)) (node (lf 1777863) (lf 792721504474628104) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 1098979474886524984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 14227767331) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 122606285062156) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 666609714691473420) (lf 1826975) (lf 1826975)) (node (lf 17249034477) (lf 1153051257985663012) (lf 17249034477) (lf 17249034477))) (node (node (lf 15101075617) (lf 13690830864) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172895966150788) (lf 90165524004900) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 8781505939988143390732) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 936849889374437424) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3490125) (lf 1071971073275052094) (lf 4764852231)) (node (lf 11879669927) (lf 7822284265248361283614) (lf 11879669927) (lf 11879669927)) (node (lf 113813078204559) (lf 129756532932668) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485263) (lf 140751448211476) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13892706439) (lf 3506559) (lf 13892706439) (lf 13892706439)) (node (lf 65424767508519) (lf 131955220676686) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901717) (lf 747672308961034248) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 140750643003460) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 17047249022) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738222010417) (lf 1044951121422778380) (lf 35738222010417) (lf 35738222010417)) (node (lf 876647) (lf 8707601870102859120652) (lf 876647) (lf 876647)) (node (lf 141304358985919) (lf 140748628918310) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1324087979878400006) (lf 1144046255204073488) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 48933166948361) (lf 122606687060006) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 828750301896310798) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424537) (lf 8560172052492199690288) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 140753059315816) (lf 40133852274697)) (node (lf 12819161231) (lf 112162400469046) (lf 12819161231) (lf 12819161231)) (node (lf 1008921229322191048) (lf 127557510496360) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1657386792662138928) (lf 114360350670886) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013707411) (lf 900827138058944536) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 9150512907644345892928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 828737102253850632) (lf 14564270233) (lf 14564270233)) (node (lf 16577781943) (lf 8560054952304818077732) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269899) (lf 1008918479804039244) (lf 1269899) (lf 1269899)) (node (lf 1153027620231119024) (lf 950356288330924052) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990851) (lf 8707628891700623392780) (lf 1990851) (lf 1990851)) (node (lf 141304358904001) (lf 8707691958588081111082) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11208532105) (lf 105563317338136) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035209) (lf 950367284923760682) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016073) (lf 792711603769704462) (lf 16712016073) (lf 16712016073)) (node (lf 3227943) (lf 140749434224690) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155655) (lf 3195179) (lf 1044936275599523896) (lf 155655)) (node (lf 15637880999) (lf 123155503644696) (lf 15637880999) (lf 15637880999)) (node (lf 8560262142083443769480) (lf 1071972721200316458) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 882783596854083598) (lf 7449960491) (lf 7449960491))) (node (node (lf 110511187370119) (lf 3162467) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071953479747289230) (lf 136351656640566) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 696403) (lf 17181597904) (lf 696403) (lf 696403)) (node (lf 132507192107185) (lf 828755800662409258) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46730922074117) (lf 864780749256523806) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524279136281) (lf 9372026958916594040896) (lf 66524279136281) (lf 66524279136281)) (node (lf 761883) (lf 1044909887320457224) (lf 761883) (lf 761883)) (node (lf 66528440295481) (lf 936845490522554404) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10403094669) (lf 1117015865977405536) (lf 10403094669) (lf 10403094669)) (node (lf 1597507) (lf 1044951121959649300) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 6789194529629104635916) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 114360618287146) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597587) (lf 3178809) (lf 1062953972912341052) (lf 1597587)) (node (lf 1400875) (lf 7822347312344609701912) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153036) (lf 1062972119417978928) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194637) (lf 6272631656766815633428) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476787339) (lf 3309935) (lf 11476787339) (lf 11476787339)) (node (lf 1378164161762451490) (lf 8855446061760190873654) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 1098995421161226388) (lf 936825697433911304) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445818464107210014896) (lf 1071953479075741744) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2080579607) (lf 13087801408) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 122604673794056) (lf 16711688377) (lf 16711688377)) (node (lf 1126021966727823514) (lf 1153052355618258952) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 9445854497302006923448) (lf 8707718976887310499876) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8191210140627843104918) (lf 1116979577059786768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943859833552900) (lf 129753110380627) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 855760899175579660) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 140751448391722) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 140753058463804) (lf 10000375941)) (node (lf 4094042125) (lf 105563719991326) (lf 4094042125) (lf 4094042125)) (node (lf 1062963875027648652) (lf 1062965522885083192) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13503584177088541573222) (lf 9002803822876323872788) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 17043571204103) (lf 3449251) (lf 17043571204103) (lf 17043571204103)) (node (lf 101167016476820) (lf 123158724870216) (lf 101167016476820) (lf 101167016476820)) (node (lf 1728663) (lf 1062937482117349384) (lf 1728663) (lf 1728663)) (node (lf 1675403390463279188) (lf 129753110380604) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 1004396184787566604) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818524) (lf 828750301762093068) (lf 193520556818524) (lf 193520556818524)) (node (lf 17181917420) (lf 792724797909237798) (lf 17181917420) (lf 17181917420))) (node (node (lf 352291) (lf 16643981328) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 1004407181514620964) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 1044949472155336716) (lf 16577781927) (lf 16577781927)) (node (lf 3408145) (lf 882802288551755824) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 1153049060707205182) (lf 13355786375)) (node (lf 11879637135) (lf 9150485867354883948574) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092016033906830) (lf 17181696060) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 90170691387428) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854089) (lf 1597456) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015777091763) (lf 136353669906516) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901705) (lf 7010528434717234380808) (lf 8120901705) (lf 8120901705)) (node (lf 8523800691) (lf 1071984265401319528) (lf 8523800691) (lf 8523800691))) (node (node (lf 6789122479188201341064) (lf 927848738507571264) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1441187618913452080) (lf 140752454778892) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925349) (lf 6789149493632830849036) (lf 1925349) (lf 1925349)) (node (lf 9445881521099197104318) (lf 7010555475006696325162) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1499303) (lf 7526983234382605828120) (lf 1499303) (lf 1499303)) (node (lf 12101532535098123517960) (lf 1098994318696153126) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132506789404873) (lf 1062937482520002574) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440927) (lf 1098992670099800112) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3440941) (lf 936856486981173304) (lf 1106053)) (node (lf 12416491657) (lf 7527136356769936703512) (lf 12416491657) (lf 12416491657)) (node (lf 5302214667) (lf 950357389721616432) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 1071934784022216718) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004101) (lf 3342691) (lf 13490004101) (lf 13490004101)) (node (lf 1450033) (lf 7822320307239519846454) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 140753059438696) (lf 1728659) (lf 1728659)) (node (lf 141303419363505) (lf 1044928582776586282) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876947) (lf 1116982328389730334) (lf 10268876947) (lf 10268876947)) (node (lf 1405189058262908952) (lf 9150593979034708475980) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1007691) (lf 140746615652360) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466033208) (lf 8707691955289546227748) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10738679948) (lf 819738698689216528) (lf 10738679948) (lf 10738679948)) (node (lf 1630403) (lf 122606553661476) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 936845488911941644) (lf 7315693637) (lf 7315693637)) (node (lf 141303956119745) (lf 1098971775351881770) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1044942872669356092) (lf 1409359877)) (node (lf 4094042155) (lf 8855392002071987912728) (lf 4094042155) (lf 4094042155)) (node (lf 114912724082829) (lf 950360688390766642) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726093) (lf 936839991890591764) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 9372062982216054931510) (lf 16308953267) (lf 16308953267)) (node (lf 778263) (lf 6272532570977943535624) (lf 778263) (lf 778263)) (node (lf 1990771) (lf 1062947379332612146) (lf 1990771) (lf 1990771))) (node (node (lf 2080563207) (lf 13423370312) (lf 2080563207) (lf 2080563207)) (node (lf 12953526425) (lf 114358336872456) (lf 12953526425) (lf 12953526425)) (node (lf 794719) (lf 639588116927201292) (lf 794719) (lf 794719)) (node (lf 8523833451) (lf 1044949473765949476) (lf 8523833451) (lf 8523833451))) (node (node (lf 10805829785) (lf 918834384642424848) (lf 10805829785) (lf 10805829785)) (node (lf 117111478853765) (lf 17181696160) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1062926485121630220) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 9003074050948594499626) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3375433) (lf 1099009158747635772) (lf 13221666949)) (node (lf 7315365925) (lf 123155906297886) (lf 7315365925) (lf 7315365925)) (node (lf 12322848423038629232654) (lf 116011227922492) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194347) (lf 882786895388966932) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961593089371192508422) (lf 3187075) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134152767963284) (lf 116561923440716) (lf 134152767963284) (lf 134152767963284)) (node (lf 2023623) (lf 6493992579054663139336) (lf 2023623) (lf 2023623)) (node (lf 16712114405) (lf 882809991307231294) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428896601853558792) (lf 16107044931) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140200551833759) (lf 950360685840629772) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345441441) (lf 6272631652368769122316) (lf 141302345441441) (lf 141302345441441)) (node (lf 14093884496544902529118) (lf 855775192826740774) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1400995) (lf 1116998268757737488) (lf 1400995) (lf 1400995)) (node (lf 15503777927) (lf 1062972118612672548) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642343) (lf 1153049057351761932) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 1071953475719888944) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3490133) (lf 1044949475913433156) (lf 11208417415)) (node (lf 16040468623) (lf 8265096195010743402526) (lf 16040468623) (lf 16040468623)) (node (lf 123709085573321) (lf 140751649882174) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 1062939682751217700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225005488064806920) (lf 819744752580083736) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 135802505322675) (lf 139653010145376) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564368585) (lf 792708305234821128) (lf 14564368585) (lf 14564368585)) (node (lf 17114800375) (lf 9002758795676143108132) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969822190145161576584) (lf 1080969474624847936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 141300197744817) (lf 116008006680590) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 6494019602851450667020) (lf 1925351) (lf 1925351)) (node (lf 17249067249) (lf 8707655929791062081578) (lf 17249067249) (lf 17249067249))) (node (node (lf 15503646887) (lf 100065759117336) (lf 15503646887) (lf 15503646887)) (node (lf 119311039013061) (lf 950357389318963242) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257865) (lf 7010501416418004992014) (lf 15638257865) (lf 15638257865)) (node (lf 3178789) (lf 9003074054247129382960) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 140751448506424) (lf 1597573)) (node (lf 15637881009) (lf 9371810764144247308312) (lf 15637881009) (lf 15637881009)) (node (lf 15772278987) (lf 122607358148656) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 1071971070053826574) (lf 16846250155) (lf 16846250155))) (node (node (lf 1006739467) (lf 3309929) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446929) (lf 8855355989767643299894) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632900) (lf 140753864646772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 801737501433020464) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253525) (lf 12214362166) (lf 1253525) (lf 1253525)) (node (lf 16711622839) (lf 9150593983432754987092) (lf 16711622839) (lf 16711622839)) (node (lf 2056415) (lf 936856483759947784) (lf 2056415) (lf 2056415)) (node (lf 136905775554745) (lf 114360215633956) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10551960965571011592206) (lf 927825091356721168) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55530505183301) (lf 122607358967856) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778560549) (lf 1153018271025725452) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 8707718980185845383210) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 140750642249788) (lf 4630618117)) (node (lf 2885984269) (lf 9372062965723380514840) (lf 2885984269) (lf 2885984269)) (node (lf 130306155323589) (lf 1098994319501459506) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 765693304540315668) (lf 15906676941) (lf 15906676941))) (node (node (lf 5167521805) (lf 3195253) (lf 5167521805) (lf 5167521805)) (node (lf 16443187379) (lf 116561118134336) (lf 16443187379) (lf 16443187379)) (node (lf 103367511432038938879508502) (lf 666607515668217864) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662515) (lf 882806692772347960) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893319) (lf 13825064995) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 1098994316682887176) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 1152999579327774732) (lf 1843423) (lf 1843423)) (node (lf 17114816755) (lf 1153049058962374692) (lf 17114816755) (lf 17114816755))) (node (node (lf 123705863954585) (lf 1144014369366392848) (lf 123705863954585) (lf 123705863954585)) (node (lf 7822338331541218279556) (lf 950356289404665892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 7231979437793722482700) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 1153019372953288752) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 8707746012778725933118) (lf 2617319431)) (node (lf 11068532859376584917004) (lf 7379562407478526738462) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 131405666967755) (lf 14966980668) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 1071938082557100052) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13892706443) (lf 3383707) (lf 13892706443) (lf 13892706443)) (node (lf 34638441930791) (lf 139651667968076) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 936838891573641224) (lf 1777753) (lf 1777753)) (node (lf 16443547861) (lf 140750240350270) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573028832560988168) (lf 16643981379) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356260921) (lf 1004407179904008204) (lf 35738356260921) (lf 35738356260921)) (node (lf 1153045214564909216) (lf 7231862344203410636812) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 115457101795695841518534718) (lf 1062940778772791334) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351813) (lf 1008918473160097808) (lf 1351813) (lf 1351813)) (node (lf 40136939708425) (lf 950352991003951142) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 1153055654421626892) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293461) (lf 8707718983484380266544) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 1153051260133146692) (lf 13745036271623)) (node (lf 12819193999) (lf 9150666011339979096094) (lf 12819193999) (lf 12819193999)) (node (lf 132505178579145) (lf 1062965523690389572) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662171752) (lf 792724804620124198) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3422724115) (lf 10201096216) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 7822320312737077985344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 1153018270757289992) (lf 16711950553) (lf 16711950553)) (node (lf 16577880247) (lf 765702100633337892) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080595979) (lf 1116999922857476160) (lf 2080595979) (lf 2080595979)) (node (lf 141300197695649) (lf 140752454795278) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990891) (lf 7231889365801174908940) (lf 1990891) (lf 1990891)) (node (lf 141304358969569) (lf 1153019372550635562) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 127005875298439) (lf 7822239225953552613400) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 122606955495466) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 765690006005432334) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326245) (lf 114361155158066) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1153055657374416952) (lf 1597575)) (node (lf 1044931881714614408) (lf 8265042148516679974936) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 59928551661581) (lf 116012436815920) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 765699907515662356) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10403029131) (lf 3162479) (lf 10403029131) (lf 10403029131)) (node (lf 16174817457) (lf 8265096208204882935862) (lf 16174817457) (lf 16174817457)) (node (lf 1098997070630109380) (lf 6493884492663606050824) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419314385) (lf 882802294725836848) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295408773) (lf 927841584031490102) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 950352988990685192) (lf 16711622839) (lf 16711622839)) (node (lf 1728667) (lf 1071971069651173384) (lf 1728667) (lf 1728667)) (node (lf 9445854497302812360920) (lf 1098968476816998436) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88521357615247) (lf 864777994168942608) (lf 88521357615247) (lf 88521357615247)) (node (lf 55531042086981) (lf 14966587452) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 828739301277106188) (lf 15638241445) (lf 15638241445)) (node (lf 3260675) (lf 1153029268155433002) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 17181573180) (lf 9463472261)) (node (lf 7315218445) (lf 7822239229252087496734) (lf 7315218445) (lf 7315218445)) (node (lf 1062963875027697860) (lf 1004407182856798264) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826572574823) (lf 1153014973027663892) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112159649513604) (lf 3252619) (lf 112159649513604) (lf 112159649513604)) (node (lf 12416491669) (lf 139650862661696) (lf 12416491669) (lf 12416491669)) (node (lf 2023641) (lf 87970057519112) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 104464342564924) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 14227767363) (lf 10671546503) (lf 10671546503)) (node (lf 69823216672799) (lf 950349690724188172) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 936830095748923404) (lf 1843297) (lf 1843297)) (node (lf 16846332141) (lf 1153055656032239652) (lf 16846332141) (lf 16846332141))) (node (node (lf 123708011454617) (lf 13825064976) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 116009483075620) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1153025967607234572) (lf 15638257831) (lf 15638257831)) (node (lf 3162383) (lf 8707691961886615994416) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 1098992671039324222) (lf 4765048839)) (node (lf 12819243179) (lf 8265006123018195828766) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125297862) (lf 129757338239036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718443) (lf 747687708834709540) (lf 17114718443) (lf 17114718443))) (node (node (lf 13892837519) (lf 3539327) (lf 13892837519) (lf 13892837519)) (node (lf 34638307680295) (lf 136353267253326) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385241) (lf 936839991085285384) (lf 5973385241) (lf 5973385241)) (node (lf 8121147507) (lf 127557308776552) (lf 8121147507) (lf 8121147507))) (node (node (lf 101715631349909) (lf 900825489529700416) (lf 101715631349909) (lf 101715631349909)) (node (lf 11806208975238779568176) (lf 1062965519932293132) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942183) (lf 8781388846397831544844) (lf 942183) (lf 942183)) (node (lf 141304358887615) (lf 1153029267886997542) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1324114369164140578) (lf 1144050653250650128) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 57729259970569) (lf 1004407181648838694) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 87970460172302) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473689) (lf 8707746005082144538672) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9739988966106397196292) (lf 3473761) (lf 140753327751276) (lf 9739988966106397196292)) (node (lf 16040386703) (lf 113261912113206) (lf 16040386703) (lf 16040386703)) (node (lf 1080978823360118984) (lf 129756533751916) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1657386792527921200) (lf 1062940782262845478) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12013756563) (lf 1008895936929988632) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8265096213702441074752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711884953) (lf 936849886690082824) (lf 16711884953) (lf 16711884953)) (node (lf 9372063017957968363702) (lf 8707628904894762926116) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671579283) (lf 1008922875703066708) (lf 10671579283) (lf 10671579283)) (node (lf 1153027620231119008) (lf 116008409333780) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1597603) (lf 8781415867995595816972) (lf 1597603) (lf 1597603)) (node (lf 17249018097) (lf 8781478934883053535274) (lf 17249018097) (lf 17249018097))) (node (node (lf 15637733541) (lf 109961363914776) (lf 15637733541) (lf 15637733541)) (node (lf 8560262142083443769540) (lf 116012436766762) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 936845489046159374) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260711) (lf 1062963873214988338) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155659) (lf 3244331) (lf 1062950674377441336) (lf 155659)) (node (lf 12416589989) (lf 131951596797976) (lf 12416589989) (lf 12416589989)) (node (lf 8560262142083443753096) (lf 1098994318964588586) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 114358739238926) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 3195235) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176731369614) (lf 139650191573046) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1745107) (lf 1062977069569114216) (lf 1745107) (lf 1745107)) (node (lf 141303419363561) (lf 93469226270762) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1243006692703223812) (lf 878307491057238046) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524816023577) (lf 8265096218100487585864) (lf 66524816023577) (lf 66524816023577)) (node (lf 680011) (lf 1062924286098374664) (lf 680011) (lf 680011)) (node (lf 66528306077753) (lf 8707655926492527198244) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805747853) (lf 1117024662070427760) (lf 10805747853) (lf 10805747853)) (node (lf 565315) (lf 1062965520469164052) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 792710504258076684) (lf 7047258181) (lf 7047258181)) (node (lf 17248821441) (lf 1044928579018129450) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 1071961172301299772) (lf 7158066364012550996100)) (node (lf 1342130965958639626) (lf 8265069170114444247064) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12249124504285601103884) (lf 1098994319367241776) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429734148749317144652) (lf 738671706776043540) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476885643) (lf 3342703) (lf 11476885643) (lf 11476885643)) (node (lf 11289920813158002606098) (lf 9150593966940080570422) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 729159) (lf 8707493781512778776584) (lf 729159) (lf 729159)) (node (lf 8892402629997261095088) (lf 1098975076840013872) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1677910023) (lf 13422362659) (lf 1677910023) (lf 1677910023)) (node (lf 1515673) (lf 1004407179635572744) (lf 1515673) (lf 1515673)) (node (lf 6510321749) (lf 720654015100207116) (lf 6510321749) (lf 6510321749)) (node (lf 9445854496202495295672) (lf 1153025969217847332) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8191210140627843104910) (lf 1144001175226662928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 129756533358700) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 882782497342455820) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 8707908131370195288106) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 1071986461069115452) (lf 11074117765)) (node (lf 7315365937) (lf 109961766567966) (lf 7315365937) (lf 7315365937)) (node (lf 1695823) (lf 1098994319904112696) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666995278) (lf 1153018271562596372) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 43432789811215) (lf 3473785) (lf 43432789811215) (lf 43432789811215)) (node (lf 134152768077988) (lf 131954818023496) (lf 134152768077988) (lf 134152768077988)) (node (lf 1827015) (lf 1098966279136378888) (lf 1827015) (lf 1827015)) (node (lf 1675405039932047444) (lf 130852622024764) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 31337759301653) (lf 15033983072) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114341567) (lf 950356287794053132) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818520) (lf 87970325954572) (lf 193520556818520) (lf 193520556818520)) (node (lf 16779215084) (lf 936845490656772134) (lf 16779215084) (lf 16779215084))) (node (node (lf 417827) (lf 17046683664) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 116012436717604) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 1062963870664851468) (lf 15503777959) (lf 15503777959)) (node (lf 3440913) (lf 114361020940336) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 8781713133058793504830) (lf 10134610055)) (node (lf 16040468647) (lf 8855355976573503766558) (lf 16040468647) (lf 16040468647)) (node (lf 114912858317001) (lf 122609506697278) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718415) (lf 855774099891798052) (lf 17114718415) (lf 17114718415))) (node (node (lf 26939175837705) (lf 105564055535632) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107957927) (lf 139652204838996) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973286937) (lf 936842190108573704) (lf 5973286937) (lf 5973286937)) (node (lf 8523800631) (lf 140753058922600) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969714099905612644488) (lf 954868685058244672) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691389089) (lf 122606285078542) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990885) (lf 747674507984289804) (lf 1990885) (lf 1990885)) (node (lf 9445881518900173848766) (lf 7231916403891613597738) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368199) (lf 7822131139562495524888) (lf 1368199) (lf 1368199)) (node (lf 114912455614661) (lf 140751649685542) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145191) (lf 140748226936846) (lf 16175145191) (lf 16175145191)) (node (lf 3473695) (lf 140751448440880) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3506477) (lf 1153029269094957112) (lf 1138821)) (node (lf 15637880997) (lf 7822284261949826400280) (lf 15637880997) (lf 15637880997)) (node (lf 13893214411) (lf 950360688256548912) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 140747018305550) (lf 16846282987) (lf 16846282987))) (node (node (lf 13490135177) (lf 3178857) (lf 13490135177) (lf 13490135177)) (node (lf 4362477585) (lf 8265042165009354391606) (lf 4362477585) (lf 4362477585)) (node (lf 1744981) (lf 1071986467847127148) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 1062942981286101034) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220755) (lf 1116999920575774750) (lf 1220755) (lf 1220755)) (node (lf 12953526455) (lf 9372026965513663807564) (lf 12953526455) (lf 12953526455)) (node (lf 614427) (lf 936853185225015304) (lf 614427) (lf 614427)) (node (lf 13872496543862660726840) (lf 1153022670682914852) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10335977612) (lf 10200743952) (lf 10335977612) (lf 10335977612)) (node (lf 1663171) (lf 116009886548010) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 8560081960708442816524) (lf 7315693605) (lf 7315693605)) (node (lf 141303419248833) (lf 140748897353770) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 1062957271447273532) (lf 2483101701)) (node (lf 3288686605) (lf 9150539907251877609496) (lf 3288686605) (lf 3288686605)) (node (lf 130305886871749) (lf 116010422599730) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 8560036929110215540756) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957195) (lf 3506545) (lf 1140957195) (lf 1140957195)) (node (lf 16308920467) (lf 109964048269376) (lf 16308920467) (lf 16308920467)) (node (lf 974919) (lf 639585917903945736) (lf 974919) (lf 974919)) (node (lf 8255348851) (lf 1071954578587369522) (lf 8255348851) (lf 8255348851))) (node (node (lf 3691241495) (lf 13690830883) (lf 3691241495) (lf 3691241495)) (node (lf 16711688377) (lf 122609506254856) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 7010402336126691033100) (lf 778319) (lf 778319)) (node (lf 2089211) (lf 1062963872275464228) (lf 2089211) (lf 2089211))) (node (node (lf 12953329823) (lf 954863182198259728) (lf 12953329823) (lf 12953329823)) (node (lf 125908377247941) (lf 950350791846445092) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 1071933684510588940) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 1153051258388316202) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 140753461166140) (lf 13221798021)) (node (lf 7315169293) (lf 131951999451166) (lf 7315169293) (lf 7315169293)) (node (lf 12322920488879339945998) (lf 122608297689148) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140203907735783) (lf 114359141892116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961593097067773902854) (lf 3219847) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1499191) (lf 123158993305676) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 738665109706276872) (lf 1630359) (lf 1630359)) (node (lf 16712114389) (lf 1044939577892864062) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330573011789929414664) (lf 16107724912) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325151) (lf 116007872462860) (lf 17114325151) (lf 17114325151)) (node (lf 141302345375905) (lf 6493992581253686394892) (lf 141302345375905) (lf 141302345375905)) (node (lf 14093884496544902398014) (lf 882796790993616934) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1466531) (lf 918844280247222288) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 1071972720797663268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 9003074034455920082956) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178773) (lf 1098975073886765104) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 1062963874422947908) (lf 13356032135)) (node (lf 12819194023) (lf 8855392005370522796062) (lf 12819194023) (lf 12819194023)) (node (lf 132505178595529) (lf 140752455188542) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 1071946882005975076) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1225005488064790536) (lf 878301993096364056) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 105015642742935) (lf 136355548954736) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 7231916385199915925512) (lf 16711885013) (lf 16711885013)) (node (lf 16712130791) (lf 1153012775078117412) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822190145161560200) (lf 1080969471201927232) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 141300197744801) (lf 122605076447246) (lf 141300197744801) (lf 141300197744801)) (node (lf 1990887) (lf 6789167508031340363788) (lf 1990887) (lf 1990887)) (node (lf 17249067233) (lf 9002803834970951778346) (lf 17249067233) (lf 17249067233))) (node (node (lf 15503515783) (lf 7379517368183718068248) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035269) (lf 950360687853895722) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 8707601871202370748430) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 1153051258790969392) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 1153049060304551992) (lf 1138823)) (node (lf 15637815433) (lf 7527172385566955733016) (lf 15637815433) (lf 15637815433)) (node (lf 13893197963) (lf 950363986791481392) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 140751448162318) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 3342697) (lf 2885787659) (lf 2885787659)) (node (lf 1369155863667154960) (lf 9371864823832450269238) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 102762089264516544363790356) (lf 140753864745076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347153) (lf 828759099197292592) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14295441557) (lf 13087719478) (lf 14295441557) (lf 14295441557)) (node (lf 12953526455) (lf 9150666041026793046100) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 1153029265873731592) (lf 1826971) (lf 1826971)) (node (lf 141303956283625) (lf 1044925280483246116) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10551960982613777399830) (lf 1116976278524854288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 42336097181701) (lf 116010826072120) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906709733) (lf 801717703512834060) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 1153025969620500522) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 127557308317756) (lf 2483200005)) (node (lf 7315218469) (lf 100066161770526) (lf 7315218469) (lf 7315218469)) (node (lf 114912724033677) (lf 140751649783858) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218402152652) (lf 936842190913880084) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9887797105876965343236) (lf 3228021) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12013838485) (lf 123158187999296) (lf 12013838485) (lf 12013838485)) (node (lf 1777875) (lf 936830095480487944) (lf 1777875) (lf 1777875)) (node (lf 16846348531) (lf 114361558630456) (lf 16846348531) (lf 16846348531))) (node (node (lf 12282175639) (lf 13825761358) (lf 12282175639) (lf 12282175639)) (node (lf 35738356211743) (lf 140751649439752) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827023) (lf 6272559594774731063308) (lf 1827023) (lf 1827023)) (node (lf 17114816747) (lf 8781713118765142343716) (lf 17114816747) (lf 17114816747))) (node (node (lf 12953329817) (lf 12885426192) (lf 12953329817) (lf 12953329817)) (node (lf 8412634141899923931268) (lf 1004399484933111844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 8560145011103226118156) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 828759092486406192) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3440973) (lf 1153029269497610302) (lf 4764803079)) (node (lf 11068532865974057385996) (lf 7527136360068471586846) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 114912858267791) (lf 127557509644348) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734831) (lf 140747420958740) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671480967) (lf 3441023) (lf 10671480967) (lf 10671480967)) (node (lf 34638441930775) (lf 116562057658446) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510288981) (lf 8707601867903835865096) (lf 6510288981) (lf 6510288981)) (node (lf 2007269) (lf 114362363936836) (lf 2007269) (lf 2007269))) (node (node (lf 10330573028832560971784) (lf 16644595832) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356260913) (lf 950367282910494732) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214564843680) (lf 936838891842076684) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358985975) (lf 1071947978161750054) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1876133) (lf 1117005965339246608) (lf 1876133) (lf 1876133)) (node (lf 57729259986953) (lf 950356289538883622) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820872) (lf 738678309348737038) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326229) (lf 8781505959779352690736) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 1153052359644790852) (lf 13745036271621)) (node (lf 16040583339) (lf 105565330604086) (lf 16040583339) (lf 16040583339)) (node (lf 132506252353741) (lf 1098994320709419076) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 91270203015206) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10134659219) (lf 13087473688) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8855355995265201438784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 801715504489578504) (lf 15101272217) (lf 15101272217)) (node (lf 17114783975) (lf 7010528450110397169700) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302683) (lf 1008916278633300040) (lf 1302683) (lf 1302683)) (node (lf 141300197630113) (lf 950350790772703252) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925315) (lf 936842190377009164) (lf 1925315) (lf 1925315)) (node (lf 141304358969537) (lf 828755793951522858) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11879637157) (lf 9150404799263056248856) (lf 11879637157) (lf 11879637157)) (node (lf 128107668971721) (lf 950363986388828202) (lf 128107668971721) (lf 128107668971721)) (node (lf 16712081641) (lf 936842190511226894) (lf 16712081641) (lf 16712081641)) (node (lf 3162407) (lf 1044932977064640562) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 882809985133166652) (lf 1204363)) (node (lf 1044936279761125512) (lf 9150485864056349065240) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12249124504285601153092) (lf 122609506582576) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584194667) (lf 792721505279934484) (lf 7584194667) (lf 7584194667))) (node (node (lf 11476770955) (lf 3211631) (lf 11476770955) (lf 11476770955)) (node (lf 16174817457) (lf 8855392018564662329398) (lf 16174817457) (lf 16174817457)) (node (lf 972894631594852500) (lf 630578718649188360) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419314353) (lf 114361021759536) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1745045) (lf 1008906383028650038) (lf 1745045) (lf 1745045)) (node (lf 136901614297241) (lf 950356287525617672) (lf 136901614297241) (lf 136901614297241)) (node (lf 2056395) (lf 1098992667415445512) (lf 2056395) (lf 2056395)) (node (lf 9445854497302812360888) (lf 140748494700580) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014166282395) (lf 900806791724777488) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734412128261) (lf 122608298491966) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 936849886958518284) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 1044949474168602666) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 1062977062656868412) (lf 10000343173)) (node (lf 4094042149) (lf 8264961087021922041886) (lf 4094042149) (lf 4094042149)) (node (lf 936861435992506508) (lf 950367285863284792) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574799) (lf 792714902304587796) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 16443187365) (lf 112163608428616) (lf 16443187365) (lf 16443187365)) (node (lf 1777815) (lf 855771899257929736) (lf 1777815) (lf 1777815)) (node (lf 66528306159701) (lf 107762877497404) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282224791) (lf 14228676692) (lf 12282224791) (lf 12282224791)) (node (lf 12953575607) (lf 1004392886252634124) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 738678309214519308) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17248985325) (lf 765703200144965670) (lf 17248985325) (lf 17248985325))) (node (node (lf 1008911880453079192) (lf 14227767312) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5302198343) (lf 90166329311268) (lf 5302198343) (lf 5302198343)) (node (lf 16577847527) (lf 936856484028383244) (lf 16577847527) (lf 16577847527)) (node (lf 3244303) (lf 9002839867066505691184) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 140751448555582) (lf 9597689991)) (node (lf 11879669903) (lf 8855301933377975222302) (lf 11879669903) (lf 11879669903)) (node (lf 8191291231262545068174) (lf 130856044576828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943823) (lf 765702107344224292) (lf 16040943823) (lf 16040943823))) (node (node (lf 927828394254614662) (lf 1597475) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407855638) (lf 139651802185806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 1153012773199069192) (lf 6510288969) (lf 6510288969)) (node (lf 8523817079) (lf 129756332032108) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715631349897) (lf 900827140743299136) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441187619047702584) (lf 1062972117002059788) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942187) (lf 1153011673955860492) (lf 942187) (lf 942187)) (node (lf 140204578889919) (lf 1153049059096592422) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1324114368157466630) (lf 86871619387416) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12101532535098123534404) (lf 1044951123167608870) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13282196226605860044872) (lf 855771899660582926) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490073) (lf 1153029268558086192) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205138888510980100) (lf 3490145) (lf 140753864622196) (lf 9740205138888510980100)) (node (lf 16040583311) (lf 116560447045686) (lf 16040583311) (lf 16040583311)) (node (lf 1080987069898670284) (lf 129757339058284) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107241) (lf 140748629737510) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 1008913529116033048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 8855392024062220468288) (lf 1515577) (lf 1515577)) (node (lf 9150593986187708924056) (lf 855758700152324104) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2039929) (lf 8781415881189735350308) (lf 2039929) (lf 2039929))) (node (node (lf 10671579275) (lf 1008922877850550356) (lf 10671579275) (lf 10671579275)) (node (lf 1153027620231053472) (lf 1004407180440879124) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8929278100447367282850) (lf 9002776796880513089548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 1153022671085568042) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416589991) (lf 112160387203096) (lf 12416589991) (lf 12416589991)) (node (lf 7969930299079227113608) (lf 122609506533418) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 1153018271159943182) (lf 1925227) (lf 1925227)) (node (lf 3309863) (lf 1153049059901898802) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p34937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16cc15290f903c50b6e0cf8cd50ab60eec2c782db1a35156e2ad8d1d04c244422adc19f19aa07043fd8cdd0ab643fc67c91191a1e0b743028ce704be32c402c81e30ff2233c40b855f05491fee12d82672206339a1ddd1191a1e43fc67c83bb0ff60b7466e82671a3a16bc1018d188ff7067c66a81c1222a3474130826704da339c66e8cb100b202641138807117a1fec0ed51158aba43fc67c819f19aa07042d98cdd04b609946738cb10132089c40388bd10320a921ddc3bb1a36067c88a8cd483a707040e943bb8776446468790ff19f2067c66a81c11a0608cc673825f04b632c466e805905ba078c3fb88cd0fda074a001c1e30006089a88ccd03225244646735129833e335412e87278e4e33c2893c09f0451446e16a85b322354496053852483bb07044128829119a228c3fb87f103ba076c2ac800103a5448e03384d2a19712ec25e90caa2431f4c45187f0a23f1bc488ec4f90bf61c8a88dc1c103b944660cf823319a9445e2ad81e2a22b0934681484390ea210a889c7990fd944460cf8cd519ce08cc681510f88661492886c3c50809442e2188524a20f16c42ee50ff839e067c66a8d03049608cc12690fe9a2b0f1c0134cb7870e124c1d143bb8b3e067c66a8029007600dc0198d15196e32941c5849b07751c9e11f8d028e3f1c7c25e8726912722f444947b9919e1ee2881c6051a391e4e3c9800aa203070c16982a48f2f1e5c005419f833e33c40e48d03048a08b412390ff994a339c68d90fb813e4402690c38f0a49330e33885d8965f18542924b2d916a233c4484407880e0a5a595c38b077710ec1dd4b29870e164424983a4902b10bc29247e1919a20523d5c1550f561f8245cc51f08811e8e36281090f4622ea446c38b0775201603784d28f530e1c1d287a78d8a1e7e420879b914622e23ccc8cd0fed1e563cd87fa8d5f15843d3888c8d5b18243058524880f1fdc466881083eb15fc01381f50afe009c37d83d982820bea16dc73f1a410b664678804833f07dc0cf42a381ea0a8a0cfc20719fa0b646878cdd05aa067c68f81c3080e32dc10582b91a3233e42d880f50546205c3cc87f903b90b6612e8ce7033e347c15c8cf919ba070c1038cfd05a6101c65b80f50546205c3cc87f9041634642d88b2a833f337487f819f041634620cfc20719fa16c43838585080e32dc35685dd07a2441c36388b30f2a1fdc1038cfd0e0e16142038cb70b621ab42ee83d1220e1b1c45c879f1082176416d82d905aa43ec67c86bd033e19241ec8d148c930e2c02785a9076d0f662038cb707a2441c2c28b2d16520e1c01c83d907a60e9425a88710f52218446b86490c4a346a324c89d110a19ac2d8858503862cb42d186370bfe181c30685611a3a339c35790e50e9e1924205844c965743941348cb0833f101c65b841b033e34541c380390749067e1038cfd05aa343c20381c916562cbc1c5804f0b520ee425084ef09d613c48858d1b085e440c35c85250e86330c1b6819f037d442e335866d1a4234741b691098eba1e42883c48f09263454882c38b009e16a41dc46ad840e33f4383858505aa343c87d8cf9080e32dc0e488910f3222d436386c3091e124c3568d150716013c2d483bb1a06440c68d823b04ba339a881cd03059e10ec65282390562339c00f91018c1a08a287fccdd0386101c65b820719fa082c68c85850e0e16c4880848f092634541c5804f0b520ee41e885dd21fe223a880c20b040e337468c85b119fa1c1c0e190ff0b0a22cc36347d5838607723d1c7a30fa943fe3ca87f703b9200e4668802a1fb183431b50fb840e33f416981c30d62101c65b80f5054e205c3cc87f9041634642d881dc880f082c15b82c31a3233e468f8585080d43e63fc90f7919e205a203c6b1038e081c67e81f70416337468c82d30e0e1b0c45987950fee20542038005054d43d625f82faa1e7104c22050f189f61012877d0b9031d43b627684a0a1d71eec41fc8bd107d43a630b80a9045122263cd88890ac1439e2758552a1cb071402c81dea1c71f0c870c8d50fc5437e2cd85fca1bb405481e835520bd436e02a85b103bd436611082190b3a17f286bc4b9096e05ec0548524a1ab06ec1908382a1a715fc3288636a1a31b7c38790cf86c6433646188c51061432e29a854d0a961d8428f845c90a322b442850c98a6a11a4207845ea18f05dc0d150c596a62d5426950c3a17e19a235bc4d30a4a1adc2bf87370df905f60be81ab02fe009a203c5b103c1100620384bb080143061c584370b52047c1dd50bf8c22183c29250bd882a14943078464a17713ec0b550b982f205ec013486990f2178646888688bbf17842ac85dea16f102c21050b5882e1192859c34f159512b625984ad0e9d42c629b83c3081e119c22f50af8a6a11b41e18462a15b0f0c29a846d08bd42ae29a84730aa142a6207843ca14f1f8c46a87d882df1d3c3f4888111b505960b784bf02c942962d786050c8d05f609c817d0355428e2cc85fca14318b431a857ea13f023c201509d89d20c14386509b866e424284cc4d1097a023c08a9097864e05aa84ac52d09ae149c2a1509382ee0692848c12f032d423e2948420a11b347468d866f19e1422e29684e30a8d422629490878a5a14fe271853e9aab0274050852499473554019802f194535566aa802b19a542162c685951e6d) (ReplayFast.packedGroup 6 0x447e18e911ea18f14ec86350b58a6e42d21d9c38b07650ee61c583b88d77122c35d40ff891a03fa2abc5350aad154e29a85528aa314d42a844a5890e129224fc487093d128e24384a288330e3c20c43b587160ed21dbc38b076d117e29b845e879f0e341e74229839a08a2230c53708c1117629b845c88c714dc23144658a6e11923b4c5390ed11d8629c87608ecb14e43b24cd5833e3352158c1cf056106a629d81a8a12714ec84941a38a76068a0d2c53b0349069e29d81a68ec714e43b147678a721d9a8edc4f323b50d060d78340a35b1cbc8d651818686460289bc6f3226d43ee0e690faa1d3073487450ab89e642aa8f8c0ad01dd47be09f91ed869206ae29d81aa90ff1b4443f871e894313bc243811f094147ae1e284d28f570654287844c8a7f138c296815522be14fa36ac4e3212a1eac441449d8efa1b4424e874323c647421d5c4870daa0eaa687c6f71a1d47a68f191e50e89479e365864aa33f121c08f919ea3cb18a48c651e38c5e1b5c3a451e18a6e0f0c26951df80e60e441ff51dd8926309a8edc53508e6154a42dc88110b545a629a91688a8714b42a151d982aa0b7438751d788d210f233bc71d0e82172c30d8676a19b14cc0928196915714e44188833118a22b446188ab0e1e19ec36d86390ec10d76866835ca3ab1b4439051d38fb605528e8c7330e6215fa8e7c5230e8d213e462884ea39b457c0a651cb8c5e18a42bf51418eda1cbc8a045558a6a1e0c2aa48d58e1e22fc469c8d50a62234c3a751418a72450240cc8bd103147263be872f0a721bb48a0514b8de21b448a54d1d9a3a12ac254816ea38f1b44195871ea38b1b8c38751c38c361d128abc4f122ad125e2428496901314cc40451b789de46da8e0c1c9058d46fe3b586ed0e4146f61c983de8f43002c43a87a0a2cb14cc8b251578db24532848c12502a121b6299833d212121761e1915682cf133c0b347dd90a21f7241cc88110d91f3641c87cc82af235442e414d82ae12ac0a651bb8f0646128d9c539236546e623a8444a36f121c2504eb3890e3aca2e3c4870b8d46d641b8364a3671db432b8764a36322b445551af897e1344390449d8dde178c38e43ab875612728d6c5390ed61bb43b150ed890e1b6487644a18d9e12828d5c82d06c54536243914c902f14cc40b47fb86261fea0b7c53102dd0bd627482f4a2b7466c38651198a624462090c12122b546a63c291a7853a0dea8d2c40f0a49468e2048524a34302ec0c742f582a20b7438642f385e6134417a516da2da1c220b7c16f032d460637c85390ee246028cfc6d9094146762078482a2d713dc09b831322d520260cb880906c5466e2f088c0a333121c8765197890a0e4c24a5195807a02f240ec8d51039464e32e918ca3230b040c5518fa26222fa437c8d510de12d28c6c6f30dee15fa8c5c59f0c6d46262889126a30f121c08b84f10941461629a847909e6154241bc839106d460e46c8863915a218a8c0c72f0ec545fe03d8154a2fb1b643a1517b864605928bcc7870aa945de27291758baa1c3a8b8c535036245c21a0c177068145ce6aa8026a2e304fc1a4909290ff178c43f916f8e621d0a8b6c4af07c545ae08a8168a2d311dc2a8487f8bde21fc2bf51678962053a8a2c07b029d21fe31487330e81150626f85408fc720b441a88d511021f8c43f9145032d459629f81251106065c3f5c8390fd5458e291874290432314410516182a2457e43d87db918a1f6a8aec6ef0dd615fa8adc111004d205e40b8196a2b320b441a88d511021f8c43f81970a0a150a88bc339222e44b245bc8bd116d455e32a845ca27b44f43f151558e6e1cd42bf513789161cd435d47e98fd244dc1b05153890e1282759c3a709393a6e759835b1d354546243849ca29f220443f514d822e12828a5c3150e414526303867f03c5429e8538150a28f14e41a786570ecd45162558542a2871974331857ea283195c3b0464f8ee61bb429c86c90d9a1cbc3b0864b8c96193c2bf513f89fa05a268ec5311a3944f646a8876868314ec1a0813f034934762a1887711aa1f8c4698d1ca27713f467e513990fe44de4408834996314d40dc8cb0a26b13e42fa8724a26704d4013478d8a6a13d43c6513191aa234a897c6330e8944b629886e706721d3a895c877212944a608a818aa24f14c4373833d0e9d1e360dd878ca2331d3c88bc8d311aa20b41af51158226043401351118a6a32c2881c5350aa9439e1e184048f1b1e342aa4d1f890a135c24c8869212934760cb84b30e9d32c627a8cb09a3304cc0b44d0f8b6e1d8267ec13702d133e636486cd0afd337644087e899631dfc2aa481b90fe2204464481786be20263f188d510591fee09b86f905ed1fde19b83031d651f7e29a90e68e4f13b424f45c7874e127a2e2c30709d205522afc07f0ab71fdc46687ac8777171c2e284d28007067c66a80030e4d0b7646482db91021f7a0f1c5970c6d07060e69126800743fc67c82db1a3e1ac40cf8cd52232343c0e081e319ce000c66e82650ff632c404c8227100e22f440c82a505a207fc67e400383c6339c87f8cf905b6347c358819f19aa446468781c105ba0a9440d88a30ffa20241dd8cb104da347430285b300050eee04c8059222e089a0f1d0ff19f20b6c68f86b1033e335488c8d0f0382097c12d82611962337468e82dd00b2)) (q (ReplayFast.packedGroup 6 0x4cfe18b92f2a67b003c048520d8d7a4832901c29924054cee0528026a6730a6497a533788e219643545285818e0efc94253358df24c8a999c30f26630cfc8d4532f8d7a215484e532da12a4cae8c48876a65311ac23051e7a3ce1d82325d1e50c961d82993c04311194c9618b91a6a647195c3b35321872210fa98fc78b263b0c6414e92f0a26b1e2c89a531b8a464c6621c818ea62f44f484a53158bd64742989c34723594c4626881aaa5ff0b2416682ab03aa4bfc013530f9046208466e886d91ae21b2986c1e504354c2e043808d004d4c260eb821aa60f17b42f9857e8f4b1e9400553058ee21cbc3a153038c0e15fa980c00f25ff02e487752fd8cce1da2954c0c72552113a97dc0e9032a02b40b8818ea5f3031c07452f7818e065297ac87b0fb621dc40e812902a2055408080730592088415081d905c14bce14c837aa5e30cfc1bd52ef908a1fd2976c5f70e3d4bae330865b0afd05fe2d083b681a705fc06981a2879f0f3c26952e9818e48c2973c39108854ac69588194a5cb132c07f52e391924b868a78542a5bf0c9c0b252dda526063a96dc4cd08094b661e1845ca5af454c24f86bd072247e296ad14f0a89479631791e4a5a701241da52d189a205a2967c52108814b3602492cb8b4a0ee2964c4fd0bee0ccc39252c78772168422052c583564b0e06880d7004d4b068e7818aa44702fc235840f24454afe85c818aa4eb0efc93a50a988d642a295ec1e700e14aee3b5872f25731bb43b052b78976133c0b552b58be215fa959c4fd066605aa879c63308ea02e487952b189621132957c6bd0e8d4a8608a92a0a55b172c38452ab8c7e114422784b12553143c0ca52a7878611fa952c6630cba33e2951c6070c6d4a861958164a53f018c10d529d899a119294dc72f0eda494294cc63308ea10f494bc51f0e8d4a568b08542a52701241db5291824a031c0a792498fb64922947c09b01794a360bd80bca47f11bc91f528b89e6154a944c177027e4a1e1a481a4a2cf0f941f1849322cd474e8e99248a50b0f844279248a48b139c35e84a507220f9492283e0a507147c221528183da1bec2e4527f80e6100a93ec1d5017949ee368871ea4f3017c04852678dbe499a93bc12524eb031c29752738ec61d8419a86390336113c938c8630fcd49be8e88524a4db1d143a185250b3e182c31b526b887202f2934c4b30e19499e31f874ca4cb02fc0745263899a1c92930c3112409497e319912f23c6147c220843d00920ee292ec34924091bd637a82ad0d75496e286874ca4b314443a752579aaa02f28c4d0e1226221b68c4886ca4ab13ac8cf52538ede1cbc928c6f906961d8a927c4eb0aa1493636f874ca43300fc048413b82764862925c0b9246949263f288610a5d491e91982dd21394916258870702a9490e01e80bd002e0242920c6df0e9d47b605f91eca38b0c148e2523f8786117a91ec4ed233d48ee3978790a47347443a1523784fa086a91ac413087d48ce094830502a948c61df844ca45f1764916c847112145b62ea916ca45716a416647ab82821eaa914c4f50f121542913c4f50efe1542912c88d0b4216943a352238cb21182434c8690929488624b85e1243f21e42a141398272009a90ec4f90bf6233e4678402a43701cc1f05219855603fa90bc5a5076d466e8cd8494a42b103c22e52138a1e1132908c54310d21262907c4a50c920b32906c61b0e91482e3978764a4131e8442552078b360eda902c1e505f50f660f583d8a3f347e4384520383ca0882900c7930f9d47fe3098228a2b305543ed9158a3fb1cbc3b151fb9036151a8fcc4af07bd456643d8546a1a74384860c8770a8d42f639787609a3f102c22548d1856e07f417c48cf899a1c8a466c04d076d23160f282f2918710ac29248bd83ae075444648b5805a040c03f87970f5d22b601f8043093d229e0a088a380ca134a3d5c13b004d14be29787aa913b181c869487f8efa21fa44cc52d22b11f8e29687e28f5316443d4417d8a7605f244bc5271a3d222e29b90bc9103011c860485d88de2172151c1c705450666299819883b7070c0ed45478a5a151a153c1c7054d0a960e382a48553071c15441df8386077a113c1c5044d0e861c383a087470e1c1d143a5870e0e92226c52f089912662428498892b121424a45458a5a15123a7c5310e9d06562998194833714cc0cd47518a621d423a6c5310e991d56298875488a714bc22944518a5e1142225c52f0895113e297844e8f9722043e547b1917a1ec2423c8cf108d1e5e4678796910f233c45a483d919e20f23e8c8cf0fa11fbe46787ee910b233c44c4859915a21623e4c8ad0f9112d646284b490ab2314461482b91a22152405c8d110151e9641587a490eb20ac45348739056225a422c82b10891f0643a87c08f6721d43d94829914620a23e9c8a30fa515864668560878323341e04793919a1e4a438c8cd11391ef646687bc8ac322142b0484b91161582423c8870ac1144e4398512896b21c425a43c1908e0f02424c84907811e9642583c080171e94005479d8f3a002a8fbc5b103c3070c0f045418a5a15028fac12f032f14cc0cb4eb389da3aca8f9c177035a04cc0d247538a621d4a84ec6e32139426e299909a9a1f14e468751b38e5e46ca8b5c1b922d544ee18f913a8e4f121c39351798a6a45e2594c0391651) (q (ReplayFast.packedGroup 6 0x14e429a84b90d025182605c18705992f4e6328c0b04662f4a890c4c90a7214d425c869928c12dfe1a984c909962dfc6278b99a89e44849024b7f96fe51bc5cc8b9ea8df2dfc1a99121173d2dfe1a985350a7651d45bf5437983231ae123822d18d54486188944e96ff0d4c2648535099614ec25c9437037e51240a2816b16fe513c10082fa96ff50dc26484cb0402085c17d8c6904122dfc5e282cd058a00dc35a82b10b1203c40e99121020d50dea1b946ea88351045c6546ba8d6074aa20cb9504562e42615cc6f288230aa635cc6b21f62fe2a3cc245183151de29a853b28eb0c9c0df5473a8e62d245a8823f167d51cea398bb7048a2f02a39c2410496305290fc4e5243d51c63918790a8c31e4439f8722a89b5134a305467a8ce093c1258c5ca883132429c84cb0a765102a37cc19187a0d6c627544d86a65132a36c7d10f5d51ae3d987f2a8d315b431b5467978209445e654658a2a1d1aa31c2bf0e85518628b818ca8bf0a042e18668a87350e4a26545da8561a1ca1d545b80c6017c142544ba89631925b3c0c716cd513e29c853b289e516ca228abca8b7513c53b51d9824a4762a2cc36b06da2eb2a0fc4c90996507aa2bcc6f06ee2e7aa01c325280551568899430a86f50dc60a835518212e661aa8b98a8a71ac4361544f8a76513ca28c33b067228daa27c539150e14e429d833714a5513628b9449031d512e625835b1855512629a853b022a06faa23cb9d172a0d6c5cc5445867a2912a21c055285151061a8826305f150fe16a87d4a87b01540f0543b8a2a14e429a87910da21d1aa1cc5370a765062a1bc35706b230eaa1ac671286716bc2ed543180b250a2a17c063004d50b602c81daa85716dc29b85390c0e19fc33454298b66077aa13c09b01bd5096188930ca8470164a10c5b103bd507e18782faa83b145c0c7541b8586063aa0cc09b281d505e0b581bea82b077ca09c5db282321cc400540f80be037aa06c4f7220543ae01a83a121d602da037c06f00d2117aa05c78527ed50261f88648a80f01fc42287b4a80b06dc0c854038f024752869c0c721a60662a00c4ef0d9e4542328c651079211721fac3f50b36010c1dc48cf89f2233a38ec5970b3e1c729ffc4df0a8d4ff625384b10a8644f40cb53fb9b0e3c0c1278fcaa7f317c439151018d6244029fbc60d27eb168c31b4ee59dd23a943398ee4a7531b7c9d453f3822e127a9f8c6850c6d4ed627093b50a8d4fbe8d8887ca76b4ed443e53ed8b4216943a453eba7d63f44784824b1b294fae9f58f1f048236ca9f5c23f048a357a9e9d3d31e0236041258f8ea7a74f4c11c82331abd4f4e9e98f1ea7d34fa478a82351b514fa611c82331aad4f9e7c28d7704963be29e4c2cd01f60ac27fecffd279235c411b8d50a79308f49e44ffd9b5a3c6411a8f889feb3fd411c824b1df93fd66bd82331ab536667fa8d9904a23ff29f2c23d20714f8e3b892f2a7c3244c48b918ca5e70c8497953df9f5208cc79a53dd8ee24f6e3978744a7b3075c36b82c6a7af10e423f53d58f9a220a9e9cdb327a308d47c753cf8baa41129e6c1bd22f14f2e6a082331a7d4f261278ef4a78f02249e2c083004d4f0e2759102a78306bc9d053bf89c2150a9dec44f277714042a153b98a52150a9dbc27104394d26271807b0a8e457c919522da45a176a995c12f0dc6138419e934b24034cac2a151fb805a43340cd850b02ea05cc02984b502120e2490046ab88ea18cc355517589c247ec8ba45c789da3acc2e386bd02024d22170c1c3038e0b829dad1b10cf11f761e383fe87cb13a42ea807b02aa1f741f253b389d205429d8c50d08954d263719348a75f17e420253ad8bce4eae0f485c8a7531c348c7874c882f105c01353a789da171a9d2c60b08314e8e2b685fca74305dc0c6539f8ca60a12597c22921d22cba9ced18d0ecd464e8aa87638ec6464c3b2521f8726149c85b882b243d4e6e28f843ca73312fc2678402a72f1e148975395a27a421a908c52724214e4e0d79390a52b149c26b9294a72305dc0c5538f8bb601fc9c6c7b311294e2e22c847ea713102c22753878a3e1d929a7c129269d04e609e8138a70b18e43b041a9868a06a29c1c5d51dcd4e0606e81a6a2b70e4c8ad8494a6ff15d431b537d868e1d9a853c12f214e47d2948c3bf25214dee11482790e6e1da29bad37526fa4dec7b1824b1ad94df61158241047e35c29bdc233046a361a9bad3751e06353c11c8ef0a6eb4dd46a682451de94de61158243047e3e229bbc233046e3f2a9bac22f045a35429b9c0f702854dc67e78d9304723dba9b4c4e126d14dbe23d86a8a6db0134446529180f64a429b5c5030a854da626d84e914554d9e295849887d30fdc1f484d28b7716ec2dc84d2a6c74d8c22f4a1da6ce4d9427084e909ca28729b3c4d709ba136450e5365945e138c58a536384fe11729b0c82b08494d7e119823f1ee14d7631980bca6b71b9c9a2d3450a8545868b09088a6b304a40a853578726125a9aad2e30e194d4e36f86e313f12aa636f86e315514d4627488550fb61c3c2598150a69f0494520534d88e2155a9a5c5050a0605ba9a4c12905e9376627991029a4f349c65580e71bb10eb617982b7043104761d6811d0e4d4c9e99383fca68f18cc854513586321bc489a534591a621da9a1c63308794d0627c85f507f9) (ReplayFast.packedGroup 6 0x1c3a42dc625215a42bc2048639084a216ca4b501389d247626cfc54f2022367c39f8b2b030e404c724d00d09263922a4fc0b50c4a109c33e885b90b622ba8fec76f23f9527678393771ed93ce67d6904904663ce2a3ac11528e937e67058def046637e2a4dcf7b0e0e3eb2a4cc38d0912134aa4bc6250cf1525645e8222a29b323427892172299524e6c984931a71524609880fe82d312dc2628168a5a312f4968548f826a01c295ec3c7257952360e781cb05f1522e291818ca03b3f147e784931c7d059e25d81669c9740747258493201d52261e38070a90f10141ff859b111952160bd8115064e46568ca81648e2305e40e782b10af642e2385c70b09521c42a41c6df290318fc3a991832711466e29584db0baa0e4c8cd8710a8ff0d2c37c813706364812a3ec2cd058a1ad4158547981aa42d2a3bc337135151d604792dea8e312ec2a9546f823e454aa32c531226221bc2849240827b14ac9ab40f7827a03dc01353e18df24f829bdc0a526f5491e2749246976f0cfc5db5445867251129bbc22b26ed4d969b49364a38b13a48e2523389d248ca1e0c389078121261c488489d3714e474d449b8b4a126a42ec53910b9488626b852724415186275849ea81b06e4a0653cd89ee4f321d5c4ed07554ec631f93b10ea1105e23184610796105aa2ec177035a062aa2cc54128af21f48d8867ca89f0a7c3bd837a9a3306b468c4c69884e31a484a4e9b89120e3427e86ed09a50d5e74d835506ae3a5aa24cecb04723a4a9f1c34727c5511e7458ec104763b7aa1cc7810da21d22a0ecfa11fc608b481c541789c613744bf53f3815a064289dc1152275475e1c5838f23ad4fa62759150a7cf047c36c92c0a78b04540c853438a46062a9a0c5230e894c5e1c5838d09f6100a95ad3e927cd47c63a791bf8966065a8b2c29f070544f60e88ffd049a3fd2612c53909120e3437c8c24992f11ac1c5838f2685324e280844e991b13c49f94c6f8e5e14e4635c38f091205dc2924c6990b221f2633c38b071e18cc2214c4b87160e349a04c3d89fa452a61dc4ef093d30ae27e8489071a1bc4612c13709a5306698b819697f31b4427e832b237d25864b0839312d12fc618393b297bb47c4877449b89360ee22f5c5eb2569183e2db860f0afd2f4e2e59424979b44f40cc4bb98a0614448b24bb783ca507a5d9c3b908792e7e5939473167643ec5bfcb7f173e2fd411f8bb2973f08b4a1c4b7f982a2edc1198bea96bf003400b80bc967751bc59d823f049a309259dcbb7048e2f32595c0490b422caa174cb2705d251cc59d8c15176e08cc1268beb21f6309259dcb2705d251cc59d8bc1045a091c5d990fb17992cee59382e928e608fc115946f21f62fd2174c5350a762ceca3a8b9f16762f4c59382e916be513c6278bf9045a30625afc4c90a6a132c29d84b905f607eca0b42e9973e2ee415c8b3b17a650740ea81d703922dfc59385170a2a132429c853b09720d445ee82e902761bd4492802701360a143268b5f0e425174391464d8ca619342bf4b9f96762f4ca0e81d50a2e14e429d809f173e0d445ee813b23212e7e5e9941d21f62c9ca328b9e97bb14d4265853b097206fc041816a97a7512459d4bb98992132c5dc8bd305ee513c627945917f12f4e2648539099614ec1a88bc583ca0be25dccb27099214e4265853b173e2ee417c835096ab313ca3c8b5496772c9c5ca8b9d167608b41238b9121f62eaa5dccb270a7214ec5cf81e506a12e7e26484cb05ee513c60c8c6b189d2e665ca8b9d048e2eaa59dcb95173a091459d4b5f8a2a14e429a8b5e964f2c9c12e829905362f145cc8bd3288e0b34a24946097332f1414d8299164e09ac29c853504162f743c88c930a6a14e414c829b178a082c5ee879117722e7c5cc828d16fe14dca3e8c8d0e0e325c15c8c2a97bb132425c8725288e1c8a5dccbc505320a6c593825d099214e429a84b917e230ec1198bb91896082ca239470978b0a64593825d28ee081ca304b279732319c61e81ff040e08541098bdd178a31a49e28b2698cf0a6c17f84b928ae2e646379447099214d429c87910e4614dc29a85fb0902319aa3ecb030c7e2beaa2bcb9928ad516611c8b54973f2e64a3e9459173e0ddc6374b9f97322e7ca2cd45928fb2dfc29c8abca8f714dc29a93d6a8cf01cc0774b99866a1324265829917312d7e3c88742967f519c5a88b3f049a2d7a5c6cb9d175609345c6544d8e7e0b32a25c6190afd51065ca8b9d047e2e3286dc1c321b550ee26384cb25794f160e1802f0b12436c5d6d11303a52dfe1a985390a6a14ec5bf8351278a0c4c0df8baca32307341148577004d2eb69e2944d0a2e14545d6818b23220af43a390fb288150e61158bc0975b4f145d694390a2e145434c91910e8d50e629d853906a62dfc1a893c506260c5429a879106a614d429d81bf17594f161a993c528720a6ca258bad287644841059461973a2e441198b8ca8970d4c29a84cb0a7612e4a2481bf02d608241668bd3288f1cfca1d5439a78a132c264853b0a720d4c5bf835103ca0be429a84b92896511ca2481bf02d650e4142945d28c25094a32c2b928c94f1629d853906a62dfc1a884cb0992079417c82ab039e513404f825d0452511c2bb944d06a614d4265853b097251240df816b007a4f12a37cc5d182a090c5e054618992)))) (q (q (ReplayFast.packedGroup 6 0x53861e380870805537e0f3821ca9bb031c22654db938e0cf44d454d9a9b23ae24c1c6e313055366711814b1989535e0f38220a9ab2a8c37c87ab004e07c417d54d3807a4582a68c5a500922232a5bc12525ed52ce17682eb09a552be15f886ca66b0a4c4d85331940a0c14540501b9f82406c3389016a60b12e429252e38a7243a404f85250e6e08a27bfc293138129ae2cf85a10949192e26d84e5160d0bd61e38404853f260414f864b05ea040499a812f21120c148af93b285eb2814325830509d20a7c08082f51efe2bb217ac305025e1b8c53582f49eff0cf4853464b853e26047bf864b13da4ccc4c05161813e02f2325c4e10202422443d87db212221dc898864b22c20cd45dc9241068e2a1a325d08909c2040443d87db21220bfc998429f853e2934971829f0c962602436d199295d192e502894712861e148f1886d260a1cbc325486d825e2bb419e87e5064252c23f2c7e510d952c618286e310aa208484e82df0d7a526e15082c8a89f3e3c7b8823f1e014d4e1e5846486cf0d9c7654bd397a61c22971c29f1eff26049998a8098d33dfc11d90188b6b0294144453f81b6009a14fc53f130216d4634829f13bd31a663492e309c214a49a94c6989c214a42a18a6b18d14b8e971852909c248045659349138d4b8e84494b710f529ae35e93048b6b14fc4c0944f13be04a418284e10a5216d48e2909d0b961af48cc87850e861d24291861b031e02b4595854310f221ec41587db24664ecc039840108de109c2128493081629aa2dac52925c501762429367092a21bc07a839f00ba16d408387d11091513e14f933589c214a499a86bd260a4d4a99ac29f09c214a499a9353a402282a99ac4e10a52150c634c6e309c221ec42a8c690e190a7e844887b10aa471484e84e10dc60c142e586bd053e0c8497a529fa53e088a991c1e5050546a606087a4a3031b64907453f930214fc8c091a8a1eb12f487a529fa53e02428d4c41b064252ca8c0d23d0a7d459ea1282b905e52a8e0bc813a935f0d1c991453f935e14fc52549afa35214fc4d786df09c214a42a18877140629fc898830f230126be29489af06862b9a4d7c4e10a8621ec3ed8a8d154626bc4fa807b024a0554634c2ff22cd14fe29f86df266631a229fd1a9266a0c3c29f5335a3524cc429f49f98d7a21a229fd3e3152626d44fc807b0a7d46a699991a8a52b526c7d3527d867e0de23bdc09f24f90d0e1a1877b266941f681e8fa5047641f21bfc29d06fd46a68d489a90dbe12bc29484e10a8621dc0ab90e127c64d4c521878524ee2a6c19085f908de4054382907aa35314a4270854310ee44c463489f5147a0c848b38aa3230352c419a91a8a2cf0d1ca274c6993524f8c4f687850a5213842a1887b0fb621548b3833523021c3435e87490c3602d46348493212228da8c0c2ff234d459e2a18877226228dca588a868c971b2c3258744a2c30bfc8d44981a302260454fc1ad02ee44a229fc4e10a52150c43d87db109e21a41c9916707c21c1c258853e930346044c08ab893071b7c5554981953e26044c181af2726046c9e0834501ed2a7e94a9393153e0404270811f145a0c140949160953f0d0408f8a9ea52b4e4ca688101140e0c140949294a9a30d0454140f782ee424c0d3809b01ed533e08a94cca54f100c9538400a99b13ec09b83132997023c0b554c9863605aa8c0d1811571531e91e8b2b080145ee0db811522f54db62d0936ca98b0e4c8384869872621a42a154c38cce1da428f94c188c211941e18482a97f01ec92254b985320eb60f283aca41f454c276920ea673172c99c54af8c9212928c0d1952301480e0e482c4a32b106c0db811522520c8ca02817b23290c5e18b9202a303460452754ada7ee1d1c29187330382063aa43c30f05320794141828905e60294155808d0f56009c17d808701b612f423f83c7290d023604681d50431460650394ad295e281c574812509d2460420d908910ee21ec44190e1226221543ed87cd061e2bc436f94b1066a270c14c81e505e60ab4a5d94b9032a05c4288874d0c720a2414180a5297a053c03983ad043249f40c754bd824a04040a592faa97307944a5894f017e031c144828129722b6aa5dc4e902aa1c3c03985cb044152e630986650afe4c1c0eb9424a95f293ca578a07295b52b457454b7a65e4c12a56d089296a2bc498286bd295952d69958a82a95f52bc50354b3823e1b6490754af958e2ba4844887710f6220c87081570fb61f3427494af138552c65dc874ea95f252c4a78125061e01ec93a814f15b6040419f829903ca4bec17980bf055a0a24332865f0afe1b5c0eb82cca95b21ec42a909d15054abe30d92aea95746c44195451866e2a1a529d45114a5529e3838362a1cf13cc23690e6a0433af42a79020a70b20c4419885523621c3433c86db2709434619d88d309564342923d2710899449e8709131294d446619b8125060e491c84e88bf1196438441b9126902f0cec40b85112231449e0cd80e506c5429e0948151214e1f642889131224d52a60708194a023404475c54a3a9463b12469c6df06760d8c404882d0a22234a9b0c363101220bc282850f26c1529e19d8621a4821444866461d8c42187442354a59d323f442a78fc6a947412c2a79038a02340642a79010a943438489881990a2249028ecc4e9060e) (ReplayFast.packedGroup 6 0x178442888c123f13516867870c9a2b102c9744b9789d6454a4b2c38d1a29231e41087e490af031c4b243e586220f6216ec3bf24ed0b6e27482db060e215c16e83e50ede1cbc3a187450d7a167c30d88c711c62394148938506c60cd43b148c78c361cbc3b7830709d20a5488c938506c60cd48fe87650c0e4f821f2c66b060e049429a841b24aa0f9414a88d326622b9c54388c7016a18941888dd91892368c80c8183030e2cac936873d1c95231e92a8ae70a6a106c05a86250622367c6a29011172e1cec39f925702364a321f2c307024a231c4e342dd90ae0c1c1f2876f0e5e1d0c35e82dd1372466c92a89be85bb0c1c09282dd2232494c53c43e590ae0c1c092925507ca1b7c19d88d30c420a5445f917713710f965658ae707ca271a463c29111a5215e42b91bb1386231c578876f0e5e494c3a18a830d7a4462463c307024a0a3c4694857a4aa215c3b7872f0e861d1435e86d71d6e446446391190c524f848a04eb791c6239494d89c290af0c1c092819308363adc36f833b11a6188445f87d923b2171414789c313721e0c1ee94fb201e215c82b4eb7824a106c4e38af115962b9c3c1807b072653ec2e290710fb211c4870815724ea2b7a463d2531505215e18883508ef314ac8cb42db824a13a416d830514ee495455a8857157226dc3bc8aaf118e2acc20580c712ca2af43b7872f0df249ca4b2c63f2712219443187eb11b20654288924c918f13cc92a8ab5060a29dc17f8923124a106c1e1846d0aa21dbc55e86df118e25943a386f523be216c983860b0c0e4b624b2c46d1246249428f87310e66259485692d9260e075c1369236918f4954274841b0d7a1b5c365885b0b964c1c3848415117e230446390ad21c217843e480bf297a4d9a42dc46d078613cc99390e690af2ad4092841b23761e0c55794fb136e01ec1c9907108e24a1455942db824a13a492a8ab50a5626dc75b8ab907ca2abc27982db157a1dbc39785510e8611b435e8ab30816031c93986db0e1a438c46042db824a1b7c16d8ab30c7e031c9c4886510c61fac46c81950a221d3216dc6df024a0f9455784f30a560f0c236936111ae215ca5d82db0d7a1d1c30d885b0a1e107c1c883fd20260ffa8efc5a10b2e0ff216dc4e90e1a230446485e105b612548ef8154a9771ca428f924d0c724b629b0c4e910aa1f6c38781550b9601cc8734eb7956a106c8dd8783155e53ec1c98eb708e241c24b2c923124a147c8e8866525b1258e3978af912c625948f447798a560e4c3bc48e78e5e239c47491e913950f961c983e4a69b0e4c76d854b20e14cc618381250dc60cdc987c82123f720c41b151d38df20d2c3b450e39056432e05a90af8c4a1092853c0bf0c7242ba42dc0b50526216c05f819521c603aa3bcc5d52a0519563bc865508e24d3486585508e171be43b042dd89d201ec2ea815505ba1c2a75bc125136e2abc559807b018e0efc8e94bf18bf21a9a554c22b1e3d1e763ce87d3020d251637183030e1925062cb85fc916b22d45024821860e21543ed8821238a42745f885c505be0b8c35880f52a3d22d6a8e8eb72a220c1c09291811552429c45a8ae9051e02d43129360916b5444183812509d214cc540894512822ba4371829110120d8c0ba882d1062438442a87db033645dc5f885c500a622d48fd455fa1b601542af50a7928e250ca8d4aa9860e0494274951315522a04576862126624c3c85388bf0fb203d4171870d0e1e1714358951ea53747948f34eb7aa3a46041838193083652ec397834b25361be43b48667037e11fc1888eb6a9770c1c092951315da1b7c4698621051a22fc3ec831103ca52eaa8fc2a921f2436aa8ed181156d546e39791e98eda47a48a051e78e5e1db48f191e70e85546636b86cb2285545e3d087fe8c4343848988620aa2b05ec2925513956e0cec5765511866e2a02a87c523031d54362e18220aa1715c42bd86fd293154262b485710bf946562dd85fca30346548c0550788061a4c1ff550588ca1a2c22f54fd8a1a10828c0d4fd2301540e149949ea92b0fc41f7949484470ed41d986490086166c11154fd853253f2a80c6830ec153fe1c98a02a9fb0c84a7c4513896a144aa7dd3ed076553e60dd8787070546061909180a9eb167c87e54b18c4a19f2a43c04522c1460614c918114094cc6987833d05bd46069f194f529624cc419f835303260a7c4e0894712864604335841b06f607947bf8625016a53a46c88fe30906521c046938b22c20a02a74c1e505e61cfca7482b7295a168c9518282a9d350941668597030e18dc3069374a9634604092936929d253aca5854e9a5e253d41a98193053e270420d8f7f016a53a46078c111b0a1cfc39d818724ae53de0ea82cca02701cc2e59012a9eb46041c1877129ea49f499854f586f20cd40929369067e52c65768a810fca429c08094b0a51b06440c582cd008e4a327becf7d045a4022663c14b198d4f269e482c6a9e701240c752dd894a466453592dca9e312948cc819114d64a4a2b5c56b0af218da907c11f241d53be0bd8228a9db0614292537f8c4a0a4c05a8d90a303047c8c045678ace4dfa213c60d0451108e2118501084d53ae576833d150146061909180a9d3189414990191d720ddc7de5181883646028c7d18f22ed481e1f79206a9cf0c84a72c29906f1538e42187f303a5)) (q (ReplayFast.packedGroup 6 0x2af2993c2371d0d4ba635e89449a1f00bc2c781d29283343c4a090a30e81126e221804d809a126a844d08900b94b861e68070a58f1dbc3a1529b8976117a946c69d1d954a1643a8800a4e704dc1a8449f893e485c8a9526da5c220d246ac6df11a949a637a924fa1421d1a923d4ff13fd48de270882d106a44c48a78dfea3fb1fbc0e951f984da474a8fac33b28a1479e9f7867aa36b017450b51b38bf21e428cdc35506b23a628ccc121233146060f59488a2b70d5c75e5127a7da2232891c6d90e8d43e68e982910c72525a868c2331d25433e08f86d929e24f9a853c2690ed1417643287eb0329404e08a94049fb713fc035912292430c444904eb780be009a724c02f03a537fe9b592409b3f4b1c21f4cfd811204640b24b13886e4b4a404c337025e2022154c2a921f2077a2e7c5cf24112c1e3ec85c495b304049a84aa5852a0d82547c4770aa525fe1898cfc92fb0d2ca6a49799aaa10623f4c7e9032d25de8a191d29243079437c834b05f5247e270833b0dbe04948938bb910ee23c40b748fb874e323247cc4c10a49232623494712429208e234855285bf1b8c09782df1046453c66e88f8917f251445f88c921c2453c47cd09b11e314142a148ed89c24d52465d1b5119522b6255926890d7199c8e94859818e4e2240fc3bf11dd02c619e8a7680bb017405881b9022a106c0c59485032104763b7940c80bb02c402e86bd230e0474570464b8c361d1a08ec0b12a3a192c08e805d103e0bfc181885907261c1c35e841b022a1cbc3a182cd0eda1924241906d2056082c1ad8fd890b351fc547481f80ba14ac05886bd023a2704a8e88592a222a04371812f158a0e4c40f886a9157045442dc3270591216602e80b1023a192c20d885907261af41a58115062646cc16684830c92403242cc6bd083625e44bb811506261cbc8f482cd09061924724481f825e0cdc40f8823103a20ac66e882d23ea066c1b1850f01c6108202ec11d0c962704a8e80b1028a106c42d86e306060cdc02e88ab09ca35143868295117e216487091f502e237fa455d157160d017619b83030dc6136c295915b00b9216e05888ab11da22ac08e8a8f123e2484325852b0726216c2ea951b154922ae325947f0161047608e951d11f223ea433c4db0a56125208ec8f90c962704a8e80b10836544408e88670dc61af4147812f06c620b440e886b822a0c9ca4d82de90cf1af4490891f011e045484c83270e5e479c85d8747059204c42b382b0823b04744e0828f2a3921664bf897d2a362c4a08ec0b1028a2704a8e83d111f25444540805d025e1b8c3258d4506c62024253882d02e2250c4a38ae111de438440e808f023a045c56c819b05c60b7c1e1866728f202fc0ec82a110b1017609786e30a66136c295870d117e2304870881d0bc201740cd4859a91e52440134851a3a61bd416687470b46450a3bcc72f23a5192e576864b2a3a23ec4e0951d1b3e192e75b80b1083604dc3bc82ff10a22b844e088590ef2106c0588eb7026e0bfc428864b0e0e1af4a8e852b072604541668649051e540c574829b1fbe3f6c34e8fd890b33adc5624851822e22b2325d1812a263adc4e0864b158a2b8436f852b07261254433886b10b2438489894a110a203843a783e10a2212c40cb47799d6e02c43bc86bd230e0c4c5628ae1138254744788eb701621af48c3841b07260a3c574829b04463ee23bcc6df1d6e02c420d8ac509ca1c3445588c115c217843bc485990ce21ac898885929fa1d3a6ffcc8d229a045ca794cf59b2a33d40708dfe9d6f547447c88fb15da2704a8e8d9f851e234c0978a8091f70c0c54048f9a99e02c247ac6fb23d523be063840b1d6d23b68ab8a9c916b0a6c110405d85c60b7c063805c915b13c48a688ad02d522ae2788117229a22b416d48618b420eca42dc4e51b3d16961a88ed485b704dca6440b1a30222d416d90cf2336495405885a510c2494c42d830313d9216e809876f0e5e280c4f684db10b61d0a430c72f237623ec47c91e88b4b02c48cd82db0b4a2184181925313d9218680984e50ede1cbc9298a070baa22ac1b1833713d9216e37183370d7a35122d2c2db233602c4272876f0e5e16943718303066e1d0c35e828f1a891e7636b86cb0afd1696929872f11da23bc8f440b1a4aa466c16d80b110b623d41818a0b0676404c50386df083627f4501879d13da218426d846d0b4a22fc454867b0e1219f431c86bd0c364a5c96c5013852a281a47aca0b0676281c14a8363105a20bc898882b2482140c28690ca90c31b7c4fe90a70f39216e16d80b1237627f22d2c3c308da13cc17f85350b961c1c42d85a50dae4f6428d94b320b902c692a919b05b602c45018a070a560e4c43048f1852a175486840b1a4aa0b6c8098a0b140623d44788a010dbe02c2809c78308e20f4420d8a03072653ec8384d1589ca14ac1c984950e0e0f7a430c2950baa527a42fc35b05363f7a3ceca0720262802059c78308e2493a058c52b09b612142058533077e0e4c68a885f10c220ac2f084b508424d5c095812d016602c43ce519b85b627ea8cbc2930cf916961e1846d09e6216c1fe85a523be1d1a867d181219e22d288cc7950f75439e35e8708a14f1b7c89894a1214e1d4a867c2db131d4066279846d0aa1404e0639480a0230a3c1b14eb7a48e066a6cfc49510d6) (q (ReplayFast.packedGroup 6 0x1f6c18783ad059a0f06a56830f06f6079414194e90c721d1c394924d138d0eb609284e105c304040a780730759016ea6d83ae80af4f8c0db805700b627b4064d32b1415016e02b82e1053206dc9f184e10a8e21dc02d86d91406149c19f86bd10f2178424a8391112e040436b88830f9a21ec42a90e1061e0dec39f92e7031e02b414980ef00e60cfc35e830f0dfe526c18b84b32559016e270854710fa46c444187cd036e016c5018299067e032414993210e8e0f0430d862d02f619e4114863926450326270854710fa46c444187cd067e061c18781e505e60adca1285cb067e0a4c9ba867b264218e406442e1836e263a02bd3e309c2015c170908b10f62154427909d22da5244a58832114f248f414c908b10ee21ec42a909d29520cd4270884f22da21f48d888830f9a1f6c43c85e1202a12142938897092a04141c88c111f7d52a63108a869f7f0a4c7f894a906ea03bc0a58fbea963040408f8897202952469f1805729220b82a54c39121c2049420d8533015a063c0b892e7032a186c06380c501c219f40aa85cd0ba21c141d0886f107a2122608c37b02021ce439f92e7031e02b414980ef0296303c60894a8a9230a6427093e3024a422c43b90e110f61f6ca489319067e1b5c18788830f9a1bfca4d54a99f76527e2168524a937079417982b9284a086403992fb017e0a2414085b70c2619a485885fca923422c43e91b111061f3443d87db10ee438427093191c894c6e98d87429c8b0c3c19f81e505320a4c7e78fbf1c8a052ca5e80ef017e094414494078c7219e298cc33f061e0494080814f00e652e2170d40705c226fc380c6d900b50b8609284e10a4e425443b887910f6438489883af0bc2215419a849509320e4408082e1267e1cfc38092e78a42060c22147018712063c05d80b9138e138436f870911ca238c2e585d5004e0c5c04389b885c30e2418782c9039e0b8439485230e661c040c742e18e861d1c1e083770c5a05c40bd92e70329015e9f186bd00ae501c845887b109e1f6c170811f1d6652fc53c932b15950b869f186bd00ae501c845887d236221ec3ed887721c21384a48852305264c64170833506de0dac3108fc1292f0c14543531985fe0dc41ba90910e924c647f342e1a7c60b8480aca7f26562b9a170c4e127c61af4a03908b10ee438443d87db10fa46c4a488523052640549f194070a3e148c24287310e661ca428a851b2116220c3e6887722620494299837b0e763594164818f056202b405c80f101d603bc11480bf018e030403d8281050e0b8431c85c3249a430c8588a92a9231af409287430e8e0dd41bb861b052619f43838155181e30447dd842b087214946c281712951501e27094db21820ebe31089c680af1af402b805b823e12941d79153097e12f418782c9039e016c17d836f22fa3df63a485230876063a02dc38b00b607b48e8405b871607b49344057867e015c02d85230e66422c43d87db10fa46c444187cd0526501c0c780ad017203ac11480bf05323df2a03c30f0d7a049427081012122053c38380730cfa186c3a48377075940561bb87490c3619f43839091202a4c660809318a6431ccc291851f061e0dec39d8d65031e02b405c80eb25cf08a405f8f7d83ca0a026b2c101030e4b9c9104bb7899a01c202dc057211621f48d8830f0d7a1d0c3a383770c360a4c33e86790e0e18e47dd8fb7019210e47b082391b09015e9f189bf00b61ca42918733067e015a381c101030e4c8424b4057a12a21ec3ed887722620e2418786bd0836015c08082c9031e073c380c0bb017208a414c89c7249a18fc47289bd0c72009c06d828680af1b04242812509c214cc848814f24421c0c018886f07aa015ca0383a080b71af43a1836f00b50f063a3862d0c6a1bd41c4830f0592063c0e780bb017207d45db8489221d016e18786bd27c61d0c1bb89bf0d7a1d1c31684e10a8e21f48d8887b0fb621dc37a82cf00b618e40648283039607cc47290a081931d1c31681cd0452008c052926903e60a2202dc4850c364384092841b0a66524433c867502e205ec0c185d50b9a1c043838195045221bc848815500b63df4082807f0f5a1ebc3cc83c10f721f5422380c9016e19a42e18d64a923186c33a870721220404249818f08722cac8065485907a2242a40c70724654dfe0639450a6734fdc0ea916126fd48ce14994b09f7322f41498fb895470c8499c47a58f560bea1c4c10f15450b8643d87db10aa21dc40e84e126921b8c8e28305246621bc2e682e100ea01dc1c487a4a8e3143c8655459861e483a8b6c07b22d9514695484b108a14f9ea5e814ea5eb172c97a53d9881e119c96c533f867e4cfa076c07b01d91946319840f08d642a4328912f27da47429ddc7e721c2218c43b93bb0899126e28f844108ea148c28f849b031d4ac6294854310ee43840ab840b018e4ac29dec3a7274e061c21f5389832a4aa4282815710ee421a9c2c7e721c2218c43b93bc961f1b6408f917d0e92148c96e4a95952a4cac58751738baa516267ec32719f9347e262813522e52a2e0ec863905092a2636d84b3095e1b8c0cb8a89066a1da431c86671a3e2a2a4aec72f12be25748f4522b8e7610f422083910092125c1dc81012455439e8738742a6cf1cbc3b6912ea6c3168444649678e5e25a44b391e8a6af260457b53518162) (ReplayFast.packedGroup 6 0x21dc29982df10ae0c4c08a8057017202ec8ab8859116b2494491897d1579216655a85270dbe44c41e883130712138449289231572009c31981f110b21af43a387490e52147c399922b0d16490411486a3066a0a0a42cc8550e12172c04188b489e3213c42a84f125ad20760e792028a67215c16f8057022a533455744958dfe1d2c36f879121cd0b8e207846085bf125429982a989c222fc181833705be1ac42a38303066e1b8c097887710f6438440e88552136066c171870f02e601642d882a88a67125442c805709c2215c2a38ab922ae045499586e3025e1384299887710f621f442a91b1136e24944918abd156a0c9c242886f077a1cbc4c185cb0baa2abc27d808f2176100c2028135075210dc87749838e121af448ac7470c36465a42dc4fb213d215e02b853d032606fa2e8c30713d912560c9853d00ae06fc42b89a922ae051442c841b00ae138437f853d051e2a0c2a3887710f2220c43e90e10bc220dc8d8885b02e2148c0bd8183122a260c3a3861b0c6a18b433c867d0c7217442ea8a8706c629fc0cb87070a4e225c095849500722a561d0810715271f4c4204a87866a4f843b449838a46138442c828f1506151c43e91b10dae260c973861b0c5a1cfc33c863927c21d824c1c6bd09c2151c43c85e1072229fc48dc527092924560c9879123ea0d443a283611b7a18b411c82291f2d216e270828f0a8e220c3e682e9022a063c05689150e5e03ac05f80c712361d1c887885b123b123424582b092371cbc36586d71226245c53e914311f3103c47c8464922b138437f853d03261e448fa83510a8e417c43b843922621d14488c72924822a1a455d46702d5227e0f3948e90b3015c270853d0326216444f8303066e22fc16f86bd054222ac0df489f90b2015c29e8193037e455c9b38a8713524d9c8fa863309c229fc84a8877113e44c435e92410e521d1a44fc877113e0314a5048ed810642ea44fc6df0cd621dc43c887b21c244c4a5085e110aa49043a980bf018e030438485110a061cb431c85af0c8e065c44f812b0b8e2a6448d891d092a126401c879690b3215c02b932b26ce2af242bc05714ed17361de921b256d032604790ba80af173402b80c9265606dc4f6484991b60a7e8a7854680af0324995853d036e0d4c0c980570cd60a7c4248785267e29ea424c0572666032402b87850c661d2442486bd26561b7c48b8913135229fc3288527212a29f443b8883018e43843e68897297a23b2424c6d90e9118762fc83fc8b8f103c99440c9836e03249f18a0a875f14dc8d240c98a7a06dc1a9819300ae19ac14f93e315aa173402b87850c661d24897849b0e6602e411481870d7a03249f184e10b8e151c43b887b110643840ab88550f9a42741d745cda666015a2e3c6330a7f11d483e43c198d2402a1d7c125152601ec93a92fb24462a6a170c0c725f503269f189c680af032402b81b7140d032629e81b706a6064c02b829f27c6032454a94b5130613844ed8aab26920c1458585c71632425443d8855213a471435e8aa2819314f40db83530326015c14f80c905c21c0456842e18dbe049429e835303260a7c270830f15a2253c4a58ae3067e425443d88550fb6079414c82f305c20ab41e082cd03aa0eba1e0c6bd05722f4a1d7c389059a4bfc0eb801707b207d437d873324d10eb62078467277904f603d915881934f8c02b8af0811b031c955405b887210cc22e4057a7c606dc02d80c913da015c1d68389036e4f8c02b805b131e13842a388790bc221dc0ab88f71406149c09e8495141623cc4ff924713fa0234500863f10b1023619f830f05320794179808d055a0f0209ec1b700b6015c270854710ee280c19f8389061e263c43e91b110f217840ab90e111ee0a6429f88f313fe07942e682f3027a0ab44fe83af011a02fc95580d5140114fe0db93e300b6282a1e0c0d5075f079414082892672184c983942480b7015c19082190532016a10cc6d9241d016e9f1805b211621dc870812510f6086444187cd109e215443c85e100ae13842999015090a149c1d7909d22da225c24a810502060e1c29f86df10de4d543848a7b12220f0229fd08b10f6215484e8a86875f422c43b90e1202a1afc2938485024a21ec3ed887d236221e42f0882b22621384299853f0dbe4cac4378a7b122a244419088570b9a42440a7813d0e0e01d41d745cd8d7a040424982cd29023ee229fd08b202a21f48d885cd064214fa2e6d08b10f61f6c2709497212114fe35e810109260b347dc83050e0e48cc54b43ad8db2516210cc29927c6016c845887710f61f6c27090e1075a4c6442a833f10fa46c444187cd04310f06a5e85cd10ae03148d44219861e049437f81e51c8a0bcc36586d70572073ca1282190b9601cc38492fb0db602fc17d82810512133c30985b70cd215fc851838f07f6117a1d6c3ad06ee4cfa1d6c05721160cfc092887b0fb621f48d884e10a7a0eb206ac0d50a7d0ebe1d7867b0cfa18f430e8848875f039407381950a1e1444212866f24990eb635e830f03ca0b8416694ad05060a041498639271619ec3838fba80b7015c9f189bb21120eb402d8876875b0c3c02b93e309c2151c43b887b22620ebc42a87db066a304414c81e5075a0bcc4e386df0e12172ca1282b90781304614c93e300ae1af4270854710ee44c41d7833510f6))))) (q (q (q (ReplayFast.packedGroup 6 0x149c270891b092e0f841ef86c1005a173a20bc867255e107a204c33b15a9022e042800b09c247d421185290a8621dc15491311222015c00580850116109427d842309c214a42a182a9135221dc870811503260d448fa82e90dfe14f420b87910e8a1d0c82f8c6d0c361b2c23f83c30812063c0b88521032e066409180bf23c211942e6c5bf0df9102608a80ad0306102220bd1f509c2108c2948543055221dc8708115082e063c0b885210332434c05f923f14f9105e8ab884b082d10968fa84e122ae108c2948543055221dc8988a7f03260d4437f853d14f20e4c43486bd12221d0c3a3879110c21a5c8294423855229ea045d1f509c20aa404585290a8621dca5489ec881313ec27085290a8621e441584250812149426283272995105e193808f0bf219ea045ca97123e27c2042c057001613840428857022a455c55884170df204dc189948d0116533429e84e10a52150c43c85e10dfe120c2e6838b12d254244af89610845173639788510e5e54648e9408b86261be409b948d22ae1cbc04591e909f6309220bc4e100ae002c0428857022a2ac4294854310f6215443c85e110ee055c87091570e5e249455a8417031e05c40bd81791512173433187fb0d7a0c9c40e8327011e0b3485d81d522651fee270853d12361c241c887fa8cc714f49ab84e10a522ad45578483072621a48ba86bd05fe1d1c166861b10c252b48b9902b045a3e622e6c52102e219ac045885d11ce4ac44b1441780ae1384005808510ae045455885290a8621dc870892510f621540ab91570e5e0ba429e80ad0306212c20b85cd26ae198c54487fb0e1e1c2417f86bd059a0b243a380470ace495c24682b08ff713ec2e5808f254d198e27085290a8621e4415850f215d1736397876d23d21d14010801326b9105e2948543156a21e4415872f05d214f40458aaf0906198a045c5290e5e1db44b3895d13f21d0a042c05705d2002c27086ff0a7a215c08a8ab10a52150c44187cd124624944708389026e0c4c045851b0a3e543c056841709f642ec039803d010a009c04d88f523a21b5c2e682cd0b461d243c8923f1565173697c89b68847219c806870720d9105e0569157156214a4470831309c2150c55a887b109e21e441586ff0a7a2abc96988690726487c35e842308420b3430d850f008e1d243c8841708f61a1c2e695048d0f011c94744178dfe14f43c883930a521384434854310ee2494491887b109e21e42f090e1201a345438384b120da06545598687017e105a045d157156214a44708313026e13842a18925124621e441581150ff6212485d8085011643ba424cab50a52138437f8849155d1fee8ab8ab10a522384270854310f220ac08a94cd0ff5238655e932b14ed212e02492248ff72ad427086ff155e4b4c3fd484990d21fec35e88610e8d1fee294853d10d20e4c35e87430e8e1e4430d86990d2e108c7ec824520551b8625b84c5212d19ee27d939902d5198e1c9842118e2468a24ac41301550b7e93486cb0dc1002e24a82df0016015c29e8193037e0c4c37c8137291a1cbc1a591d30cba199c33d87fb0cc614840c182ad0dc20e2c612843f09f61202370c57f0dae49a233dc3130df204dca4681150a72063c05c80bb12fa174e2448d208b8f08e47b84495a6ce002e0058a9b10ae125416f80570dfe14f42e38791138e0c4c08a8ae70a4e425443d88550ba619ec35e87490c362bc4551829522e519ee270909510f217842938499123600e41c3887d236221ec42a887721c22bc44ac8295154617548b983990e1219ec25986e10dba180460c819b109605d40b980c50f41174e270833515e243742e986bd26361d222e9c137154617540f287090db60bea2e3c00b138e18cc16f8857092a0c4c08a800b15362b9c84a88830f9a212435e8747059a148c0c780bb0b8e174a424c4e1092a002c42b8115153618cc573909510f2178444187cd12360e442e9d2e72152063c56f80ad018e158614780ea80172a6c42b849505be015c2b086ff0a7a1e4419d86df09c2045400586bd10921d0a005c41b09c2151c19d86df09c221dc43c887b21c244c4a5085e110aa49043a987090a221cac39685af032e04b40958a950baa174c57189c31292253435788971236030401c800a8ac3125454d885705be18cc19d86df09c2158435e874710931ca4424874e8b8f16a4a6683b88ac30454270854706761b7c0a2841b09c221dc43c887b21c244c4a5085e110aa49043a980bf0e121444395872d0c72171c2d7819702562a542e98aab112e246c1c38039020e1f3c2b08935018e2382555c9bf018e2b5a54ac1451556225c48d80390b0e2a52555d4cd15852a8ea668aca9537455c42b4a9998a608cc5fe4a87888611142078480930741247c682311f9d22d634b9500863704dc18d8bc490b3020c16d45338c6646e2278c63308ea10f224ac4e10a8e21f48d8887b10aa21dc0ab90e10a66215c08a805709c214f442c866b0baa13c44db818f02e2148c24a8983157a1b6c259819724ea0cd497e8ab289e3138442b81150a6621ec42c85d509e2215416f831300ae02e405d88b50baa19ac27086ff0a7a1d2c36f8ab50f221c2429386bd136e0a4c3a488bf8c3645ca42cc8790bc2215c08a805709c2216455c91570c662ad40c792e70a460e443a386bd1235216643c85e110f6) (ReplayFast.packedGroup 6 0x212e0ab90e126fd1d9e8fa93508e07186403c853d03264c4c0df47018fce4e1443184a708a11aae2a285470a02219a328d18d2281186630c8409036e002c55d8add018e19440cb8877212a2b9447d8ac90a82031428281988ca31cbc0638337150a1be48e9863910c2217443281570a0a1fac43b81950956151a30cc409036e002c5798abb15ba17ce19d849b832e21dc42544098a7a064c20444178a7a064c0a28409837e4f8c03c43ad810e4af21cbd1f514a50cbe26b891a8633207497f42e1841e234216ec6ed0eee26ba0b7d29d0ecd040e1e48464818b137c06388568183543c3a1408d8822186203cc0c100f2064c29e81bf020613e40468a0b024a138c845887710f2220c87085e10f9a0314573852705ba2b7c20790b10786119c38180bf02de4bea16ec877032e0cd419782990f020dea062c87b0fb621dc0ab90e109c6049427c83ad074e4e9c56f810124ee053c1de80730bf6100a046c1930a7a06fc16e80c51406281c26b8527212a480443b89ed21c2055c18c808d1402102419f90b127b209f42fd9167223d031627181930a7a06fc2a380c5216202fc23383c309c613e41cb816f80e6105a062c16f09c6151c43b80c50de213e4a0142dd874e5002081c0c105ba21f48d88079032614f40df8781064a50e4368861b0c5a1d0c38f87310b96465c4a7894b0bd503160ab90e11506023453e40c1818221dc84a8079032614f40df80c50be644d45738a0302de29fa062c2e10205030603c80c10bea064c29e81bf0f160a7435540c18e02064c29e81bf00f21e2c060840f08d6040c64b80c511e61942081d09527fe2b0a062c4e3024a1e2c24d807b027a0e5c17f80bf08be17dc25d92628183040c06291890f16030498f8a7c8e03128403c45f389de1e2c23a85f5074e0ff4266832f0e49126e5659189093514fe18c92f089371e2c98e8a7885c31e2c31986cf0e910b769ff854709c627f2081c15721c2282c56582dd15bd03168c4878b13da280418c8197066a469a060c12502ae43840cb9275066a4c9453c40798a7a1c0403c8877212a4d942a340798016064c29e81bf06a61c04170807902ae4384504895312ae22ec57288f511ce0494271852710f2220c29b840f21624f6423385e10f9a02fc38192fb032a197c332807302e20c5c2f99307091649ba03ccac90a7a28742a3887b0fb62824579895112aa2b9445f88e1024a04f40b7807902060e5c06080c50f2e209c18542e1a1c2064c29e81bf272e18cc3c287330e92126c05c82290a7e002c56493ff11061f3417048f5a1162822473caf315de023456e47018016064c29e81bf0e0222ea170c1930a7a06fc9cb86330f0a1d2424d8187001628244a98957117e049432882e115b9238650488bf024a138c0a748bf959201ec50448bb94122a140b78af291570cec31f87fa9133199432f8cf9249d041609781049097031c42585470a0a1404253819924e25372433c4ab10cd045e08b91b690d314142a24867818e41742274861818e324c42ec0c71096151419a88770ed243840ab863928a1215e1df93ba90a30cec2a38545095612a49a544ad8332066c28884ac909715140cb8876888b1a74348844490931994232452f818e137c2a083bf10ee4eec0ab852e906f17dc39247fba1c244c43a887530a2246fa396c33b105a20d444c9131229e4dac25646c5879251e2331c2491aa117be0f482208b9f457c0a74425871e0e2c22144239a62039c6fe44218ea612bc9d8439b8fb21f6c870887b0735105e2fd8404881342c413693d8873f103c9a9439da29e33741cdd0870a0a43320b7c4e3024a0cf43739201177214140b743998b2200c490441058dce05ba03cc079020a053a1cbc12511061f3443d87db10ee43849f38154872b17bc38f419782ae4384063819b033212c4909412b824a066a045c4cf05f5021608d818e8017022c0428057001614f40c981bf022a04aca66819681930c9c0644197825613ec08a872f09c2108c294854310ee21e444182a921c220ac41b89171352244c8f48a83052a0e541b182ff011e05ac0919471032d0e5627085290a8621dc0ab90e105521cbc19a84fb022a0c9c047909902d61da409186390cce4aa453e412b8256455c154947f0a521cbc2708a7f14f2245c4d4891310d247a435e8a830e8e0a5445f412ba8fe108a045c0850016022c42b8115299a455c0a2839902562b9c1ca84e10a52150c44187cd106e21e44158acb138e0e4c05a828f211e03ac28793fd07350e5627085290a86220c3e68313026e0cd44e381e505f612f405a828f115504ae27085290a8621ec427885510f2178441588772262438436f833b294249043a985110a1a1cac3968197096204b4095839521c20cec89892410a22065c095812d0e5a1cac394850d0dbe1d4ca508417070e0e4c1cf839d1372249c0608793241207943e785b30c7a16bc0838e2d1c62173c56343958a5213844df8ac3127a24ec0608409072e0e543d09209117616bc362870888130f840708420873310241cc8ad48737425443d884f10f21784270891b07c20f7c07294a687331b7c5668527212a21dc43c887b137624c44978abf21c244c4a5085e1109e49043a980c501821444395872d03ca065c9fe812b084a0e6c1cc879324121f3c2d9863d0b5e041c7168e3115a2173e34e8e2e884b)) (q (ReplayFast.packedGroup 6 0x3b226ffce8d04723b0a498ce8504723ac246ec8dd1d1e08e476248dd84a224c2258c4b111ba2e741228bc5845e3a1a5cecd47045a350246ec4b11d02350c11c8e98896323745ce8bc5045a12c2549ca9302152e7646e8e811cbe08fc7434b918c6e1ccc6aa48dd91ba011c05e88d9171e2e446aa873b1d25237602380bd11b223741168b951726355439d8ea891bb2e6c5ce8d550e763b2a46cc86311b23a3c1168ec491b3091c1188e8690c73a04751823b1d311e8e24980390f452086371882082fb4b0c0be47fb86761fea3f5d14d07691f8e0dc87e2889f1fac46e87e710c6031c31f844e8a1b1384286923102ae218c43b88d91bfd143627086df0a1a14049a24e2f8a764a24a854e2d981e30341698bd69acb0cdc55c46f58e621bd2587c6d9023e12948be8f7d161d049e0298127029d05be9c3816e9ab702440014d4f88d210fa649c5fb192535363c385569a6313d48814149a48a04040a6814f0e0e0522692d19d08c9348607585449a3f4a9495d4d1580f603ba673c6d10e921d0c4a693150e3d3376368872f0ed61d0a651c1fd05091846092830711a510663088418992f1f6c8fd4c9389f21012635c1cf03960bca204c587081131a60d690c68bb3077ca0885d8984b349484183dd20ed306636f875298233e641ee8ce697bb0f747944bd38062328a5e2ce811d3208cc7304ba38016017247cc53711f12c661a780dd0ed2147c2918465099e06aa585d1cd0a852b9e874860d224a08a256fc6d115af0ca49764ab5866e2a12559d049209a19b48214aab851e23aa551caf714be2a6e02e8b02952f01a41414a95822a4b7a544cd4301c232ea4fcc5390eb235544fc852494ff3f4c7eb866d1fa929f6051817701bd294e2c98e48943b072c0e68284941704c468f49f9a17e115420c49af935e4de49bb8f62935f3c0c78c82311de925f6080939292ef00441584969a0a21c1c8224967805a16141ee8493074652142ee437f868a0dfa07bc11b01ed19761a281af06f1193e39792b9244e193c37684f5254a19743a0871d0c6d258e238922892c311a417148b589ea1dfc0d891028c9f1cbc37688b50c9e1d02470c33322391f8e27b85528e5b0454195913e895320b439687e3226212a492c48af89ea1dfc8a547218692238214fc67d053e22ba2dcc7430e3e1c842dc91d092bf0d148f9415182520c140a8495d8602445a4acd04b1e3e255611b8f8e92a34c443b446318c6215fa4a6c6d30b2e1c7a1abd15b06ae466c758494994d612948a9843b09da4a4a49ec4890916146428d944a9277164449d459b8b360ee249dc493196e1e7e3cf86c68f471ac407a87a2926f39c48688eca926b3b141198e8e926308f4743492f849a3a8a491d45503a5246e232847c922b3ff47fa825104763532489c913006e00ec72649139c4e00e478949118b2600dc0e948fb8b12074a384c2d30e1123d682d8ed30a9e41aa479c30126b123c6273917e91cf0d149c048e1827e0374468c177035522fe21b8190917703d4083489990ba21a6953848290cf34341ee903490cb0f1420148618046005405e40138042004c05e485d89f213d4241481b807620f431283a0882b105423240eba7aa03aa384c7990fc250f42ae82a68a8313842ea854110361c221c0c345070121667f587071fe106a609981b3035103de0c380f690af014c01580e100fd16d62c390db074220f43fc44b38b2a47f2258ce6504563a1a1e7c4b3079d0f8e2da82288293139c258814907c5214630a82288ecf2e845d185248eab14ec63546ab89c2151a33bc1572262113a331c4e9060e1c321cac6ef0dd615fc67c83948a2313f439041a782ee069a259c4b30a2208fc1208dac8a2312cc6c8824b27f512ce126824f0486361a1e7c3cf0966353c12893fa8967091c33143cf9e0e356c1228f1887770eec1e744af8e5e4b1a225c8a9115e055c8a785450a8e1404253844a889f114422784af24b5114e43d86df02520ce4410419b909621dc43486aa8333066c0cc84b10966143c288845323061d52330c87710ad196e0dd9102895b06c4849440987ba0e8213fc33b095901e613f8079036e4ffc84a8aaf11f62ad2197c72f0ed6199c95c431b81b60e7a13fc4090ece13f40db887d23621864492892304fe0c6c55c86ed0e5e1dac95c86390cb619841498cf90ced0c6e3768773259109fe20481b7157a1d9c27e887d2362220c3e688790bc221dc30c918914ee04dc378831f063609fc197914a84ff42c49ec827d04fe0bea197c1b7022e2ad455c8923124a13f4197872310a21cc439985ea90a3172c48a432f89fa103c29b853d0d7a1b2439c873f065e22646b2839102d62a1c9738073015a499447c431b863e1bc427e85f706360a6c98682b90e451d9e20481b700162aea381d15512ed186642c87030c321d9c84a811715ad1d9e42c8703036e2acc30c876710fa46c4397876b257218e44288adb052a470c33c4859893618643b3833523591d9e381876710b2425456b88fb27fe2b0242cc8830f9a21dc38181b70ece186427e8ab315be24e449b918914fa0c7c4288adb052a045409b816b10b201cc0448bdc90a324dc49c849d89fa1272256d13121c212b23b3c703036e186408b8767212a2b9c4288ab48ecf21dc0cb83350c321c0c0db8767026e1bc418f920490af066c0cc84ab11e1) (q (ReplayFast.packedGroup 6 0x3484056818c8a03138c27c838b071a424c48b81290bf6100c039814f02aa0404180939312490b5e06281a9070224b20d4c53d129e24e447283d109020b5c47b81a910ee4ffa0d4c3bf02ae06a422892310c7e1ddc280895b124a3a6c88541a9a262055c27e80bf018e240c85490930352256c48b90e712490b5e1e888e5002a00740a2807b1ab503164728939002a15dc011801d222e24b41148c3b124a031447b809100f60b5c0d7858b0c66331216bc8e51272008c00e80df1206031c30c8caa818b24e4472838b00460074198895f191a06dc06f8903127e2d9c06380c50a4e30ac6ed852f05ae245a61dd117125a0e2c1478fb90202319c61d88f7127e13f42938e9b12060ccc68c4fb9a20e137c250893f0a4e3ee447b84fd1d36240c85491f30eaa424c4ad83350e524d6c48b4e9ba20e21dc063852f04fe048c74d895a9f7321dc0ab90e1077e49dc7dc81771205441e1c591069f73137c948890310f6220c3ed87cd1f7223cc076812323da245a633d117125a01ec147838b020230ec49f909511061f3407780ad18cd445e23a8c4aa21742a44815107a12a500449f47778c7218fc3bb895aa1cf0ce49d84701824a031c38093889c5f120477049899f0a3da411f8ef886ff06bc1bf4345868a45e20a9d27f02a5261e14a836292f714ec09991f3069e542a485c4ed22a12406485805d12f523ae2408d9e8fb3261c4c486df09ca24e41df81b1251223ac54183030fb2240427b81331c5d437609f88d0a1a73e3c7e882312095129608f84a48c3b0e2c1c684f308f21872868c78b064a1b4497647778dda1ddc9be4915a27a24521c0c08f0bf64c5a0d9c1b30701433603d8cb2a15f136425a48f58c7e23d2854c1331d35427e23c8c4a8f1313d43c49168a1371df4976509987160e3c21e47738dda1dcc8a35053862a414a84bc9351fad424e378853b027e5262848c51b0a2a134a847c0eb0a85422637886f90f21420e2c283dd196d405e0718e0e9933038c64c4fff82520c149d9915f277d1abe0e185b30d5d325e7ff901705a63d7a1a2c4bf068a12b2478c129192d1f6619c812911e251943ec44eba95619e223bc783237645a423b84eb24bd231e3718337025e231a410c8211061325e03d84e70602325c0aa507d860a04a43718339261d25063978940a0ef101420083a912c920de292842d24ad1bd636586f4863b1bc418e88368e4b1bc42fb831d0e49306636f8307231e30623fdc7fb225541b619c9189060246aa41bc4f50f1220da210d13102ae18fc210419986760662227c13318d1066631f844f018e0662835c26d04d6069a82fd11321b51b0636086bf2459417631f93a8a0a704fc378925c9f73139c8a24a1d818e0efc092924911e120160e581c90435198600d802101be28721ddc8050775031606380c5032e19822f1c6ef0bc61c921c0c29d070125de10582c6881300c42044143803a00940a194989113045440e417f8db243b4252886d02fe25dc1654819832e1f62403c05921ca032c3e087fe8013071411388071032222400482a69d07181c9f84cc1886e481a2c5cfb90b16186c7eb48dd829633022c5ce830b1608ec30d88dd1d7e414c760505b829600b40405053808e10dc05e8881013a062a24fc3b5242e2e5c24f848308f612ec34784649c9316bc2ed8e49111d40562d885db28224392748c0492216495a746c1c50132014c3c9487190e2191a744c2d30fa93a0e2c5823104763ee430d8fd71d32082410581f7197a3b0c73b8e738b620f74018858d0b6a436c3129412927700e449d45d7912a175a3cdc8410f361b0a65bc039196d162e7dc8e5f0b1632e410490528b173a347428fb91cbe3a241e8858b1d220b0c15c8e1d1d0e3a0c016814b048e03d474081f71ce6015482e4e8d9f72397c10390528b173ee472f858b1ce607dc829458b8b163ee472f8e8907a2015480a8e1d005a052c04087b510e63a1c1238e8104163a3438391068e1303d438450158b163ee472f8e8907a20adc7438e83048e0b4c740820b1d1a1c1c2d88e7123ed3a267dc8e5f0c36405482d8e8891671e64459505b8c923a2c21b88dca02b414c7dc8e5f04163a340fb8e730b62405465c8055040e3a1401883dd20b63a4416182b91c3a3a0c0a580f520bb020438487aca0b70f742c1870712ce177470e8891056e221ca298e82a02b4054829ce81048e3a1a80acfb90412397a549cb290072124c549500d975a077a7fec5b100b250523f5c3f10fd602422ecc5b100b217627fac8450f6a020246ec8dd1a8e350411d8d4a9faf397c736823b1cc93f4e29a85390f213efe13590bc94a7164c1ee8a530fe21fd43cd88730d8615742ee4935926a3ee612693269efb1a540f144b389662242769c5b10bb124c672289310962082465c8239197924c64988e449d2716c4a1e4e459c8a397c1258e869c8b08e411a8e649bff17749c68080926302b44988dff1d220b0c0c84dff926202b46ff8e85057a06426ffc4b11c8a24c445e8e8904163a342c383dd015a1c1c0c882b703ee3a0c7498e729263237472288bd047237fc4988ebe9bff1cfc7654931847212c410593f31bfe3b2476182b7057a07dc2c883dd1d5624c473b8e9385a616c4a1e8e71a8221772724c79921b5391671888dd0e7e5122718c11f10d937fe15e820b126237fc3838e910472) (ReplayFast.packedGroup 6 0xa943fc87ef1037074c01b803316f22d0c2acc187171d0a965fb82d5090e0a943f087ed103647dc0f08c010ab2074c01d802f17f60fd458e481b890e000402a81d311f62c742ca8c0107ea2fea152cbf705aa130c17f84c503b20bec245848d05622fb43ea855d054920261bb8c088fb300f4244848d01363ada3d1c789179608ec5d84789849a08cc601477796fa052c59147759636052c5bb477396f6052c58f4757896e4c123a9c7b9016d1d362d99431250a191a393c7090f591c0632194308d8303d43cb46438ffe1f0406646418c82190c3608247046235c2360cd7b045a36b2321c641049208bc1228f888c8319043218d6d0476361a321c251047a3d8a320cd911eda08e47e5461d8586245230cc6a3090517d624385248b8b09fc43b445b8a6e130422d85248b6b2a1c241455583c21e5444d452f8f221c5c3a3450da926362a280c3dd1a350e8e1ee83a2895b1a3c9c544a9867612a2251c0310b690f862ca881a870b16443d143818106227a010c02300410c8e1918888868b01cc5e943418b2232da0dec14103790cc68eb805686330c4418c41f598d607d2111d495044500860109300837b021c8c040b1867602c20dac11f295d06ce9f7909483530a5440483630a0a4b5441a41a5829602020b7c53b0a4a13140d24153898a14920a8cee502a219bc3388ee282a33a8c3368ea08293110424083a9088504f63338b1882470d3c33380dd02de2c643ab8950818b12f485e4057827a256c0628057024624e43c38785128e253c31f819b11c904f6062877100ad031649280570246031449c88e5027a251c24d819b06760cdc31c895b0ef2245a09ec8e5124a04f447b8307143a24b430e894f03321dbc4ad413d89ee14f402e81b9023a24cc4ad8a8f0332253a02bc13d00ae048c0628939128e2494a06805d11ee24cc18390ab125a2874472413d818a048c00581a880af048c06281b300ae187409181931272008c00e80df279a24b447280c7002a007447b80912199015e0918193018a1bfc49c8023003a253c0a8810102a624b4a8484e50baa015c06f88e5018e4a4409e8de280af03140a98123128e015c0a44153824603140a981b3928e015c0d4415389e6196a0a4c94f0dfe05220a8c151018a251c091805702a506a609181931272008c00e80df11ca031c6f341539dc2062c0c893d7268105464a780c50dfe196c0dd84f3029324b4a849382827b06f447b412392061d5439780c5029223dc0a88925060e240c09e89470eaa1ca40d884e912720e2c1c6895b035212fc091813f0aaa245c9a1894f067244b4080863f11aa235c60c85cb0fb6054c49641a982a22494062895b0dbe240c0bb813d128e052447b83070eaa1ca40d88939095a068c19a80bf2482235c42a81a90f06253c8bb9483125a476c49941a9920605dc09e8947036203140a488f702a22494183895b0eaa1ca425683352482235c42a84e90dbe1c3435e818d11aa1bfc00a80231bb21d24496935d0baa1f620a8c903027a251c0d883448293240c09e8947023a15c406286ff026614ec27b94990af61bf40bb8133036a4a1a09ec903027a257c062814911ee24b41a08917269223920a4c0c50292054491e893e82a313844be9210829305244be893f212a21ec3ed80c511ee13840a88341122d052635e838b121504f648180c509c224e41c5838d124a06a447b8307027a052403981b30a8621ec19886bd070224fc27684030946172c56c4381924a23dc49c80c5027a0cc427083070366150c1e8887b10aa21dc898830711be0e14637895b0eaa1b7c394870f24ce1d3432186410d810cc606284e112720c1c0d9854310f621544a28663122e1b7c09f892112b506ce270838b071e06ca0a4c30709c20e2c1c781490367140c2948527126624fc75984f118de1af44a7905d12b505260bb830709c20e2c1c78543161621dc43c887b020244c441588550fb61c9c2e2893f115a124c637818f12b61d540568729216e499c49984f1129d04f649288f7060e24b49ff887b0fb6213c42a83bf09c2239403d813d07c205344568493029224fa0d4c903018a24e409991f318d20cd405f81a9125a1434637895a8353240c27d81ad018a1bfc944897a818b06a448181b312ae03143c689248367255c06288af122e0d4c06281a912ae24e4097833703660d441988789213e24cc496881f11c90cc64ad89390aee15c44a7866911e906ce27a85350dda1dd4a0681428353255c45a80c5928e03144ab81a90366007401180df11ca14f449c838b071a0cc423d84f90bea100c039890307165004499893f212a220c3e680b525f10cc61c594011896240c0638e11126624fc1c9892c836724e447281b3018e240a0d9c53d08fe007401180df127215dc2b8894f1c2e1dac3348e150c7e256a0d4c957018a06a43b981a90366434449241b3926614a40d988f7210e21dc898895b03521df41c59401127e14f41988917212613e4496847b29890cc689687290ea906ce4ad81a90efa14ec29e84fd026630aca4c89170db606cc4929107067221dc89887530c7217dc1c0829b26dd06ce19881b2835314f41c5838d08fe06a449684f90bf60ff216bc4f9080503164ab853d12722394062894f035224b4883887710f643843ed82d711ee140448180c70e0204943bb92f7124a06fc0b88505052a)))) (q (q (ReplayFast.packedGroup 6 0xbdc17d82ab03e205f24c3ca4707262922454c301130d18fe31f84211151323623492149903457439142e381ba0b8a63ec25f1f1d31a62d0840098cf2c2c7e847418e5e1da238ec34f0ed11b3638e86cd0e81312e3338057228530eea3f8a8281a7034c06c80268fcf0874a31822081d31f9c3e480e89833530423f4c098a3e1d0a602cc051fa20dac8144c0586de30121ddc4e10775301e1ba8ebc980b0ddc7e14c0385263482318c62b0c613006232805697e311d45f84bf7861e1e0436891af17ed2ff6376876897f73f441ba8e98930f0ce4271835f130e25725fbc30f0f021bc4368871f06f6080c17d49878a0649b22abc1b71d950eee2a39139130d0bc60d8855685df0bbc17883ba971f34ec729823d1c692de611e8f8e8ba7015c29b85d2931326245c7823316f12e3e5c78f1497e701542d8938e97df33b41198ce097db101ca114beb897612f42e44be99a7232740a58d8497ab21647e045c796163f442e38d9497a73f146c582391ecd2ec633f828496172c2c7c782451b012e5e3268282971f26241168f0496f33e141158fc696ef2ddc5bc8233047e3a025bcce61045a397a5bbce651d0e08ac74c4aa9a89e2ddc5548fd096ef4d7c1168f0896d70e341c7845d00ad26be4d78b6b16ee08b41238efc96ef3c1c11d8ef096d726bc9bc824d29392d9e5b38b6b1b0a091c6d04b6b84a209147de4b679f6e367412490069693027c87d8b4590a21d125a1d4eb14992c7e192927a8d4b19343524b1d80762c6e2ca89228c9b196402b864c96334dc458c8db1045e3e3258cc245045a35fa585c22f045a36ca288c511182a2d2411c8bea8a2314445fa824516891446117822d16a10e5627e85e319f20e542884ad98b163a3a547c8510a492a1e14680e5084529de3338480818b031488140eb81d6422a518c2c528fa062c00c8710915322a433c48ed826a23b2516c6e323b12876397876b0e890cb619693c702c9283e09f8349258925f63ce9238919b4fa44668b9692f713f419591d492bf163401a83a09273067c6f080e51d3d248610484351241156e03e855b28851d4e3a987ae924344141058404921708d411c8bbc91eb158ca34455f8056157a46fc4ef0771235e27784d291ab015c8c986688e6f4d949b484d709ba28c239ac7350e6e450c9ce48b584fa3d6a459cc7d0cde3202456c32927f1209e02c9516904b0b4c54147e1848a2f620f1c60d03c51f5e1248c5a8d8f073424584890c1a168c2bf455990521ff2153c5af0b0a1c1c66142a585a616cc3ea41a5834a156446a41a597e606945f488d716f223541528bb1090e2cac5fd82a705660afc5f68385180d0a9e4568bf3034a2fa45f7835b11aa121c5958bfb054e2de426284b7180e1f5c2498591141e1b1c0b542a796f20a945d881a517d2146c24384c5096e0c845f782a70572301c3eb87e117f6124c2c886c702d61d0c3c28a2d052626fa363c8d5054a2ec40e487d9042207ec5b58c0117aa1c1ca1188b30d8d1f8646a8bf3034a2fa42438b2b11ad1f5e5f788d50a36121c3eb8bfb16561d1a3ebcc0717e606945f488d7054a2ec446a814b163a2ff40a284390422490c60083d10e0e24ea153cb7917da0a9c1908bef11aa0a945d881c902962c743ec81fb04222dac5ea8c0105a6508c2c9c7f921ee0a8a153cb7917da03d41908bef06a6164c5ea82d30612209441387990fc21f4415388bb0aba00040f0459397da2de419088d5054a2ec428e84870986131425b81fb03fa2c740b588b5180200b42c9910511762fec3eb9403031606bc2c38845143e278c5d183a091af091c60148d5834a2fa45f98245168505b626284b702d6061c0b648b5890e130425b8403080a10dc45e4727815a207a0d2c8b5163a0a945d888d505862de401681f7040e082c5ea8bef180201542d8872717f60f740d287ad0f32078416982b917d91c9e02a82a517620b0c5bc802d090e44141e882b9034a1c9c5f648d5916a0a945d88487098212dc60388d503ee081c1058bd517de30042c2870711ae22f48828405086a10dc5f98c0304a22d0a46bcc010b622c7402a82a517622fec1ee85dd111e1e640f082d3056e2fb246ac2a5176223541038bee91ab22d458e8b79005a0a945d88487029607dc1058bd5180201542d885850e0e259c5fd910507a237fa45ac2a504122ec244fc04326c1206e13581aa901316dc40447898ff21fbc47d4593890e206a152c2a517de227c0ff8bd5042a300445a8b1d0f12164c017905f03a522d644f82a504262fba251c3dd09451e266038789115b1cfc604489ba0be23ea3c4c78917e5207e28e818e854b2fcc152881e9013122c244859726050a961528809171d0a965f982a517aa098c245848d11360794158489b97ee0d5417f84c3098a2fb417b82d114ed206e1e883dd17f62c4c5fe43b580a6039403f42a5854a121c40d87f30f660ed42ca858f0b2616245fd8c03180e300459583f516862c740198055113601fc03e83d1029601345bc43b5854a0ed4134889f903e2fca1dacbf3076a207e11f8be8876b206c1da8bfb00762dac4918c0504d60a921dac3b5103d226e07080e716d609a45f443b58fea21cc5fe8049090e330421b8c0129a20ed42d88c0707a21c1c2ee481b9036121c44d42a5890e0a9444dc5950b1e2fec6018b2b103f2d0c1258bf2854b) (ReplayFast.packedGroup 6 0x10042f2867f16d625f23c6c8930f6250d403f83b5209e015445a8e0e8e4334346d980350c86068429e8c6318ca1e343f485a31d06208434d86370e42182430586ad0e8611fc0c082bf0572530472b826520163fec7ad814b0e121f3c45d48218722201610584008fd31e346868db30c860f44825858d12be210c42288950f6a08f47c7825b1eb6082c82285b110ae176c707866d04f2413a3c6cd0d1b66190c1e88f1f0dda412c81e869b046a3e3c12f90fd04b6383c2cb8f5b01c2157c8224643900a1e340d0853d0fd2208447e8c67042207ec8228f5b11fe36cc81e847b088e190c7078905814a109a321c0952846016432148ff8c1a3f446d980e3207a383c341827507c523f63c693ea90ff1a4c3419045102e413a410cdb30f1a3f44124904b27d64fdc58548058f1a3f446d98d0d034214f43f4903d09061a4c341866b208a413c402881781ce08bc7c7802b07ba161ca1a8bf3112a3d6c3d9885704e2383a402d0350c924faa3f4cdb30f1a3f44124904a8f1b0a6c0d0853d090640f2390c1910586458c0c6470b812e025438547158b424a4a385cc7d1c1d1bb61278f1e8d9b052c085464f85aa50b22fbc2d523ed174e81a8d0d1eb639cc822455784863f4229fc26112a9143e8898d0e86ff174c4f1433d87a211ea16ec03d031d068616e833d05ba06844e0829b1fa20a3c1bf8ab686bb219c82241a185ba068419ec1b11d9506861ae82dd207a136c19e8c63090603742278721156e143c42e8ecb0a7e155c81481a123c22bb4540830112ba402c39487150e85155e65b8aec8a7f23fc47e8ce68a1f0cf426d8ab701ba113c3908a0515d6208454044db82ee048a1aec47f20790cf60d78eca85bb0d7416e833d09b60c74765833d09b6143c2ab853f1219174e8da8a1e8aaf0c744a0450fa30a5034287899b0a7f0a6c1478fd08a1f27844ce8a5714aa01ec68680b5248636ca26dc4db1a36193c2e944db867a195432b829b0cc2195402b951a867b397c1a184fd23921c9468d864f14b90b7616e835d09b6143c14e853f0f1a53ac19e85f7100a251c43f450f8f1a293226dce8f0687250c52642dd86ba0b74747835d1286155c4f48a7306861c2c51f435f80ba27521aec35d09b6397c1af850f19ba1b32287c50f19ba22bc327c35126a240a2287c50f0c9e1b364578d1a8c9f13d439786ed2576287436692a28a1f143c45785d28a1f2414483864e86bf0d7426d835f121e250440b895315de2714092829515e62b4c19d8aa50fd220bc282850f21c5254e504881780ba2b5436f89ff024a0c1c40b494195760174558490f948a294468d89df060e0c4480548c1930e292a418c2171a19174e531835114725114814435f86ba136c72f835f1062230476585d3121b27145d189ba8ba73b2c2e9870d95de2e8c56845d39d9604943978745095e167c35e8c6318ca0a547e892530e1a2ad481487e904d605c485e86ad0ba6254c8c6470d974613a43868a7a91830d7426d8e5f06be3b2c460890d139a2e8c4e4490d8e5e1d14257859f121a243c1498fd0921f25d44b981eb04d609a485e8e0f099a4634063841515f524365d18ab091832a6c57b48319cbe0d7c7658a09174627fa415ca0d00ba284a1b0c99700ba264a1afc3611336293c765882b0e5e1d14257859f0d7a318c63292a3217a1d9436d833506be20c442a866314d224344878a71231920ae25786bd14c2297c52b899d1282406452c840b24a628e484e88c110562c3c52d852b2195250652f8a6112824f3c52a43618e5e1d14257859f18c631944f28361131618dc538c0b50d5a060c6d94361a7863764a7d836092872b3c02e8aea89b73a3c1ae84db128e250c67344db9d96136c4f48a730e164cfc51f470b860a0c84805435da81a0d742ab870b09fa2934a89902922960d42385cecb149a136e26d8aea86bb50345fc85570e5e318c63287450e861af42cf863725461ab43b2870b066a0d7476581831b66136c58680b513b1136e5d18ace86bb29745388a73147e0a44587835d09b629b21b0d03513ca279c1c989e286bf0d7c1b08295134a0c1c4c54e9b949e2bc419d8ab89d1f06ec7654e5f837e3b2a70bc5831da538563a38851135d32ae2c58ec4980f3b146558e6486cf3c6c6d782351f150cf6603836906cd041619e8104980f301c8144e1186e60dc4765482195da32dc094830710420d7a387c6e306061c3a6ffcced01c237ea6f3c5b303be4a143224de38e0e3f226bdc00f1af50eee18183ba9bc30fa42fe45d1860617426edc28f0522276a357c6af100135fe32681e905092e5e0f48b9686bb0c0c1ae89449af7104c6cf4d718a9e0ffa6b6d30708e64c2c83b4d5b8b2a074a465c63108791c36371830311961c32456d06520b2153c76746478b66191a369c6d311590e8e2c383a29a4f09d49bd40c58ede03124afc41d12bd008600b802099830124660464f8ede193a259c0370965339e1948ce69417132c50548078132201a64cc5891ff92a266938a8901ca32623b1c96508091be60718cb2827b1be409e445788ae134a39ac38d071e30020f5c7350ec505060a081eb05f106a619b81a89a370d441cb902895bf1df456f4d198de20c543914cf988be015a0bec31502f9275e23889d6998709d48124cb786722a02655c24f1a8d292620a847c85ef414c541417d8692)) (q (ReplayFast.packedGroup 6 0x14fc0d087bb0342106c15283eb0dda0824686820b208a099c3f48f5a8ddb40f478f853f034210e46d9870b27a114fe0d082a507d6412c37690450a7e1c846d94817849e36ca29fc53f1e3e205c1048d0c902f099c7ad903d083610dc3f4c4a320691bb61f586ed05491c861308b788e170a9413083ea8ddb412c105853f1e3d0fae15281a108361c841f582091a1a1bb4822870b1eb6128c81a87bb886a40f23c4c02b01c21fa2385c2a503ee0faa376c2a504160fae39082a503423c7c1f58e0f04be1e221f5cf1f0e1641143768f5b0b121c8482781a107d636cc01989228ddb3c7c39081a10dda1e22385cf1f0e42068438587899f1e08d41f58db28e1706841528f1f04063d6c827841b04be383c3c48db30e1600cc3f480e110611e2687d8721a09e0a940d0904b0f121eec7c782370e411eee10487ba895b12b4a1447bba0963c7c1278db304b63d6c12f8e0f0b1e1edc41f90348f6f00ec4914789a09e412c15281a108361edc3dd8f8f047a36cc10590450b0620fc3c447bb9a1a412c15281a10836096c7ad8817208a160c3c4883f1b6600ac3dd8e0f01c202543f4481784160a923dbcd0d1e3e1edc40b8f5a907f10dc81e4817a09e412c11b8f8f005e163c3dd89231c1d1eee12f82a48f6f412c78f82370dda3e3a3c4cd0d0f1240d2376c25b054b0a9481e40018b62176c44788910f3220f40ef80010741155ea429434854b155c1528fd10342106c21a8439206a36cc01a86ed1616084482281fb1eb61edc82782791c1e025407187bb28451ede15286ed0aae07ec7ad81a1087236cc21a9035006a3f4420d87b71c1e025407187e9a8621eee88c80b68f6f155c0d084391fa2241458546ed8aae068421c93ea8aaf412c7e886ed0fd10fee2d3864c854b3f4468683fb0aae0a9481e4753805602543a98856854b168c0e481a1083610d421c90351b662c2c01880e70c1a0a94827868304f2383c0298095016e1eec3db883f0f7a102482285b7019a111c13b88d4854b068421c8db301ce10d481a803108360a9482281fd1eb6510c3fc87b9016e024c21345579fa2412c2ab87e9849236ca2abd04b07f63f44869903d013e068421b855723fe413a2abd0350b1a34340d0841b0aae41143c4c8670812521423745578c0219bc2c681a1083607f47ad9443095b1fe4442862687f706842ab93eb07d710e481e433da2fa22f2152c671102d06860d082a507d612b419e83fb0e43082478f43fba07a0cf4256803d017a026c70780a122c23e3c29e8c6318ca1a6c1fd872108fe41149f694c1206a099c01d8f5b0b621e24872433d895a1fa4108904503f63d6c2d1803d0a7a318c6329161017a3e3c04d8b911c1e19aca11880110ea40f410890450b4650244389035209e161c8529015088e0cf23f4c4ad007a1e368b08aa8895b318c632878d095a011c2d1903d0e431a6c5c880bc895b40f46868f1f0f1a0a3430d853d0d36120c23f83d107861c847c7887f208a16243f48639095a3a0c70793ed206a100c26a82671eb64054251867927de4ee23f4cd0d10fe41143f4859f27da41443a190350a3e530404d80bd008a395c44fc91125de420a3f4cc6318ca1fa431b487f98c631947be87e98d5a060c765478d8a7a1e343f448718d064a8a3c6c5a3008e07247e88c6318ca458443080bd1f1e026c5c88e0f0f1a21c435486070ca625f2438c04722c202f404d81fd17611e3668680e50cd61a0c349904f208a1e341e888210bca40d2410c0310b0e0ed49c694348f1b3434324847b206a219c22380310b0e1e3445090a48fd343ec55443eb854a0fac3f482091e3e412c01e916112a90fee35083fb0905155e8258fd104863c7a079c0f3020d0fae15281a10aae1fa4686853d20960fac1e8820b208a160c0239161017a3e3c04d8e0f00a607dc7ad85b1202a43943358e730ffe200481a87c110e6177481e8047017a05ec049853d08fe111c44080cf0016062a1f5c649206a082c8228583008e45847c78603207a120c23d866b0d1e0fac223904f111e16bc43847e9854a1bb65a490d28d9b0e240134647a8864a143234557a0960a940d08f1f0aae412c78f82371f1e0984827858f1a1a14f436683d1207a458402280491cae40d43769045096611ba376d161009240d41e88261209e1a8423f84470c02097c12d8e0f1eb61d34a1883e187c21fe2366d04b0b1e14f481e9161090601140248e57206a12cc1f5464380924582237c66d28650fae33586a10d1e411482783dd28650a9632182a5206a0fac237923d113d11be15290350c8611bc2f2d23d117911be152903507d6190c9f58db30b420f4478f8d0d046a3a0c7c7904f0c1a097c87e8f7d1c1e19ac82285890b5e215c9c685da87d70a9481a864307d60fc481e43eba09636cc1f582491fa10fae32182a5206a36cc37688bd09da343401581f7040e51bc08f83eb1eb6402c15c8e570f9e1c247fd43eb891e06d408f900b0d9a395a152c64307a236cc2f283eb039201043f48fd10492412c81e83fb208a161c63393f7010e07ec106846f0d063d6c8058057209e43bca1a82b7111e3fec3cc82a48fd30fac10485e487d74fac6d986430bca1bb48258f1f034214f411a8f8f207a1a6c1f5847f0e430984a3c84268bcb0e443218db31a1a1c847e893eb0492412c63393f70cd621fc30685a30392) (q (ReplayFast.packedGroup 6 0x9b406088b510c3015c29b838f09123a7c7f386598e760faa076c5770ad2141431b88e9071e0e2c21f805708ce128406088b50cb2251c47288f7282e253c30d8547110621f43e691b10cf218e439a80bf01da24b2282c5050da21dfc3a445058a0a1094742885d002a353c1c580250046007424185fb254e08248c886408a0b128406088b50cb2015c05688610662426423388f7128e24b4472893f1a2a4252192c69b0d0a2daa170c1af11cd030602b838f071a1e040608861053250e421c832526c60dea060c781185600740128023002a46442bd83250da22c7c06082b112ee171a060c7810da2030419291af163e1bc45fb836b05c21412615c18d0da2458a282c0230a09196602b8537185615ec01286589d0b2adc5b5827904da19026a7c9151da60f3a474c05707160e3c6a748b5916a0a4c14888e8912f3a148698f7104763fba32cc2b10656045436882c88b9f14a42a244978cb22daa1ccc52108e610fa093c1010b9e049c44b8399092d0d26188813f06924b140f281d51e0f00fc10f4f01859a084468c45f1865217c49844efd899e0be233bc4e30cee430245fc7df117e5182778c24704623e1c7c687071eed3a16869822d048e3eba4acc9591d0a3cec11d8f009d0b08cc1268fae9cc3153c30c4def847637a2699cd331a5209446f74d33849a092c6994d3f9a7e09341258d4a9a7f34fc1288e6c9a6f08b469b84931ae932e612282391c66124c7b347bb9d0a38740a58cb886e70dcc1ba87bb125f398411f892e9cc339841238e6c9dcb09447f74e45852603aa5fdc2391ec91eee3dd8bfa94c339149e58a609da7098412f87349d9f35346ec847c9d9745bc9e447a598d607c43d24cf580ba27c237cccf50df203940738d349bff325463c849317110bd604382f49af712046bd40fb859a03ec1634a678dc621ec9978dfe8ddf13e437745298a52149c56649a39302299a1afc35f134530f6504800b13bd27ae4f58a348933137424c49ad933201744d645cf89c604942e7908692f709247e346eb987a1b444bd86eb279246bc10892b29d6f479c2a14ea18b22248a385c5690e153a3e06d8e8e807f010401f82cc82330464a7b45418a8248348b94e8f87960e0272fc1cf23811bbe37791ea9c372aa45a493ea9c230ca41664c818da20ca43988733279217ac0eb8c809b4737346d187071ba925a64b4900a9a2b4f5468a4bfb9c222fea6ffc87b10aa0c1497a91c48347068c4db4a718eda29c23a9c0e10ea51fae02187ea9bcf13648de4b0d891a2c32237c58308dd2c7e3c08b1e9723507c174471588761c521cac77d07292b5e05c8b909243248445e478b81ba015c9614505a6ea109c1e744a9867612a2281c78b15ad12a641684a921c244c4282850323e1346e2498e9c869b0d348f94d0f8a5202d484747c3869a43723b2c09f0ec913ae2758364854b00b41524561818e065c3e180b50ac11be637c8ca899f30a4430843979c36038c7f840b1872e02c265bd48d285e235263ed45f050d288e33293aa942331f450849eb93d601745114c7d860a2a0a633c14b19752af602e8acc947315949d140b1957a02c451c4c65890a42ba51cd445147130061a48a8293c3162ca6c41a38676266a069c13f291a034c0d1482b905627821b0c361131515662ac830897631ac49174085810a367a0f9c1f317612fe621c8482976f37d411a8dea95e72bcc64f43a380620e8a5d8c351050d2e8e319925696f304c49594b0d82f2149257dd0371a060f748154af399c608d46674aed9ace36ac64f84a31b4d2b461178da8959f05dc1a84ab7871a0e3c67c4ab5802e4cf2555d4ef031909065de8c1304822d3a552c09b24d529165228190953734ec6d384931b612a060d7819094f713140b5490b834a242c5a746c98d9245ba538d1e5217929a678b8dab046a3e1a531cf111f0208d46d24a619c8a351a52ec0b9222a4afa522c18f02ee06fa29fc53f1f8d250e5228cbc904320844a14a5b8c02379a52cc4d1176d295e70582311be9101e203944294ab0e9c86f4a4d8d9a3a62525cf8527ca36a2522cd4701c23772451c061114528fe3a58de690cf015443344ef89de13e48824a1f84d2482a509c1330355283695d826b235927a62218c1893cb12041cf848293c7338c683823d193d1d96130825d0ec91dde3bb8c388e1715ec1c78c4b0e1527567bb9007046e3c2a037c40f00dd27360c3909693933c6c11b8f8a92eb25d481f499d999e341c11b8ce292bb257481c49979f023c4411b90249327061c65549879c1634b41278dea92f3093c6d2495592aa3d524bacf17046e3e1a4b9cdeb046e37d246bc48711ad25c681c8f15049e36a24afcc5307d63b024aecf85046e3c524aaceeb046e3cfa4a9c183217e23fa4a1cdff1b0d0fee0e483fa9283119c2fe490f837e32aa0aec15d037d243609c90c6920f04e40d548ff92f20faa47ec0e71b5114fe29f8d028d9b1b346ee48d58f560be23c4c0950f111d9642887648ec3130c28d8760916b2aac4b848a189860faa43fc1b51179219e015807e907f1c9c5a748319eb23d3c2498e2a9043208464f80e3195d119625d8464904303940738d2c8fd3019c06f46cd81ca32f20f8c1f10d991eee73282431d891c862d785b31ea51c2e1c68c008ddb0f74410453f81ca381a1f5c1830a490a960a588ba8343) (ReplayFast.packedGroup 6 0x2b6a375c115238e0cac37548cd95ce0a2a229c45321291b3e367940127da233269fc1cf0392045419582c49a730f8c1414d378f1624324c2c0bb130900960db80249a3f044c086878a9a2b2a7c5274ce78bd6331e4ad87229973069465c822d04562ef265ccc1304662ed265bce15013e26ba64dc1a9016132067a68cff203e408c739902498fb100423a923b106d31be1238dca987b38cc11c8d38871f05e41c7406f80de2a5e3348a9718f901be03780d5050130ae0228185221e495a585d1bb1615301e3e888ba97ef350c1238d4a940b30f45024b6b96d609141168c9a979b3434675823919512f266548dc31ad6128c6e64b45884e2d125e3cd8f04723daa5b5cc9d0472338258fd0070e0e40fa54dc23b1ec929d654d8a751fd12a6e11682471f4d143658c850d203a2a6c1178e3509263e0a585d0ab0c6d143665c8d370a19007600e8b0b0476260c6f18fb696173dbc7b087071ed52ade8308f930476408a53ac23b1ed529c64c08b1694db40e478a82431f8d29760a5946b010124be4978ec51cca090c74c4a538c2615fa1a4c6f10f560bea00ac01506911e9600a87a481ab005406a4a1f802a493a381c0150e0505f600a817c941f00546404a0b802a32da069c01501a5268e00a8a70930b005452e41f1802a07c246ac01511a9243600a890c920f005448348cb802a232a4bec0151ad918c600a8630872b00541ca4971802a25f24adc01522b90cb600a832c92af0054507494f802a4b120f5c01503d5253600a91ca928f0054673479d802a1e7209cc0150271194600a8650927f00548cc4933802a282a24ec01509390b7e00a82de925b0054a8c4925802a49a248bc0152a3503de00a80f68f5700543d5460f802a183a2f5c0150bd5240e00a926e8633005418c4901802a4c1a47bc0151a3d23a600a92be91cf005497548e5802a474246ec0152229048600a8120916b00548c6489d802a22720fac01503e9218600a90ee902f005485c46b7802a1ada3f1c015214115fe00a857e804f0054013475580d208823a8c22d252900767f4801d1f791cd639a8f3304663e9a39ac24d04763bea282c50512e11c2e81b82511b891416282824d04a2355a32dc22d199519661188f3e8c3b3fa47e482511b1d173e11d8f668b8b29b402e8b148b7309841e7457b89fa1c8a2bbc4c30992443a2b8cc1b23ba2dea2b4ceff049635f22a0c5411e3e357c1288f3a8a83150440b904a8a8309341258dd08a0b3cbc1258dc6892f34fc6034037806e042a244cbc717921492232c9a314e9109632d81bb08ca3b3a1c5c4bd099a100c21a840486633dac6bc82451f0d0c8e34d8914862f1d5c2a942e1839a07249ba40e983763532063c0c701d252da0d4c1b12721050e00a81cd267503b61258efa80b700543a4894d09ea16e202bc78522c9009600a9129022a0c8c0bd81790659008e1798a82802b00541c586d9094900763838fec802b015c00e801508e2125a00ac1a912b600544928023003a14f402d805712ae23944a7805d052a24cc30884690fc623da011c2e11205007617089030352256c00a8925002a06a402d8057071600749a38791129e0a444a3805b0a0a23dc4ab88e50016150405693c4803b0b8439a8015124a24fc2e787fb10ee18e4076827e802b0b840d4805b00ae14dc1c580150af6009401185710ad200748c88425268e0c5c198909908ce17f424481b70285122600e8025004600548c8829911b10e364ac8377935e0ddc84b4317871a0c5a1c7c30f05610e3602b838f003a00940118015232210941c6843926c614dc24492f30cb2539a18bc2e1035200740128023002a4644212838b00ae4d1c02d8537071e15ec2b8856911d210fc23385fd2026050e04884ff062e1bf40a14425802a15dc0118569017a109431b857d8f0a0a742e3442585321902170c2e111c90e5e3838a52864b0e5c6ea42e18eaa06a402d8015004a008c00e919105c202f417893a1035e0c943c8873b0c821a8c3468b6a864b008c00a80bd003a00948c885770ad2109431b83250b8d10969d081ad035e0bc400e8025004600548c88a450c3a1d22178c17703620632170c75500ae0b8419884690e760bc2170c94700ae05dc170838b00ae4d1c45a805b03521e4421280ad0a830e2c02b93470352016c4ab895b127e253c36f85271a42150405f90b1125910961c58057268e00740128023002a46443aa805b071e23a421f842508ce186c39d8b0b128e255c49f894f125a149c8b941a9a7c61714637872f0ea21db42be894710c21c2c8fc890300b624944ab894f11ca245c18181a890c331bc430890291071cfc32048618ea21db49f188b5003a009401180152322218402d800b12ad21862588e8110c63a6411c8d43087221823a8c72f00ae4f8c1c58015004a008c00e8751268e464445a88831d52015c29b838f09120fac2e3488380ae15f43338a1f0e151d463a8805b12ad1d4663789030b8a31bc39a84e10a521cbc02b853709120e3c29281710afa199c385920b017e0cd45e685428e6b016c48089848b8b1cbc02b85770ad219543b787450c6e015c2bd857d071a15a46258c8c80b72b7c02d450589c60cec1ce8bb911b61d4431c8735017e17142a340ed817e1cd2060c0c10926237475a40c1998e3aea02dc0570aee0e342b485050c6e03b421c805b156e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3e2c58ee28dd7371c11c8fa08d9f2edc2f146af834a158e1198b8a8a63261429840ed94d203b411c85628d0b3eac82382331e6d188607b81a88bc734ac69482331a59158e1198d588ac3182c8c58c088a63205c0c6450b8f1e06ec19091648a131cd44ba432386464dd227acd6f1b0a08b46ce44e7845a363a272c23b1ba103b60768d7889bb34cc4c34011803e004405e44d986de064226ac2331f2d12ae255823b04663c92255cef7049a3e52253c03d008a0592242cfd11dca3652238cb49079d0e5618f839481671d0c0598748883f0ce41b1882d106a44c48a7936b22590e5627e877d072a178c2b28575020910460c594870319102e397876b11ee1d0a0f0c6af03c10f7e2b2841087af397c6734117a4aa045a1a4cc6b06910efe72f8cc680b71dfc02d43938ae6158a1bfc03115e10d860e58d56863b07345294119864e0462181c04715490bbe0e786b50afd07c638a923d1655065e40b852482ab1b4484d412f89e625f2096c1cb03e102ce398894c80bb01743c1918519de291c02e8783281a33bc4ef805d02aa1e0c8c28cef281a11dc29a807b161e53ec0598745051e230463c8d171fbe2b9c92182090dd502ce3c1918508ee055403d80b3161e53ec02e8cef281a148c398812d025e230468b412f956a0b749218427003601942e3894d0d0a372a096c7330a46146ca7d807b281a14d43a488c11a2e3b6c16e801b20e2152c45386fb0f3904164a688e50e8902ce3c18b0f02aa11dc3c18cef00ba02cc51d8adf14820c1c03d918529f628f41c990351a2e403c10682131e5608fc7ef40b386720a3c478405d95be01740828155067611dc147861115ba1584569405d820a05543c1918508ee14f42388963016653ec0968ac900ba2afa096c07b025a2b4ca628ae4825b049419d8621160d04160828783230a33bca0684770a7a04bc096847112c602cca7d89ff00ba5314517412f88ee14f41bf831d13dd04b63c18b0f06061e0c8c2940d08ee14f4a7d812d157a28ba096c4770f065034096934d13fd04b629e84770f065034082836102aa0cec09789ff230a503433585350a7a01742958393145231e482b83bf032e102c47782ef109a214c20f812d1eba385c1ef436199ea27da181c105067605543c1940d08ee13d439289f30ac227c2097d185281a11dc26a84ab094e1544238812f0606139426c83610e4a1b3c4fa4361a81a2c3c517412f89aa461427484e709ba04bc5878b08825f11dc39286cf151904163c1810509aa15442388155230a503423b8b0f094e04bc19d8eff0606136456688ef14490c0e50b88ef1431041656f812f02aa04143f288550f064614677940d08ee14f477f837f077e0d8402e830311a61c3c510828d0b964cda1b0d40d14110416298850b0a1204120aac783230a33bc23b853d02aa267c4e7805d15be274a0aac78302aa2c3c4df415588ee05541c989ba82ab1e0c1b08adf090a461423b848f29f6262c0aa8cef0a7a40d41eb8307135a0c4480743d793660c4442f900e82ab0494273878306021f9429888550fb60efc0aa83d507ae1c3c4eb907093171e0c8c28477091e53ec56f836119de1d2c1a9853d134226941c98307201e0c444d6833906a2415a298c5310dce12d43f24361a30a33bca06853108ee14f41b089911316258c27a87250d9e26544c689bf077e1b9c0978c650fc93bfe147906c8b7716ec8864efd83ca3bf277dc78319df06a41788045036211dc88184bf251e431a669c02111a92fbe5f78ccc972f06945cb822d0476308a5cbcc130462316a2b1c56f0ac60a6c5cb43a799a633ba090c3a702424e9a656ccaf047632b2779c071004d2ece0e090e90aca2eca4eac9d51df63bcc1268f7a9df708cc11d8f0c9da73b3c5da8bcb9796091c5de4ecf9d9e08fc1268c229d9f316c1218c128f471e8c0d28c5b046e2ef275dd0e907d5108e211819e95ab017456a4eb5a5de0d02742ce851fc50b7690c82dd01213aa608d810f004d38567548eb51c2a333275ac243048e333a754ccf319ae08fc6834e85849a3c1270ac24d19d9334e11f8cd29c2308fc7944de3821e046c0a14dcb8bce4a026becdc7048e36326b6c6050132089a6abc09b00d2009a2f7c5e70bdd29ee25b8a7a94a716dc5294d4f89c21c1ca2b93b892831b44708457b8de215ea20cc45508311c0602c87008243492c09042e78b6e250433442e585ce0b9414145bd8b6e16f4141418982ee113c0d680d701a206220d3c25f04ba069a614c34f18511c963be87248b8b17145664c2982ee14ec8748525098a130c69388d0831323740c44a8781fe009a211ca87084603846c64a9b98522a6c7ea822d1f292a6e1238a9a985340947c082311f851c7e19485eb0e3d2d8e5b182451851339e25b848b19cd10462b68411120535362e4857e9963179ca864bf39f8636941178f8095e3161c1ee8bf28fef1a2c14246eb9f3a370c11a8f2a822f2c3c2508790804b009408b45f3822e1e0437541179572045c0dc8cb11a2a064c8b58a8306a22bbc19387f6822f17cc3c884fd022e2ba468a8af115c60454368832b265a2a0c4a5cf0105b517cea0686eb15d217cc5778a9f149e3a6c0058ed506a20c4c4a58115278a44a41c4816516be05ec01e802695b72bdc4c08b028be72ae454f894b15de2bc4527800b13864f142f989851d1e) (ReplayFast.packedGroup 6 0x7ec59149b3903e1e6c49ec22d03491e6e1ec877a8cb7172449e43d98a3a1e6c0c7879b0cb611cc23a81c90a3a146c245848d0986011c21c89b30422167410781fd041617ec53d8b97013e0c740c58027106a09d41ec87690e8e1d1415c852f2726273c4e98247188a2ccc5c3814b1409274e53d8c0f1c5a1dcc4f649cf94f6316c609877718be19bc50349b38cb610e402381c9091a130425b840304122e5c04f94e1004d1e6e161851b0e8e0adc15e82c30cb6072424584c1096e10e43cd8403120225dc30689a592a606923cdc4c305860af488e865b08720adc025841b07a20724246821103f6021c10480270126254c0d28de3132a269460d8c27181e30346108591006a1ac4383879b074126961228c5118c22db42c880e321d5265626184c505f22d845ab8b4d168e2d2c5a08b5b1672164416987070bb20a4c4d9495392a62d3c1168b4692a708e41178c128cb7130425b83ff04220ff22b1c563173513d61198b3c8437269477b824b0cb5055614c93ea80af0a6427a860d039a015c19093c129f22aac0db821b0b46502c9fb837b067e109c00b800f10c2047c4b8815502020b0c2f385ef00e615f42e2cda312d209145ea457d8e6e2bac294854310f61f6c5028569a69e053a10dc05727d60c8427a860d0ad218dc02b8aab28e6140c0c081b729f21cec10d82288ac31584120421b801e029405490d70a4a13042cb821b253e09cc60c91de8ad31e142b44503aa1e063c28e8ae689eb0a6402b84f50e7e171a27ac29900ae4dd42d1851109ea140c31b857d0b8a08e41178c130d5a060474c45c58a060a6402b84f526ea168c31b85110b8a2d1c35681811a85171602b829926ea13d42d185030afa18dc288822d169e1ab40c08d468afb140c14c805709ea4dd42d186370a22069435681811a820a6402b937509ea140c2d186370a22069435681811d0209147434331866208e41178fc88a07015c2be44f58532015c0c8899500ae0a6458c93751c6222f42868acd032226fc05a8a812a1e13d42e2829312a6140c57287070b8e1a44273495383762ba4537874300161e0457245c58532015c9ba8e31117a14340c889bf159a02d458c84f503762a04a8783530c362f4c2c889530e861e042e28a711a9e2b924a9c191137e02d46c384f503762a04a028b1926ea19ac2818737139e2fa410881fb178e254c38385d91a1e2c524e7ca2b13ce002c51749ad8bc6092c6f449a594c608e432d47098e121f3c15249a1934208d411c8e26934338d41258e24933f2f4c11782451f051c463888bfa92a7254c6b0499797a608b46ba44e79af2139c6d5499586ea171a4a9cd63045a359a44ecbf30e22362232dca631ae608cc6a9456980ae4faa2b0cb47047e2cf21b6c9691b46092c7878f3d0e0e3cd21b4cf8515a23f1a1b3c36906cd03e607e80f905910da62b482390466357214ecbef047e0a7202bc32100ad0a7632d8ccc80af0a7472f805711ea15841b485a3008e23943a1836f06da062c28e851724ad03060608e211c3a08b470f467f9c8208b471b436d86d20a7402b8e5f11ea168c2b3857f06da43ec0c2867f28f61abc62a467f86d20a7402b8e5f11ea168c47281850ace15fc30592a3008e0db4a7c90fb0a4a182c9478c190d5e314a1b4c36d21f60a741b48aa886db158402b829d06da397c47a874311ca168c1b6833f1d95158614c8057053a0dec1bc856106d2168c02392a31329158614e818728160b3202bd0fb00ae1a0414c829d0ac20dbc1b480471329158614c84b080af0a742b082cd030e015a2b0c29d0e861cc402380bd00ae007c0c382c926660ac214ec59f0e7e1cf414e838329f206dc0d7818316be004c87d85610c52265c341867f12a6227425c84c716fe011c19e897107fa024465849538026122c326489d932e167c39f873d053a0e0c00989530d9622724cbc73f053a43ec1c181af0306004c2cf873d29f215844cb899f24ae011c554499f8c521cfc2cf84c9098e4eb44b849978986130424593ad129915865af92a30c6e15844cb9427251e14dc0238cb90a49265e2b08c19207a1abe21286ad183e08b45ff4425834a08b460e429d8e7e0a741b592f286fb318c0d2823317a1022e37d808b0b910a762cf837d053a18da1bec6af0316148428e8b270e7e0df487d859f1d061cf4314925704d2229c2128c1911811abe1618045164e1cfc87d873d24ae1abc6314995a51e0a1a388c245045a35ca1bbc3770e7e0da614c836906ee4dd465c8b7f0e220b324c8c6ad0c6e1cec887436985324dd41bb8cb916fe0da4388c73b18550da61ba829926ea0ddc258843901760c3c1b4878503160b2c0bc838f039e1c442b785750ee201ba4c6c09b017253024c5c0b9004d23e647c94c0930f11fc3c7497d974e2e2c1268b9a92eb0ffc10b83fc92e71bd40fa49639e4a36e4125902492bb401c11e8d9c8bef0f7420480311fe9156616a85590bed23de11c8d4891e30644a4582c30e8d0f2e1e580db08bd23be0c688d382f6109a460ce8b1d8208cc73448a78096011c0c8485f8b1e39dc76389231bb9214e796824d20f121367348edf049a3b0241ac4c509821234779482d897612fc03847e59cc63ae41268eb0895712ac4cb47259bf225cc12687248f1f25743c7823b049a3be23c7cfa104663cba39acccb0476335a392cdef1bf1)) (q (ReplayFast.packedGroup 6 0x15c21ecc51d031e0ffc18ec31d0d321a6c642431d896e0c7426f83d9030e1dcc2a943d98986131410384df03ee0adc17c804b0412072428d83f5034a0f64134826d0c961da432d44df8e4e137c40f82070ee63102393c207041229ec0a18487000a441428e8a1b031e082c3b98c7b033e0f7463844df8412207c3b98b830296067a18ec31d040e137c1058c4289bf081c1048b21090e00148828c3f02860f74561431d863a08240a18487000a441426f87270f36052c5c083dd07462bd441d81f706021e6474987748f37081c1048a7b0286121c00291050a3a286c0c783dd0ee631c2393c31d0e4e0824103851d0e7e0b240c7877321fd137e10484df04162cc226fc20704120c7453d87270c36050c1468487000a44141058c730e7e121c26184b70e462e14644814b152628bc5158d4f140d0c76104861b0286081c1468487000a441426184c50586082c0fb82b705f2137c3cd831d18e62f7c5988c89186200c416986b10f522a746a78a82863b130c262820705f2050c2438005220a0c743838c3518ee2f941ee82d315191e6e61f8b21185a311c62186b10b221e9c1d144df8286121c26184b7040e0b0c1058723098a07dc15b82f90412186c1468005220a2c5c5808b09162a2a8408a84df145e0c0414f8c3f07ba2c82393c143040e121c26184c50f361c9c62482c3041607dc15b8c9519162f9c17c8c370e0e0b4c550479b840e130c25b91d48e4f081c1048a7b051a186c0a18487000a1cdc5c4879b145e28ac50d8a070baa0a7a0a1c1430fae1dcc393479b9892052c59b47738b46001428c84c108720c0c34d8e8312351c9e39381430e7e3212393c143040e1c9c2438005220a122c24682c905621e6c10384c303ee131417d82090e4e1464260826908be01c418c87728faf1c9c40f479b8d3237fa3b9c487000a441423e8c711706124c64147278286012c39381870986082c0fb85a3000a072424584c10ee63a0c2e4894d098202f494790b508fa2e823b9c43917411c9e0a181f7009608240e483f507b209b40e481430412012c0fb83f507b209a4261814303ee13140e4804b07ea069410382b705f2146c3b4864b0532196e28e848d098a253c058464b8982130c26284b7189a08e486243d98a3a14641ec43f583ee082c26084c30d8e09842e443d9815620d20a1c14305720f620a1c3ff0286207a18ecb210e0e2cd20a1c3ff063a06941058207090e0014882820914f6050c63a8c45170e321c59983dd029627f20a1c23b02850c7602381c904b6027c12f82091069050e1058207090e001488284c3098a30e46288c2f18ae08240fb86e116461ddc17c8bd907ba0b4c4f74141870e00e41d18e8d107503a626084c30cb50016074864b000a121c1fa82bf0b52122c1618773057217e41058727063a273c0a081431845050612381408c9703a4002804f090e22f40e482c30c9503a6074820f000a013c0748487117a072415e864a8ee7130424384b7000a248439385ed0d8d03a6002848701d2122c45e81c90a3617b450f4727890e06945cb8b2b12a503a607482b7000a013c24388bd0392192e28e848d096e063c010843705ea009a2e8c11505910d06137864081d30d041468005090e22f407485d10282091c5a7843718a503a600282c90202130c1a0828d009e121c45e83910392123426084c5096e2cac21a8953034a1b1c2f6840505ea07ec01382f90c961c9c87980e905a630bc1228b4a8e4f30e41228b4c8c971f845a040e995060a4414989bf135603a4910933482830014146804f090e22f42d481c90916123426184b7188a30cc5cb85d116ba10dc04f802702820bd42fc81fd063a2f8445988248683001428d8487098212dc1a089210e8d0d06002834107a2121c6138c0f181a308c3588b2b12a6069436385ad0bda308438385850bba2cb436143418a36192a0a1c0050c36121c45e85d1168e10dc60e4005800a0adc16182bd098212dc0a1897706810ffe16183d98a361d1a1dac5d1169e2d741238b468287130c25b8005057a0b0c1ff872309820ff420183b512a6069415b804b07b212340eb94e103f6050c4ca85d110121b1a2e8c5d10fae304a2e8c24504a2308a1ffc3b512a6069400282c307b2146c26084b704220ffc4208746876b130425b83b5000a0f640c3877b096100161ec84c10986131425b800505720afc39387d9080642ec40f879b04162e5c60781fd0bf6015c3b982f9141217444fd47d9800a209c10485a707b2072426084c3096e08440fd83fd10e2172436381a512a61f6414248278e4e08246098c23172e09443cd8b468e4f001415c8727107e069449e81c90fb20714116821103f62df46288c57185e2db45ec8039070e03d404c8827284524f641f81a5051a254a41fc51d0f36063a404c8710b911c9e39383d9098212dc20183ff10121e6c41f8841048e2d72420c69327ed202625b84c107fe100c393828d039224f45a78b9710120c0c65145718a3a062a002c571000a207c3cd81a5184e08b46304571898212dc1dac20b06830824201400587a20ed42b88b7b18360d0401c883b10821e643e98b7b0216042400280f5181a0acc6078773042207ec610942117ad0ed640f879b034a0ed41168c50876b207c1e889b316fa0d0401c88450f6a314c3cd804707b20f445cb928f0b4621c45b683b5050a) (q (ReplayFast.packedGroup 6 0x3a940288e7528520b4c3fc8a830fa20544152821119750dce1738299068e119487d892f008e0dcc04f81cd11d2062c114885123fe15d48bd8321071e539c0f382c9067e088438b87870f0a448c3188293131e5364123866f1d8d18c639b8a0715d22a0c5778a670d5518ae7718ed9198a128c73e446585ce06141b98347013e073414c8ea921d2109c428892f07960af4292837904ea50ea1e5cba7048e2e6a1b9c34705ce0a641b990fb125d0dce1a382e705320c8487d8211007a027c1a98379045215d42ff86150c2605440fd83cb048e3b8c5d58ee9174e39f40e182751bca2fb4a1180590e9a030c3fc8edf22c210dca4f8ed9071e06141c38ead06e6388a1e5c09f06f208a40fd821121f6184c0a8803d0bfe0d4c7628ec31d623b1c73b8583038609d46ee85d917da508c02c874d01861c1c3fc8ec11d92458421b82c305723afc7108eab070e0dce01c86c0868f0b9c14c88d900ae10e4760829911b2015c1738439068e08b4745434785322364173805708723a7a173c29905ce0cb61968347048a08e47404347978a3a62196cb9d1a850b9e14c88ef036507be053800f0a4a0b9c0028481142d06ce0d98ec51d4609146a541b3836609445fb41b39d3209246a340fd8e1a1192060c8bd23b64412037c78706e60adc0f780fd039e01bc04e8183065a0c8414c837900ae011c01388d30572252421c843b086602b419f81e707960ac406086910d02516c11040c18aea15bc0f3829906f20d1c19a861b0cd2516c1428221017e172c0d98ae909b2030457044d9931e289c51982930c7d06ce14c82af0182263c5038293036619f2157c9bf1406391457141ef86e6015c15c82b703de0c641b98057056e01bc19081ef05560ab402385a3002e062c1b7862d03e907be02b862d00de0dcc2d181ef056e015c0c5836f05321dc439d82af09b224744c844d980ae10cc3ab82b7031606dc05c843908760c8426381e909b250ac1fe822113320b7226cc1e91a710e4e0a58a92855f02e402381cf0fc6122c15783af21f62a5c01341ef86e60adc02b806f03160dbc05c80470b46073c14c86910d0218ac0f783930992131c9d58631055e43ec69c8361050d07be31584c3091a122c4ff802703de18c21c9c373056e015c037818b06de10cc0e790fb07d61ae41c9863080df0dcc15b806f11a6063a173c42f086a20542fa80051b3d01be26c80570c5a0dcc3c287710f020adc2d1829903220dd40c780fd0042073c0ea886112e60ac42b7899900de079c11082e705051c463888bf289b30dcc15b84d8913b013c27791b7220a021c2fd87628e231c4444e401f8562007c213437385320dcc5108a258e7e0f3a510c3730e7e286c1bb82991676287e76989cc871f03f41c7927d0561286e14c83730e7e24ba1b9c37706e61cec50d90fb06e5286e5cf8373053209045734a17813e48d21b9c373142d286665b83ce942f0a644d783cf013e3b4c59d90e9038221442ba93c9067e0fac1bc49f394fe27cc339866f20c527ce4f9906088af14dc22b40098d6200224d5c587135528160df8fd693ff13042458d4c93ef41541ee8d108af707ec140431f863e15ea4fac41b094527ce338906693e318cc02b49e7892626fa099c13324e5275e2fd91b285f300ac03e4137826e422417c49d393a637441238db293a70924122904a93670a344d989af16760f3c4e6c09f21d2272642883ea93673b3c5e549ab87ba16c43bb85dc933f167c39f81eb116a3efa4cec28522120a0217ec4c505f91a9614d86a49333017c031828123fe0a224cbc1a31da9265618882b0930b3e3411a8db082d30c9c0b4421b8436298a444cf9119ca0f747c94169911205a21fac233189906e61498291136d05a608a81b909ee14d40c8818b02d24b440b284a707e925e60e481cd135d258e75e8ed1049a399a4aeca6d1d0a091c11f8f2e92af1d1c3a1894d0f21254e06a9353004d044e4c28531022606424a8c76f27b524f64cf899692370ae415b88b291ff05dc4ab48b3aa1e1d1a0d1c1a3138d225676d8ee71992128c73f48418d5a443c47f4735933a1cd4126823319d120fe35186990a09209e0df8a60903f207c81e4825822a063a40fcf3104963722404c6a30a811f866318bd1049a32423ecce091be632b47398e048eb71d6c1454643886e190a2e9c5d320951f5e7939029049a41a226ad0fb06a202c479384d520511a164e486848f53258c3d48251049a354a3d4c9791e211e9e4e682cc85fb2f0c17e80b08f371e6c3d3823d04a23dda3d3cd6f047625723cdcf7b1b4208e4803477787ba224444a883d0f66102405a88668eeb161c2c2858320e51dce81f84a3205d1c9e13089148def00bc49146f39f8a33b47e484a31e8915864c7812502522662120c561048209141258bb48cb7184c30389ae8c9718841784123925a1d1a068c123069e1cbc29c87470c364ed431c874112a2130c37986f701a2149450f93a48ae305dc9d080f70315137e02f802687ff14741fac8a3102d0f663688e5f128d0c76041881682db1dfc4a34143853208241ec820702da0f641fa820b008e07240c383ff028608ec0d2825b013e097c41a414387b20fd40c3820b063a050c1038487000a441463a8c45190e2ccc5c383dd0296286a1ffc143040e121c002910518a22c8c3bb8c5707ba286a1fac31d07fe) (ReplayFast.packedGroup 6 0x1c04a1884470ffe1ecc03f83d108fa106c3c44651879e085c304c915079e096c78c903f0b1236b4019857992463d522bad03f06fe40bc21b81d88ac30b0c824455b80aa156a0ecc073207e07642d8837f21b6088481788010c9221cc1e882bf0bb6161482443b787a20f741db902e8687247482442e585860b9439f93ea85cb167c17283430a8b031431b43438e7a0b0c2198187142d0bee5bf8cb918550b9639f8633008a0b0c3c641f3898627fa081c683020611ea0caca4715922b2c48f89fc82cf0a6c2b986530ca207cc14240c5815a15942b685790aea182431486070c1618b402b86af05f61d840b8851d0a2e05dc0bc818524ae00f40238167219e257c1468941032a03141a1805705c90d0e0f28311289a43d488142e58562326c165873f1da9065654a8c19017e0d0c29485451a4221dc87081950e061e444cb41958ac206544cd41678c5a0bec3b0818510ea12ec28e85170c12495c01e8167099a133c02386af00ae182c303860d0c5215b42b282e504d2098c4a08c191bc2031410f8311159d0b960bb871f018a440c567873f289a0b9416548758ec2147428b86090c5a495c023818505f61abc3068b770c5a015c30586070c5209a460c8415018a11f456788751bb1257e30682fb0c5a12c23b0c2fb03160114304860b0eae1abc31686070c1a18a4a3d8c2b017a4a3c2fa84c1034a22fc85a8b2b197211f43b088d704662f3c5d78b6928621fe416c8d6c91af2ef46288b6d18be2c745ec47618406080420142fb8d5e18b402b860b0c0e183431486090af2060c008947b0eae1ab42fa81a5165622fc3b082fb1832153c5e8823318c50bee65c84c1098613140c3841904d20994201821505f651f23b0ccb90982061c241847d1cc210541348761098613149308c9b18d922fe2608607060600145244317830a061c18b4875862251323ddc22d0f75217e70f8c671d2d1abe31680570c161824174895f0c1218b402b885f05d21abc023851d24ad1abe30686ad02861aba42fc8750c5a18a4304860b0aca015c30682e90e56217c4c884890466069243ac62d0c12182c02b860d05d2314c230c3eb1181116e230845d08b612ec0c1855290bf060c46047cf898e2c344b2472b9e6240f41198fa48e3f06fc5bb439394ae37ea1c8c6bd0e3e3f241c8804707263e1c118903f0e564a3c0c384a51c12394407289e68e5710e481b4393808e45840c3841b0726394238fc1f70e3e061c7a9885f20861cac704805500623944249810b0f9e1e64a1881db20820b54135902290bf0b0c15c8e510e123fda395c055008e09a494790230836061c16a8e5102962a4c0ed90430ff20ae487b82a31fed1c7e0a581871ca10dd61ba82e68e0b0a6c50c46eb83922e7a364c9cd125d16e614d83ce8a271a7c2a044e5834213947d782511b01139611c84e489bf23943a34491902a4d8220cc03d0136137a0a9c53b02ee054a0d5c42d0831054e0a981aa890b03846f84449897a4b6a1e9ce4d1c5639447398e5286b738a471d82331ca90d2e8018fbb045a3de218dc9d309090c261228dcc82a3292c3758251047635da0a3cbdd19a9031e2cd85b480cb07042dc40618c5a1b24368871e80330b9c4be90fb018e097400c820d125d006601e809f29a625f417380c704ba07042ff91ff21f60734474806300a2106c497821102a200647628e771d863b1c2c184ac803300f404f897d0316070487d82e7018e097449791ff042205442ff8575039a23a403180510032217c0328061059e0b4c56782b1147e3aba030d4d3007a027c0e6897d11d2018c0c590fb05ce031c12e8065038224bc8ff821102a217fc0b8805f00a2106c03086a7086e076c3fc87fd10022214414887310ea051c74e8ea30b1a189a0a3c83d03860d6c123830b06122e945d48ed91c4637947718ee90e0a13a41c385870072051c2d885db0e9a191442383a507a6112439584910a25019673e82471ce90186a69803d013e07344be88e9031643ec17380c704ba24bc04391ff0422054428b831b00ca01845038a83069622fc24090890f22235c5d948bf831643ec28b851d039a00f447482e7117e2ecc2a488a30de22ae41838aee90bf3a5c1238eb8818f00f404f94d3031607042ff81cd11d247fc87d817100be018c0289391015a01cc4cc820904260a6c10b8a1b086e031a2acc03b11f5031e4b187e510be0d545138dd71cde39ac7368e5d0cda1d342ac8a5f018e272a513c24d1db239f46f28b1d1dd1217e7628e651226217a50dd0fb109925f687d809f030a286c10494d310a225f45c6949f1099286e87d8b99125e0b0c87d81850796027c94b8a8e942f5104a768b8b172608fc5cd43cb87962e4a48ecfcf049236c2469c245194d1e1e123825119391d465b7824716e51c36599824716451b06643824718ad19f663a824718a119c634e84808c7f3da411d8fc686f3091c11d8e3286e70de41b94617845a33a2273ce39045a390a232c465048e08ec7b44465a06e19cc7e3438f9f9640fc3389046803b00741bc8ef10ea22c7a1b9c98306e63fb21bcc983048e08b47d6437384763dba1a3cf6904723632198c33109cd0b9e1bc829906e62e4c5ca82e7068e027c11486150c2e53b21bcc29905ce0d1c50d90fb008e0dcc70f809f039a1e14960818b06420ae48ff881706f23a5c137833f1d2a)))) (q (q (ReplayFast.packedGroup 6 0x341c0198007208e40e4a51904b0d1607ec7aa8293042240fc0718dad083610dc81785870bb2000437f83d114ee1e42032c02b000e411c4d7865b00c902de003904704f2001c82394a32072412c345938b08b202fc019802b1f96316c62e864105260a3c5748af90336297c68a8177140e527c33b8759160902563279006806700ac7e58007208e0a4c01982790c823b1481c8007208e116404d8131035e412ca07868b06ea341c5038651200d00ce0158fcb18b6317470580e501c6341c7628dad20960dbc4d989cd0af500ae0158007208e00cc68382090e4d00ce0158dad000e411c070826d1c1500ae04a8f55000e411c1308f891d8a00cc6838055018e401c066820b008e40fc05b85b1251e382c0c390e51ca61ffc016814b0f6602041e883dd005503360198d07018e02547aa9007000e411c78c821f005e09ac13690251c160b54a1690390ff233043f78578818f08540198d07040e3c6401780951eaa226c81f40b78066341c04a8f5508361dcc21b90388067001c8238033209640e40398ec5015a02547aa828d000e411c136854f01de382c10b87c90f9a082481f887d11623c6433c8c9927fe2ba204ac00704ce411a019c68d2095001e0039038805719248174007806600ac7aa81fd207e043468383b71f96001c0728e0b01ce36b4343807d083640bc204858707ba155a015c10d1a0e0edc7e5800701ce36b40728e0b00663b14a2187f90fa220f4343807d030e106c8178e530ee62ca41079049200e0ae41528ff8800f02544db83b71f960a441db8fcb000e401c1ac90251d8a528c8258095021a341c019802b0d3a07f47aa944300aa1ffc3d980b71b5a0be40a28301180206fa05bc007200e3b140868d071982061c8178e530062052c2ad402b876e3f2c003900706b240940868d07207e088413d8e0b0dda40bc1a084370432088a003c10d1a0e0edc0198639041e07e481f838f1eaa0dfca21902f0ff21ffc3dc87d10f6615d40ec8dad08360af40158867016e394c1e88007220a123c08440959d8a04c40868d07076e3f2c01981af20960dd48038095018e03340738dad013601f43438651205e106c503869d08d640fc06f80510bed0336063809520960dd4803813106a6043468383b71f96263c203814b1eaa394c13881870c81031e04a81bb20960dd4803836f0262043468383b71f9600cc0e4863918b63174335838f052616744c7814b1ca6012c1618181030e1904087811f056e07f40528de3018e0bcc874896500ce0fbc1fb921d0bda1ada04ac3b71f9606ec825836f06ea401c0988353021a341c01986391c1603944c7814b1ca60b0c0c390491b5a025414b838f03fa0a2204ac095021a341c1db8fcb01ca014c82588131022224c3d887bd054e215c066903f07a2111c3384131836e0b9c825410d806607241db82a30c820b4c20c80410abe49e4098863904220e3c2ac809b00be316c62e8687102e0434298883728ba0584a078457050611ac3af80248abf0edc31c803304220e3c81f85591eaa0b4c151864107a20fc481785870002106c343455983f600ca169c3b7054600cc54581fb1ea90a8e01983b71f96084481f85af041a07ec8038f550546382c1699049054e223c3cc943f19850b4e0198211207e083480381fb1eaa16bc1618e5305723fe474482d30b250a8e01994230ff2200487b8873054e41241618e5305723fe416982a2876f00cc1db82091a0d0ede76280330ac2096c7aa820b207e18248178643009e16a46d68559076e157a2acc5610c1240bc3218dad04b63d5420d825f0ab1157e12f855f01c2382a304c0330ac2082c81f825b1eaa27d401985610532082c81f83dd0b0e081c12d8f550b66072431c877b1b5a26ac3bb86ff163e176c82594a3209219ac730847f0f22169c12f825d0786105445a94c28ac300cc1038209041607dc8038d07207e3d54390805528861ffc40087b310e61824341902f0b0e0f742ee905b163e158472946838066013c2d4888d076e416c08f8e528c1300cc7c482091a0e07dc7aa94430ff20b64105860508361dcc21b8dad012e089a2acc7891c1508160a5830c8067317462d8033135e0f3c4e68ec4806f09c44d740339e3200dc683802f207200cc132825f1eaa2454a2187f90fde15e403ec43700924a3a01bc037042e40fa01bc0330426401c81c8f1904d20804812825f1eaa245488d809b007a02f43fc84370fde15648174033a072382c01b8fcb0c12341c0728f19005e014c01989af040a051403e87af0fde190c2bccd5b205d081670580371f96182468380e51e3200bc01989af131e190c81785950ca2401c10285788ca3052c72981871d89081601b8fcb1c1618246838033135e190c81786ed040a40fa304d039006600f401b860900c626bc04f897918b6317440b8b2e8c1300cc01b89af1c163c647aa8643163a40ba01bd039006e341c0198e0b1e32085c81f82010b123d543288b5f0fd61822328ce0b1eaa00cc78c84370c131edc817403780e600cc6838e0b20723c640178037040633047aa8b1b205d00de78c8e0b0066341c76281871ca640e40178053207e162430481ff200e052c0e98a5d0fe20f441ee87d3205e00dc2478b128c133c6481f85891a0e00bc2bc8e0a8067382c78c8dad079e245481c86090ca2341c350805301c200cc04a825b1eaa) (ReplayFast.packedGroup 6 0x1b61b782e680c301841bb89590346048c0de8187058a0b340c180bb017201845cf862d08661cf48878b0d19720dac03641bda12e018417381a329ca048c05d8b9f067e28c476581850e7a06a488741a380c2068c1ba83711551068e1ba89368247018414c937480c3048c03886d1037a397c0d18060837b0ca403841a3973e068c0fa81230e7601c43bf86d1059a04540de88c302ee209a0ded2b5034701c436881230c6a18b45cf843303461cec19482cd07ae53b20d1c32907b105be81b8f9f04663cb207dcd151aca2a0a046c5e30d9e08e44d64071824601c407d808d034605bc41341a383ea048c39d8b9f02ee230c95a408d80e20a5c07d81230e761cfc31a862d0866023421c81a3118105be08a816e8347061c0df816f864e5132046c791173e0d3c0bb899102de061c04640fba7a6068c07d41a98ac606920d1c72f0e86048c21d84330c5a2e7c20d8aa906fa267c05d83eb29da49440e58a310426085444a40fb81f6048c9e980710c6a18b45cf8aa906fa2c3c05c80bb09aa0c441c4897304d2068c39e8c2b221e0b1440e881705de0bac17681bd079a134c1c084fe83470c441c48973161e1d0c72f82cd058e25c401387ab022a0bb40de83cd09fe424207dc12327a610ec5cf841b15520df40d1873d017603ec10981ff042a06a40d093df1f3a3d0c2518cea81f73b2c72f80fb11fd06a6554821303fe08540d093df04663cac77784a319b101c603893d300e2048c21c872a80e3048c39d81a900e1023626284c30a3a32e4046826d103506a60d482f1087210cc18b40718546048c39d873f0c6a18b414b8b9f00e210e421981cf132215dc3ab8cb90aa6061c046c2cd011a08540ff89fe839f048c038843308721cec5cf851d08c101c63b7821b054607d40e781230e761cfc3168b9f03ca0c4472f82cd058e0b7c038828b88265452038c6fb26ea0a2c13482eb1d520f34038821725010a2e14583e501bd0a8e0e7876f02461cfc31682970cd215cc2e185bf0b6e0a8c9ba826b054e104c10d831124c23c1c3d542a785461dbc0fa81230e761cfc5cf852504360c44166818114c10a8e3b78297039e048c31686690b7e170c2b7873b173e10cc58682a3098a32e40d2826b24c202c415883f505f90a8e5cf812308661cec586876f052e18b4334856f0e7e30ac0ecc2cd132a0b2a0e7c1cf081e048c39d873f173e076458682a3219209b417d808d01760352151cb9f081e1cec25d84c107d6208a0ecc469081e1dbc9ba826d04d6117c26784cd24c2086a0e7c469081e048c39d845b2569048e48a89af039e103c151895108d2048c0ec82a712c2323413484cf099a12ac0c3926119350a9e4d7826d04d6117c25584cf099a498405842a3852e25640e782a7081e1e4439787a3122a2e7c15141cf839e0a9e36882a685571b44194905327910a9e48a83290f4d073e4ac8297039e1e4439790970f4624545cf878f085a0faa0e7c959039e425a151c3eb212d0a5e319815e84f713e42f4910c843702c41a8821a84e705a41998790844750049f4879083f302e405d8d3683eb0694485823909e907b61e48a2283b311a40d8906b05c5073e29a854f0f1e4ad439d84330306066c42041a382ee443a0cdca990911058e27d808f078a240420140e982f61252046c1cf059501b635a82b10dae0ad44b9401b811a006c16f80e917d60f34269806d0b91058645a874081b30364473839e82bf0a6c4d74131811a15fa091c469081e2324411826d253504360e581ed0f3904260f9852481c708e45e440cd9b8608e47ce40cb9f5208e46e640c79fce08b47d240078a16031c4a88006818f031c003c9b71df6017423b853d15be001a063cefb0caa195c4d1829b0cc102de02c8a5a812b14e4450876880cb359c11e8f3e8067528c000400793ba2b544d34001a09600cc3c0803320960b9c1b781af06ea401c0008131131e0a6400389af0c82061c0238e530296341c0fd8281251e026c93c903908ce503a003c0010066412c17381af06de40941ba900705323f2c00390470c2609e41398e0b1eaa016416a942d0ffe1f044d9809500ca032c0498228812b27644d8835f05e60aac15681d503ae0adc01081f480cb001c823803304f2382c82582e706de40941a98375200e09cc7aa82d5285a1ff4414800b061500ce7628001136e00cc4bc904b000e411c03287590245019600089c100663f2c1488065209600040039047016e263c04a8d14816f00cc7e58979000e411c62d8c5d028a06fc0bb90bf018e02dc6ed40c7800e411c62d8c5d028a06fc0bb90bf00663f2c1488979209622a406382f70f21031e0039047016f194c3ce87050e8e075c4724065800e411c8258193037e0194812875d00663f2c0dc8025000e411c82580958d1640e2032c193037e00cc7e58001000e411c0328095136e0d6419d90070cae05740af816305b626d2032c00100c902564db8291067630ec4ed40338002001c823826b204a00cc0c981bf032626dc0d1947f28ed019619b89b68067001c823826d1c1609847c4809904ce3d5402c8001100e032c2d887bf207e1e5410a809480574b3c1f792e6800340e40158fcb016e382c0728d07000e411c0328211207e528c825868b00660a4c14781fb1eaa508c40088730002120c57b83d11302177a000c06500563f2c05b8e0b01ca)) (q (ReplayFast.packedGroup 6 0x6c40b482e705df0594523861113f90bb61188032832b0654562816913f906560b2853d02661b445644165803a2aba099c01d0e961bfc099866b0f222b141768a4700160bac19d8ed5032a04549e2912906a225fc290934109762fe49b1413385da291c3a58195004a0bb4562800b0e964f14894817b064e129c9ae801d2252473c0bd8179022a4f1425392d102ca0a6c1ab813306a2282c15c892e85db2a7c0ca42eb8cd638ba0cac6ff0e962b140ca8177158a138449489fd13720bac19c8a79071247bc47f80bf023646841478d0f157d0bae1839237202103ae560834d0f8602fc3bc8639158a26e44fe844b052a03ac128867885cf0a3c14889d085cb113c68f945c85c71314769825f07590b7e6aa809f000a1e8a16ec301083d0496092939525ed0b6e2a78d0c858f3a9c68d8e1e858b340420e8c9e856b00f402083ce855b0f3c0e089ae85333d7c1ee8f5c850f3f440738db2850705dc4834281902e2a1a13bc33b09520d8a0e7c14b1d32061c71f40fd9c7e407407a82b91f6101fe4d7864119da014c05f807f149a061c71f901d20b60afc7db402b81fa00ac01941bb82a21a8c32041b780aa17da0d3c1a7144a4faa0d3c1a7110600740d386d903aa0afc17485a705c21cfc39c83b521d21494221844107720fbc1f8822103ce205a0d3c01d05d20b0c0d385c6835f2d8c63141a78a060c6a0afc01d03920734038415982b2063a0aacdcf1b26091c1a1414f85aa0b447a440db85020a0c06d866880df00cc822866d209d01b639e8524803b01bc00e806d05324352037c06f25e501e66b48ca11b6a128c6db406f85ce06ec00e400188fe000202bc245049200ca00fc3cf135e3b4c59d86c8803b0a6419081a7035e007c3c0801d13822714010c00b13350076190801d034e06bc0db89f100ae00841568ae88043007c3c08321034e06dc00e806f0e7e0b2408f8737030e1dc439d806d035e015c1a982930042073c2a3807914a2277c53388c5050d00865aa8711182e2b9a00fc01d003e43ec02b8439018e068200fc1a10b8e007402b81550b4607240e5832106f609dc316856f03aa27c48748b0f034e109c36288eb12020f149d586db04de0884039802105ca1d0c3948101067e007c9f183d9036e1cdc19a81af0c3618c480d814f02be37541228ff0829f13640a78aa7266a21620a7c129060a053c53989d910322c420afc54710ee21ec89887db0e9e057c64b87070ad228d20aac15505324dd45108aa882ab0a6400e8057084e0084172815506ea01bc1634155803a43ec0aa42a5854a00cc71a82311c7d0abe7bb82311f6d0ab65038a4f082e270a153c2a70c2e33ca153c23b048e3382152c37909cd0a263c38cf2850f2a140058a3682bf2ab40058a428257075445e811f10c1000600080fd81fa25ec6d440fd84a235f2000c00100573f8c1228dc6803b0074a1c93dd053225e4153837505ce01b40db81af050e00ac28d85150e52148c39987390e6221444e6818f1432005c5b3815f02020adc08f88c50e6e075c9b988e503d20f8c31c860f0b9a1704110909100e60b741fc83f3249614a42a1857d1b3221dc00582d122624934521402b850e0a9c17381af0f0a01b41ba829912f24f74a1c83530e8e1b2c09583cf076a2d9c16982c30572075428b80a7102e231411491ff00a226640f3856d04420a2486c86fd00ce0f4401583e901fa42346cc812d1a7a393c1288e58825b0a94a36905a82571d1c8918287054e0b9c0d781b70f0a01b41ba829927ba50e400e80ad0382060c0c38613144204b415681e7051202fc1578527212a21dc87086311806263c4cd94db02550ab604f90e9008e0ae48c892e516190a1e14c89af055a1d1c15c82a705ce19040c38183008e2e5c0d781b70f0a01b41ba897927ba50e400e8353056a0a1c14081fd03ce170c3ce865f217e132c07f8027017203f423f846518fd0ad64d782b9118a448c39b8641015a2e5c05f809b0d0e0ebc06f940f00d2088414185cb0b7a18e415790c30a4e425443e91b10c623adc33a8231048e2fd2156c299135e075c32082a705ce06bc036837512f21ccc47285bd03d2088469c82810cca5062153c29905470a9c44b401d803a50e457541a785ce0e0a0afc06d05460b1415a401d834e057c14c889706ea01b432e877103ae2a6c0e48b43039e079437a82b905061d1c307801c82bf0a640af82a796920c6a0afc1a705320dd4173806d0cba0a9c0af82ad0545057e1ba82990cba01b40d3815f15d20b6c16f82c5055b01b41ba82ac85bf3dfc6c842db86ea0a6432e806d034e094415a82ad8ee2246c0e742a785320dd432e806d05ce43a40d386ff02be2ba40e0812d0ada184c30a809516861d1c15189f3214650dc0028eba834f2e7c1c681a705320a9c17341a7871a2e7c0d383210559069e1c68b9f04ba0b6c1878371034e15043eb876516850b6e12e94e50a821f844e642d3a8361d1a0afc15f0f0a07243a491e30d960b2e35285e702090b1612882451fa90ad66d28d89048e36e20afcb9f02be0a6417382a7135d057e0af829b08e10ab61c182a7943e0f3a151c2a3006504b6023809f025a1e945c884c313990a8e6028c4f189a09244e68da4852f36ac124861c83eb3f4480b8db2839f23145a141cb91ca068c3658742837b072416182b919a5068e47287e30e89) (q (ReplayFast.packedGroup 6 0x238c00386ff06c62704005909527fe04fc4df400b801626a400388e300421bd439791d3189624b431a8746804321f48d8800b1352001c471891713860c9c39790f91375002e00388e3122e270c193800b131e1bfc1b189c1060e13a439786e3055204a48ba899b007e48f44df90950a4e1b5443d8fff00e621540808945145a0d0435e85cb0e8e531c26d93d6801700844e281691382001c08d89a9069a266c00588e30265046e1938169138200844e282a9153e266a010c8e30816001e01089c50da20ca472f84a1137e2b7c4e38007064e27044e184d70a4e425443b887b109e046c4cd92010ff609fc45589a90c7202fc4de86f1223e034401f84bb077a0f249fc8d1911ca172c4928de71375046e4e38021138a12844df800713820c9c56f89c30da22a7c4c7816d023626a20b6c4d705b90086471816d02fa263c54f8021026505f64e3832702da001c0be89bf212a21ec42a88e30dbe247c229866323b2266c4d486bd0b9605dc1c4801482fb455c08f8117247a1b642528341032a1c54436870482db001c4e0413fa47a00fa08dc13f02ee0c5472f86f102fa47bc08d91a106821a1c1664007938e06c40b4898f000e270c193816d115e33e44e2416d864e05a44c781b105222714471816c8523231c4d441b1852206c44cd4291852245c44cd4291864e271c88889c502d2263c00389c313520a4483e4395857e0af44594363823a0c9c1b180070522270a1b1c335000e0c9c4e18169131e271418384e912a2186c25786bd0ede35141b186db106642f48d89406871f09e41369374871b0454087878b037d0e0e24385190a3a00146cf818d0a9e23aa139c4f307f9007600e827282bb00740ae4167803a059a111c01d044503ee00e80fa80e30074038421b803a086a1bfc01d0e3d0df600e89d6826f007409b437b803a28120dcc01d03710de600e899c85fb007417e4377803a255a1bac01d104d0dc600e890e86df00745514117803a045a1b5c01d18f90d7e00e8c9a86b3007456d40b1803a02c21a9c01d13f50d4600e8a10869f00744154343803a2b3a1a0c01d14890cfe00e8e9a867700742974339803a3f4a19bc01d22410cce00e896c865f00744b5432b803a25ba0dfc01d037d0c9e00e89b68647007457c4321803a2bf218ec01d14290c6e00e8aba862f0074558430f803a1e42182c01d14bd0c0600e835085f3007458142f7803a2bfa177c01d16090a7600e8ab884572fbc14e8ccf0456338a175cb6b07ba24f20cac63305360654291809d259e0f3c23a85a9009e448c1dc409d832a027421b80490536148c0c188d923fe1a9c5f891230b350ba60c188d8832b18cc0ca42e7803a07ac174881483772fac8864195803a0b9c1758475032a07ac17484290a4a0bbc88285a90d461a7434581bb0392239439c915710a207a455a822117d60af48a942ef85360c6a175c19511720b4c173c1950b710a5627c88de832b0a542d481c9032a0b9c2f388e485cf0a6c14a85a90392065421d84370d4e194c4724295832a10ec14d89af04ef027c4284195887610c421b80490eae0654260848d090e07ac3d181cd013e1c1401392cd010e4eba0f5c487000a44120cac4310a4a05d600e82e882e70c8c95a41658d661ae4164413d803a02c41a88a9a824f1a9c39f86a8823b12bc4a8876f0b3e07aa069c79d01650346692846280bb312c0eb93c8807f00fc5638929122e034a01fc929023a00fc54f8a46807f034c66e811d148e059401f81b1158a05dc02e829101a62b244fe84e1211621ec42a92e901a100fe01f90b30ae1017602e8a78823b26e40698127027a2b1408e89fc827b059409e833709362b041dd80d3065e2b2209ec12701a601744f78919023a2b142058a91001604ce8948a9519fa0c72093c0d319ba2b240b2829500ba4cc453c40eb818a4fd2069c03f1595017601f8acb003a494c02e80d3028a06fc0758ac9065e1dac17540eba4a601745239253158a138439789b90a8e21ac8e98877158218e442540d3a8fe27f202ec9b902ca0a54335813d09021f0c3bc826d01d63f1a01fc195007e2b148888ac900ba19ac01f8ac5032a05940b482f913fa0bbc83e82e680bb00fc562816500ba2b1a01fc01d05ee19ac3a5811701a60bdc01f84e302ca0654493892b1586291c293909506760e6c1ce8bb90ff6347443b887911b61d3c31d863d02e205cc0ba827f0bc21b94093818a81a70bdc099803f09c605940ca81772742062c0228101021e422c43b887b0fb623cc4948a790ae21bc418a833501a609da099c1650a7a04cc56442f782ca14f40998ac915be2b1a01fc9fd007e059429e8133032a1d2c0128a9f05ee0cec564801d0efa34fc1ca85a485ef2a7c0b2853d0266242424e8a64807f0bdc0b2853d026606544fe8a9f12122994950872d22524f1419585230da200fc49942f793fa0594335853d0266065417b8ac30a4e135c5649201227629e217bc01d0e96045a16ec29105b90b9e9448a78832b0bdc56f816505ce065217dc1ed09010be6173816484ef1084560419582ca06540d88ac5035a0bdc4fe84e320a60b7453c419585ee12840b282f902d22b14523827715860bdc17f8169158a13f40a284d70a4e48040ca8a79022a252a02dc6d11cbe016a17cc01d05ee05940df8a4713fa41b44578a7885ef0594564813300ba) (ReplayFast.packedGroup 6 0x1c41081290c82029442883cf062a0b845a282d311e205e42a7847f03aa0352094c007104204a448293748253001c03b812902af304c0738b4e8253001c18a85a310e201dc41081570a2204a431b822b0e7e1ab4121829301ce08bc6a3877f2576067401281be8487001c6c380b5126238c40c088bd0a1a2b32117c007051e0a4c0738d470a9e0d62115c1570b8d04b671f8fb1025a3eda10ec28f05260be2094c07702520c520abc007062a01dc9fb81298d2e0a1a03bc82119da327c124822f006624146714075886a1a4c34b821c806f056401b807516462c9403b8439006638541188ce301e3027c59789cd021501de03b809b80663854118877b19c501de062863721f6168c115403782b200dc5918b251a1a044434b80331c2a08c40238ce3013e09c4526818310a220da01bc15901ca068408886970066090c118807701361a1c01b409b88ea09c41ab803e80ef381470483931bd60f743bd8475007d01d60d080e505260a3c0ac834906ba10e42168075072629343a88b6d073501d604d8159051e0a4c0d0834906ba10b421c8333017601d419c82dd0e722c34013836129be0afc110407582b20a3c149835d087200cc574833301ca01d401f848100f60e2406a8a07030e2de203ac09b0a5a0cbc195833308ce13e416b832329c20ef44b2942701e2064c8298d151506281c094807700ea422c271887702ae114422686010a0e103443787a10dce1ba4452864486bb22641ac434982b2153c5268389007e11cc34393b709610c0e0038fd11a1a386c07286871c1d087623a835d007d041e10e81110606041c1358261076e02e421b8143008e09d410381c90776148c39c872f19560d242a782dc820f0c0c088821d0286011c13a8033040e0e940834349920e32041a480b0877710b4023827502ea0fac65543b78286011c0e48b5f102e0edc0ba8836876f011c8b0814304ea1ce4655854f030e0b7443688bd113109d621c947b04e90e961a98437073b192445e888121d9041e02381c9022231646828f532082401402a94431d861fe43ff854f0306061c3e887b3106e394482d851f005a052c08383d1183203c44f2898a8607087402382070286001c134826d06064a3c03e825f0066106c2168c810c46187c1a98c591a0a3d4c8209005205a0154390944305aa0e1c01887f90ffa078441e882907420e9403d830d0d7e1c3c559873907d50d4e3368d091eae39cc818421d822208740038293073a0d4c110439f9132169c16e439d808e001c149928f00fa106c3794353808e304c60a8007149a153c0c188370a3e0d4c43f8c19113227e41874353883610dc37942ed8e5e0092148c2911f9a19cc820411182221a8c1768697003d0bb608882ed08ee153c23c803f0c920e22176c29702220bb41a9843708ea00fc1c4ccbd1d860f7475f42ed852e04443518353086e11d401f82ed024b33b40928fc885db0444345829706a610dc23a803f04fe06c4216841b0d2e19ac176838916462c94671839b813e27221c4c0330c02510c3fc888506ae0d8c62c8c5713990d8e2c1862686af3e1c1ee8f8285db044434b82ec86a70a5c02381110d2e00cc34586a30cd61dec1a983d1064e0d5c32c8f4486af0d5c7e48fcd0b0639221abc231000e03949478df486a700fc324847b036209fc22386010c8e0c9e676823119c50a5e08886970d4600cc1a9803f0492001c351869700660a5c1ee835701ce0c9c6d343579f8a0c9e0ca832686a700cc14b85830cd60f4400383530b62176c447879921b609266768249193d0d4e66d8f4501ce359a1a6c1ad09f6538406f4327879e06d645e81b504410c76a39852482230a6c0ac80070a7e0c54024809b063a07c40e485a90d4e0c9c32488bd09da10143b184cf078e05e408880ff127e1ad43264327832a056218ec29b04390c5668188fd1f8d0c1e25e84cd2a0d0c1674381871c690bbe2a68d7085bb0c3c3978746858f04e449981be855313042438b2b07f909d639d925683cf061c0c184390d2e153c9538b2b0e7e4b720f1c69103c505c6728902d0926410a092c3dd1f89042e453897902e2147428b85210a4605ec0bb8179102e47fc11489530ada2a54154820f0216079c0c88cc10182001c92b8195113a24e452a82751d3e0d5c14981b905ee0c8c1828ae90a4e0492085c10b03cf06140d9410b82f60aa410788a712f2205c0f3805123fe0b7442f8e751d3a387c65d8ea5285200c43fc87d11176042c74a82b9058d0ba67a28fcd28521fe43e888bb02163ec415c901c85bb0aa41078a9505ba00fc2fc81b929b2091c17741b98372281a16ec2a9041e2a5416e94d9000e0a3c1a942dd92f2229c28e85170a42148c0bb817902f647fc4a982290aca15b454a82a9041e0b743a583d10322091c003925703721b3421e8275251a17f4240833f204234c216ec3d103220b7412382e885df3ac4710814b19790ba6003925705260a3c366843d04ea4a342fe8bfd05dd0b760c894d9000e495c149828f140e4d9c18e42a9914e25e440b81e704420afc8e742918cde19b47e4427f9a1240c41ee90408363336c7a783dd1ea505f6174864082db3f142e78fdc82b3100457d803e827f179c2bf40c18fbe030209acddf01c2352208dc3dd007d008601381d528f9002e09a8817126605640c64007800e002c66e89c48017))))) (q (q (q (ReplayFast.packedGroup 6 0x304016800d0066008c48a89e303ee081c14d80650f3603f416182b9171e1c247b9823d1b2d008e016829b018200b4003800d0066068412d825d04c2097c091816b004603840298daf1ace02dc311866d1b56082c37b8d50816f180405b874d0e96111c18784810dfe17ec70b8daa80470304016800d006613747068e03040e082c07e8e01004638220b5c0c1005a00340198c9f1a1233fc1278ccf040e082c07e8cfb1a0a008e15c814f0cda008a091cd03020a381a060c00d005a0124091829b086210dc06081b5039e05fc0fe81a10172061c0c1875700c2098412d825d04be20d40a9809507d606fc265801d02d507f60bf85350f1e027c12d825f106a0faa0e7c2770246030403041b5824610dc760417f839a1bac3d183ea82bf4a2c0af8125824a17b447241258a9a443447240c1824610dc218802d0392082c2d4817503420304092928b0a9a4434472816582860faa092c0c10342048c21b804902ea16a401681f70416050c0e4829b086203f43688449005a0c3c39c86cb18962c346aa874104d2026a060c02d0536441406086d901f9030688281a1024610dc09280c082af1d643ad41258a9a467a091c02d0246081c10c88bc8247012405e80a1251e4584016800d00661cd4655878f030e481c24f850907a2160c14d81230a9e11fc60c82670cce255418785b121b61bfc738412380924584006895881fb003401680ed8e92013c2d4820704161d1c3978733061e0a541df408d9b5e093c78d40758e36087a02dc32900b501c692a811f22ae0d02006c02d001a0234397807104da09a43b484bd233d01c6046872f005a01fc5068539000e01c40068075128603b41d8806101fa057c40b81f7105a467a076c72f0a72121c2d08e830ace18dc8e986ad030205fa046c07f022e0032038c00d00fe168401681cd0c1a09741308161022d00362d0800d220a0ee41d9800f084e0182014cf3f046a359a006c07f00ea168401683d100e210d41f788f50ad618dc87e936126da22f407688e50c16242c579800d001e00a40918525024a354400380e1011a3994132819d1dd6037c86d805508da1ffc0df87b3028a0202092d0fd10e2049469d802d21fa03b457986370c1621c40a082651ace436c3fc93d30fde1cfc48889848283001c60c8943025b153c9e9412586ce03b42d78af307a200b44d08235024a3e3439f93d2824b08d42c489110fda1fd43cc88730bba1c1c7bb81ff21b63cfa091cb5117ea08d45e0410581c236a204dc027105a41da038c09b020a05ec2138179075200b4038826700c2072440b8965124209b4416410583421cec03a802d05ce106c1e8806104be041440a8b23169e1d4c5b6410587a22c945a8875316dd01c603f809b03420ea403a802d00e21cec082812300c2072440b82e68247073440b8c5518a62052082c62d002e04141148122820b0f1c39d81f71242324c25e882d214e0c3a038c1a1075210bc038802c81fb0b9c485881480e313cc29a862d0e76489c0af80fd032e0a2c17a8427041601c207ec4c109162404202409b80fe01d42d090fd117a4ad203fc29b005901d621d85a1005a00de14d8544805b01d401681f1006e0564016859700fe068401680751d8231546298183132101fe0168691207900de003802d00ea10e404d80e5006e3f1403f8075005a03947e48f0319da10e406286370b3e3f3c07e80bd008a227c71f40fd805a01d4609800f04ea3f42072c4390b2e1a4c2a2409b805a01d421c80470b4602f40ba809b0d2618dc45f8ad6813700b403a81750872011c05e85a3000e00dc6098ad700ff1a5c181402d80ea001c0ba8105005a29344e6807e805b026c03a801f02ea041401681fd01ca049401f8fc500663f242c18ced008e08bc343836104fa106c23981791f9a0a4420481a106d616bc42186ff0bad01fe04d8f63072602646768053000e29340e280e500ea007c0ba8105005a07f40c382a501fa01d404d8ced00a63d8c0728fc50062007c0ba8105005a07f40928fc900fe02040a0815701ea0acc7d840fd99da3f1401883871f921eb43d78793107a03f41d140e5813633b400f822f000e01d403e84370c8629341c98649117a21fc0c3805307a20fb48a982b90259026e03a801f02ea041401681fd045e001c01b807d086e190c1c980e50135041600f822f000e25e403a848b18261c345cb81eb01ca00dc1e58b6d041e16740c38279139e179c34e8104805b0a1c46c828700ea007c023822f030e060c41b8231005a059421b81b482cb3f247a28033064e39cc7e2402d80660c9c1188f4500aa0a94016801f045e25e403a8cc1041e16740e781650c1e0ba2118c033064e0a94016801f045e001c4bc80750462039479f839300fa1a1c7c180370836083c2ce81cf02ca183c5498f8b1306510c15c87f9180e3dca143c07501e2007a124cbad288508be03a80331f8e08c462a8c5312ba03c47c241cf80660c9c152814b055d055e0e78fb6825305d457340e78e762b9a03bd3f727d501d60038077050e001c18a8129045e01d421a80770836055c41080e7034e2414288832d16321cec461819d037e06040a291570a1a090c7e28a931c7d090e147829305ed039e2a794a501ce351a117c0070252208432080a5034e08ae4288746825308ac00388210252190403b828704e20c5434e82968457) (ReplayFast.packedGroup 6 0x37ca014cec1030e244c8158f151ea240ec58d8e068013008c01a8081001200a42cb8545087240ea014c00d001240c401a80810052008c0ac827f087200fc2a280650b3e0d6c02a904c801300d4040802900460034016808d1a02338c2ca8605012e056468284390b5e00442b385450b3e342c05b81ff03ca098c1328cfb19fe32bc158809919ee0b4400440b7811a00d4011800d0052025c0ac8081087215142cf8d0b0ace340401d859519b6087c05b80c1924632ba05bc02300220034680928f008a32d41c2899519ed025e0068d01007616540168215040633ec66d892303a632bc3f682690f32446c67f408d806a023400681590b2e020401180610a89023601a80810052008c006802d087203942a2859f011a40b404b8e4d030e3afa04bd033020224443f6879921b63d3c0ff82cc811b008c0148035005a10e407280810a8a167c017808d0202025c02a904311f61fb43cc90db1eb207fca269050812f008c04084390a8a29ac2cf800701ca00341e8807b07ba2fe40b881691405023601180e5001a023401f83dd1ca2061c1c4408d801a008c0408065087203947108e570e76153c0f38899097a13ec187871d037d019621c801116be15ac0728187008a009c94780a1183213cc6ec8403098209d202aceb5122100d60148023001a00b401987350d0a08dc0178f83006a01547c3835708de12cc18240558e4a00cc2c786850406248c4aa4035805e00cc2c7826504922552014cf1b005200d40168023199e1e3c101895500aa50a43ff87b3042a275403283d11e3e3f5c016854f00c21862032d05b1326389a01ac00d1e2600a4019858d1dea333c016850907ba19b47248eeb08de223c40182651ada1c92014c00d1e26333c01180ad005a0a3430d808104b2203c405914f105e00a40ac8f1708720f742d78545007e167c1d58f1d1cca061c713896709261c1c35583651e3e153c190402981ca3c52011c08d004600a401a809700ca37aa04bc0b7012e00a40468023001a00d41a2802d000e03f4070825b04ba09842ca8df31c02380c7068bad223502de04b8029011a008c006802d000e03f407080b5042a07fc6f984a31c11025e0468023005200d403286ce80530234011800d006a0d14016825f04ca0e3c1b38007012e08d40148f83015f510c2ca8bac812f02bc77a82311dd50236016808d1a5a099401180351aa2359c02a808d1a5a00346d38595068a0e3c6d785b3201902360068da7006a35442ca808d012e008c1a2802d016e00fc1ee8dab0b2e080c6b389231b5e098405fc061254502de0168023001a369c01a8d510b2a02341a283d1016e080c6b394e30742106c8a489231b5d02de011800d1b4e00d46a88595068a074c046802d0046003401a8345012e369c6a880071b5602dc6d8859f020a02fc3f687f30f32210c86d84091ace106c12d82670c6e182c0a040b78b2a074c3f6879921b6359c0ff83971b39023601a8505006a008c016808d122a001c070825f09b90236091800d006a00cc0608097004600b40b581a1036a0f446a889150066080c130825f1ace023426e8055016e0f84a2141b5812e05ac00685b482d700d40e78914824700d448a802d02d606d40068035004600cc48a8097024600b20b5c0350046003401980c1122a05ac01641238342096c091416b84b6071204bc035005a020440480968183369c1278f12812f00d4040802d001a144c0ac4081801a025c0164035801a00b401a8081012f1a6c34a8158810300b414681d1006a186c0608259101e20e401180971ace01540e1800d1b4e00c41c385a30416081c6d58d9d15da436c1ee85b10b0e106c3fc87ff100218dc41e87b310e617fc1d1808120b61774423852b0d7e1262060c097004600b40b5820b001a00b400380b5015e03047a78df31ea609b412f84091eae3cfc41d86051006089a060c007015e08bc0608e091f0e09b482082318c0a0164a21422f800e02d405790db09461fe407e8e0505b23e0c13690310c0a089a0fecebf1d86128c73b416b804601960708006806b008c04b800d00ca00b4019803502b201fc0b581a10247048c130825f038a36bc6968dab1ace19b402980b6838b097c00380c101c239cc6f9416b801a019401a8097004600b4003825f02d6030407080b51c0a128c6f941239b4e03f600380e104be3812060c00701c2097c7044065841600b201ac02d0416003401980c1012e01940118e73006903066d3823d1f05025e0fb802c806b3e1c11e8daa8047327c0118ce3012e2bcc016820b03ee081c6828cdb19f616c401a8caf04da09a46848cff0c0a0b543ea80598ff20b641134035805a008c579820b1a0a07dc66d85b1001a34041038cfb193e001c05a8ce3012e07141c3803521ca01643fc90f7107a1e5c0608cf7220203d468582c3196903060068d01056e0ae465a8b291a15008e0118d0d164a2c8c0734023993e00340168033058a096c66d80c11a0a098401183531a121fe4300888506c50306016824f0416333a011c25f284632ba006c02d001a001c060802301fa278c12f894305b6048a07ec023018203f46d48db30a9e351a0e7c02d036b001c0b5c25f1286048c2a78db281fb001c070816b01f905fe2a7854082d7008c060802d000e097c4a181230a9e383a07ec00d006608f401180c115b205442a784e48047)) (q (ReplayFast.packedGroup 6 0x169c1e0818b11ca045c0a780bf097a12fc5f581ed01fe09ac240894f02c606fa0a7c437111904963a4814f024a10dc02486d9224d053e1048958824b1d143a4934112b2072410581f7040e0ae416185a70782062c472854b017f0024432803f004a049411d80bf2101049671e8ceb0e123dd205fcd2307ba41d2032c20b024a082400480bf015a00fc128806482973e7c83c823b206d051e2c5862a8283082c3c741258e1641e2091c009024602b411c8c10824740dc6e282391f3d046e07681118db24412083c1c9039a0182082c4b7098225d2074c0bb0172072410580bf03e216a421880e9078a23943e740e9817e16a40ca8209089207dc0e48c93080a12fc27980ed05860ae4140882d04da09a40dd8741061e072a04dc0bf032a16a402781f7041608240e48c93080a13cc1a082c3021e03b4316809b04da09a40dd8161061e25c204dc09b01d2098408240fd8ade03f2082c1cd089210142e488e521ad03f6245890281f70024654824b19b103de10585e5080103ce31b8f7d18d103060e488bd0b52049489140b7816e030402b8fc481af187402b8c6f1b550346144878711a5030605b805704a23f7205fc209100902be35180ae816f362c6e082471b4d02be23f825f04c25302056cdbf194a3714200811a813318fca0e4097859a0844105885e812b20b452c8722811b0cd446280b081030f740b6822d048e3e6a03fcc1104760192037c401007e214c032824d028d0196280906e80b32d64125848880770c4c2e8403587ba0cc2016c8f7111100a66598e1307ba3862012c29919bd008e7ec83dd1fc100360e487170bd60adc35d4009801201fc0eb81a10012008c016820b00de009450381f70052016400381d1015a0a34006822504a6203c8a787cb211603bc01d8ae8801b0024032806f004a281c02c802d001a082c0ac8207006a27842a7837080cb00241618064806b00240118035005a011c006820b02b202e40ba82070286072409c8177010209a406e80d701ee1884240828106d60ae44674081804600240ba800d005a082c0ac80350286011c0fb802902ee527c05c81c9121a47bc0ab854f061e23945f58a0e804b01bc016800d0012082c0ac8059005207dc103811502d219ec95b848101a20094134947f01f63202037c059005200b40048023001a082c0ac81f7020e01ba032c02300120adc040818700c9020602c8033005200b4004800d041607dc1038d011a1233ec66d8d051a1633dc1c3858d0e42180433681c30e0e2ec2032c009006a106c016800d041607dc0fe4035801200d416182b700c900d6011802d001a002410581590052011c94780bd014230640b481c916be205c02c803303ee081c0c5854f1a1a00d41e9814b00de281a032c02d0012008c02c804722c2081c4c982c880b3008c016800d0012082c0ac85a3010210e42a24029801a00b401180090416056434780290b4610e49514029805a0034004820b04da09840fb80330fb200a46718cdb1a0a180c04c8059284500a6016800900460034105815904c20234655817502ca1cc4016802300120034105815904c207dc1368033195601940ba808d02ca148c103803504d632040e48c4b00520b0c15c83d305e6053c0a580b1142627b2046c0a1035500a60068023001200b4105826103ee00cc6558207006a0234006802d00460024105820703ee00cc130826d0fb232ac029826b190200a41508187059100a6006802d00460024105820703ee00cc01a8029107621143cc87b521b606c47a4905b056e38aa01ac035200900a6014808da05a0e448214029806600a47a790331fe6436c16a8707056e1ff41e98829040901960eb8008806b40047398f4a805339cc1d18f49056e20c2004c02d0012099c0168023001209840148689006a019410a8599181632aa032c02d004600241308689006a1e3c6558061006a1e8c009818300ab16dc47287470e8a1c5c4fc854f061d00d62cb80be805300b4011800904c218e4006828d02b21a3c1368007043e09ac17f80290c3610e447a8607017e15ac2cf802f0cd2115401a90ad0a7a05a4325803f0652015403d8cff062202c202aca0709d60d3a01ac15903422264187402f8cce12bc23f4029801a00b4004826100661cd428489551ce63c4c11b8f82801300b4004802f04be00a2017c02d04b60022014c0230052002410f802f21f600b4011800d02b200d412e809f039a068401d885100aa1d043a384bd14b20b04434842d017602544744055861e1c6c3a3403b806a00b4006815904ba320401981a1000e07342a781690c96152401d8a0700f600fc2398403082213342918769067d00ee006862503f900d600680810222174a017ccdb195e333c0068d01007616544918d0880530024006802d040600a46808ccf1a12336c01d859504be0302014c02d040608540048023001a097412f802901ca00d478d90311c1a42148048f57204e00bc02982d5175a076a01ac2150406097c01480e50066097411280ad051a180401a8f1317762efc1298deb1e163bac78883870062163440680530b66510c16a8e650ff21ff43ff81e1030e1f4441487b31c4e052c82d83d507b60c3436e80f3096900d6101825f0052039401980351cee143ca2140358406097c01480e50066163c017803511ae248c1018bdb139900d60178e05015e) (q (ReplayFast.packedGroup 6 0x2aac12f8037039a09740a981bf003a056c041808910c1007601b801b00861834555825f04ba054c0df825b04c20a6c0e680590e8600740298503015e05740c08635043e23e407e89010ce100768c3829b04be073425c84c90a2e14dc19c801d28761c8c0c788e111ba35ec0f140598086097c003801b0e7e03ec02c8b7501c22d9202cc043006e006c026c60d155606fc08a8502808700dc00d87450e8e016459f883f0a0a2c34057826104b6097412f844302a6010c0c6818f037e0574026815b07de087a021c443039a05ec114806f00860fc44a9848080df01bc1878769099a296420a8149004d01be38b807480b31d1c0e6801b0412081c16982b90586097c0bd817906824adc12e88c50702008201bc25d0a6a006c01b800900b201bc029814301ce0194220874711e20304088406f8036153c0c6819111de473c161849680b3073408e801b05e214d43a287430c1a140c55581810586149426182bb0582096c04682fd04962d4a01bc535039a006c10b82090402084c02980370e8a1d0c306869b11de140c2cf94f50302230c13081f280a7006c282860d0a062aac0c0852500b2314a01bc01b039a0474178854f031a064447791cf057602343d4401b8036073404f826110a200dc05d80530c8610b421c8b450d46096c12e825f02a601fc586807d004e130441a806f0702153c00c407f8c8614d429c84c70a6e0ce4240833b10b6011416b407d803600dc029809f08722d1412f842d10a2097412d86a30456190c05d841b04c207341f5819729da07042b6806f00b605a44a884730032428c52c83e506be18ac4568cbf1cf239cc766406f93ca021ca448a5927321da419d40538036027c5a2801b21f6006c01b809f0456014c074811100fd014e029801b006e0a6c19c809f0456097405d81cd04be0a0c428806f00fa01fc218809323b61f7c5d94093813e07344288b0d004e060c1f585f505c64b2a03fd0e9087901f60df884c80df0a6c12e816904c2073419c830f04be1da426184cd0702273408940538036027c368822a808b06fc00c40378036027c42880370e8e2d14a698009017a1dec024804500de1a7c38b8339109a07044e681051471011600d809f017a01143bd8851006e2d14a6986a304b6097412f81c121d202bc0a9805b12a2153c029831106be258a029c1690a7a001c10f8a3908da014c4f5834f140e28040cc89de80a70024a6c805312c60d543f2405386de189418b4037a1f6006a00ec53b0a6a14e400e81be8037006c029803700c2082c10480e9007e01f40a5807f24aa441203ec053006e006c03080e9007e001c10481d119aa01ec0fb820b0a6a10ec21980bf0e76059403e403780a605a429a801b012603147be8037019e00f492180bd09e60aa46aa873b0aa1033e0628f7d0036033c38a91bb01e5033e004816f0802039201bc5a3006d024e00d80ce80a7006c0498053019f1e3c0a0814b041203dc01f864900fd014e0498053030e060c00d80c51efa033c395873f0e761a644a48b2b023600f410980bd066e02840cd925682373df40b7800901e60396001803f07ba30441198f28819f03147be81d1041203dc2d18cd5007e19242a28699017f41ec1ee90708127014c0c38183000e006c20d806102ea07440a1820b041203a466a803f00f6024c31a843b086618cc036899120fe41c45498e5a812700fc049806080a7001c00d805300c20744105820903ee03a466a803f00f601f2049c14b00fe065408d407f80fe002203ec41b288e3b7473d843b036e3b5a029c01b00262d7c02980bd102e0284a238ee10e761d9a029c01b114e230200dc01b0d3610e42a285a300a601140c28187017a028403e847f131a199c49b873b061e09d43ab84c30da501f6029801b0d3610e42a28045030e168c03e847d1bb206a413a407d80361a6c0298045030e024c21c85450b3e12bc0728115017a4a3c2d085a308da42d401f924300f9024e25d84c104ea440a03ec00904d641ac133821f062202c444482331e463c841ee8cd080a7006c34d84390a8a167c2d180110ace076200dc01b086e0e7400d8437009202f4050809316be1fac0048013102e01f466080bf05361e8c28487250e6a014c84b8e610a9e0f441f38987131a111c29b88490cce099c74888e5061e087c39c85810dfe00740928193019e1efc4498795116e1774a10855d0d863ce41268eec803702fc00d81470a9e425a0a3c01b00c22d7c00980110f4602fc14d8619130e14dc1e18147061e0df442e8899007a084c20c881724ae222c39c85ab077d051e0308987078614dc5af801300221e8c397886b09b6495c16f8045024a216c10a8020824b0dec0df89348037050c105820903ee011c00d85390e5e495c41b841b0306051a00dc01b0e8e1ccc14d80bf239e081c104820b0392075c4728125061e233c4ad82fa824b011c104820b0392153c2a4818b10ca043c15b803f024a07e48358d370d8a11f2092c2090012081c105808d01fe222455b823b13ed03fe103820b04d60c0437d8efd2501006e023820703ee08241058143039202fc14d87390586169c15c81750da2495c41b830f08e6205c0bb818302d200fc04689e1140e03fc134826b0686296400d40ff956e175450440bf85364f6c9a087490e8a1ccc398812512b20724105820903ee081c02382b90586) (ReplayFast.packedGroup 6 0x6c00482a7005a0724010939b02da0f7453a85eb061e153c4314059813e2144023802d0392008400d90fb0e8e1b2c16185a705721b4402c818b00e60c3c97184c5000a1b8402e8281037e01f606c848080e7027c42890fb0e8e0b0c00d8059031605d4016854f00e5017628c805c80e743a4597805d83d610f202cc183021500b60168b49005a001c00d86f9014a2d12016c01b005a171a00ec0590039008e0e48022805b008400d81d7112e151421c805c80472404200402180360084011802d0e8a1ccc0e08896805b008c0398047005a02f4050802100361dec5cb897916be205c34381750a4a1cc40eb8d7f11c900b603980790046011c3c1801b004225e405c9347005a08ac0e090e900fa0b0c36582b9057e15b427888cb098a19c4a6b8280805b01cc011801b004225e400482a7005a1d1c2d386cb057e0fec2f7813080fb05d40784079832a00ba039c01b0042007a016c01b12f21cc4399802d14ea147c04e84f1010200fa037c67d183501963608c208047008400d83cf12f2008c3a287490e62169c16540238042006c00480d10046065405b8533088a00fc1ee80d68047008400d800901a20f3c01780b70c8223c43c1839500561a7406b83dd007e4e640118065037e2344137822080cb045433d40238c8209c41104021803618cc01181751c361a4434b806526ea0084038936d0a05019600d94c70e2a000a011c0230c66006c032869700de00bc010c00900420914056406f80ca1a5c39d8175004618cc004801b008e1dec5d1802f034a08b401040658046072431786330012006c032894d00de2d7c00880470ef61a1c0178027014201cc03a803f078a531c1838871275501d61e88103018d01ce314862f1df6059a037c023039201944a680070036171c37c81e9014a21443f340238392008a032c56f0d9602ca02ec0c70011008e31486910bce034a010c401007e008c678400380120084200803f0012000c02e8e11004501761d3800880070f74001405b8b4210d431b4059801200fc32493f705d5014e7f583092089010e2d1860d27ee02a43408108806f0cec18785e911c900be45e887f043100b62ce813e8053123439f80f9132100965bf8cb91aaa1cec55440219e5a08fc7f0401d8b464fdc31b8a390661006e00d801d00424ad4012806102e6120c014847f1d1e24542b583c327a61cfc39d856711ea00b41bb802f28f2237408c8860805b00740108061003605cc48a856b03124ad4012848327a61cfc50685fb063e086a014c01b003a008495a802500c205cc23f891527a6159c1ba84db05560c3a012c01d0036008495a812d0036007453080218042082400d8029031e05ec29081912a1e0074105802d02d2010c39f854f0a9a454c012804f006d010e1058209003600a40c7817b0a42543c00e874300a6010c0e481d50f9d014e016820b0412006c014950f00a613cc855833d0805014e00d80292a1e1d0c1058209003a010e01f81110012033406583dd179900b60e4801b0052063c0bb8191037e0a6c00e80210412082c8ab8207256e00b4012867b09023a3c0ea8816805b22f4882843521e1008600d8029031e05e40bd81912a1e0a6c0e4801d02a21d143a382090a9e0ae41a0820b040e07dc8ab8137005a44144768020805b19ec2da40298536007400d82c30052522c01681510e9208242a780ed05ba081c90e85b4805b006c014948b0a46147c02581c9003a08242d181f711ca0454087802d071a06fc055813925c2009a016c0290e660a6c9fa841b0e762c3c0e485a311ca07dc103820b0412002415b872f003a006c1788b0b011a03fc01f910501c62222014c04b05860a6c0a181c9003a006c3a3874302ea045415b810f023e0af410485a312ee00240fb80290a4a065c0bd8177030200dc021805300b200fc02d876f011a01740328269005901960bd88cd14b223541a1405d800e09ac1368135197d016e240895301aa199c04a830e80b30a6c1cc838b119e4e6435d88d5061e0eb402e90a680a74a8c4a9847f08fa1524a704043886a4d8201bc2090392007400d802526c244143e7809a805305d4290860b09224fd421580258802048c01f401da1d2006c00e802500521cec40f801d00521cf439d802500361ccc12d826104be001c01b82171efa10d40218ca9068a357c69a8dd51b8635ac7508dd280870024125848501f500de014801d00360734398950f10a2097c130825b004a1cec39e803700b605a417880070c36040412e872f044a0a3402182cf0622087c1b6808b00e61f8c02980b515a5014e0778dbd0f8a1f1c504880b0fb6095c12a814d1ad607741aa830a8087006c76580b10426010c6a98d691b7636dc6978ca10b121bda021c009049633440708dec806f0a6c60c87e3086a1b1424085ed078a2fac201928104263b2a014c025003a097414d87330036522c398872f039a1ea401485410e720c3c2f582ab037e0c7c0584029803605fc2824025803a214400b829b04c2097c00d950f29160734161802500521104095806480531d2400d854f01da27a2012c01d0e62006ca8782b704ba0a6c12d826104be21443978523039a1cec10485a327ee068c1058207161e106c5f586c5006e10d4432803f09020bc40468079184a00a401287891a2500de0dd8084803b010c00e81430251007600d80430c1a)))) (q (q (ReplayFast.packedGroup 6 0x767ef8fc11fe2391c42c893a8027000c0048061087210ec00d800d03f605d4108841b00263f1c7ec8f691e8e3f842d8801d1bfa43943fc883d00421cec39f8c2b1fca2ca433f40218036031a00ec0090036000c030843900263f1c0ba820d0c6a18cc08384190052031a009c01b000e000c00481070c66018421c843b086600340fd8175041a084431a82930026000c01e841924f20bb4586401386960a4c009822d1f3237dc7a08f9f0b0e17647458707030601b47d140139d8240dc8158e071ea2060c2c385d900da26444b4400d834a30741168c528013000c01e80bd00360094001803d017a03ac004816923762ad2004c00303f605d407585a316be00241068211030e00f405e80a10026205c062928f0022006c00692570986122c00289ff0afe00fc340807518c50036398873d11ca0b24158801502cd002600d84b08007006c0108009001a0074011802d006215142cb85a10006153c258800d21f600b2018c02d001a002487d8060805b002400d801e8047002400d8e1a803b0034004801b003a2d24554401d8012006c00e87330e760ab200ec00d0012008400d801f21f6007403085970a89007600680090042006c87d8b7f00c232e492b8049131222645fc847f10d20c3c27d84db06fd003600d8009079e002e9ba947304822b9c39d8e1a8013011c00e800b081e0024220844308ce01c48824009803a002c20785370046011c01680210b4618b439f80090a06039c15e81eb07ae10fc234830e80130074005840f0a6e00b439d8b0d008e0724003801b0012108c21f804f01a90026005802d0e76007400d8047134a0ebc0bb800916d61cfc316861b00460084003846908ce016c1878073007e088c49e85f3278a0f741ed829303020a7c2868ae08017008c00e841b008e00b40108009000e006c005800d1512153c0d3830f09021bfc1e88005006a18b439d805b085604a42888b6b163224f429280310b2206041d0850d0f3d00d627c81c90e8e1ccc3989283072a24042d483be801b011c016801b001a1cec39c8641014a08aa006c00b00460074023802d004200d4316873f00b600340c6818f0a9e0af4187921d090100d600d81a70e8d00360bd81770fd2145c28e800b00460074023802d0042002400d85a30c5a016c0738b6b127a0034240837d00e60d34a3a400d80361dfc2398549232a00d401f400b80460074023802d03920084003801b084600dc006851d0a2e1484967817902ee05ec53e80e7087e18b43f4806900e20cb4882800b00e6153409785bb0dea0d0c06d400d805a011c00e8037000e006c2118023039200840c6818f05a60b0c02585a305ce0e0c0ba810f057a492c0068027061e01ac03380690a9a0bbc8ca8220806f1cec45c400d839200741ef802d00361d1c14585a3057a3aa44ad800d0ea9008e0e4872f008e006c00e802d0ede069c3a385a30c5a22d43b58539000e00dc9d081ad02ee0d0417382b7023e44dc61489a50516230c754842300463f6a01bc72f008e006c00e802d0ede069c3a38539009a011c00d802d0ede01cc4128047003a006c016876f00e64f1401081a7230e0514004872f0e8e18b420d80070016016c49e8b190302143454982431879002e29081c9003610fc196804f220a060400580c8803b011c0168021000e006c01b85a327ee18dc9518511134a182c35680550ed61dbc00e807b08464b6405184b1033a06fc06f84fb005e1f7203dc037008e006c01093f70a2226942d186370d5a00b402a876f2546182c60c80a308fe07240bc81d512a501ce0df832c80ab00dc023801b00424fdc016805500b200840178055005a0c3c241837d113101662a7832c80ab011c003801b006e00849fb8511134a168c31b86ad096200b439f802f030238c42868243159a02d46c64037808e006c0158047003600b401b854f036500de02a80470036190401b80a510a21d1c01680210da20c3a02ac0470036190401b80a510a21d1c13c802112a2000406e8d2721d21344266845d090606cc16181bf057e42ea01bc047005a0084003801b08462a242a780370b3a16a41cf4037808e006c010802d000e108c544854f000201542908c190cce00da02ac047000e006c2118021005a2a242a780010a6e0ed432080370e5e43a42924037808e001c00d8423004200b4544854f090607241878037005e2262023c01b00b21dec258801b001201643bd8687004203ac0408b97008e02f405081c916be205c017802d0a9e30644fc830f1132167402a405980e610cc21d8439005a1cfc39d817500b2106c0e480210012001c00d808502660224615819f0cfe022c01f807b140e0a4c7f28a931fb1022e0ba8073005a1cec02c8439003610cc042808918560724099873f0042531c107808b03723a7a045c0090f76025a044c00900361092042c009084a0faa039c17500b2011c016800900362e5c039873902fa20dc040c099048e507203fc1c90f3a0afc08686fb037901ce02c801b0012008400383730e8e1cbc039822d048e507446c8117086e061c1218f9b09260a92039c7470e621cbc399801b00b20dcc01681c9004201cc01f89011d6601fc9cd816d08e60c3c37f88cf12760af4152407f8e5e011c01681c9004216a40a788e504f6057c18740738e8e1cbc01083d100e6045c88240738e8e1cc4397873300b2) (ReplayFast.packedGroup 5 0x1600d8009003e0034004800329a6027c115800b00360ad44bc82c30b4e0ae43658011000a27340998018800b131428e805d000a0a040c580830a9e06fc03e830e8023000c00d800929a6027c11582b503f60ae415f85a705860844428841b001625e4003866b0f060274009805100be020c00c89cd098601bc02e80650b0e1a2c4ff85ff002216c42d78be2802300441c3801518662e1c5f08b71191e077c0e380f500721d343fc80c30f2d0056123862717ae38b42aa401180662f642568c5e801b05d4005800d0eda1e0c004801b002e1ce400e8011002a002c39c8009003626bc03c8003056a25e454f81fb0122075c94c88e50d0e4e7a00ac13d0076003a008c01d0036002400b800d135e0adc0088009003626bc005876d027a1ce4399897903ae0c64472868702cd004600580170e72006c0018009135e084400e8731056e148c0068079056a25e4a2e80912532004400a82b0803b002c00b800d0012006c4d7807900062d7c031805f0fee4e6a00bc00b001a1db43c18009003626bc0018211172e0ad44bc874724ae355416182b90db21b2c0098087010613fc451800f02ee20dc1ef812700fe1732007c1bf11b10036004801b135e2e5c0058003056a25e419c800d0e5e1dbc3a38d5505860ae4007801385020b1c474400f935e07ec02f8378801b002c18780090036003446c854f01310036003828f05260a72005c01b05460026001800700360024170800b001a18341148017014a003c0d781f527d6014c2d1820d025200740ba873d11ca0c942d685850a060adc08a921907a2177444888870d861ac46cd82451f69003e007800d0c1a08a405390e90016006c00482e100061cec010812902ea004c26186c70c6607b40f7402184820c72009c0a703f605d4021400f801a183411480090006006c29a800f0e762b9c120800502d22ad2007c003001a18341148013001e005c00d80090aa205a404891bb08e601da00ec00d0016002400d8b630b8a1cf4094401389e613dc55a400d80360024006800900364dd4001820d0082269428882e100260074010873f0d2e008c07c8027010600940bb8072804b006c02c40238d5a230c9fa40218012006c2e3401d8012006c00e40138012006c009801d8e76171a009c00900362694288828b0026002400d93750b46000c0fd89a50a2221c49fa86ad01460a12009c00900361a5c2e3400d86d20d1c122822d1aed002e0018009003608440054009a1f6006c00380030012041c3198061087210ec219800d007a05d410682110c6a02e400983d1010e04840478027102e3aa4014813b00da251c00e828f0526090c10e83511c95)) (q (ReplayFast.packedGroup 3 0x6c0028641001e1d1c4288ab500160f3c47882110a9e09cc45c802e801f0034004801b000a0f3c00588f105860d042a7802a801b0014004801b079e23c400182b512f2056c0418860800b002c001801b00120ad44bc8175000a003465b8ed3135e1c64389809f07fe2cba006c175000a002450e801b12f2000c10886d10e8e09dc006831f05ca04f2006c01b001205d400286d10e8e09dc0018979001a490c27c911f141d00360ba800500121b443a38003041a002400d8175000a25e4005877f001a05dc5cb83df04220ad405c813903f61df428f87390be2137c1df86ef097613bc93c939b10921202006c045001d) (q (ReplayFast.packedGroup 2 0x43a422083f12505000600d800912f20014320800f0e8e214400183cf001a2ad447283c50016029487488490b5a08345b383d12a1e0adc10880d7000e0004017866b15be1dd42ed8891110e0044147805702aa1c1c18d401180221c1c36186b11b063ecc1288fb0802305547e782511fd9002e001800d0012) (ReplayFast.packedGroup 1 0x9003600141e7800303ae0002001c003001a002400d80050c82003c3a38851156a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34937 : (runProg 6 (evenMask 217) (s34937,get4 s34937 0) p34937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6279 := (m.poolC false [15, 53] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h29 h40 h64 h72 h78 h84 h87 h90 h93 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u126 (R u90 (R u78 Z1564 78) 90) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R Z7734 u94 94),(R u1 Z3 1)⟩,⟨(R u84 Z1021 84),(R (R Z5005 u29 29) u93 93),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1886,Z6430,Z1886,Z1886⟩,⟨(R u49 Z2682 49),(R Z7128 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3763,(R Z7845 u64 64),(R Z165 u20 20)⟩,⟨(R u87 Z1195 87),(R (R Z5658 u29 29) u93 93),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2100 u72 72),(R Z6662 u40 40),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2868,(R Z7320 u16 16),Z2868,Z2868⟩⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,⟨Z1419,Z5776,Z1419,Z1419⟩,⟨(R u45 Z2299 45),(R Z6849 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3054,(R Z7422 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u78 Z698 78),Z4694,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1676,Z6206,Z1676,Z1676⟩,⟨Z2522,(R Z6970 u64 64),Z2522,Z2522⟩,⟨(R u126 Z3303 126),(R Z7597 u94 94),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R (R Z7770 u40 40) u94 94),(R u65 Z29 65)⟩,⟨(R u84 Z1040 84),Z5029,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1965 u40 40),Z6474,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2746,(R (R Z7179 u16 16) u94 94),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z227 65),Z3821,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z5695,Z1254,Z1254⟩,⟨(R Z2204 u110 110),Z6723,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2885,(R Z7338 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u90 Z505 90),Z4496,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5990,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u109 Z2326 109),(R (R Z6873 u40 40) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3101,Z7461,Z3101,Z3101⟩⟩,⟨⟨Z756,(R Z4776 u72 72),Z756,Z756⟩,⟨Z1754,(R (R Z6270 u16 16) u40 40),Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z6997,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3325,(R Z7619 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R Z7788 u94 94),(R u65 Z64 65)⟩,⟨(R u22 Z1107 22),Z5255,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R Z1993 u110 110),(R Z6546 u40 40),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2801,(R Z7232 u40 40),Z2801,Z2801⟩⟩,⟨⟨Z302,Z3859,Z302,Z302⟩,⟨(R u90 Z1349 90),(R (R Z5718 u29 29) u93 93),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2232 107),(R Z6772 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2960,(R (R (R Z7364 u16 16) u40 40) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4533 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1604,Z6046,Z1604,Z1604⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6919 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7495 u40 40),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4854 u29 29) u72 72) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1807,(R Z6316 u94 94),Z1807,Z1807⟩,⟨(R u113 Z2613 113),Z7018,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3388,(R Z7651 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,Z7808,(R u65 Z116 65)⟩,⟨(R u87 Z1178 87),Z5274,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2046,(R Z6594 u94 94),Z2046,Z2046⟩,⟨Z2830,(R Z7295 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z354,(R (R (R Z4005 u29 29) u72 72) u93 93),Z354,Z354⟩,⟨Z1384,(R (R Z5738 u29 29) u93 93),Z1384,Z1384⟩,⟨(R u43 Z2248 43),Z6806,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3007 43),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z609,Z4560,Z609,Z609⟩,⟨(R (R Z1649 u16 16) u64 64),Z6094,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6946,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3258,Z7568,Z3258,Z3258⟩⟩,⟨⟨(R Z960 u20 20),Z4927,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1859 u40 40),Z6386,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R Z2654 u20 20),(R (R Z7062 u16 16) u40 40),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3439,(R Z7673 u40 40),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,(R Z7738 u94 94),(R u1 Z16 1)⟩,⟨(R u84 Z1027 84),(R (R Z5009 u29 29) u93 93),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1890,(R Z6446 u64 64),Z1890,Z1890⟩,⟨(R u113 Z2712 113),(R Z7140 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3769,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1199 87),Z5664,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6682,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2873,(R Z7325 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4218,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5804,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u45 Z2307 45),(R Z6853 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3073 u64 64),(R Z7433 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4720,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6230 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2526 49),Z6974,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3307,(R Z7601 u94 94),Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z35,Z3585,(R (R Z7775 u64 64) u94 94),Z35⟩,⟨(R (R Z1093 u86 86) u93 93),Z5039,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1970,(R Z6490 u64 64),Z1970,Z1970⟩,⟨(R u126 Z2762 126),Z7199,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5701,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2213 43),(R Z6730 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2891,(R (R Z7342 u16 16) u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4518 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z6005 u40 40),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u45 Z2331 45),Z6886,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R Z7468 u40 40),Z3105,Z3105⟩⟩,⟨⟨Z775,(R (R (R Z4838 u29 29) u72 72) u93 93),Z775,Z775⟩,⟨Z1770,(R Z6279 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R (R Z7003 u40 40) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3333,(R Z7626 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R Z7792 u94 94),(R u65 Z68 65)⟩,⟨(R u22 Z1111 22),(R (R Z5260 u29 29) u93 93),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2012,(R Z6566 u64 64),Z2012,Z2012⟩,⟨(R Z2813 u23 23),(R Z7251 u40 40),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z315,Z3863,Z315,Z315⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5722 u29 29) u93 93),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2236 107),(R (R Z6778 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z2973 126),(R (R Z7368 u16 16) u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z573,(R (R Z4537 u29 29) u93 93),Z573,Z573⟩,⟨(R u87 Z1615 87),Z6056,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2478,(R Z6924 u16 16),Z2478,Z2478⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7513 u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4860 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),(R Z6328 u40 40),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,(R (R Z7026 u40 40) u64 64),Z2626,Z2626⟩,⟨Z3395,(R Z7655 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R Z7814 u64 64),(R u65 Z126 65)⟩,⟨(R u87 Z1182 87),Z5289,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2077,Z6612,Z2077,Z2077⟩,⟨Z2834,(R (R Z7301 u16 16) u40 40),Z2834,Z2834⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4012 u72 72),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1397,(R (R Z5743 u29 29) u93 93),Z1397,Z1397⟩,⟨(R u43 Z2252 43),Z6814,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3019 43),(R Z7392 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z614,Z4568,Z614,Z614⟩,⟨Z1658,Z6110,Z1658,Z1658⟩,⟨(R u113 Z2509 113),Z6951,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3263,(R Z7572 u40 40),Z3263,Z3263⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z4932,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1869,Z6402,Z1869,Z1869⟩,⟨Z2662,Z7069,Z2662,Z2662⟩,⟨Z3465,Z7678,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R Z7755 u40 40),(R u65 Z21 65)⟩,⟨(R u84 Z1031 84),Z5017,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1924 109),Z6456,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R Z7152 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3794,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u22 Z1216 22),Z5677,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2173,(R Z6698 u64 64),Z2173,Z2173⟩,⟨Z2877,(R Z7330 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4469 u29 29) u93 93),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5844,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u45 Z2311 45),Z6859,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3078 u64 64),(R Z7453 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z4742 u72 72),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1731,(R Z6244 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z6978,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3315,Z7605,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R Z7779 u94 94),(R u1 Z39 1)⟩,⟨(R u22 Z1099 22),Z5048,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1976,Z6514,Z1976,Z1976⟩,⟨Z2772,(R Z7214 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z251,Z3832,Z251,Z251⟩,⟨(R Z1306 u93 93),(R (R Z5709 u29 29) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2223 43),(R Z6742 u40 40),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R (R Z7353 u16 16) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4523 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1458,Z6010,Z1458,Z1458⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6895 u40 40),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7478 u40 40) u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4844 u72 72),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1775,Z6298,Z1775,Z1775⟩,⟨(R u49 Z2579 49),(R Z7007 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3353,(R Z7634 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3656,(R (R Z7796 u64 64) u94 94),Z88⟩,⟨(R u22 Z1115 22),(R (R Z5265 u29 29) u93 93),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R Z2021 u40 40),(R Z6574 u94 94),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2819,(R Z7260 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u87 Z340 87),Z3875,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1361,(R (R Z5728 u29 29) u93 93),Z1361,Z1361⟩,⟨(R u107 Z2240 107),Z6785,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7373 u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4541 u29 29) u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1621 u93 93),(R Z6068 u94 94),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2482 u110 110),(R Z6937 u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R Z3235 u64 64),(R (R Z7533 u40 40) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z883,(R Z4872 u72 72),Z883,Z883⟩,⟨Z1837,(R Z6346 u64 64),Z1837,Z1837⟩,⟨Z2639,(R Z7033 u64 64),Z2639,Z2639⟩,⟨Z3413,(R (R Z7659 u64 64) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3719,(R (R Z7822 u40 40) u64 64),Z139⟩,⟨(R u87 Z1186 87),Z5303,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2083,(R Z6630 u40 40),Z2083,Z2083⟩,⟨Z2847,(R (R Z7306 u16 16) u64 64),Z2847,Z2847⟩⟩,⟨⟨Z406,(R (R Z4077 u29 29) u93 93),Z406,Z406⟩,⟨Z1404,(R (R Z5749 u29 29) u93 93),Z1404,Z1404⟩,⟨(R u107 Z2272 107),(R Z6823 u40 40),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3035 107),Z7411,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z618,Z4576,Z618,Z618⟩,⟨Z1668,Z6154,Z1668,Z1668⟩,⟨(R u113 Z2513 113),(R Z6962 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u126 Z3294 126),(R Z7577 u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u87 Z979 87),Z4994,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1876,Z6412,Z1876,Z1876⟩,⟨(R u84 Z2669 84),(R Z7081 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3493,(R Z7687 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,(R Z7765 u64 64),(R u65 Z25 65)⟩,⟨(R u84 Z1036 84),Z5022,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1939,Z6464,Z1939,Z1939⟩,⟨Z2731,(R Z7166 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z206 1),Z3811,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5687,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2178,(R Z6715 u16 16),Z2178,Z2178⟩,⟨Z2881,(R (R Z7334 u16 16) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u90 Z499 90),Z4478,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1446,Z5859,Z1446,Z1446⟩,⟨(R u109 Z2322 109),(R Z6869 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3090,(R Z7457 u94 94),Z3090,Z3090⟩⟩,⟨⟨(R Z748 u16 16),(R Z4772 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1745,(R Z6256 u16 16),Z1745,Z1745⟩,⟨(R u113 Z2550 113),(R Z6986 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3320,(R Z7612 u40 40),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R (R Z7783 u40 40) u94 94),(R u1 Z44 1)⟩,⟨(R u22 Z1103 22),Z5248,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1985,(R Z6534 u94 94),Z1985,Z1985⟩,⟨Z2787,Z7223,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z282 78),Z3847,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1342 90),(R (R Z5713 u29 29) u93 93),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2227 107),(R Z6766 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2937 113),(R Z7358 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4528 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1579,Z6030,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6905,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 Z3185 126),Z7484,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u78 Z816 78),(R (R (R Z4850 u29 29) u72 72) u93 93),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1781,Z6312,Z1781,Z1781⟩,⟨(R u113 Z2603 113),Z7012,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3373,Z7645,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R Z7803 u40 40),(R u1 Z100 1)⟩,⟨(R u22 Z1121 22),Z5270,(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨Z2032,(R Z6584 u94 94),Z2032,Z2032⟩,⟨(R u87 Z2823 87),(R Z7279 u40 40),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z344,Z3884,Z344,Z344⟩,⟨Z1368,(R (R Z5733 u29 29) u93 93),Z1368,Z1368⟩,⟨(R u43 Z2244 43),(R Z6792 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7379 u16 16),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z592,(R (R Z4549 u29 29) u93 93),Z592,Z592⟩,⟨Z1630,(R Z6078 u40 40),Z1630,Z1630⟩,⟨(R u49 Z2490 49),Z6941,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3239,(R Z7537 u94 94),Z3239,Z3239⟩⟩,⟨⟨Z936,(R Z4895 u72 72),Z936,Z936⟩,⟨Z1851,(R Z6366 u94 94),Z1851,Z1851⟩,⟨(R Z2650 u20 20),(R Z7056 u16 16),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3432,(R Z7667 u40 40),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z156,Z3759,(R Z7833 u40 40),Z156⟩,⟨(R u87 Z1190 87),(R (R Z5654 u29 29) u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2092,(R Z6650 u64 64),Z2092,Z2092⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7312 u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4086,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,Z5770,Z1410,Z1410⟩,⟨(R u107 Z2276 107),(R Z6833 u40 40),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3044 107),(R Z7417 u40 40),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4604,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1672 u94 94),Z6182,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2517 113),Z6966,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3298,(R Z7591 u40 40),Z3298,Z3298⟩⟩,⟨⟨(R u84 Z1017 84),Z5001,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1881,Z6420,Z1881,Z1881⟩,⟨(R u84 Z2673 84),Z7103,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3500,(R Z7701 u94 94),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R (R Z7735 u40 40) u94 94),(R u1 Z8 1)⟩,⟨(R u84 Z1022 84),(R (R Z5006 u29 29) u93 93),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1887,Z6434,Z1887,Z1887⟩,⟨(R u49 Z2688 49),(R Z7137 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3764,(R Z7847 u64 64),(R u84 Z175 84)⟩,⟨(R u87 Z1196 87),(R (R Z5659 u29 29) u93 93),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2101 u72 72),(R Z6666 u40 40),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2869,(R Z7321 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z463,(R (R Z4212 u29 29) u93 93),Z463,Z463⟩,⟨Z1420,Z5783,Z1420,Z1420⟩,⟨(R u45 Z2300 45),(R (R Z6850 u40 40) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3056,(R Z7425 u94 94),Z3056,Z3056⟩⟩,⟨⟨(R u78 Z699 78),Z4696,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1677 u94 94),(R Z6210 u40 40),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2523 49),Z6971,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u126 Z3304 126),(R Z7598 u94 94),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7771 u94 94),(R u65 Z30 65)⟩,⟨(R u84 Z1041 84),Z5035,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1966 u40 40),Z6478,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u22 Z2747 22),(R Z7184 u16 16),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨(R u65 Z231 65),Z3823,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1275 u26 26) u29 29),Z5697,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2205,Z6724,Z2205,Z2205⟩,⟨Z2886,(R Z7339 u16 16),Z2886,Z2886⟩⟩,⟨⟨Z512,(R (R Z4514 u29 29) u93 93),Z512,Z512⟩,⟨(R u90 Z1451 90),(R Z5994 u94 94),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2327 109),(R Z6880 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3102,Z7463,Z3102,Z3102⟩⟩,⟨⟨Z772,(R Z4779 u72 72),Z772,Z772⟩,⟨Z1755,(R (R Z6272 u16 16) u40 40),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z7000 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3326,(R Z7621 u40 40),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R Z7789 u94 94),(R u65 Z65 65)⟩,⟨(R u22 Z1108 22),Z5257,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z1994 u110 110),Z6550,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2804,Z7234,Z2804,Z2804⟩⟩,⟨⟨Z304,Z3860,Z304,Z304⟩,⟨(R u90 Z1353 90),(R (R Z5719 u29 29) u93 93),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2233 107),(R (R Z6773 u16 16) u40 40),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7365 u16 16) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z559,(R (R Z4534 u29 29) u93 93),Z559,Z559⟩,⟨Z1605,Z6050,Z1605,Z1605⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6920 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7500 u64 64),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4855 u29 29) u72 72) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),Z6318,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R Z7021 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3392,(R Z7652 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,Z7809,(R u65 Z117 65)⟩,⟨(R u87 Z1179 87),Z5276,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2047,(R (R Z6598 u64 64) u94 94),Z2047,Z2047⟩,⟨(R u87 Z2831 87),(R Z7297 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z356,(R (R (R Z4006 u29 29) u72 72) u93 93),Z356,Z356⟩,⟨Z1385,(R (R Z5739 u29 29) u93 93),Z1385,Z1385⟩,⟨(R u43 Z2249 43),(R Z6809 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3009 43),(R Z7388 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z610,Z4562,Z610,Z610⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6098 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6947,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3260,(R Z7569 u94 94),Z3260,Z3260⟩⟩,⟨⟨(R Z962 u23 23),Z4928,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1862 u40 40),Z6390,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2659,(R Z7063 u16 16),Z2659,Z2659⟩,⟨Z3460,(R Z7674 u40 40),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R (R Z7740 u64 64) u94 94),(R u1 Z18 1)⟩,⟨(R u84 Z1028 84),(R (R Z5011 u29 29) u93 93),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u45 Z1892 45),(R Z6448 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),(R Z7141 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z182,Z3773,Z182,Z182⟩,⟨(R u87 Z1200 87),Z5665,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6686 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2874,(R (R Z7326 u16 16) u40 40),Z2874,Z2874⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4236,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5813,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 Z2308 45),(R Z6854 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3074 u64 64),(R Z7444 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4734 u72 72),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6234 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),Z6975,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3308,(R Z7602 u94 94),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R (R Z7776 u40 40) u94 94),(R u1 Z36 1)⟩,⟨(R u22 Z1096 22),Z5042,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1972,(R Z6492 u64 64),Z1972,Z1972⟩,⟨Z2763,(R Z7206 u94 94),Z2763,Z2763⟩⟩,⟨⟨Z244,Z3829,Z244,Z244⟩,⟨(R u90 Z1283 90),Z5704,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2214 43),(R Z6732 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2892,(R (R Z7344 u16 16) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4519 u29 29) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1455 90),(R Z6006 u40 40),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2334 45),Z6888,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3117 45),(R Z7473 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z776,(R Z4839 u72 72),Z776,Z776⟩,⟨Z1771,(R Z6280 u16 16),Z1771,Z1771⟩,⟨Z2574,(R Z7004 u94 94),Z2574,Z2574⟩,⟨Z3339,Z7627,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R (R Z7793 u64 64) u94 94),(R u65 Z69 65)⟩,⟨(R u22 Z1112 22),(R (R Z5262 u29 29) u93 93),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R Z2017 u40 40),(R Z6568 u64 64),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2815,(R Z7256 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z321 u23 23),Z3864,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5724 u29 29) u93 93),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2237 107),Z6780,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z579,(R (R Z4538 u29 29) u93 93),Z579,Z579⟩,⟨(R u87 Z1616 87),Z6058,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2479,(R Z6928 u16 16),Z2479,Z2479⟩,⟨Z3211,(R Z7522 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4864 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),Z6334,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,Z7027,Z2628,Z2628⟩,⟨Z3397,(R Z7656 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R Z7816 u64 64),(R u65 Z127 65)⟩,⟨(R u87 Z1183 87),Z5292,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2078,Z6616,Z2078,Z2078⟩,⟨Z2840,(R Z7302 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4036 u72 72),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1398,(R (R Z5744 u29 29) u93 93),Z1398,Z1398⟩,⟨(R u107 Z2269 107),(R Z6817 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3028 107),(R Z7402 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z615,Z4573,Z615,Z615⟩,⟨Z1659,Z6118,Z1659,Z1659⟩,⟨(R u113 Z2510 113),(R Z6958 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u126 Z3291 126),Z7573,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u84 Z970 84),Z4936,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1870,Z6404,Z1870,Z1870⟩,⟨(R u84 Z2663 84),(R Z7073 u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3467,(R Z7681 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7757 u40 40),(R u65 Z22 65)⟩,⟨(R u84 Z1032 84),Z5018,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 Z1925 109),(R Z6458 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R Z7157 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z194,Z3795,Z194,Z194⟩,⟨(R u22 Z1217 22),Z5679,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2175,(R Z6708 u64 64),Z2175,Z2175⟩,⟨Z2878,(R (R Z7331 u16 16) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4470 u29 29) u93 93),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1442 90),Z5853,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2312 45),(R Z6862 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3079,(R Z7454 u94 94),Z3079,Z3079⟩⟩,⟨⟨Z724,(R Z4743 u72 72),Z724,Z724⟩,⟨Z1742,(R Z6246 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2531 49),Z6980,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,Z7607,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7780 u94 94),(R u1 Z41 1)⟩,⟨(R u22 Z1100 22),Z5050,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1979,Z6518,Z1979,Z1979⟩,⟨(R u126 Z2774 126),Z7215,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z260,Z3842,Z260,Z260⟩,⟨(R u90 Z1335 90),(R (R Z5710 u29 29) u93 93),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2224 43),(R Z6747 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2924 113),(R Z7354 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4524 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u84 Z1459 84),Z6014,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6897,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7479,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z809,(R Z4846 u72 72),Z809,Z809⟩,⟨Z1778,Z6300,Z1778,Z1778⟩,⟨(R u49 Z2588 49),(R (R Z7008 u64 64) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3357,Z7639,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,(R Z7797 u40 40),(R u1 Z89 1)⟩,⟨(R u22 Z1116 22),(R (R Z5267 u29 29) u93 93),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨Z2022,(R (R Z6578 u40 40) u94 94),Z2022,Z2022⟩,⟨(R u87 Z2820 87),(R Z7261 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z341,Z3880,Z341,Z341⟩,⟨Z1362,(R (R Z5729 u29 29) u93 93),Z1362,Z1362⟩,⟨(R u107 Z2241 107),Z6786,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2987 90),(R Z7374 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z589,(R (R Z4542 u29 29) u93 93),Z589,Z589⟩,⟨Z1625,Z6070,Z1625,Z1625⟩,⟨(R Z2483 u110 110),Z6938,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R Z3236 u64 64),(R Z7534 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4873 u72 72),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1840,(R Z6348 u64 64),Z1840,Z1840⟩,⟨Z2642,(R Z7035 u64 64),Z2642,Z2642⟩,⟨Z3417,Z7662,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z7828,Z141⟩,⟨(R u87 Z1187 87),Z5304,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2086,Z6634,Z2086,Z2086⟩,⟨Z2853,(R Z7307 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4078 u29 29) u93 93),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,(R (R Z5751 u29 29) u93 93),Z1407,Z1407⟩,⟨(R u107 Z2273 107),Z6825,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3037 107),Z7413,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z631 45),Z4578,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1669,Z6156,Z1669,Z1669⟩,⟨(R u113 Z2514 113),Z6963,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3295,(R Z7579 u94 94),Z3295,Z3295⟩⟩,⟨⟨(R u87 Z980 87),Z4995,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1878,(R Z6414 u94 94),Z1878,Z1878⟩,⟨(R u84 Z2670 84),(R Z7086 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3495,(R Z7698 u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3559,(R Z7767 u64 64),(R u65 Z26 65)⟩,⟨(R u84 Z1037 84),Z5023,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1943,Z6466,Z1943,Z1943⟩,⟨Z2734,(R Z7172 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z5692,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2201,Z6718,Z2201,Z2201⟩,⟨Z2882,(R Z7335 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4485,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u84 Z1447 84),Z5974,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2323 109),(R Z6870 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3091,(R Z7458 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4773 u29 29) u72 72) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1746,(R (R Z6258 u16 16) u94 94),Z1746,Z1746⟩,⟨(R u113 Z2551 113),(R Z6991 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3322,Z7614,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R (R Z7784 u40 40) u94 94),(R u1 Z45 1)⟩,⟨(R u22 Z1104 22),Z5250,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1988,(R Z6536 u94 94),Z1988,Z1988⟩,⟨Z2789,Z7224,Z2789,Z2789⟩⟩,⟨⟨(R u78 Z291 78),Z3848,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1343 90),(R (R Z5714 u29 29) u93 93),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2228 107),(R Z6767 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,(R Z7360 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4529 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1582,(R Z6040 u16 16),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6908 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 Z3186 126),(R Z7485 u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u78 Z819 78),(R (R (R Z4851 u29 29) u72 72) u93 93),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1782,(R Z6313 u94 94),Z1782,Z1782⟩,⟨(R u113 Z2604 113),Z7013,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3375,(R Z7646 u40 40),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3677,(R Z7805 u40 40),(R u1 Z101 1)⟩,⟨(R u87 Z1175 87),Z5271,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2035,(R Z6586 u94 94),Z2035,Z2035⟩,⟨Z2827,(R (R Z7282 u40 40) u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z345 87),Z3885,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1369,(R (R Z5734 u29 29) u93 93),Z1369,Z1369⟩,⟨(R u43 Z2245 43),(R Z6797 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2999,(R (R Z7382 u16 16) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z602,(R (R Z4552 u29 29) u93 93),Z602,Z602⟩,⟨Z1636,Z6082,Z1636,Z1636⟩,⟨(R u49 Z2495 49),Z6942,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3241,(R (R Z7538 u64 64) u94 94),Z3241,Z3241⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z4900 u72 72),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1852,(R Z6368 u94 94),Z1852,Z1852⟩,⟨(R Z2651 u20 20),(R Z7058 u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3434,Z7668,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R (R Z7836 u40 40) u64 64),Z159⟩,⟨(R u87 Z1191 87),(R (R Z5655 u29 29) u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2097 u72 72),(R Z6654 u40 40),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7314 u16 16) u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4088,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,Z5771,Z1411,Z1411⟩,⟨(R u107 Z2277 107),(R Z6839 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3045 107),Z7418,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4632,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1673 u94 94),Z6186,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2518 113),Z6967,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3299,Z7593,Z3299,Z3299⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z5002 u29 29) u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1882,Z6422,Z1882,Z1882⟩,⟨(R u84 Z2674 84),(R Z7109 u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3501,(R (R Z7704 u64 64) u94 94),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R Z7736 u94 94),(R u1 Z9 1)⟩,⟨(R u84 Z1024 84),(R (R Z5007 u29 29) u93 93),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1888,Z6438,Z1888,Z1888⟩,⟨(R u49 Z2694 49),(R Z7138 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z176,Z3765,Z176,Z176⟩,⟨(R u87 Z1197 87),(R (R Z5660 u29 29) u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6670 u40 40) u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2870,(R Z7322 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z474,Z4214,Z474,Z474⟩,⟨Z1423,Z5785,Z1423,Z1423⟩,⟨(R u45 Z2301 45),(R Z6851 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3061,(R Z7428 u40 40),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z702 78),Z4700,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1678,Z6214,Z1678,Z1678⟩,⟨(R u49 Z2524 49),Z6972,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u126 Z3305 126),(R (R Z7599 u40 40) u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3581,(R Z7772 u94 94),(R u65 Z32 65)⟩,⟨Z1042,Z5036,Z1042,Z1042⟩,⟨(R Z1967 u40 40),Z6480,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u22 Z2750 22),Z7189,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3824,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1276 u26 26) u29 29),Z5698,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R Z2206 u110 110),(R Z6725 u40 40),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2888,(R Z7340 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4516 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1452 90),(R Z5996 u94 94),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6882 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3103,Z7464,Z3103,Z3103⟩⟩,⟨⟨Z773,(R Z4781 u72 72),Z773,Z773⟩,⟨Z1756,(R Z6277 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z7001 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3327,(R (R Z7622 u40 40) u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R (R Z7790 u64 64) u94 94),(R u65 Z66 65)⟩,⟨(R u22 Z1109 22),(R (R Z5258 u29 29) u93 93),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R Z1995 u110 110),Z6554,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R Z2809 u23 23),Z7236,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z305,Z3861,Z305,Z305⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5720 u29 29) u93 93),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2234 107),(R Z6775 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z7366 u16 16) u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z565,(R (R Z4535 u29 29) u93 93),Z565,Z565⟩,⟨(R u87 Z1606 87),Z6052,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6922 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7503 u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4856 u29 29) u72 72) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),Z6320,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z7022 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3393,(R Z7653 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R Z7811 u64 64),(R u65 Z118 65)⟩,⟨(R u87 Z1180 87),Z5282,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2048,(R (R Z6600 u64 64) u94 94),Z2048,Z2048⟩,⟨(R u87 Z2832 87),(R (R Z7298 u16 16) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z359,(R (R (R Z4008 u29 29) u72 72) u93 93),Z359,Z359⟩,⟨Z1387,(R (R Z5740 u29 29) u93 93),Z1387,Z1387⟩,⟨(R u43 Z2250 43),Z6810,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3011 43),(R Z7389 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z612,Z4564,Z612,Z612⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6100 u64 64),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6949,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3261,Z7570,Z3261,Z3261⟩⟩,⟨⟨(R u87 (R u84 Z967 84) 87),Z4929,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R Z1863 u40 40),Z6394,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2660,(R Z7064 u16 16),Z2660,Z2660⟩,⟨Z3463,(R Z7676 u40 40),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3530,(R Z7748 u40 40),(R u65 Z19 65)⟩,⟨(R u84 Z1029 84),Z5013,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u45 Z1905 45),Z6450,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2714 113),(R Z7142 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3774,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1201,Z5674,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6688 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2875,(R Z7327 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z486 78),Z4242,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5829,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u45 Z2309 45),(R (R Z6855 u64 64) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3075 u64 64),Z7449,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4739 u72 72),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6236 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6976 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3309,(R Z7603 u94 94),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R Z7777 u94 94),(R u1 Z37 1)⟩,⟨(R u22 Z1097 22),Z5043,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1973,Z6494,Z1973,Z1973⟩,⟨(R u126 Z2768 126),(R Z7209 u40 40),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R u90 Z1284 90),Z5706,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2221 43),Z6735,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2893,(R Z7349 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4520 u29 29) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u84 Z1456 84),(R Z6007 u40 40),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6892 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3119 45),(R Z7474 u40 40),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4841 u72 72),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1772,(R (R Z6292 u16 16) u64 64),Z1772,Z1772⟩,⟨Z2575,(R Z7005 u94 94),Z2575,Z2575⟩,⟨Z3351,Z7628,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R Z7794 u94 94),(R u65 Z70 65)⟩,⟨(R u22 Z1113 22),(R (R Z5263 u29 29) u93 93),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R Z2018 u40 40),(R Z6570 u94 94),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u87 Z2817 87),(R Z7258 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z323 u23 23),Z3866,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5726 u29 29) u93 93),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2238 107),Z6781,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z2983 126),(R Z7370 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4539 u29 29) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1617,Z6062,Z1617,Z1617⟩,⟨Z2480,Z6933,Z2480,Z2480⟩,⟨(R Z3232 u64 64),(R Z7531 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4865 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1830 107),Z6336,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2633,(R Z7030 u64 64),Z2633,Z2633⟩,⟨Z3399,(R Z7657 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R Z7818 u40 40),(R u65 Z128 65)⟩,⟨(R u87 Z1184 87),Z5298,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2080,(R Z6626 u64 64),Z2080,Z2080⟩,⟨Z2841,(R Z7303 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4074,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1399,(R (R Z5746 u29 29) u93 93),Z1399,Z1399⟩,⟨(R u107 Z2270 107),(R Z6820 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3031 107),Z7409,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z616,Z4574,Z616,Z616⟩,⟨Z1660,(R Z6134 u94 94),Z1660,Z1660⟩,⟨(R u113 Z2511 113),Z6959,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u126 Z3292 126),Z7574,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4991 u29 29) u93 93),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1874,Z6406,Z1874,Z1874⟩,⟨(R u84 Z2664 84),Z7074,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3488,Z7683,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R (R Z7758 u40 40) u64 64),(R u65 Z23 65)⟩,⟨(R u84 Z1033 84),Z5020,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 Z1930 109),(R Z6460 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R Z7160 u40 40),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1221,Z5683,Z1221,Z1221⟩,⟨Z2176,(R Z6710 u64 64),Z2176,Z2176⟩,⟨Z2879,(R Z7332 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4471 u29 29) u93 93),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1443 90),Z5854,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2320 109),(R Z6863 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3082,(R (R Z7455 u40 40) u94 94),Z3082,Z3082⟩⟩,⟨⟨(R Z746 u16 16),(R Z4744 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1743,(R Z6248 u16 16),Z1743,Z1743⟩,⟨(R u49 Z2532 49),(R Z6981 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3318,Z7608,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R (R Z7781 u64 64) u94 94),(R u1 Z42 1)⟩,⟨(R u22 Z1101 22),Z5055,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1981,Z6526,Z1981,Z1981⟩,⟨(R u126 Z2777 126),(R Z7218 u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u22 Z263 22),Z3843,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u90 Z1337 90),(R (R Z5711 u29 29) u93 93),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2225 43),(R Z6755 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2928 113),(R Z7355 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4525 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1572,Z6022,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6900 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7482 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z810,(R Z4848 u72 72),Z810,Z810⟩,⟨Z1779,Z6302,Z1779,Z1779⟩,⟨(R u49 Z2591 49),Z7009,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3359,(R Z7642 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z7799,(R u1 Z91 1)⟩,⟨(R u22 Z1118 22),Z5268,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2025,(R (R Z6580 u40 40) u94 94),Z2025,Z2025⟩,⟨Z2821,(R Z7262 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z342 87),Z3881,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1365,(R (R Z5731 u29 29) u93 93),Z1365,Z1365⟩,⟨Z2242,(R Z6787 u40 40),Z2242,Z2242⟩,⟨(R u126 Z2989 126),(R (R Z7376 u16 16) u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4543 u29 29) u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1626,Z6072,Z1626,Z1626⟩,⟨(R Z2484 u110 110),Z6939,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3237,(R Z7535 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z4878 u72 72),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1841,Z6350,Z1841,Z1841⟩,⟨Z2645,(R Z7036 u64 64),Z2645,Z2645⟩,⟨Z3418,Z7663,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z146,Z3756,(R Z7829 u64 64),Z146⟩,⟨(R u87 Z1188 87),Z5307,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2087,Z6638,Z2087,Z2087⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7308 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4079 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z5755,Z1408,Z1408⟩,⟨(R u107 Z2274 107),(R Z6828 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3041 107),(R Z7414 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z633 45),Z4580,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1670,(R Z6168 u64 64),Z1670,Z1670⟩,⟨(R u113 Z2515 113),Z6964,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3296,(R Z7587 u64 64),Z3296,Z3296⟩⟩,⟨⟨Z982,Z4996,Z982,Z982⟩,⟨Z1879,(R Z6416 u94 94),Z1879,Z1879⟩,⟨Z2671,(R Z7098 u94 94),Z2671,Z2671⟩,⟨Z3496,(R (R Z7699 u40 40) u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R Z7768 u64 64),(R u65 Z27 65)⟩,⟨(R u84 Z1038 84),Z5024,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1962,(R Z6470 u40 40),Z1962,Z1962⟩,⟨Z2737,(R Z7175 u16 16),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z225 65),Z3818,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1236 87),Z5693,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2202 u110 110),Z6719,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2883,(R Z7336 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z503 78),Z4487,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u84 Z1448 84),Z5978,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2324 109),(R Z6871 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3099,(R Z7459 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z752,(R Z4774 u72 72),Z752,Z752⟩,⟨Z1748,(R (R Z6260 u16 16) u94 94),Z1748,Z1748⟩,⟨(R u113 Z2552 113),(R Z6992 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3323,(R Z7617 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R (R (R Z7786 u40 40) u64 64) u94 94),(R u65 Z62 65)⟩,⟨(R u22 Z1105 22),Z5252,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R Z1990 u110 110),Z6540,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2792,(R Z7226 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3854,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1347 90),(R (R Z5716 u29 29) u93 93),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2229 107),(R (R Z6770 u16 16) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R (R Z7362 u16 16) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4531 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1591,Z6042,Z1591,Z1591⟩,⟨Z2435,(R Z6911 u40 40),Z2435,Z2435⟩,⟨(R u126 Z3189 126),(R Z7488 u64 64),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z822,(R (R (R Z4852 u29 29) u72 72) u93 93),Z822,Z822⟩,⟨Z1784,(R Z6314 u94 94),Z1784,Z1784⟩,⟨(R u113 Z2605 113),(R Z7015 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3382,Z7648,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R Z7806 u40 40),(R u1 Z104 1)⟩,⟨(R u87 Z1176 87),Z5272,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2043,(R Z6588 u94 94),Z2043,Z2043⟩,⟨(R u87 Z2828 87),(R Z7293 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z346 87),Z3886,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1371,(R (R Z5735 u29 29) u93 93),Z1371,Z1371⟩,⟨(R u43 Z2246 43),(R Z6800 u40 40),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3002 43),(R (R Z7383 u16 16) u40 40),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z603,Z4554,Z603,Z603⟩,⟨(R Z1647 u64 64),Z6086,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2496 49),Z6943,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3246,(R Z7551 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z4902 u72 72),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1853,Z6372,Z1853,Z1853⟩,⟨(R Z2652 u20 20),(R (R Z7059 u16 16) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3436,Z7669,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3761,(R (R Z7839 u40 40) u64 64),(R Z162 u20 20)⟩,⟨(R u87 Z1193 87),(R (R Z5656 u29 29) u93 93),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2098 u72 72),(R Z6658 u40 40),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7316 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),Z4102,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,Z5774,Z1412,Z1412⟩,⟨(R u107 Z2278 107),(R Z6842 u40 40),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3047,Z7419,Z3047,Z3047⟩⟩,⟨⟨(R u109 Z657 109),Z4674,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1674 u94 94),(R Z6198 u94 94),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2520 113),Z6968,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u126 Z3301 126),Z7594,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z5003 u29 29) u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1884,(R Z6426 u40 40),Z1884,Z1884⟩,⟨Z2675,(R Z7112 u40 40),Z2675,Z2675⟩,⟨Z3503,(R Z7719 u40 40),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3521,(R Z7737 u94 94),(R u1 Z12 1)⟩,⟨(R u84 Z1026 84),(R (R Z5008 u29 29) u93 93),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1889,Z6442,Z1889,Z1889⟩,⟨(R u113 Z2708 113),(R (R Z7139 u40 40) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3767,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1198 87),(R (R Z5662 u29 29) u93 93),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6674,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2871,(R (R Z7323 u16 16) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4216,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1432,Z5802,Z1432,Z1432⟩,⟨(R u45 Z2306 45),(R Z6852 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3067,Z7430,Z3067,Z3067⟩⟩,⟨⟨(R u78 Z708 78),Z4712,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6218,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6973 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u126 Z3306 126),(R Z7600 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R Z7773 u94 94),(R u65 Z34 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5037,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R Z1969 u40 40),Z6486,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R Z2755 u62 62),(R Z7193 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u65 Z237 65),Z3825,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1278 u26 26),Z5699,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2212 43),Z6727,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2889,(R Z7341 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4517 u29 29) u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z6000,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u45 Z2330 45),(R Z6885 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3104,(R Z7467 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z774,(R Z4783 u72 72),Z774,Z774⟩,⟨Z1768,(R Z6278 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2557 113),(R Z7002 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3328,Z7623,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R Z7791 u94 94),(R u65 Z67 65)⟩,⟨(R u22 Z1110 22),(R (R Z5259 u29 29) u93 93),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1996,Z6562,Z1996,Z1996⟩,⟨(R Z2810 u23 23),(R Z7237 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z309,Z3862,Z309,Z309⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5721 u29 29) u93 93),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2235 107),(R Z6777 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7367 u16 16) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z568,(R (R Z4536 u29 29) u93 93),Z568,Z568⟩,⟨(R u87 Z1607 87),Z6054,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6923 u16 16) u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7506 u40 40),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4858 u29 29) u72 72) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),(R Z6326 u40 40),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R Z7023 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3394,(R (R Z7654 u40 40) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,Z7812,(R u65 Z125 65)⟩,⟨(R u87 Z1181 87),Z5288,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2076,(R Z6608 u40 40),Z2076,Z2076⟩,⟨(R u87 Z2833 87),(R Z7299 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z365,(R Z4010 u72 72),Z365,Z365⟩,⟨Z1388,(R (R Z5742 u29 29) u93 93),Z1388,Z1388⟩,⟨(R u43 Z2251 43),(R Z6812 u40 40),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3018 43),(R (R Z7391 u16 16) u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z613,Z4566,Z613,Z613⟩,⟨Z1657,(R Z6108 u16 16),Z1657,Z1657⟩,⟨(R u113 Z2508 113),(R Z6950 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3262,Z7571,Z3262,Z3262⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z4931,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1864,(R Z6398 u64 64),Z1864,Z1864⟩,⟨(R u84 Z2661 84),(R (R Z7067 u16 16) u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3464,(R (R Z7677 u40 40) u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3533,(R Z7753 u64 64),(R u65 Z20 65)⟩,⟨(R u84 Z1030 84),Z5015,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z1918 109),Z6454,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3793,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u22 Z1215 22),Z5675,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2155,Z6690,Z2155,Z2155⟩,⟨Z2876,(R Z7328 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4244,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1440 90),Z5834,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2310 45),(R Z6857 u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3077 u64 64),(R Z7452 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R Z4740 u29 29) u72 72) u93 93),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6242 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),Z6977,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3310,(R (R Z7604 u64 64) u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7778 u94 94),(R u1 Z38 1)⟩,⟨(R u22 Z1098 22),Z5044,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1975,(R Z6498 u94 94),Z1975,Z1975⟩,⟨(R u126 Z2771 126),Z7210,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u22 Z250 22),Z3831,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u90 Z1290 90),(R (R Z5708 u29 29) u93 93),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2222 43),(R Z6739 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2898 49),(R Z7350 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4521 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u84 Z1457 84),(R Z6008 u40 40),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6893,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7475 u40 40),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4843 u72 72),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1774,Z6294,Z1774,Z1774⟩,⟨(R u49 Z2576 49),(R Z7006 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3352,(R Z7629 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R (R Z7795 u64 64) u94 94),(R u65 Z71 65)⟩,⟨(R u22 Z1114 22),(R (R Z5264 u29 29) u93 93),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z2020 u40 40),(R Z6572 u94 94),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2818,(R (R Z7259 u40 40) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R Z326 u23 23),Z3868,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1360,(R (R Z5727 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u107 Z2239 107),(R Z6784 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z2984 126),(R Z7372 u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4540 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1618 87),(R Z6066 u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2481,Z6934,Z2481,Z2481⟩,⟨(R Z3234 u64 64),(R Z7532 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4868 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z6338,Z1833,Z1833⟩,⟨Z2636,Z7032,Z2636,Z2636⟩,⟨Z3412,(R Z7658 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R Z7819 u40 40),(R u65 Z130 65)⟩,⟨(R u87 Z1185 87),Z5299,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2081,(R Z6628 u64 64),Z2081,Z2081⟩,⟨Z2844,(R Z7304 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4076,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1403,(R (R Z5747 u29 29) u93 93),Z1403,Z1403⟩,⟨(R u107 Z2271 107),Z6822,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3033 107),(R Z7410 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z617,Z4575,Z617,Z617⟩,⟨Z1661,(R Z6136 u94 94),Z1661,Z1661⟩,⟨(R u113 Z2512 113),Z6961,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u126 Z3293 126),Z7576,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u84 Z972 84),Z4993,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1875,Z6410,Z1875,Z1875⟩,⟨Z2665,Z7078,Z2665,Z2665⟩,⟨Z3489,(R Z7684 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,(R Z7762 u64 64),(R u65 Z24 65)⟩,⟨(R u84 Z1034 84),Z5021,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 Z1931 109),Z6462,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R (R Z7162 u40 40) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3800,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1226 u20 20) u23 23),Z5686,(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2177,(R Z6712 u64 64),Z2177,Z2177⟩,⟨Z2880,(R Z7333 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4472 u29 29) u93 93),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u84 Z1444 84),Z5857,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2321 109),(R Z6868 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3089,(R Z7456 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R Z747 u16 16),(R Z4748 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1744,(R Z6254 u16 16),Z1744,Z1744⟩,⟨(R u113 Z2549 113),(R Z6983 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3319,(R Z7611 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R (R Z7782 u40 40) u94 94),(R u1 Z43 1)⟩,⟨(R u22 Z1102 22),(R (R Z5247 u29 29) u93 93),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1982,(R Z6530 u64 64),Z1982,Z1982⟩,⟨(R Z2783 u86 86),(R Z7221 u40 40),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z269 u14 14),Z3845,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u90 Z1341 90),(R (R Z5712 u29 29) u93 93),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2226 107),(R Z6758 u40 40),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2930 113),(R (R Z7356 u16 16) u40 40),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4526 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1578,(R Z6026 u64 64),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6904,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3145 109),Z7483,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 Z815 78),(R (R (R Z4849 u29 29) u72 72) u93 93),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1780,Z6304,Z1780,Z1780⟩,⟨(R u113 Z2602 113),Z7011,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3372,(R Z7643 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3674,(R Z7802 u64 64),(R u1 Z92 1)⟩,⟨(R u22 Z1119 22),Z5269,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z2029,(R Z6582 u94 94),Z2029,Z2029⟩,⟨(R u87 Z2822 87),(R (R Z7264 u64 64) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z343 87),Z3883,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1366,(R (R Z5732 u29 29) u93 93),Z1366,Z1366⟩,⟨(R u43 Z2243 43),Z6789,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7377 u16 16) u40 40),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4544 u29 29) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1627,Z6074,Z1627,Z1627⟩,⟨(R Z2485 u110 110),(R Z6940 u40 40),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3238,(R Z7536 u94 94),Z3238,Z3238⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z4886 u72 72),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1847,Z6354,Z1847,Z1847⟩,⟨Z2649,(R Z7053 u16 16),Z2649,Z2649⟩,⟨Z3420,Z7664,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z152,Z3758,(R Z7831 u64 64),Z152⟩,⟨(R u87 Z1189 87),(R (R Z5653 u29 29) u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2089,Z6646,Z2089,Z2089⟩,⟨(R Z2863 u40 40),(R (R Z7311 u16 16) u94 94),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4080 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z5764,Z1409,Z1409⟩,⟨(R u107 Z2275 107),(R Z6830 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3042 107),Z7415,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4602,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1671,Z6178,Z1671,Z1671⟩,⟨(R u113 Z2516 113),(R Z6965 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3297,(R Z7588 u94 94),Z3297,Z3297⟩⟩,⟨⟨(R u84 Z1016 84),Z4999,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1880,Z6418,Z1880,Z1880⟩,⟨(R u84 Z2672 84),(R Z7101 u40 40),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3498,(R Z7700 u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R Z7769 u94 94),(R u65 Z28 65)⟩,⟨(R u84 Z1039 84),Z5026,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1964 u40 40),(R Z6472 u40 40),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u22 Z2738 22),(R Z7176 u16 16),(R u22 Z2738 22),(R u22 Z2738 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3820,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1245 84),Z5694,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2203 u110 110),(R Z6722 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2884,(R (R Z7337 u16 16) u40 40),Z2884,Z2884⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4494,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1449,Z5982,Z1449,Z1449⟩,⟨(R u109 Z2325 109),(R Z6872 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3100,(R (R Z7460 u64 64) u94 94),Z3100,Z3100⟩⟩,⟨⟨Z753,(R Z4775 u72 72),Z753,Z753⟩,⟨Z1749,(R Z6264 u16 16),Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z6995 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3324,(R Z7618 u40 40),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z7787 u94 94),(R u65 Z63 65)⟩,⟨(R u22 Z1106 22),Z5253,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z1991 u110 110),Z6542,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2795,(R Z7229 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨(R u90 Z1348 90),(R (R Z5717 u29 29) u93 93),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2230 107),(R Z6771 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2949,(R (R Z7363 u16 16) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4532 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1603 87),Z6044,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6917 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u126 Z3195 126),(R Z7492 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4853 u29 29) u72 72) u93 93),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u43 Z1789 43),(R Z6315 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2612 113),(R Z7016 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3385,Z7650,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R (R Z7807 u40 40) u64 64),(R u65 Z115 65)⟩,⟨(R u87 Z1177 87),Z5273,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2044,(R Z6590 u94 94),Z2044,Z2044⟩,⟨(R u87 Z2829 87),(R Z7294 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z3930 u29 29) u93 93),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1383,(R (R Z5737 u29 29) u93 93),Z1383,Z1383⟩,⟨(R u43 Z2247 43),(R Z6805 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3005 43),(R (R Z7384 u16 16) u40 40),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z608,Z4556,Z608,Z608⟩,⟨(R (R Z1648 u16 16) u64 64),Z6088,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),(R Z6945 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3250,(R Z7560 u64 64),Z3250,Z3250⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z4926 u29 29) u93 93),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1858 u40 40),Z6382,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2653 u20 20),(R Z7060 u16 16),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3437,(R Z7672 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3762,(R (R Z7842 u40 40) u64 64),(R Z164 u20 20)⟩,⟨(R u87 Z1194 87),(R (R Z5657 u29 29) u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2099 u72 72),(R Z6660 u40 40),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2867,(R (R Z7319 u16 16) u64 64),Z2867,Z2867⟩⟩,⟨⟨Z455,Z4104,Z455,Z455⟩,⟨Z1413,Z5775,Z1413,Z1413⟩,⟨Z2294,(R Z6848 u94 94),Z2294,Z2294⟩,⟨Z3052,Z7420,Z3052,Z3052⟩⟩,⟨⟨(R u109 Z659 109),Z4676,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1675 u94 94),Z6204,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2521 113),Z6969,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u126 Z3302 126),(R Z7596 u64 64),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z5004 u29 29) u93 93),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1885,(R Z6428 u40 40),Z1885,Z1885⟩,⟨Z2681,(R Z7117 u64 64),Z2681,Z2681⟩,⟨Z3505,(R Z7726 u64 64),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34937 ok34937)
