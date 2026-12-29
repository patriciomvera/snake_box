import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29252 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 208137) (lf 3589) (lf 3589)) (node (lf 13838868007) (lf 47212572) (lf 13838868007) (lf 13838868007)) (node (lf 17062194735) (lf 6624300948789256) (lf 17062194735) (lf 17062194735)) (node (lf 120551) (lf 16378081337386) (lf 120551) (lf 120551))) (node (node (lf 27017945737) (lf 213321) (lf 27017945737) (lf 27017945737)) (node (lf 28604971) (lf 8740315387177000) (lf 28604971) (lf 28604971)) (node (lf 14112033289) (lf 6625950753114124) (lf 14112033289) (lf 14112033289)) (node (lf 120427) (lf 8386823738390578) (lf 120427) (lf 120427))) (node (node (lf 74257) (lf 213919) (lf 74257) (lf 74257)) (node (lf 5516420680164066322) (lf 66123834) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32132402831) (lf 19087253518) (lf 32132402831) (lf 32132402831)) (lf 32409244369)) (node (node (lf 48049811) (lf 21244165136) (lf 48049811) (lf 48049811)) (node (lf 16255315509) (lf 28358762516) (lf 16255315509) (lf 16255315509)) (node (lf 108183) (lf 12254091698212) (lf 108183) (lf 108183)) (lf 16271069753))) (node (node (node (lf 3412485) (lf 210207) (lf 3412485) (lf 3412485)) (node (lf 7661178405) (lf 62971932) (lf 7661178405) (lf 7661178405)) (node (lf 17480567053470) (lf 6626087655197704) (lf 17480567053470) (lf 17480567053470)) (node (lf 61196965) (lf 12942106982442) (lf 61196965) (lf 61196965))) (node (node (lf 53288587) (lf 216399) (lf 53288587) (lf 53288587)) (node (lf 6589011495) (lf 27426068526) (lf 6589011495) (lf 6589011495)) (node (lf 7614145052117128) (lf 11701129860108) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 15195741743) (lf 16793889441848) (lf 15195741743) (lf 15195741743))) (node (node (lf 28089589389) (lf 37766672) (lf 28089589389) (lf 28089589389)) (node (lf 15717393941) (lf 8742242753765440) (lf 15717393941) (lf 15717393941)) (node (lf 32401366733) (lf 11289873106964) (lf 32401366733) (lf 32401366733)) (lf 16808995381)) (node (node (lf 29031214216) (lf 32250060816) (lf 29031214216) (lf 29031214216)) (node (lf 16255308313) (lf 14522670142502) (lf 16255308313) (lf 16255308313)) (node (lf 56994457) (lf 13078728568868) (lf 56994457) (lf 56994457)) (lf 32298555))) (node (node (node (lf 51726981) (lf 216367) (lf 51726981) (lf 51726981)) (node (lf 14107828777) (lf 41448478) (lf 14107828777) (lf 14107828777)) (node (lf 35395) (lf 15961199505416) (lf 35395) (lf 35395)) (node (lf 8671741968485542) (lf 31165804592) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27418237578) (lf 212315) (lf 27418237578) (lf 27418237578)) (node (lf 32123999911) (lf 8738942608244788) (lf 32123999911) (lf 32123999911)) (node (lf 14651005509) (lf 13487825776652) (lf 14651005509) (lf 14651005509)) (node (lf 34288293551) (lf 8600954971672636) (lf 34288293551) (lf 34288293551))) (node (node (lf 76309) (lf 26218099758) (lf 76309) (lf 76309)) (node (lf 32930883221) (lf 32266313806) (lf 32930883221) (lf 32930883221)) (node (lf 42515) (lf 13488899514388) (lf 42515) (lf 42515)) (lf 34022484693)) (node (node (lf 25677344399) (lf 23393754136) (lf 25677344399) (lf 25677344399)) (node (lf 32799291) (lf 29977240624) (lf 32799291) (lf 32799291)) (node (lf 114379) (lf 6907841538446374) (lf 114379) (lf 114379)) (lf 34021161148))) (node (node (node (lf 9808650761) (lf 219447) (lf 9808650761) (lf 9808650761)) (node (lf 28079659) (lf 11979752758312) (lf 28079659) (lf 28079659)) (node (lf 8036632798268098) (lf 9776968768524) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 33483510501) (lf 27945639984) (lf 33483510501) (lf 33483510501))) (node (node (lf 21378702983) (lf 213361) (lf 21378702983) (lf 21378702983)) (node (lf 8737021481) (lf 8738942876680246) (lf 8737021481) (lf 8737021481)) (node (lf 15146256012428) (lf 6625951021549582) (lf 15146256012428) (lf 15146256012428)) (lf 29679209)) (node (node (lf 14588969297028) (lf 54101582) (lf 14588969297028) (lf 14588969297028)) (node (lf 5588619561984085014) (lf 14522662278152) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 8600133718083732) (lf 16787447011348) (lf 8600133718083732) (lf 8600133718083732)) (lf 31780407)) (node (node (lf 18979) (lf 28494047256) (lf 18979) (lf 18979)) (node (lf 8740697655) (lf 28371355704) (lf 8740697655) (lf 8740697655)) (node (lf 66435797) (lf 12941557526566) (lf 66435797) (lf 66435797)) (lf 33350209)))) (node (node (node (node (lf 69253) (lf 199957) (lf 69253) (lf 69253)) (node (lf 23532490375) (lf 17066889341980) (lf 23532490375) (lf 23532490375)) (node (lf 25954184863) (lf 6624438387743752) (lf 25954184863) (lf 25954184863)) (node (lf 120515) (lf 12254912209962) (lf 120515) (lf 120515))) (node (node (lf 7047339141565572) (lf 200011) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 28598821) (lf 34135407656) (lf 28598821) (lf 28598821)) (node (lf 5912387942937561096) (lf 8596275604768780) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 62772907) (lf 8389847395389490) (lf 62772907) (lf 62772907))) (node (node (lf 6581132809) (lf 210303) (lf 6581132809) (lf 6581132809)) (node (lf 32528492723) (lf 27430787136) (lf 32528492723) (lf 32528492723)) (node (lf 8389164252630158) (lf 8386131711779854) (lf 8389164252630158) (lf 8389164252630158)) (lf 32408981712)) (node (node (lf 78361) (lf 24196966416) (lf 78361) (lf 78361)) (node (lf 7664849433) (lf 14522669618212) (lf 7664849433) (lf 7664849433)) (node (lf 102039) (lf 14315683864612) (lf 102039) (lf 102039)) (lf 33484559065))) (node (node (node (lf 5511685) (lf 218399) (lf 5511685) (lf 5511685)) (node (lf 6587436553) (lf 17349552955420) (lf 6587436553) (lf 6587436553)) (node (lf 17071673) (lf 11700579357704) (lf 17071673) (lf 17071673)) (node (lf 16798750967972) (lf 8600952555753514) (lf 16798750967972) (lf 16798750967972))) (node (node (lf 72205) (lf 212309) (lf 72205) (lf 72205)) (node (lf 14911036943) (lf 32257925166) (lf 14911036943) (lf 14911036943)) (node (lf 8177645701662856) (lf 12938067861516) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6597710796861000750) (lf 16386402865208) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 14313150027912) (lf 13424765463576) (lf 14313150027912) (lf 14313150027912)) (node (lf 15718443557) (lf 28506630216) (lf 15718443557) (lf 15718443557)) (node (lf 32401366673) (lf 6626089265810452) (lf 32401366673) (lf 32401366673)) (lf 16807930421)) (node (node (lf 15481371) (lf 12527360030744) (lf 15481371) (lf 15481371)) (node (lf 5660817894048293930) (lf 14523744937002) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 17071611154584) (lf 16377276035108) (lf 17071611154584) (lf 17071611154584)) (lf 66975475))) (node (node (node (lf 18616839) (lf 201009) (lf 18616839) (lf 18616839)) (node (lf 22726658697) (lf 8738939655454750) (lf 22726658697) (lf 22726658697)) (node (lf 104131) (lf 7331286930716680) (lf 104131) (lf 104131)) (node (lf 15194165801) (lf 13081949796400) (lf 15194165801) (lf 15194165801))) (node (node (lf 6316368399) (lf 220075) (lf 6316368399) (lf 6316368399)) (node (lf 25681546895) (lf 8739767241971764) (lf 25681546895) (lf 25681546895)) (node (lf 5984586550283113540) (lf 6909074999375884) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34288279215) (lf 8389851421921360) (lf 34288279215) (lf 34288279215))) (node (node (lf 11422413333) (lf 51210292) (lf 11422413333) (lf 11422413333)) (node (lf 32930876053) (lf 32267886676) (lf 32930876053) (lf 32930876053)) (node (lf 108179) (lf 16787446980628) (lf 108179) (lf 108179)) (lf 33484548789)) (node (node (lf 15281266961550) (lf 12527361092632) (lf 15281266961550) (lf 15281266961550)) (node (lf 17070621) (lf 28369254448) (lf 17070621) (lf 17070621)) (node (lf 108187) (lf 22294847526) (lf 108187) (lf 108187)) (lf 34291441343))) (node (node (node (lf 4758337233298133510) (lf 215355) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 61430955) (lf 23397948456) (lf 61430955) (lf 61430955)) (node (lf 8036632797480068) (lf 5780426305054732) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 33481411241) (lf 16798721298480) (lf 33481411241) (lf 33481411241))) (node (node (lf 27824824975) (lf 202101) (lf 27824824975) (lf 27824824975)) (node (lf 17064489) (lf 32260022326) (lf 17064489) (lf 17064489)) (node (lf 14919441995) (lf 6626088460504078) (lf 14919441995) (lf 14919441995)) (lf 29679153)) (node (node (lf 14592728181380) (lf 63014512) (lf 14592728181380) (lf 14592728181380)) (node (lf 33201942195) (lf 14521858017292) (lf 33201942195) (lf 33201942195)) (node (lf 42567) (lf 6626091413294116) (lf 42567) (lf 42567)) (lf 66974455)) (node (node (lf 13914661) (lf 33862776856) (lf 13914661) (lf 13914661)) (node (lf 8740695599) (lf 13081955302460) (lf 8740695599) (lf 8740695599)) (node (lf 65119) (lf 16789862903846) (lf 65119) (lf 65119)) (lf 31777345)))) (node (node (node (node (lf 71303) (lf 214297) (lf 71303) (lf 71303)) (node (lf 24607805063) (lf 33317483548) (lf 24607805063) (lf 24607805063)) (node (lf 34276212383) (lf 7328538151626760) (lf 34276212383) (lf 34276212383)) (node (lf 28627557) (lf 13079533875242) (lf 28627557) (lf 28627557))) (node (node (lf 7048439728771716) (lf 212301) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 16009741) (lf 24473267246) (lf 16009741) (lf 16009741)) (node (lf 28104298121) (lf 11426251951116) (lf 28104298121) (lf 28104298121)) (node (lf 32823915) (lf 13081949796408) (lf 32823915) (lf 32823915))) (node (node (lf 6581131785) (lf 217471) (lf 6581131785) (lf 6581131785)) (node (lf 92725) (lf 8739906291539008) (lf 92725) (lf 92725)) (node (lf 15187877453) (lf 6697969033705486) (lf 15187877453) (lf 15187877453)) (lf 64349875)) (node (node (lf 14955017) (lf 37778448) (lf 14955017) (lf 14955017)) (node (lf 8739121689) (lf 14523743364132) (lf 8739121689) (lf 8739121689)) (node (lf 23374409) (lf 16789594464292) (lf 23374409) (lf 23374409)) (lf 17144231350488))) (node (node (node (lf 39129733) (lf 200999) (lf 39129733) (lf 39129733)) (node (lf 14103629321) (lf 23395327006) (lf 14103629321) (lf 14103629321)) (node (lf 17068593) (lf 18268315656) (lf 17068593) (lf 17068593)) (node (lf 62771943) (lf 13080607614000) (lf 62771943) (lf 62771943))) (node (node (lf 20193805) (lf 221525) (lf 20193805) (lf 20193805)) (node (lf 14910508559) (lf 24474840116) (lf 14910508559) (lf 14910508559)) (node (lf 54368971) (lf 18818818060) (lf 54368971) (lf 54368971)) (node (lf 32409245359) (lf 13081961856060) (lf 32409245359) (lf 32409245359))) (node (node (lf 13380115) (lf 17480959458328) (lf 13380115) (lf 13380115)) (node (lf 5552520258781471764) (lf 34143796296) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32401363601) (lf 6626364143719444) (lf 32401363601) (lf 32401363601)) (lf 6705727163172169780)) (node (node (lf 21247108234) (lf 39860248) (lf 21247108234) (lf 21247108234)) (node (lf 8740173365) (lf 14525087119402) (lf 8740173365) (lf 8740173365)) (node (lf 63051) (lf 8597928093448228) (lf 63051) (lf 63051)) (lf 32828013))) (node (node (node (lf 52236935) (lf 212277) (lf 52236935) (lf 52236935)) (node (lf 22726396040) (lf 27690310686) (lf 22726396040) (lf 22726396040)) (node (lf 5840188786643076100) (lf 8597924335351816) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 6489413298765205544) (lf 25261275184) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 10611334667) (lf 202089) (lf 10611334667) (lf 10611334667)) (node (lf 13080233331854) (lf 32259498036) (lf 13080233331854) (lf 13080233331854)) (node (lf 5984586549879670796) (lf 8386818638116876) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 8953355324464302) (lf 8601373194116200) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 24333593235) (lf 14044996081728) (lf 24333593235) (lf 24333593235)) (node (lf 8470687283) (lf 8954176305952852) (lf 8470687283) (lf 8470687283)) (node (lf 6128138514200037396) (lf 12939141607444) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 32943483573)) (node (node (lf 17055261) (lf 39875608) (lf 17055261) (lf 17055261)) (node (lf 32799261) (lf 58513456) (lf 32799261) (lf 32799261)) (node (lf 8811378329097370) (lf 15965226033190) (lf 8811378329097370) (lf 8811378329097370)) (lf 17557083503806))) (node (node (node (lf 22722974343) (lf 209815) (lf 22722974343) (lf 22722974343)) (node (lf 12867109) (lf 24471694376) (lf 12867109) (lf 12867109)) (node (lf 19172871) (lf 10189287729164) (lf 19172871) (lf 19172871)) (node (lf 32407655081) (lf 12943168139314) (lf 32407655081) (lf 32407655081))) (node (node (lf 23529856647) (lf 211321) (lf 23529856647) (lf 23529856647)) (node (lf 29655601) (lf 50364474) (lf 29655601) (lf 29655601)) (node (lf 6020121941324106766) (lf 11701384664078) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 15195230769)) (node (node (lf 14429715) (lf 66160252) (lf 14429715) (lf 14429715)) (node (lf 16930540709030) (lf 28356669452) (lf 16930540709030) (lf 16930540709030)) (node (lf 6165082517612825622) (lf 8385310030842916) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 64874167)) (node (node (lf 24203315844) (lf 17063668104220) (lf 24203315844) (lf 24203315844)) (node (lf 17062723103) (lf 16792815713852) (lf 17062723103) (lf 17062723103)) (node (lf 114335) (lf 16377544497190) (lf 114335) (lf 114335)) (lf 203659)))) (node (node (node (node (lf 99979) (lf 215325) (lf 99979) (lf 99979)) (node (lf 15829951401606) (lf 53516316) (lf 15829951401606) (lf 15829951401606)) (node (lf 34275679903) (lf 6274106492733448) (lf 34275679903) (lf 34275679903)) (node (lf 30722629) (lf 16378081341482) (lf 30722629) (lf 30722629))) (node (node (lf 44898955) (lf 221517) (lf 44898955) (lf 44898955)) (node (lf 10559441248733196) (lf 25815449646) (lf 10559441248733196) (lf 10559441248733196)) (node (lf 31325522569) (lf 11701116228620) (lf 31325522569) (lf 31325522569)) (node (lf 6561611630829422668) (lf 16792815695928) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 10884489741) (lf 13420736819216) (lf 10884489741) (lf 10884489741)) (node (lf 15718443571) (lf 32262643776) (lf 15718443571) (lf 15718443571)) (node (lf 15187876425) (lf 16374323271694) (lf 15187876425) (lf 15187876425)) (lf 125557)) (node (node (lf 20574709896) (lf 26881331216) (lf 20574709896) (lf 20574709896)) (node (lf 16255314457) (lf 15972892200996) (lf 16255314457) (lf 16255314457)) (node (lf 23368217) (lf 7330603494040612) (lf 23368217) (lf 23368217)) (lf 33356411))) (node (node (node (lf 43326085) (lf 220457) (lf 43326085) (lf 43326085)) (node (lf 7661177353) (lf 12528166399006) (lf 7661177353) (lf 7661177353)) (node (lf 50691260) (lf 7330599735944200) (lf 50691260) (lf 50691260)) (node (lf 62770887) (lf 16791473513520) (lf 62770887) (lf 62770887))) (node (node (lf 27552717445) (lf 217431) (lf 27552717445) (lf 27552717445)) (node (lf 5444222897855679502) (lf 17066620908596) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 54367883) (lf 6697281570497548) (lf 54367883) (lf 54367883)) (node (lf 34288819919) (lf 8176268602279996) (lf 34288819919) (lf 34288819919))) (node (node (lf 47000211) (lf 32263430172) (lf 47000211) (lf 47000211)) (node (lf 25414690453) (lf 33339535436) (lf 25414690453) (lf 25414690453)) (node (lf 16520780026000) (lf 12251944214548) (lf 16520780026000) (lf 16520780026000)) (lf 34021435093)) (node (node (lf 8138255) (lf 7189177199251480) (lf 8138255) (lf 8138255)) (node (lf 16021045) (lf 15971283161130) (lf 16021045) (lf 16021045)) (node (lf 113363) (lf 11704603792422) (lf 113363) (lf 113363)) (lf 34022746332))) (node (node (node (lf 52252295) (lf 210231) (lf 52252295) (lf 52252295)) (node (lf 31182899336) (lf 33864349726) (lf 31182899336) (lf 31182899336)) (node (lf 28641168005) (lf 14311933124616) (lf 28641168005) (lf 28641168005)) (node (lf 32407670441) (lf 25529711664) (lf 32407670441) (lf 32407670441))) (node (node (lf 4866635141830415366) (lf 200045) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 12869161) (lf 47739958) (lf 12869161) (lf 12869161)) (node (lf 29717011085) (lf 10189554067470) (lf 29717011085) (lf 29717011085)) (lf 15195757161)) (node (node (lf 28628560517) (lf 52528712) (lf 28628560517) (lf 28628560517)) (node (lf 7395364375) (lf 33887942776) (lf 7395364375) (lf 7395364375)) (node (lf 8600134121530564) (lf 8598063384919060) (lf 8600134121530564) (lf 8600134121530564)) (lf 8742593090398388)) (node (node (lf 7614993) (lf 8738938850148376) (lf 7614993) (lf 7614993)) (node (lf 66158781) (lf 14317566861362) (lf 66158781) (lf 66158781)) (node (lf 32815693) (lf 12254361707558) (lf 32815693) (lf 32815693)) (lf 33356401))) (node (node (node (lf 27015844485) (lf 204101) (lf 27015844485) (lf 27015844485)) (node (lf 16012837) (lf 26887622696) (lf 16012837) (lf 16012837)) (node (lf 54365831) (lf 5992632050796556) (lf 54365831) (lf 54365831)) (node (lf 8460291869348008) (lf 23919095858) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 7259957204161670) (lf 199555) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 5480322201191731216) (lf 54041658) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 28105873039) (lf 12251138908174) (lf 28105873039) (lf 28105873039)) (lf 29676081)) (node (node (lf 41759383) (lf 10464695169040) (lf 41759383) (lf 41759383)) (node (lf 8668436843023510) (lf 15352397864974) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126681) (lf 6626366291203108) (lf 126681) (lf 126681)) (lf 127609)) (node (node (lf 30648912516) (lf 45636636) (lf 30648912516) (lf 30648912516)) (node (lf 8471207455) (lf 32804497516) (lf 8471207455) (lf 8471207455)) (node (lf 118501) (lf 13079533871146) (lf 118501) (lf 118501)) (lf 209815))))) (node (node (node (node (node (lf 9733) (lf 200975) (lf 9733) (lf 9733)) (node (lf 5299825134215644166) (lf 17066620905500) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062194719) (lf 7327988395808776) (lf 17062194719) (lf 17062194719)) (node (lf 124647) (lf 16790399770666) (lf 124647) (lf 124647))) (node (node (lf 27022140041) (lf 214345) (lf 27022140041) (lf 27022140041)) (node (lf 28595725) (lf 32256352296) (lf 28595725) (lf 28595725)) (node (lf 14114132489) (lf 6696319497816076) (lf 14114132489) (lf 14114132489)) (node (lf 29153899) (lf 8597929972496434) (lf 29153899) (lf 29153899))) (node (node (lf 4464141) (lf 215421) (lf 4464141) (lf 4464141)) (node (lf 24609384083) (lf 66649146) (lf 24609384083) (lf 24609384083)) (node (lf 8389164252632262) (lf 16786641674254) (lf 8389164252632262) (lf 8389164252632262)) (lf 32408981712)) (node (node (lf 41758343) (lf 22586347536) (lf 41758343) (lf 41758343)) (node (lf 8739122729) (lf 28358793236) (lf 8739122729) (lf 8739122729)) (node (lf 126687) (lf 22026412068) (lf 126687) (lf 126687)) (lf 31773241))) (node (node (node (lf 5509637) (lf 213279) (lf 5509637) (lf 5509637)) (node (lf 5513169417) (lf 65073180) (lf 5513169417) (lf 5513169417)) (node (lf 17480430476446) (lf 7329775102217224) (lf 17480430476446) (lf 17480430476446)) (node (lf 64342725) (lf 8597928898754602) (lf 64342725) (lf 64342725))) (node (node (lf 44906123) (lf 218447) (lf 44906123) (lf 44906123)) (node (lf 6589011471) (lf 27694505006) (lf 6589011471) (lf 6589011471)) (node (lf 8177095005538440) (lf 8596687921632268) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 17074804303) (lf 15970863194168) (lf 17074804303) (lf 17074804303))) (node (node (lf 28089589385) (lf 37783056) (lf 28089589385) (lf 28089589385)) (node (lf 8202250789) (lf 8883529998987328) (lf 8202250789) (lf 8202250789)) (node (lf 28105874065) (lf 11289886738452) (lf 28105874065) (lf 28105874065)) (lf 16271067733)) (node (node (lf 29031213192) (lf 33323806736) (lf 29031213192) (lf 29031213192)) (node (lf 5622748059043647512) (lf 29974093862) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 65385161) (lf 14315683868708) (lf 65385161) (lf 65385161)) (lf 66976507))) (node (node (node (lf 6907426824589445) (lf 219439) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14105727497) (lf 17475986551838) (lf 14105727497) (lf 14105727497)) (node (lf 38467) (lf 18281951240) (lf 38467) (lf 38467)) (node (lf 119401) (lf 28340272) (lf 119401) (lf 119401))) (node (node (lf 27417449604) (lf 215387) (lf 27417449604) (lf 27417449604)) (node (lf 25681548943) (lf 8879680097648692) (lf 25681548943) (lf 25681548943)) (node (lf 10891856397) (lf 18818822156) (lf 10891856397) (lf 10891856397)) (node (lf 32139746991) (lf 16380497287228) (lf 32139746991) (lf 32139746991))) (node (node (lf 11415071251) (lf 51207214) (lf 11415071251) (lf 11415071251)) (node (lf 25414683285) (lf 33340059726) (lf 25414683285) (lf 25414683285)) (node (lf 109267) (lf 15962810114068) (lf 109267) (lf 109267)) (lf 34022484661)) (node (node (lf 15277104901262) (lf 7049264343574552) (lf 15277104901262) (lf 15277104901262)) (node (lf 16793237021) (lf 21786672) (lf 16793237021) (lf 16793237021)) (node (lf 128735) (lf 11704619521062) (lf 128735) (lf 128735)) (lf 130687))) (node (node (node (lf 9808654857) (lf 198969) (lf 9808654857) (lf 9808654857)) (node (lf 7931188747) (lf 6767379195386920) (lf 7931188747) (lf 7931188747)) (node (lf 7473132551373956) (lf 9776970865676) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 32407669449) (lf 16383181627440) (lf 32407669449) (lf 32407669449))) (node (node (lf 23526186631) (lf 218023) (lf 23526186631) (lf 23526186631)) (node (lf 15179472425) (lf 8879680366084150) (lf 15179472425) (lf 15179472425)) (node (lf 15145852569740) (lf 11289081432078) (lf 15145852569740) (lf 15145852569740)) (lf 15195755089)) (node (node (lf 14592728181394) (lf 55674452) (lf 14592728181394) (lf 14592728181394)) (node (lf 5588619561848556566) (lf 29966229512) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 45651) (lf 5992772710976548) (lf 45651) (lf 45651)) (lf 33353271)) (node (node (lf 20003) (lf 8740313239693336) (lf 20003) (lf 20003)) (node (lf 8740697647) (lf 31197024312) (lf 8740697647) (lf 8740697647)) (node (lf 66435789) (lf 13078997004326) (lf 66435789) (lf 66435789)) (lf 32830065)))) (node (node (node (node (lf 71301) (lf 205077) (lf 71301) (lf 71301)) (node (lf 24606232199) (lf 17341768297500) (lf 24606232199) (lf 24606232199)) (node (lf 34276212407) (lf 5991532002289672) (lf 34276212407) (lf 34276212407)) (node (lf 124611) (lf 8386135469876266) (lf 124611) (lf 124611))) (node (node (lf 7048438653193348) (lf 203083) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 16015885) (lf 12392874928174) (lf 16015885) (lf 16015885)) (node (lf 5912387943877872648) (lf 11426236222476) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65918635) (lf 8600953629495346) (lf 65918635) (lf 65918635))) (node (node (lf 12853775) (lf 211867) (lf 12853775) (lf 12853775)) (node (lf 16654588274322) (lf 8458293873776704) (lf 16654588274322) (lf 16654588274322)) (node (lf 8389164117101710) (lf 12938336301070) (lf 8389164117101710) (lf 8389164117101710)) (lf 63295696)) (node (node (lf 6564361) (lf 12526287350800) (lf 6564361) (lf 6564361)) (node (lf 16255315497) (lf 15347303339044) (lf 16255315497) (lf 16255315497)) (node (lf 126615) (lf 15964957597732) (lf 126615) (lf 126615)) (lf 17144231350488))) (node (node (node (lf 9705989) (lf 207141) (lf 9705989) (lf 9705989)) (node (lf 14105727527) (lf 17350626701340) (lf 14105727527) (lf 14105727527)) (node (lf 17071665) (lf 6626362533106696) (lf 17071665) (lf 17071665)) (node (lf 29151847) (lf 16790399801386) (lf 29151847) (lf 29151847))) (node (node (lf 10342373899) (lf 214357) (lf 10342373899) (lf 10342373899)) (node (lf 6319525391) (lf 33331671086) (lf 6319525391) (lf 6319525391)) (node (lf 104011) (lf 13075507339276) (lf 104011) (lf 104011)) (node (lf 6597218146260130862) (lf 31972710456) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 27955371148) (lf 39863832) (lf 27955371148) (lf 27955371148)) (node (lf 15718443541) (lf 32264740936) (lf 15718443541) (lf 15718443541)) (node (lf 32401365705) (lf 11702187873300) (lf 32401365705) (lf 32401365705)) (lf 15729994293)) (node (node (lf 15482395) (lf 13764315330584) (lf 15482395) (lf 15482395)) (node (lf 5660817894048293914) (lf 22838800426) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 47691) (lf 16789594468388) (lf 47691) (lf 47691)) (lf 66975467))) (node (node (node (lf 10231303) (lf 203057) (lf 10231303) (lf 10231303)) (node (lf 31317118629) (lf 8879677144858654) (lf 31317118629) (lf 31317118629)) (node (lf 100933) (lf 8175711867140104) (lf 100933) (lf 100933)) (node (lf 16267907625) (lf 13494268229680) (lf 16267907625) (lf 16267907625))) (node (node (lf 10611335695) (lf 202083) (lf 10611335695) (lf 10611335695)) (node (lf 32128196263) (lf 27696077876) (lf 32128196263) (lf 32128196263)) (node (lf 5984022775292528652) (lf 7331287467587596) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 8953355324476622) (lf 16383181641808) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 11416119813) (lf 17068649934900) (lf 11416119813) (lf 11416119813)) (node (lf 16792832795796) (lf 33341632596) (lf 16792832795796) (lf 16792832795796)) (node (lf 109141) (lf 12251945788436) (lf 109141) (lf 109141)) (lf 34021427925)) (node (node (lf 7824008685366414) (lf 7190139271932952) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 16794286621) (lf 29979867184) (lf 16794286621) (lf 16794286621)) (node (lf 128715) (lf 12941557522470) (lf 128715) (lf 128715)) (lf 34290392767))) (node (node (node (lf 4758337233298133508) (lf 217403) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 31452649098) (lf 8948810281147432) (lf 31452649098) (lf 31452649098)) (node (lf 101959) (lf 5991532539160588) (lf 101959) (lf 101959)) (node (lf 31332864681) (lf 31972710448) (lf 31332864681) (lf 31332864681))) (node (node (lf 27829019279) (lf 205173) (lf 27829019279) (lf 27829019279)) (node (lf 12866065) (lf 33333768246) (lf 12866065) (lf 12866065)) (node (lf 14919441935) (lf 11426520386574) (lf 14919441935) (lf 14919441935)) (lf 15195742769)) (node (node (lf 77335) (lf 65073187) (lf 77335) (lf 77335)) (node (lf 25683644055) (lf 15346491738124) (lf 25683644055) (lf 25683644055)) (node (lf 42519) (lf 7329778860313636) (lf 42519) (lf 42519)) (lf 65400551)) (node (node (lf 5263726380768838660) (lf 34131213336) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8740695583) (lf 13081958448188) (lf 8740695583) (lf 8740695583)) (node (lf 48671) (lf 8175715893671974) (lf 48671) (lf 48671)) (lf 26404953579584)))) (node (node (node (node (lf 75399) (lf 217369) (lf 75399) (lf 75399)) (node (lf 12530342776454) (lf 33855403036) (lf 12530342776454) (lf 12530342776454)) (node (lf 25683648159) (lf 10188764489736) (lf 25683648159) (lf 25683648159)) (node (lf 30724709) (lf 13491852308522) (lf 30724709) (lf 30724709))) (node (node (lf 19668491) (lf 215373) (lf 19668491) (lf 19668491)) (node (lf 28604965) (lf 8738254608165934) (lf 28604965) (lf 28604965)) (node (lf 31327621829) (lf 8385306809617420) (lf 31327621829) (lf 31327621829)) (node (lf 32825965) (lf 13494268229688) (lf 32825965) (lf 32825965))) (node (node (lf 10876099081) (lf 219519) (lf 10876099081) (lf 10876099081)) (node (lf 8202250803) (lf 28504533056) (lf 8202250803) (lf 8202250803)) (node (lf 10892384785) (lf 6909075267811342) (lf 10892384785) (lf 10892384785)) (lf 64874163)) (node (node (lf 5047131659050690568) (lf 7190825392963600) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16257413685) (lf 28362960932) (lf 16257413685) (lf 16257413685)) (node (lf 31765077) (lf 12254093272100) (lf 31765077) (lf 31765077)) (lf 33484820696))) (node (node (node (lf 43324037) (lf 202023) (lf 43324037) (lf 43324037)) (node (lf 7663276581) (lf 8456227726056478) (lf 7663276581) (lf 7663276581)) (node (lf 33337) (lf 12937530990600) (lf 33337) (lf 33337)) (node (lf 64869095) (lf 15966836646960) (lf 64869095) (lf 64869095))) (node (node (lf 10342373893) (lf 210263) (lf 10342373893) (lf 10342373893)) (node (lf 5442533085787212814) (lf 8738255413472308) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 61709003) (lf 16374054805516) (lf 61709003) (lf 61709003)) (node (lf 34288819943) (lf 8386962519522364) (lf 34288819943) (lf 34288819943))) (node (node (lf 4938833749578622995) (lf 17948) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 5552520258378024980) (lf 27702369356) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 16520780028104) (lf 11702203601940) (lf 16520780028104) (lf 16520780028104)) (lf 34022484723)) (node (node (lf 7612941) (lf 17062862796824) (lf 7612941) (lf 7612941)) (node (lf 17070651) (lf 14526160865322) (lf 17070651) (lf 17070651)) (node (lf 63003) (lf 13078740630564) (lf 63003) (lf 63003)) (lf 6849877879488034876))) (node (node (node (lf 43851399) (lf 214325) (lf 43851399) (lf 43851399)) (node (lf 31182900388) (lf 28495620126) (lf 31182900388) (lf 31182900388)) (node (lf 5840189336398889988) (lf 7331424369671176) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 6489413298764681256) (lf 16380497262640) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 6316367367) (lf 207209) (lf 6316367367) (lf 6316367367)) (node (lf 16378768215182) (lf 33333243956) (lf 16378768215182) (lf 16378768215182)) (node (lf 5984586550283110412) (lf 7331424906542092) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 8953355323415726) (lf 16799526607980) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 28628560531) (lf 51216448) (lf 28628560531) (lf 28628560531)) (node (lf 7664854567) (lf 33348972656) (lf 7664854567) (lf 7664854567)) (node (lf 6128983214411523092) (lf 19892563988) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 8883537143515348)) (node (node (lf 8139281) (lf 17062862812184) (lf 8139281) (lf 8139281)) (node (lf 34007775925) (lf 32804497456) (lf 34007775925) (lf 34007775925)) (node (lf 24422989) (lf 22308479014) (lf 24422989) (lf 24422989)) (lf 17556546632894))) (node (node (node (lf 27017941639) (lf 222127) (lf 27017941639) (lf 27017941639)) (node (lf 16015915) (lf 44069928) (lf 16015915) (lf 16015915)) (node (lf 54366919) (lf 10189301360652) (lf 54366919) (lf 54366919)) (node (lf 33481396905) (lf 13080607617074) (lf 33481396905) (lf 33481396905))) (node (node (lf 27829026447) (lf 213369) (lf 27829026447) (lf 27829026447)) (node (lf 29647377) (lf 16518473613370) (lf 29647377) (lf 29647377)) (node (lf 6020685853485732878) (lf 6626363338413070) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 29678161)) (node (node (lf 14433815) (lf 66649123) (lf 14433815) (lf 14433815)) (node (lf 16930540709014) (lf 29967282188) (lf 16930540709014) (lf 16930540709014)) (node (lf 111315) (lf 11704335356964) (lf 111315) (lf 111315)) (lf 66973415)) (node (node (lf 30648914085) (lf 17338547059740) (lf 30648914085) (lf 30648914085)) (node (lf 8471211567) (lf 29985134672) (lf 8471211567) (lf 8471211567)) (node (lf 52837) (lf 12254897004586) (lf 52837) (lf 52837)) (lf 205711)))) (node (node (node (node (lf 99987) (lf 217373) (lf 99987) (lf 99987)) (node (lf 15829952974470) (lf 17344721098780) (lf 15829952974470) (lf 15829952974470)) (node (lf 13219822918814) (lf 6625950216243208) (lf 13219822918814) (lf 13219822918814)) (node (lf 30722597) (lf 16790399774762) (lf 30722597) (lf 30722597))) (node (node (lf 53287563) (lf 210255) (lf 53287563) (lf 53287563)) (node (lf 10562741395805196) (lf 8457466824130606) (lf 10562741395805196) (lf 10562741395805196)) (node (lf 31329723081) (lf 6626363069977612) (lf 31329723081) (lf 31329723081)) (node (lf 122479) (lf 13494536666168) (lf 122479) (lf 122479))) (node (node (lf 12853769) (lf 26210220048) (lf 12853769) (lf 12853769)) (node (lf 8201201189) (lf 33336389696) (lf 8201201189) (lf 8201201189)) (node (lf 10891858449) (lf 5992633124538388) (lf 10891858449) (lf 10891858449)) (lf 16807945813)) (node (node (lf 14863981684872) (lf 27418204176) (lf 14863981684872) (lf 14863981684872)) (node (lf 8739115545) (lf 28362987556) (lf 8739115545) (lf 8739115545)) (node (lf 31765017) (lf 12254106903588) (lf 31765017) (lf 31765017)) (lf 32831035))) (node (node (node (lf 51714693) (lf 211245) (lf 51714693) (lf 51714693)) (node (lf 14107824677) (lf 24469072926) (lf 14107824677) (lf 14107824677)) (node (lf 50691260) (lf 12937530994696) (lf 50691260) (lf 50691260)) (node (lf 62770855) (lf 25248690224) (lf 62770855) (lf 62770855))) (node (node (lf 19364385924) (lf 218455) (lf 19364385924) (lf 19364385924)) (node (lf 5444222897720151054) (lf 7472305203609652) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 8247326714725514) (lf 12250885678092) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 34288819887) (lf 13494278719548) (lf 34288819887) (lf 34288819887))) (node (node (lf 47001235) (lf 33874049052) (lf 47001235) (lf 47001235)) (node (lf 32932981427) (lf 33876408396) (lf 32932981427) (lf 32932981427)) (node (lf 16520779501712) (lf 19878928404) (lf 16520779501712) (lf 16520779501712)) (lf 34021435061)) (node (node (lf 16530959) (lf 7470652178059288) (lf 16530959) (lf 16530959)) (node (lf 8202775069) (lf 28364560426) (lf 8202775069) (lf 8202775069)) (node (lf 113355) (lf 11704605889574) (lf 113355) (lf 113355)) (lf 34022746300))) (node (node (node (lf 6977933276680327) (lf 213303) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 87595) (lf 34132786206) (lf 87595) (lf 87595)) (node (lf 30791801541) (lf 8388192490790920) (lf 30791801541) (lf 30791801541)) (node (lf 33481412297) (lf 16380765699120) (lf 33481412297) (lf 33481412297))) (node (node (lf 21378702987) (lf 203117) (lf 21378702987) (lf 21378702987)) (node (lf 17064495) (lf 17066889344054) (lf 17064495) (lf 17064495)) (node (lf 15146256012484) (lf 5851894829828110) (lf 15146256012484) (lf 15146256012484)) (lf 29679213)) (node (node (lf 28635902613) (lf 53577292) (lf 28635902613) (lf 28635902613)) (node (lf 5586648824694721558) (lf 34156379256) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 7755433910044820) (lf 15962811191316) (lf 7755433910044820) (lf 7755433910044820)) (lf 8883537139837108)) (node (node (lf 17054233) (lf 26883428376) (lf 17054233) (lf 17054233)) (node (lf 66157236) (lf 29977270322) (lf 66157236) (lf 66157236)) (node (lf 24418845) (lf 6626916315456550) (lf 24418845) (lf 24418845)) (lf 33356353))) (node (node (node (lf 22722974341) (lf 206149) (lf 22722974341) (lf 22722974341)) (node (lf 11291149) (lf 27424495656) (lf 11291149) (lf 11291149)) (node (lf 8106588688450694) (lf 11288797267980) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8741766846058664) (lf 16379155083314) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 7259959083474570) (lf 201607) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 91699) (lf 55617594) (lf 91699) (lf 91699)) (node (lf 28105870991) (lf 19073622030) (lf 28105870991) (lf 28105870991)) (lf 15194169905)) (node (node (lf 40185479) (lf 20438855696) (lf 40185479) (lf 40185479)) (node (lf 8739122741) (lf 29967833102) (lf 8739122741) (lf 8739122741)) (node (lf 111255) (lf 6696735035905060) (lf 111255) (lf 111255)) (lf 31780469)) (node (node (lf 85543) (lf 16516057685020) (lf 85543) (lf 85543)) (node (lf 17062196783) (lf 5005819820644360) (lf 17062196783) (lf 17062196783)) (node (lf 120549) (lf 13491852304426) (lf 120549) (lf 120549)) (lf 220075))))) (node (node (node (node (node (lf 17925) (lf 206095) (lf 17925) (lf 17925)) (node (lf 5299825683971458054) (lf 13218583964700) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062190623) (lf 5991119685426184) (lf 17062190623) (lf 17062190623)) (node (lf 118467) (lf 12254898578474) (lf 118467) (lf 118467))) (node (node (lf 27022144137) (lf 216393) (lf 27022144137) (lf 27022144137)) (node (lf 16015909) (lf 33330098216) (lf 16015909) (lf 16015909)) (node (lf 5912387943877872708) (lf 11288812996620) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65920747) (lf 13080619678770) (lf 65920747) (lf 65920747))) (node (node (lf 6581132813) (lf 217469) (lf 6581132813) (lf 6581132813)) (node (lf 32662973107) (lf 26893914176) (lf 32662973107) (lf 32662973107)) (node (lf 7825252091006094) (lf 12251140482062) (lf 7825252091006094) (lf 7825252091006094)) (lf 63298792)) (node (node (lf 48053911) (lf 23391656976) (lf 48053911) (lf 48053911)) (node (lf 8739122713) (lf 14522132745252) (lf 8739122713) (lf 8739122713)) (node (lf 114327) (lf 12941289087012) (lf 114327) (lf 114327)) (lf 6777679273082794040))) (node (node (node (lf 9703941) (lf 215327) (lf 9703941) (lf 9703941)) (node (lf 14103629349) (lf 66123804) (lf 14103629349) (lf 14103629349)) (node (lf 98881) (lf 8174200038640648) (lf 98881) (lf 98881)) (node (lf 64342693) (lf 13079545936938) (lf 64342693) (lf 64342693))) (node (node (lf 53302923) (lf 221519) (lf 53302923) (lf 53302923)) (node (lf 6589009423) (lf 8458428896812078) (lf 6589009423) (lf 6589009423)) (node (lf 8177644761352328) (lf 12250870472716) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17074802255) (lf 16795500060728) (lf 17074802255) (lf 17074802255))) (node (node (lf 28089588361) (lf 51191824) (lf 28089588361) (lf 28089588361)) (node (lf 15719494197) (lf 27432884296) (lf 15719494197) (lf 15719494197)) (node (lf 32401366729) (lf 8596276678510612) (lf 32401366729) (lf 32401366729)) (lf 16271059509)) (node (node (lf 79387) (lf 33860679696) (lf 79387) (lf 79387)) (node (lf 5624718383880622104) (lf 29974097958) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 56988313) (lf 15964957601828) (lf 56988313) (lf 56988313)) (lf 66451187))) (node (node (node (lf 3936775) (lf 220463) (lf 3936775) (lf 3936775)) (node (lf 14107824649) (lf 7472302250819614) (lf 14107824649) (lf 14107824649)) (node (lf 101059) (lf 16785836371976) (lf 101059) (lf 101059)) (node (lf 16270021193) (lf 31972683824) (lf 16270021193) (lf 16270021193))) (node (node (lf 27418237572) (lf 218459) (lf 27418237572) (lf 27418237572)) (node (lf 32128196267) (lf 26890768436) (lf 32128196267) (lf 32128196267)) (node (lf 14651005453) (lf 16374054809612) (lf 14651005453) (lf 14651005453)) (node (lf 34288291535) (lf 16792815720508) (lf 34288291535) (lf 34288291535))) (node (node (lf 11416119827) (lf 17480965225518) (lf 11416119827) (lf 11416119827)) (node (lf 32932981413) (lf 33876932686) (lf 32932981413) (lf 32932981413)) (node (lf 108227) (lf 19892559892) (lf 108227) (lf 108227)) (lf 33484557013)) (node (node (lf 15281266963606) (lf 24199063576) (lf 15281266963606) (lf 15281266963606)) (node (lf 8740170269) (lf 55341104) (lf 8740170269) (lf 8740170269)) (node (lf 108235) (lf 8385585177187366) (lf 108235) (lf 108235)) (lf 6885977045520137278))) (node (node (node (lf 4757210232804084740) (lf 210235) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31587128971) (lf 7048854174194728) (lf 31587128971) (lf 31587128971)) (node (lf 8036082504795268) (lf 6624438924614668) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 32407669417) (lf 31166877744) (lf 32407669417) (lf 32407669417))) (node (node (lf 27821153927) (lf 199029) (lf 27821153927) (lf 27821153927)) (node (lf 8737021457) (lf 27428165686) (lf 8737021457) (lf 8737021457)) (node (lf 15146256009356) (lf 8385169639098382) (lf 15146256009356) (lf 15146256009356)) (lf 15195755057)) (node (node (lf 7471476828873860) (lf 62971939) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 25683650215) (lf 29966233608) (lf 25683650215) (lf 25683650215)) (node (lf 61017) (lf 11429457447972) (lf 61017) (lf 61017)) (lf 31247927)) (node (node (lf 26147) (lf 32252157976) (lf 26147) (lf 26147)) (node (lf 8740697631) (lf 55367736) (lf 8740697631) (lf 8740697631)) (node (lf 33880910028) (lf 14315952304166) (lf 33880910028) (lf 33880910028)) (lf 32830017)))) (node (node (node (node (lf 75397) (lf 211225) (lf 75397) (lf 75397)) (node (lf 31052354215) (lf 25786610716) (lf 31052354215) (lf 31052354215)) (node (lf 25954180767) (lf 10188750858248) (lf 25954180767) (lf 25954180767)) (node (lf 16661580728514) (lf 8597241703982122) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 7048439726935172) (lf 209227) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 28604977) (lf 24204830766) (lf 28604977) (lf 28604977)) (node (lf 5912387943877871624) (lf 11426238319628) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61707947) (lf 16379155109938) (lf 61707947) (lf 61707947))) (node (node (lf 10884489743) (lf 213375) (lf 10884489743) (lf 10884489743)) (node (lf 32527967890) (lf 8739768852584512) (lf 32527967890) (lf 32527967890)) (node (lf 107089) (lf 15962004811790) (lf 107089) (lf 107089)) (lf 30729779)) (node (node (lf 14955029) (lf 24465402896) (lf 14955029) (lf 14955029)) (node (lf 16255315481) (lf 28362956836) (lf 16255315481) (lf 16255315481)) (node (lf 8670640303869078) (lf 22040043556) (lf 8670640303869078) (lf 8670640303869078)) (lf 33484826856))) (node (node (node (lf 18098693) (lf 208165) (lf 18098693) (lf 18098693)) (node (lf 7661178377) (lf 22590017566) (lf 7661178377) (lf 7661178377)) (node (lf 17070649) (lf 7330049980126216) (lf 17070649) (lf 17070649)) (node (lf 27577895) (lf 23905461296) (lf 27577895) (lf 27577895))) (node (node (lf 7610893) (lf 217429) (lf 7610893) (lf 7610893)) (node (lf 14910510631) (lf 33868544046) (lf 14910510631) (lf 14910510631)) (node (lf 20748875) (lf 13487825772556) (lf 20748875) (lf 20748875)) (node (lf 34288819947) (lf 32779589688) (lf 34288819947) (lf 34288819947))) (node (node (lf 27955371144) (lf 39880216) (lf 27955371144) (lf 27955371144)) (node (lf 15717386773) (lf 33338486856) (lf 15717386773) (lf 15717386773)) (node (lf 28105347729) (lf 6274520420209684) (lf 28105347729) (lf 28105347729)) (lf 6705727369736931380)) (node (node (lf 41760403) (lf 14039194286104) (lf 41760403) (lf 41760403)) (node (lf 5660817894048289818) (lf 28364533802) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 63069) (lf 12941301676068) (lf 63069) (lf 63069)) (lf 17488635880682))) (node (node (node (lf 37556871) (lf 197939) (lf 37556871) (lf 37556871)) (node (lf 31317118601) (lf 26885001246) (lf 31317118601) (lf 31317118601)) (node (lf 11428729413) (lf 12937543579656) (lf 11428729413) (lf 11428729413)) (node (lf 6489413298765219880) (lf 14318905096240) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 10615529999) (lf 207203) (lf 10615529999) (lf 10615529999)) (node (lf 32123997839) (lf 28501387316) (lf 32123997839) (lf 32123997839)) (node (lf 5984585725245949964) (lf 8175712404011020) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 8953355324476590) (lf 16386402867304) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 11422415381) (lf 51211318) (lf 11422415381) (lf 11422415381)) (node (lf 16791892478100) (lf 33878505556) (lf 16791892478100) (lf 16791892478100)) (node (lf 15725791765) (lf 12251959419924) (lf 15725791765) (lf 15725791765)) (lf 34021427893)) (node (node (lf 8141337) (lf 24467500056) (lf 8141337) (lf 8141337)) (node (lf 16017949) (lf 28369779760) (lf 16017949) (lf 16017949)) (node (lf 104091) (lf 13491315433510) (lf 104091) (lf 104091)) (lf 17557085609182))) (node (node (node (lf 20573393543) (lf 219451) (lf 20573393543) (lf 20573393543)) (node (lf 61429386) (lf 24203257896) (lf 61429386) (lf 61429386)) (node (lf 20746823) (lf 10189285632012) (lf 20746823) (lf 20746823)) (node (lf 33483510473) (lf 32779589680) (lf 33483510473) (lf 33483510473))) (node (node (lf 23529856651) (lf 209269) (lf 23529856651) (lf 23529856651)) (node (lf 29647401) (lf 33870641206) (lf 29647401) (lf 29647401)) (node (lf 14918915599) (lf 8385307078052878) (lf 14918915599) (lf 14918915599)) (lf 29678185)) (node (node (lf 8139287) (lf 65073219) (lf 8139287) (lf 8139287)) (node (lf 33201942183) (lf 14522663326732) (lf 33201942183) (lf 33201942183)) (node (lf 36375) (lf 8174203796737060) (lf 36375) (lf 36375)) (lf 65400503)) (node (node (lf 24337795717) (lf 13215362726940) (lf 24337795717) (lf 24337795717)) (node (lf 17062723127) (lf 29979891772) (lf 17062723127) (lf 17062723127)) (node (lf 114383) (lf 12941570111526) (lf 114383) (lf 114383)) (lf 199555)))) (node (node (node (node (lf 99975) (lf 211229) (lf 99975) (lf 99975)) (node (lf 15829952975015) (lf 50364444) (lf 15829952975015) (lf 15829952975015)) (node (lf 34275684015) (lf 5851894024521736) (lf 34275684015) (lf 34275684015)) (node (lf 27576901) (lf 15965762908202) (lf 27576901) (lf 27576901))) (node (node (lf 37558923) (lf 216397) (lf 37558923) (lf 37558923)) (node (lf 28592653) (lf 45642798) (lf 28592653) (lf 28592653)) (node (lf 28104297097) (lf 11701114131468) (lf 28104297097) (lf 28104297097)) (node (lf 29678157) (lf 15968178829368) (lf 29678157) (lf 29678157))) (node (node (lf 12853773) (lf 203137) (lf 12853773) (lf 12853773)) (node (lf 7664330277) (lf 8740318608402496) (lf 7664330277) (lf 7664330277)) (node (lf 15187877449) (lf 8175712672446478) (lf 15187877449) (lf 15187877449)) (lf 65922739)) (node (node (lf 20574972553) (lf 25807585296) (lf 20574972553) (lf 20574972553)) (node (lf 7664325145) (lf 29973573668) (lf 7664325145) (lf 7664325145)) (node (lf 23374361) (lf 6626916047021092) (lf 23374361) (lf 23374361)) (lf 33484296408))) (node (node (node (lf 51712645) (lf 207143) (lf 51712645) (lf 51712645)) (node (lf 6587435529) (lf 24200636446) (lf 6587435529) (lf 6587435529)) (node (lf 33329) (lf 14311925768200) (lf 33329) (lf 33329)) (node (lf 61198023) (lf 23919092784) (lf 61198023) (lf 61198023))) (node (node (lf 20199949) (lf 213335) (lf 20199949) (lf 20199949)) (node (lf 5444222897855681574) (lf 8949361647578164) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 53843595) (lf 16786373238796) (lf 53843595) (lf 53843595)) (node (lf 32409243343) (lf 8598068753628220) (lf 32409243343) (lf 32409243343))) (node (node (lf 39660179) (lf 34332) (lf 39660179) (lf 39660179)) (node (lf 5552520258781464596) (lf 28507678796) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 14390073069712) (lf 8385582761268244) (lf 14390073069712) (lf 14390073069712)) (lf 33484564181)) (node (node (lf 5119330265992800268) (lf 17337741752344) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 8740173341) (lf 14527771484202) (lf 8740173341) (lf 8740173341)) (node (lf 6237280849675981850) (lf 8599302482993188) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 34023008957))) (node (node (node (lf 52240007) (lf 219445) (lf 52240007) (lf 52240007)) (node (lf 15965644998792) (lf 32253730846) (lf 15965644998792) (lf 15965644998792)) (node (lf 5840189336935760900) (lf 7331836686534664) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 33483510503) (lf 16792815695920) (lf 33483510503) (lf 33483510503))) (node (node (lf 10611334663) (lf 209257) (lf 10611334663) (lf 10611334663)) (node (lf 16380782793870) (lf 33870116916) (lf 16380782793870) (lf 16380782793870)) (node (lf 28105348749) (lf 16374054836236) (lf 28105348749) (lf 28105348749)) (lf 8953285932850350)) (node (node (lf 28635900563) (lf 16518897262656) (lf 28635900563) (lf 28635900563)) (node (lf 7664848407) (lf 33885845616) (lf 7664848407) (lf 7664848407)) (node (lf 32940337813) (lf 16787446984724) (lf 32940337813) (lf 32940337813)) (lf 8883537143515316)) (node (node (lf 17055257) (lf 17337741767704) (lf 17055257) (lf 17055257)) (node (lf 50428596) (lf 12943174170674) (lf 50428596) (lf 50428596)) (node (lf 32815701) (lf 16377544466470) (lf 32815701) (lf 32815701)) (lf 8989227831901374))) (node (node (node (lf 20573393541) (lf 198981) (lf 20573393541) (lf 20573393541)) (node (lf 12867085) (lf 25813876776) (lf 12867085) (lf 12867085)) (node (lf 52792967) (lf 8595176093132812) (lf 52792967) (lf 52792967)) (node (lf 8742248285587656) (lf 14317562916914) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 6132957785691270) (lf 214393) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 15183667753) (lf 17343110479930) (lf 15183667753) (lf 15183667753)) (node (lf 6020685853485730830) (lf 8174475721856014) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 29678129)) (node (node (lf 14429703) (lf 66684542) (lf 14429703) (lf 14429703)) (node (lf 16929599868054) (lf 16795909023756) (lf 16929599868054) (lf 16929599868054)) (node (lf 114393) (lf 6274522567693348) (lf 114393) (lf 114393)) (lf 66973367)) (node (node (lf 30645766788) (lf 11979749609500) (lf 30645766788) (lf 30645766788)) (node (lf 8471211551) (lf 16385220598864) (lf 8471211551) (lf 8471211551)) (node (lf 58983) (lf 22831718442) (lf 58983) (lf 58983)) (lf 206083)))) (node (node (node (node (lf 13351210519684) (lf 218397) (lf 13351210519684) (lf 13351210519684)) (node (lf 86569) (lf 54041628) (lf 86569) (lf 86569)) (node (lf 17480567057582) (lf 8174062599686152) (lf 17480567057582) (lf 17480567057582)) (node (lf 64344805) (lf 6909079025907754) (lf 64344805) (lf 64344805))) (node (node (lf 40705675) (lf 213327) (lf 40705675) (lf 40705675)) (node (lf 10562741394229260) (lf 8879679292342318) (lf 10562741394229260) (lf 10562741394229260)) (node (lf 31327621769) (lf 6696731814679564) (lf 31327621769) (lf 31327621769)) (node (lf 17075330639) (lf 16380765699128) (lf 17075330639) (lf 17075330639))) (node (node (lf 10884489737) (lf 13426105548816) (lf 10884489737) (lf 10884489737)) (node (lf 7126927893) (lf 33873262656) (lf 7126927893) (lf 7126927893)) (node (lf 15187876369) (lf 11289871009812) (lf 15187876369) (lf 15187876369)) (lf 15733664309)) (node (node (lf 29031214228) (lf 27686640656) (lf 29031214228) (lf 29031214228)) (node (lf 16257413673) (lf 29973600292) (lf 16257413673) (lf 16257413673)) (node (lf 56994505) (lf 8597240898675748) (lf 56994505) (lf 56994505)) (lf 33355323))) (node (node (node (lf 43330181) (lf 216365) (lf 43330181) (lf 43330181)) (node (lf 14103628297) (lf 8949358694788126) (lf 14103628297) (lf 14103628297)) (node (lf 99006) (lf 13487288905736) (lf 99006) (lf 99006)) (node (lf 64868007) (lf 25517649968) (lf 64868007) (lf 64868007))) (node (node (lf 14038137640068) (lf 221527) (lf 14038137640068) (lf 14038137640068)) (node (lf 25681548967) (lf 25817022516) (lf 25681548967) (lf 25681548967)) (node (lf 105037) (lf 8597237677450252) (lf 105037) (lf 105037)) (node (lf 32409231023) (lf 14318912446524) (lf 32409231023) (lf 32409231023))) (node (node (lf 47003283) (lf 51199006) (lf 47003283) (lf 47003283)) (node (lf 24340417173) (lf 34144844876) (lf 24340417173) (lf 24340417173)) (node (lf 43603) (lf 12939141603348) (lf 43603) (lf 43603)) (lf 32947153589)) (node (node (lf 5155429569463331854) (lf 22588444696) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16793237045) (lf 16795916888106) (lf 16793237045) (lf 16793237045)) (node (lf 128733) (lf 6626366559638566) (lf 128733) (lf 128733)) (lf 17419646122172))) (node (node (node (lf 70153) (lf 214327) (lf 70153) (lf 70153)) (node (lf 15490603) (lf 6345166727175208) (lf 15490603) (lf 15490603)) (node (lf 28642216581) (lf 8599298724896776) (lf 28642216581) (lf 28642216581)) (node (lf 33481412265) (lf 26335021104) (lf 33481412265) (lf 33481412265))) (node (node (lf 23526186635) (lf 205711) (lf 23526186635) (lf 23526186635)) (node (lf 12869137) (lf 17479207777334) (lf 12869137) (lf 12869137)) (node (lf 7754883078391948) (lf 5992632319232014) (lf 7754883078391948) (lf 7754883078391948)) (lf 15195757137)) (node (node (lf 28635900549) (lf 16520106008652) (lf 28635900549) (lf 28635900549)) (node (lf 5588619561984091174) (lf 34157427836) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 8600134121530516) (lf 8389843368857620) (lf 8600134121530516) (lf 8600134121530516)) (lf 126583)) (node (node (lf 17054225) (lf 27420301336) (lf 17054225) (lf 17054225)) (node (lf 33873296052) (lf 16795918985266) (lf 33873296052) (lf 33873296052)) (node (lf 32815645) (lf 6697285060158502) (lf 32815645) (lf 32815645)) (lf 33354353))) (node (node (node (lf 27017941637) (lf 209221) (lf 27017941637) (lf 27017941637)) (node (lf 28595749) (lf 27692932136) (lf 28595749) (lf 28595749)) (node (lf 102985) (lf 6274107029604364) (lf 102985) (lf 102985)) (node (lf 8742248285573288) (lf 16791473516594) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 7259959083474566) (lf 211325) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 7933291059) (lf 62971962) (lf 7933291059) (lf 7933291059)) (node (lf 32132931215) (lf 12938336296974) (lf 32132931215) (lf 32132931215)) (lf 29663793)) (node (node (lf 48050839) (lf 8454714018508816) (lf 48050839) (lf 48050839)) (node (lf 7664855593) (lf 15346493835284) (lf 7664855593) (lf 7664855593)) (node (lf 108231) (lf 11704351085604) (lf 108231) (lf 108231)) (lf 31779433)) (node (node (lf 7394316839) (lf 17340694551580) (lf 7394316839) (lf 7394316839)) (node (lf 17062196767) (lf 9638992943112) (lf 17062196767) (lf 17062196767)) (node (lf 124645) (lf 15965762904106) (lf 124645) (lf 124645)) (lf 198921))))) (node (node (node (node (node (lf 4650039322884967428) (lf 212243) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 24607806119) (lf 47737884) (lf 24607806119) (lf 24607806119)) (node (lf 25954184879) (lf 9776431897608) (lf 25954184879) (lf 25954184879)) (node (lf 124651) (lf 6626916852327466) (lf 124651) (lf 124651))) (node (node (lf 5921439234722948) (lf 221513) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 12864013) (lf 33866971176) (lf 12864013) (lf 12864013)) (node (lf 5911824443228325896) (lf 8385169370662924) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62772939) (lf 15966837723186) (lf 62772939) (lf 62772939))) (node (node (lf 4464137) (lf 219517) (lf 4464137) (lf 4464137)) (node (lf 24474904210) (lf 8739493974675520) (lf 24474904210) (lf 24474904210)) (node (lf 8389164252632206) (lf 6626913094231054) (lf 8389164252632206) (lf 8389164252632206)) (lf 63298768)) (node (node (lf 48049799) (lf 8456225847008272) (lf 48049799) (lf 48049799)) (node (lf 16257413687) (lf 15346766466084) (lf 16257413687) (lf 16257413687)) (node (lf 126663) (lf 13078728564772) (lf 126663) (lf 126663)) (lf 33485089513))) (node (node (node (lf 18092549) (lf 217375) (lf 18092549) (lf 18092549)) (node (lf 7663276583) (lf 66649116) (lf 7663276583) (lf 7663276583)) (node (lf 17071677) (lf 11700577260552) (lf 17071677) (lf 17071677)) (node (lf 60132005) (lf 13491862800426) (lf 60132005) (lf 60132005))) (node (node (lf 7118946179815563) (lf 211285) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14911036967) (lf 28499814446) (lf 14911036967) (lf 14911036967)) (node (lf 8177645701663880) (lf 18805186572) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 17074789935) (lf 31166877752) (lf 17074789935) (lf 17074789935))) (node (node (lf 19498866824) (lf 13421544225816) (lf 19498866824) (lf 19498866824)) (node (lf 7664323093) (lf 27701320776) (lf 7664323093) (lf 7664323093)) (node (lf 28105872017) (lf 11427309964308) (lf 28105872017) (lf 28105872017)) (lf 16807938645)) (node (node (lf 8141339) (lf 34129116176) (lf 8141339) (lf 8141339)) (node (lf 5658706694147429402) (lf 28364529706) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 65385113) (lf 22040047652) (lf 65385113) (lf 65385113)) (lf 66451179))) (node (node (node (lf 10228231) (lf 198961) (lf 10228231) (lf 10228231)) (node (lf 5335924988247821320) (lf 25811255326) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 102083) (lf 6909074462504968) (lf 102083) (lf 102083)) (node (lf 16270021161) (lf 32779563056) (lf 16270021161) (lf 16270021161))) (node (node (lf 73231) (lf 207763) (lf 73231) (lf 73231)) (node (lf 32123999887) (lf 27427641396) (lf 32123999887) (lf 32123999887)) (node (lf 14649952781) (lf 16786373242892) (lf 14649952781) (lf 14649952781)) (node (lf 34288291503) (lf 15970864255056) (lf 34288291503) (lf 34288291503))) (node (node (lf 11416121877) (lf 14594748753972) (lf 11416121877) (lf 11416121877)) (node (lf 32932981397) (lf 34145369166) (lf 32932981397) (lf 32932981397)) (node (lf 124627) (lf 16375128547348) (lf 124627) (lf 124627)) (lf 33484556981)) (node (node (lf 15281266963598) (lf 8738114216421400) (lf 15281266963598) (lf 15281266963598)) (node (lf 16794286645) (lf 58486832) (lf 16794286645) (lf 16794286645)) (node (lf 128723) (lf 12254360133670) (lf 128723) (lf 128723)) (lf 34291445439))) (node (node (node (lf 4758337232222555140) (lf 212283) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 45700746) (lf 7259960408300584) (lf 45700746) (lf 45700746)) (node (lf 8036632260609156) (lf 8383657542163468) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 33481411273) (lf 16386402865200) (lf 33481411273) (lf 33481411273))) (node (node (lf 23529857679) (lf 200053) (lf 23529857679) (lf 23529857679)) (node (lf 15183667759) (lf 28501911606) (lf 15183667759) (lf 15183667759)) (node (lf 106063) (lf 5992769758186510) (lf 106063) (lf 106063)) (lf 29679185)) (node (node (lf 14592727393412) (lf 62971971) (lf 14592727393412) (lf 14592727393412)) (node (lf 25683650199) (lf 14519710525452) (lf 25683650199) (lf 25683650199)) (node (lf 45591) (lf 11429459545124) (lf 45591) (lf 45591)) (lf 65400563)) (node (node (lf 84517) (lf 33325903896) (lf 84517) (lf 84517)) (node (lf 17062723131) (lf 58513464) (lf 17062723131) (lf 17062723131)) (node (lf 48719) (lf 15965226037286) (lf 48719) (lf 48719)) (lf 32825921)))) (node (node (node (node (lf 99973) (lf 213273) (lf 99973) (lf 99973)) (node (lf 31048683143) (lf 29724) (lf 31048683143) (lf 31048683143)) (node (lf 34276212399) (lf 6624850704607240) (lf 34276212399) (lf 34276212399)) (node (lf 117349) (lf 12942094397482) (lf 117349) (lf 117349))) (node (node (lf 7048439728771718) (lf 211277) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 28598797) (lf 12530313882670) (lf 28598797) (lf 28598797)) (node (lf 31325523653) (lf 6626088192068620) (lf 31325523653) (lf 31325523653)) (node (lf 17211874710698) (lf 16791473543218) (lf 17211874710698) (lf 17211874710698))) (node (node (lf 4463113) (lf 215423) (lf 4463113) (lf 4463113)) (node (lf 32528492178) (lf 27699223616) (lf 32528492178) (lf 32528492178)) (node (lf 10892384841) (lf 16374323245070) (lf 10892384841) (lf 10892384841)) (lf 64875251)) (node (node (lf 7656974857) (lf 8738250581634064) (lf 7656974857) (lf 7656974857)) (node (lf 8739121705) (lf 29973569572) (lf 8739121705) (lf 8739121705)) (node (lf 111193) (lf 16377276031012) (lf 111193) (lf 111193)) (lf 33484826840))) (node (node (node (lf 37032581) (lf 197927) (lf 37032581) (lf 37032581)) (node (lf 14107824679) (lf 8878027877404702) (lf 14107824679) (lf 14107824679)) (node (lf 17070641) (lf 12250333601800) (lf 17070641) (lf 17070641)) (node (lf 29150759) (lf 12943168136240) (lf 29150759) (lf 29150759))) (node (node (lf 10342375949) (lf 218453) (lf 10342375949) (lf 10342375949)) (node (lf 14910510607) (lf 34136980526) (lf 14910510607) (lf 14910510607)) (node (lf 5948486421909898250) (lf 14312462639116) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 32409245391) (lf 8175856285416508) (lf 32409245391) (lf 32409245391))) (node (node (lf 27955370120) (lf 51195928) (lf 27955370120) (lf 27955370120)) (node (lf 5550549658663143444) (lf 33875359816) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 32401365649) (lf 11702189970452) (lf 32401365649) (lf 32401365649)) (lf 6705586425683814452)) (node (node (lf 41760395) (lf 14588952197144) (lf 41760395) (lf 41760395)) (node (lf 96829) (lf 22841946154) (lf 96829) (lf 96829)) (node (lf 63059) (lf 8386821859342372) (lf 63059) (lf 63059)) (lf 129661))) (node (node (node (lf 43848327) (lf 211253) (lf 43848327) (lf 43848327)) (node (lf 31317117577) (lf 27421874206) (lf 31317117577) (lf 31317117577)) (node (lf 10353936901) (lf 8386818101245960) (lf 10353936901) (lf 10353936901)) (node (lf 6489131342348980264) (lf 15968178829360) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 6316367371) (lf 201065) (lf 6316367371) (lf 6316367371)) (node (lf 32128196239) (lf 8740316997789748) (lf 32128196239) (lf 32128196239)) (node (lf 5984586550283113484) (lf 12938080450572) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 8460704723606702) (lf 16798721300584) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 4974933052512019460) (lf 99898) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 93751) (lf 34146942036) (lf 93751) (lf 93751)) (node (lf 6128983214411523140) (lf 8597238751192084) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 34021419701)) (node (node (lf 8141329) (lf 8738251655375896) (lf 8141329) (lf 8141329)) (node (lf 16793233949) (lf 31197024304) (lf 16793233949) (lf 16793233949)) (node (lf 128667) (lf 14315952300070) (lf 128667) (lf 128667)) (lf 17557085600958))) (node (node (node (lf 22720877191) (lf 220475) (lf 22720877191) (lf 22720877191)) (node (lf 31452649098) (lf 12529508576296) (lf 31452649098) (lf 31452649098)) (node (lf 27038279) (lf 6273007517968396) (lf 27038279) (lf 27038279)) (node (lf 33483510441) (lf 16799526607920) (lf 33483510441) (lf 33483510441))) (node (node (lf 27824823947) (lf 203659) (lf 27824823947) (lf 27824823947)) (node (lf 17064465) (lf 34139077686) (lf 17064465) (lf 17064465)) (node (lf 6020685853485732934) (lf 11701382566926) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 15195230801)) (node (node (lf 14430743) (lf 65111672) (lf 14430743) (lf 14430743)) (node (lf 13081309170838) (lf 18812268556) (lf 13081309170838) (lf 13081309170838)) (node (lf 60951) (lf 11429473176612) (lf 60951) (lf 60951)) (lf 66973427)) (node (node (lf 30783394469) (lf 41434140) (lf 30783394469) (lf 30783394469)) (node (lf 17062723119) (lf 16792815707708) (lf 17062723119) (lf 17062723119)) (node (lf 130783) (lf 8177090283216934) (lf 130783) (lf 130783)) (lf 201607)))) (node (node (node (node (lf 75403) (lf 212253) (lf 75403) (lf 75403)) (node (lf 15828877659782) (lf 52465692) (lf 15828877659782) (lf 15828877659782)) (node (lf 34275683999) (lf 11288260397064) (lf 34275683999) (lf 34275683999)) (node (lf 30726757) (lf 22845354026) (lf 30726757) (lf 30726757))) (node (node (lf 40704651) (lf 218445) (lf 40704651) (lf 40704651)) (node (lf 28604941) (lf 17065815602222) (lf 28604941) (lf 28604941)) (node (lf 31329718981) (lf 6274519346467852) (lf 31329718981) (lf 31329718981)) (node (lf 32823885) (lf 25261275192) (lf 32823885) (lf 32823885))) (node (node (lf 21242381) (lf 209281) (lf 21242381) (lf 21242381)) (node (lf 7664330261) (lf 8881056097806400) (lf 7664330261) (lf 7664330261)) (node (lf 10892382737) (lf 12938348886030) (lf 10892382737) (lf 10892382737)) (lf 8813030826419378)) (node (node (lf 29165431433) (lf 8738937776406544) (lf 29165431433) (lf 29165431433)) (node (lf 16255314473) (lf 15349719267364) (lf 16255314473) (lf 16255314473)) (node (lf 31765065) (lf 6697284791723044) (lf 31765065) (lf 31765065)) (lf 128635))) (node (node (node (lf 39131781) (lf 208167) (lf 39131781) (lf 39131781)) (node (lf 14105727525) (lf 8949221255833630) (lf 14105727525) (lf 14105727525)) (node (lf 50691260) (lf 15961199501320) (lf 50691260) (lf 50691260)) (node (lf 61197991) (lf 16379155080240) (lf 61197991) (lf 61197991))) (node (node (lf 27552717451) (lf 214359) (lf 27552717451) (lf 27552717451)) (node (lf 5444222897855681550) (lf 47215668) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 61710027) (lf 12250872046604) (lf 61710027) (lf 61710027)) (node (lf 32409243311) (lf 7331843665856572) (lf 32409243311) (lf 32409243311))) (node (node (lf 40708755) (lf 99868) (lf 40708755) (lf 40708755)) (node (lf 25414690469) (lf 32265789516) (lf 25414690469) (lf 25414690469)) (node (lf 16520780028048) (lf 8596688995374100) (lf 16520780028048) (lf 16520780028048)) (lf 33484564149)) (node (node (lf 81439) (lf 21246262296) (lf 81439) (lf 81439)) (node (lf 16794286651) (lf 15352405205034) (lf 16794286651) (lf 16794286651)) (node (lf 114397) (lf 16789594495012) (lf 114397) (lf 114397)) (lf 34021423805))) (node (node (node (lf 43855495) (lf 220469) (lf 43855495) (lf 43855495)) (node (lf 31182900360) (lf 33327476766) (lf 31182900360) (lf 31182900360)) (node (lf 28642218693) (lf 8177086256685064) (lf 28642218693) (lf 28642218693)) (node (lf 32407670473) (lf 15968447265840) (lf 32407670473) (lf 32407670473))) (node (node (lf 10615537167) (lf 199021) (lf 10615537167) (lf 10615537167)) (node (lf 16380782791822) (lf 34138553396) (lf 16380782791822) (lf 16380782791822)) (node (lf 28105345677) (lf 16786373269516) (lf 28105345677) (lf 28105345677)) (lf 123505)) (node (node (lf 24333593221) (lf 17480969944128) (lf 24333593221) (lf 24333593221)) (node (lf 15986880039) (lf 34154282096) (lf 15986880039) (lf 15986880039)) (node (lf 32939281045) (lf 8386957150813204) (lf 32939281045) (lf 32939281045)) (lf 8883537143507124)) (node (node (lf 17055249) (lf 25809682456) (lf 17055249) (lf 17055249)) (node (lf 33873296052) (lf 12943177316402) (lf 33873296052) (lf 33873296052)) (node (lf 24422941) (lf 16789862899750) (lf 24422941) (lf 24422941)) (lf 33356409))) (node (node (node (lf 22720877189) (lf 200005) (lf 22720877189) (lf 22720877189)) (node (lf 28598827) (lf 8457466018824232) (lf 28598827) (lf 28598827)) (node (lf 60661447) (lf 5851894561392652) (lf 60661447) (lf 60661447)) (node (lf 8742248285587624) (lf 15966836650034) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 7258857692533894) (lf 215971) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 15183667729) (lf 53516346) (lf 15183667729) (lf 15183667729)) (node (lf 32132931275) (lf 8385581955961870) (lf 32132931275) (lf 32132931275)) (lf 15195218481)) (node (node (lf 40185491) (lf 17349571573872) (lf 40185491) (lf 40185491)) (node (lf 16930540702870) (lf 14522663851022) (lf 16930540702870) (lf 16930540702870)) (node (lf 111303) (lf 11704337454116) (lf 111303) (lf 111303)) (lf 64868023)) (node (node (lf 15692244011652) (lf 44060700) (lf 15692244011652) (lf 15692244011652)) (node (lf 17062196791) (lf 32002333804) (lf 17062196791) (lf 17062196791)) (node (lf 6381115388755739682) (lf 12942094393386) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 208131)))) (node (node (node (node (lf 68101) (lf 220445) (lf 68101) (lf 68101)) (node (lf 6587436581) (lf 55617564) (lf 6587436581) (lf 6587436581)) (node (lf 17480567057566) (lf 11425699351560) (lf 17480567057566) (lf 17480567057566)) (node (lf 61196997) (lf 8175716430542890) (lf 61196997) (lf 61196997))) (node (node (lf 44899979) (lf 215375) (lf 44899979) (lf 44899979)) (node (lf 89647) (lf 26889195566) (lf 89647) (lf 89647)) (node (lf 31329718921) (lf 6907838048785420) (lf 31329718921) (lf 31329718921)) (node (lf 17075330607) (lf 16793084132408) (lf 17075330607) (lf 17075330607))) (node (node (lf 19499129481) (lf 14044983498768) (lf 19499129481) (lf 19499129481)) (node (lf 15717393957) (lf 34141699136) (lf 15717393957) (lf 15717393957)) (node (lf 15187874321) (lf 6274108103346196) (lf 15187874321) (lf 15187874321)) (lf 16808995413)) (node (node (lf 14863981684872) (lf 28491950096) (lf 14863981684872) (lf 14863981684872)) (node (lf 16257413657) (lf 16795915315236) (lf 16257413657) (lf 16257413657)) (node (lf 65385173) (lf 12941289091108) (lf 65385173) (lf 65385173)) (lf 32302651))) (node (node (node (lf 51718789) (lf 219437) (lf 51718789) (lf 51718789)) (node (lf 7663276553) (lf 14589757518878) (lf 7663276553) (lf 7663276553)) (node (lf 99004) (lf 14311925772296) (lf 99004) (lf 99004)) (node (lf 60657319) (lf 27938287664) (lf 60657319) (lf 60657319))) (node (node (lf 14038137640068) (lf 210267) (lf 14038137640068) (lf 14038137640068)) (node (lf 23533014671) (lf 8457467629436980) (lf 23533014671) (lf 23533014671)) (node (lf 14649955853) (lf 12938067865612) (lf 14649955853) (lf 14649955853)) (node (lf 34288293583) (lf 15968179900476) (lf 34288293583) (lf 34288293583))) (node (node (lf 7400970914441363) (lf 51204136) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32930883237) (lf 28508203086) (lf 32930883237) (lf 32930883237)) (node (lf 58963) (lf 13076581081108) (lf 58963) (lf 58963)) (lf 34022484709)) (node (node (lf 25677346447) (lf 6415533324393496) (lf 25677346447) (lf 25677346447)) (node (lf 16021021) (lf 28366627888) (lf 16021021) (lf 16021021)) (node (lf 113307) (lf 6696735304340518) (lf 113307) (lf 113307)) (lf 34022734012))) (node (node (node (lf 5509489161) (lf 217399) (lf 5509489161) (lf 5509489161)) (node (lf 15488523) (lf 6415535471877160) (lf 15488523) (lf 15488523)) (node (lf 30791797381) (lf 5850382732893196) (lf 30791797381) (lf 30791797381)) (node (lf 31333388969) (lf 15970863194160) (lf 31333388969) (lf 31333388969))) (node (node (lf 27821153931) (lf 209263) (lf 27821153931) (lf 27821153931)) (node (lf 29647407) (lf 25817546806) (lf 29647407) (lf 29647407)) (node (lf 14321218848908) (lf 11289065703438) (lf 14321218848908) (lf 14321218848908)) (lf 15195757105)) (node (node (lf 12389946041476) (lf 17344739735628) (lf 12389946041476) (lf 12389946041476)) (node (lf 5588619561984091158) (lf 15346490689544) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 8599858840176788) (lf 16375128578068) (lf 8599858840176788) (lf 8599858840176788)) (lf 33354359)) (node (node (lf 17052177) (lf 27688737816) (lf 17052177) (lf 17052177)) (node (lf 97855) (lf 29979867192) (lf 97855) (lf 97855)) (node (lf 58043085) (lf 7330603762476070) (lf 58043085) (lf 58043085)) (lf 33354305))) (node (node (node (lf 22722978441) (lf 211273) (lf 22722978441) (lf 22722978441)) (node (lf 16012813) (lf 28498241576) (lf 16012813) (lf 16012813)) (node (lf 14114132549) (lf 11288799365132) (lf 14114132549) (lf 14114132549)) (node (lf 8742248285049000) (lf 6697973865543730) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 7259959083209862) (lf 212349) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 15450533427) (lf 65073210) (lf 15450533427) (lf 15450533427)) (node (lf 32132404879) (lf 15962004807694) (lf 32132404879) (lf 32132404879)) (lf 6633282059200667696)) (node (node (lf 41758355) (lf 37763088) (lf 41758355) (lf 41758355)) (node (lf 7664855577) (lf 14522665423892) (lf 7664855577) (lf 7664855577)) (node (lf 126675) (lf 8596691142857764) (lf 126675) (lf 126675)) (lf 31779385)) (node (node (lf 7394315783) (lf 24174422044) (lf 7394315783) (lf 7394315783)) (node (lf 8470158879) (lf 9638995040264) (lf 8470158879) (lf 8470158879)) (node (lf 117443) (lf 22845349930) (lf 117443) (lf 117443)) (lf 206089))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5e870d0833a0189e857b4c6be7b3c7567b2d0b67b1d2024335ec329e889a2a750b348590b17afcd827ad5ebb236916748591662b85eb73b78ee63065eb3488914347191417abca5e2705eab3d18f9d3dece9e2f08f79570cec21c095c17a9c7a621f5ea317e83452aec2b62ae5e9f76c80397a6ca522845e973b68f1d7a4ccc23069e8f3d38f717a2cc420f95e872f888127a1809a0e45e872f8881278691ce0d680397a0cbc22ae50bb47b90b9408d1ee4085e7f3b58ece3065e7b35c8a0579dcbde2088f9e2e7838979ccf563d48c1979bc06e0af802e0615e6b2a38f5238b5e672a18bbe2ae5e632a18ab92acc8ae2ac5e5f291896226e5e5b2a18ab1795c27218341232f7883235d8fa5047c11e004812161accc261a5e533608d8e3065e4f39b8e8e3065e473b48bde3998e7e3d19e45792c5fa73f5e473e69e373568d663065e232d38339786cbe2204830a0e2585b2d39859771c35e06d838576dcb463368f25484d21648458bb2f18f7d47fd20247f58b717e866162cc91a454d152629d202440587f2d3987d455d1ee4555893480921961fc2f20ce58733188f9961aced22f78caa3068f563568f99616c2fa0ce58472a18e8a77b8c19608ce6639f8c19414d192414502f480902d601c2fa3ba86e5477ced2476ce92474cb3e3c751cf0d78389472cbbe22b8ab546dc13231fc5823694c7b31f8c7a2c651b33ba8f9d398cc7e39851af303827a18651a3027842d467c06e06150f701b9db205d509331b9091062c1462e841830608016062509b2d18b19425cb4e0cf50930298435404cb160cf4ff33118ea93f8c2721a09da53f7cb463398f213f6d18e43d48eb23a8039229c8822a688a53cacc3a33c4f1b01f8aae0b34e6302c843134cce221844c57165843530bcff24764c1f3c68af23ca48ab31d80a677146a330386190a7cd1213440533008435001d86a00198b213b985a2fd851e601800b04c84d9001d86a001989214698b1001d86a47c98220a78006002803e01483f260198b213b985a1a298ba19b9872386987e22a843a788986a04c8176061820225e98b21368d0234498b676d84ce14f8e6230785f24238fda42686021a886a6629857a611429f47c982261a98b214784ee601985a01c81320fc8176061820225e866e61c82621a298ba38683ca62c8c2e61f813222a843a788986a0a784da3408d1262d9db6133853e3988c1e17c908e42490963f68fde3f8909a46c91a21808d321a98e3e3154c1f38683ca30b884a1ec8f5e34c8e5a46b870e3074e631a298ba19b987238683ca61f88aa10e9e2261a91ca4738fda3f7909a424919e18085f21a9870e315cc56611429f25e8e1a62c8c2e04c88aa10e9e2261a84da3408d1276d84ce14f829e17c884a1ec8f5e3988d3247491de46d429f0988e1a0f2908e4248fda3f7909a40491ce0a758ab78685f147cc07a1a183f13f9cb3a2ae4c1f3f6909a18048ab61a88aa78d83e922ade0262a8882788986a3078c4a62c98ba14784ee1469806616989201c9e4204c868619b982261c987e0618a9a016897a3f988a93e0d1f24264f773dd8b7a3e048d322288d1475c0b22c651bb3188cf143ccc6233b50eb43c91ba475501700584d93f9c26238683ca43a90f23f68fe64269016475829f1808e5e1c6829d790c0720f85e3f029842d78ec42610a802230084dd78ac0260b35e23188987e78a987276898ba1959e21417d1f24175e23608807a09c9e2178dc07262c851e6015e330208c4e0fb50673f8906578bc0720fc5e2b188862e18c982262e9e2701e8a0331283f102ac88e02a8a0231c88f5788c3f2787cbfa1865e1b41791f24235e170c386ed784d09a47c90c5783c66e62b5e0b222808231388c9781c88a0208c4e23349cb0be8b420d049bf2728b7626f5e030208c4e0fa5dff01c817577ecd1a05284d9769ce221865da33128e22186801a0fc51973f891962fb58af18386120068bfa0fc4c57125868a62b98ba3728c263158c99750c98e5865043485904107ecae241291ee45b41f707d802207e510b4429da133fccfe2408f06750510b4428db67675da34429da1622c08e3168405442cdda3709da533fcf063be988933ed1c6442492f33f8bf233e491f24b891e2c65df73448d9d6e6cd161355b836e085561529bf56e0db9a1519b8177cddca0e589530d78039251c9522bb894577bcd0e3428ba1329cb4a0d04ca348091512f9cca62f98ca1053c35e0535deb45591ee40c49972568995451c9722854ff73fd9145779c8e62845de325889b5777ce2a1864da734484dd368cda63008da1776ceea2105dd72d38341774d05246492250d1c3521dd87550ccc3462bd8331773c1461365dcb0bf835a0e55dc71668435770cc3a33a47671e487665075dbf1bd87c2570c5fa1af556717e8762198538f4e3956657086fe560538f4ec939e1bd938d559c7221c2956576ecbce5a15db762d98b236f986976cc12e04d8ba176bcbf676ac07a0fc461709c8615) (ReplayFast.packedGroup 6 0x4560b704a817582cc8e628160af0be834182addc646660a77e18f712d8cb6226760a31639df5827c10a0cc609b0408331825c95a43850132bc9011824ca5e385608f01d88c5822cb4e7eba079821ccde7d6608331188cd81fc8da77c607b2d3a0773378f2581cccde30741db07681e200e5de32909de181bd87233c606b03f8331819cf46818ced23e65f2f03f83413fbcaee7cb400f3fb800d817ccd2306605b31388d1815cb160d060530bc8341813cb0e285604b20b838962cc89a2e998b22a8604701d88c9810cb160e2603f2ea82923948aa580ec30a3ba882e1b960372e589c580cceea20b8fa980bc99e44a903580ac0260af6027450904d808df862e8601f01a805e26f601b01b817538bc96626d460b3b8860a38b4cfb2b88cfa2456017306896e3578a05454c02e0af49ff4548a9d25dddee27f8975804c8e6282600f25a89b9802c8da278600701a88c5800c106338825e096894601d9fff04a818547ac30e47a5eb301d8185277deb2277515b44a9159621c3166215ffb20c9efd7e3cba62269f8e2a858a724298a62645ff70bf80397fccb9a2855fef446921e27a4eb731188c93abceb62fe8ead7fac95a278427f0bf827d7f9ddee3675fa73d18fa13facfea2fb5f533ba8f9d7d3c40e16b5f2710386ed785c416785491b32289197a6cd121365e930208c4e0fc5e7b3d18f9977cc95a277588b7969e620ae88c9611cc8624255672588a0948bc40e1b752170f783da2345203018806a2ad51f70288b1947bc8b679651eb0c08039471c992277913644751bf32a9e9146ace6a611519b2d09fa5464cb4e7e4518f7d39f51462cbe277c51873b19f25439c6f65594f8b2929e79228cbda7a6460311898890f2c3ca18044070f18405220c88222849e32f389e12a9ca7a2a94a9f29e8a9d0decbd60de49eb2f48f89279cbce27a49df2f389dd0f5cbce27943c30f083d5437d0e64375073439907142bd0e642b51774649175445d192445503b4649039257d1f625750ef47d90ed44ad1c644a507b4719079446d1ee446517347b91e9429d1ee429516f480916d099d20209951234809121428d20242850e34859171432d2164324fef4388fed460d0e248b517f43891bd45ed0e246a50fb43890f9402d18e4024fff4638ffd2fbd19a2fb4b6b4618b6945dd18a2da517345f8b6945bd1822da4ae345c8ae145ad17a2b8511b45b8ae1445d1762b8511345a8ae1257d112257500f445895d3fbd11a25742674038265003cfee003440b0f184097f8c4d230384ce7f7c02e1864ab32ce8bbe2ac5fdb0bc838961ccbde61c5f632d39f617decb4a7de5de72929de5768cf467c451cf2f891cd19fc67e76851472f69145230c88a23048cf22288cd38bca8e38b427f2a4827d2b0ca862b04ab72a18ab52afca862af49772248975231c88a23148cb22288c9282cbda28248f722388f5283cbda2834a072f68a05284cbda2844a172f68a153eacbde3ea4f9b2f78f993e8cbde3e85fd70be9dd50e4cbe20e443872f883850e2cbe20e24f9f2f78f9d3e9cbde3e95eff3d19efd7f4c8167aa5e6b3b79e69772cbe27725fcf0bb83357c2cf1e3079f0a3b39e917dbc5c67db5fcb3d58f52359986a7938c1d0e5cbe20e55fc725889c17f0cb467efccda3c5438f2f8838d7eec2de1b058733b998717edce9639c9e357eccc6633d5faf2c583397eadec64115fa70ce83420a99ed5771cbe27715fa304082f2329512f464912d7e7c8da265890e629d8a64485f9b3108cf17e5c2fa0cf5f933b48f1e3c98e6e61a5f8f454890906dc1b607080397b7cb362ee9edd7bac2b67ba5f8b0a083397e1cf4e3d28c197e0ca4626d510747b91057dfce863dd503f439903d7dec2f20408335779cd7a7795f773d19f7320c9f117dbc3fa6e45f6b39d8e9a78d5f673b698933a18f1d433d8924335f633b68f257d7cf3a1fb9ea17d6ce863075f570bc8be2073825a0e180da03a835a2545f532f78d723e68fa22c38eea20d81d67a64abb2d08ab946ccbe220b91b17d3cbe235c81d23e68b0e7a65de72f89de57d2c17200e5de70799de52a8ca7a2a85f4723689157d0c2827a0cb3e7a05f3f3c98c6a2c65f3b3b48f1d3fac00e4638fe92aece9e2ae5f37298825979ec8e679e5f332d28102097825a04a818601d806e2509f2f2c48335409ccfa409515f464915d44dd21644d5f2b01781757c9c8027bd5f233c59e6a61a5f132f79f117a0ca867a05f1f29e8b260a68e4a2eb8aa52acca862ac51cb2a191c97c6cc962cb80c27c5c8da28b89157c4cd763e85f0f2bd8b163c75f0b3b58caa3c55f072f18f717c0c1326535eff2f78ed23e74fe72a18bc23a78fe57a0ce827a04abb2a18bc22ae5efb0bc8be20e183420ce81b60a89ed5422d0e64225ef70fe86c1420d1c64205ef32a18ab97b7ca7a0a39edd7bbc9622e846e339c8c191b7c6de2c586e17aaceea7aa5eeb0be9ee72d083397aacbde7aa5ee329e9edf38f8aa57b6c1023295ed703a80da)) (q (ReplayFast.packedGroup 6 0x2984254c3cbde4c396ae2f78fce58f530f3ec8fb658c41972f68be24c3946606595498bdcfb255456cb3ed955d5b1cfae55556bf1ae96be5b296c65e356bf1ae843a5c7972a113847e5c3a2ee5af56cb10e843e119846a5d2a2ee5b256c7110847210e86ba5d1a2ee5b162f302784258bbc09e8bacc6e10b62e72e18b6e3df62e306b94f98b7c3ba4c062db0eb83a24bf4e5b30d8e1a39654731f887da1f394718accb0a2baa2b18b5c42e00a8c198b0c08e8b062d336a8e098b3cfc23f396b9102c08e10262cb3f296b98b1c096158a2c331784058afc24a12c62bb3c98f1e32a9e4d45ed17a41b62b30cea2b24fba2b70e693798accbe251657c731d9e3d1aec6ba5f1978e11b97295e7cc8e171871672057332d38f251aec6ba5e784765c746bb11984825cc46b71ae8ade1ad62af04f857e13550fb24a9e09400d0fa40062ab1bfa119866c81a86662a71418f651b5cb163e68f9e31d85961b584350e0c38221e62a3193862e6c0629f8a7864e18b9b358a7db4e18e9cf18a6ca2228a96498a5cb3e2f08e82796629335a88ee281628f22d89b5808cbc6808628b24c8c3e01a88cd456cb22456413b09b813a00e62870c288120e462833b08c963c2627f2d080ea0ac8335870d9526c2852a728588301a8c3e24c88c9612cc8e32294f160fc072061583b0fe88026f1582f52ba1c2511582b0fe9ba1111c4466d29ada1169839111c4461108472612444762084466f3447b3118f75118c46211b84561219829118c46211e844a60f4463118982d83ecd1283e627b018811989dc01200982c189cc032007818589bd2de32292b189ac3622e862674b492b228a92c1898cf0665f625f31283e542bc3d242b625b84f8ced895cd12002623f13d9b0542bdf1e0a6916242b86696dbc4ba88f5aff6bf9b6e13b9b21644d9126db851e6c861af86b9399894c5be6fc624f54684ba55b624b4c4839e51a624703d80e200e62430e79481118c4626b2623f16c9ae588bd5a657f85fa575616f0d5a16e1faa22d6badaea88f9c6a1389b3588fc4ee13e9b01745c02e0b35aeb7049be61449ae96a7d30a4fc83b24e05a976a59a9e6ce865668f5a9f194864e6a75a9773e9a961969b2573be23e7458efe73b623f3c18efa73e623b88e98fa138994988ec4f613a9b0188dd92e6f9850e6ba623301b82cd88bd0b67b1874d88acbb605a8369889c15a4c862234a7929a846926d887c07e00e621b2f08e963dc621703b825d884c82206d620f38589fa382620b01e80822ad62073028c1236761e3290a1e1880d08e17c61ff25c8039472cb3a47261fb1358d1238361f701b80762ad49df35388da25689de27a41b787481b586ee1ba1b061f312e9bed06dc1b6254e1d20e4838e0c1895187bdeb63e941c706e81c600e61eb03b80de00e61e704a81f1878cd722588e122818cb23328b0e3355ebf3e79ebe3e85f8f2fe8611440c8da7e3890a44091220d98995877c9b62e59f05072c8f20728a09876c5126bd61d73038eb1855c10685561d30d682fe0e261cf298825d872d44a3eb944d09fc35a09f61c70d5877a3cda195430c7ea0b9a16e0d590c24148379870c39a4f358b769c84e269650ab2a990aa62d61bf0ec934586ec54e27a61677c7829a1dd85fa85961b7143852a6a24c9f32780ce469cffe4696003298a00186cc05e05e43d725683d586bc3b24c661ab4f58fba4f261a74d08fba4d361a30ec933d867cb963e85ff70c19ff5866c1ce0e3619717e87ea7b3a16d864c81a0738391863caf22bd9e75862cb7e2de8822810a1872088f9d860c81a0e45ebb2f39eb985fcd763824cfb2f388da33e616f0b9a16d85ed0de45a617717e87ea1de9cfd85cc1ae840e1020de515b2e9889a456616f1fa95c185acaa6859d0aa198616316384cd847d0aa84761573388a6225144f3855a16213c9bee1489929858c4e2143850a64d44f313c84f665461578559b0a63d84fe6b9615785598f21459af1857c4e2144850a710615b13c84fa728615713a84e6640615307582597fbc8da7fb614f3ee95f931acc6a3198b1962dc77262d614b28c98b1851cb2a2c893b5850df8684fcc3a3dd613b17e931984dc1d20e161335688fba56b612f2f88bde211612b2268aa1849cebe3b095dd848d6963eb969d832c89a83250ab45790a9847c77a62d611b0b786bf17e87ee3b19f5e7b286bd845c10a0be8ca5844cd763e9610f3b69db5842d03a43642d32f189b50b1c2d200682c57f2ced23e79fca3e9519731b8435403d19640361070798a15840e02627960ff2908e0d83ec13213560f735ea0f32908a0d83bc8922e860eb35c8a05839c81e3648fa5838ceda7ce88163c98f9e3e98e8e837cc6279c60db3e78fa67ce8f263d58f523188c3a3064cd779c8f9932fccbe3358c19362cce63c94d7f3628d7e30660d70a69f8d834c35e0778385833c8f62c6515b2a7915a26960cb2e989964568a9d831d0e244760c33cd90e182fcc46230496b25a89c582ec2f6) (ReplayFast.packedGroup 6 0x2238a8a2c663ab2f78a862f08f4676c5fcf2d082a67f3521748584b18e9ca1e50e63a38b693dd6bfdafe8e885121389c558e8dcda13e9c05767dcd276784ee714639f65a8a9a636639b8e6851e13a9c4d8e6dcba1419bf58e5cbf63008cf57ebcae62c08339748caf27eb48630bd80b5217ca52854485b63998d214498d9215cafe2a3885318686e9213c84e21688522189c91213c84e71e885e748484f215884e71d547b1f29479234c94e2508c3e23449ff3d18d763e6490b29e8ba645b40d727f8909034c2b681a4003034800203560c30d5a0c18e4c2fa7cb5f2720a8eea0be9f258e1c2f603983358dcc24a0cc62d73d188323e76013293a0110dccbd625688da24290fe44d91660dc89e18a0c30a2098391284c1d63648a1184acba684a547b1f087ce51e43bf0ef92fd87fc7168a0616f17ea16d865c356865614b2c8a14962ccb2262c574b0e89749856c2fe0e1604b138a159099ca82099495f221895d4bbcbde4bb603f1e99f7d1d4cc461d446d702b86d560fc13260f5e270c2a049764cb2a80f4f8b2f78f89763ce263038c063678e2a3ea5d471a49e253b7ca1228388f287f49773b98ede79c9e363e841432e8814225d51c725691c5749c2f20d09dc67b552ef2a2888e2d38ed22c652bf74b997e2639d254aed2ba4af8d2a4bb5bdf03f8cf14aecd2e34992b948fc16a48f5a4b3b4973161bc81e21e56fb7519cbe1139bdd4a2dd8e72f8dbe76452736a59aaa18a9a4942bcd9a2854b532e78f7d1aecb522c645c73508d3a4a2444721f801e6e0a38a11180fe2ff9ea60fb927e8e18c0a0408cf600d80320db875e0d885c61ae92724b792924b18e4a1cb90ad49ccc162ff8c1230298b649c46bb8e18c162ff9b827a984468e280fe302810233d927e00783ee00c80360db836217182ce5be45c722288922a28bc22d09e5a3da86ba2e844478e29b82222801e2248a8a00d80320db844681a9ea621f82ce2f08b4279683620d08f6a2c28ba1111e38a6e0a3860078c123058c0a2ff802a49f85c67a983ee89b8cf6111843261ba2d589bca628dc45c700a8c0a6e0a386171986e10c8bfe33b927e00784467a983ed61bc01e00d82fa20383320d0886e2d087a60b345c7302802a10b9b822ff8cee8e392d249f928689b85c6720986e1169ba18e3c88a2238b4a25263870db9b828e1887d8e2d26e0e792498e1cb4e222a296007803600c83628e187a60b383398e1c8922a28b0a2c58f1e3da8f6e2e86383007803205d81860b4ca5e0b4637f18aa3778889c2e1449be9888c4e213e9c855bed29e49b835200a803600c801e5e583f2186875e4a4a2224b18bae0a6a37649796fa4b78eb23929f1e69b9a4a45884f68ded03e0da56fb0a6a08a49f83d269096fa1bea35e4a663774a4926e4a7802a00d803200797960fc861a6ba839a17e887a49e88124a6622322288922a2803600ca2962f08ab62b092de2ba8af22bd8b423da925e2e887320d8a1864baa22220486e58d6cbde2a2888e70eceea8d652977259a261519c394a3c88a4a5a2964a342d322288920b46373222888e0408b4a250636f294a3658dac88a2248bc62715933653998613b99318d9c892223a0e98d8cb4e7d9635f2d38a8a2238eda8d6c2fa2c663570c286ed8d4c81660158b730690c24b798b64a98fc24ba8ed22f792a62a2888e8d48b4e2c682f21806353497a34f0ed926d8d2ce868d1cb4e7ce4603180926d6e0d25e68fc39a49b58b730690c24b7888a007803600c802a21f887a6e0881e20392ea4a7861e4a68fb24b8a2961e992c60b3926e5e583f24a4829a17e98b668f5b8343092de00c92866e092e24a784de89acd2612ea20716f9bfd6e0c88a007803600c802a8a587a64b1926e5e582ce4a4929e12e85be0a69a55430c0323f48fba4ba92a621e8822207927a13792866e0a3464305b833ee92ea3f492a63f192e221e881e4a1802a7f48436208927a36b8892223a206430818e0648a0a4928a4629392b64ac887a20792862088f462f7888a2248a8a00d80326e0889a4b18bc289a50c33f492a63ee92ea3f192e221e929e208927a7f4929a4309ea64a46347224888e06381ae28592c1118c1be25c8a09111c46211147532ab88cd1d3c7522d9874d817ccba817616304fa1615e8c02205d572f5cba34614297a18d1e3465c757a314997a18d1c51a5ce634335b8d62306633f210840e1ba633b3ee94a98cdc01200581fd8ccd55e5558fba554632b13384d2005a3298cbcf0660b46030e892790f1c3c6180410f027810d5f6c24a05d57971368c1200e572f5f69796144972d8cacbf60fa632704c84cd8c8cc4201c83e98c7c3a252d631b0ed936d8c5c86621a978d8c4d78e14797cd416cc6e10a4c2f30b90598c3c68e3c7630b310849e8c1c0660fa62fb126a2f98c0c93a04562ff0ea93dd5d2c39a4eb574731b84314c3d30e58e572b5c3978e5c784425d1570f5ca970e11997495cac44e10f97298becc6e0278431552cc7610a5467))) (q (q (ReplayFast.packedGroup 6 0x83f8181963ca922a182cd962cbca2e863ff20488797bcdd221b95d330bc9dc60e1825a0d69ed5640c3560b987ea0de50ef3d191b11b8cbc288686e23dc50631a4a3fd0f1cc2a0f1888243b9061142c50a64046472d09ef118dcd1613646271899b3a741864673e46271899b6218a9d31189c62618d9b55961c5fa1be9bb1960c81221c65233b58ece306982294861c335ca0656d2cb4e3c75a430278492046598b6c19b4a1159acd148da421909b55142d98a148850a143999d148d98a6588522870598b149852a1449951640d98a64098f614ba1c1640c51a640598b6c6990a1459b59631d8c6154998995fcc7a833657b34584d195de34238265732f08f463dc656f09b82bd7bdcec21c59ef595aceea3ea65673ba84de3458f992d9cb120e14b5f35ea51507ecb662d781fa0de65630bc83911a8c01a00586a2136655f18386120098c0610d655b5828a3e58c5efb7be835a74965573b4a0798edcd1a1354ccf0c386e532dccce32d9e7147bce8a2cf91ed51cca228ed47d71f594710efc3b60ef61ff2cba1fd7c4c81e7c4612b2c8a1298e1cb4a8e1615b0d6a159954cbc23dc49df28789dd835cb228355f9f2879f9d430cc0a430640b3b4a409953cd76383604f8138fa5952c96634765472cf8e827a565433308f211c8c7221bf95c594fcd768185903147990194eced63c965373109da994ce342383652f364a515461c712461652b81784b1949cb3e7994e3738d8e4e2fb65233308c1d352cd3615a4a132938a11068c1a23528fe9118ca4e118491b2268919947cd2e26760ef2a2a0ed946cd7283c4c7331c8d9d762c9c626f896229c5c477629c4613b9ca98cfc2fa8cf65170758a46944c962283650f104886183cc96283c5eef2f69eed22ec8ba2ad60f7258a0f54dfc816207937d942c5ba941c4ba6fa6503325891593fceea2058fa583ac962290a0e993ec9623e264f7294a0e993cc8ee22864ef2f19ead93ac77e57864e7071824d938c7aa9335e9f2c082f67a764df34d85a5774ddd20de5fb73d1a21a7eda4db79a9e35935c2ee0a88335934c2822a864cf3d198b97dacf469279f6a3e6627b89da279932c28e2a964af054a4ad38bcf464634cbf76c8185251cbc629681062ac88ae39c894638b8cbd25dc9763e764c7420856d930d4ea0f4957992fd8727708f7192ec70e1cf93991d4c07e1d464b712b84a233283f1815caf2815517f45f906d90ec2ae90e4eb72ad8eb679864b301e83e106ec1ba76c824d021cb4a0ac808592bc24e097818e28689e192acd76929ca5e38364a3114a2c1284c8e6284649f3d19f05926c1d635e88a1925c28281a490f2368a1e24364930be9ed97d1e0125875ef70b987fe7bd50270c990267d1610328a88da06ba101559ca46559648f03f825d922c81621e61031fc8d42840648742990d1920d932141851e6fa647f03b824d485c1063389216855647b026803991dc0ea0cc6473297825d0f0c04a0f0646f03da46b0ab8331823c9ae823646703f84a1918c0fe096645f29789bd8cfe33e1b9645b3baa45720a8f9d3a8c25a294943922dcea222d8ac1914d17643661f72588a4627048b302981e9021c8b2480a1f6882808581fca1e81f5ee32ea9ee1913e1c6503643335da431912c78a5094ff32ad8ff279864472988e150eac3aa4d864435469f265365d372269d3590fc73a1c394e18efd0420b983561faa0c20de89568ef48d32398a4e234643b7b5833190dce9a39d8c19289ca262655d6f75b898e66548eb22388e990cceea20a8fa9844ceea20aa11190bceea3e647e335d85a51f5c7e21f5642b17885b6554642716d94d1908ce9a39d9e51907ce967985da320a9da1809ca2206b837a809a3b52b4c95a44d90e22b49df18f4cd728f4641b01ca3d9905cc7a10c64132ff8c0a33a5093128909212c50af302888e304889242b640f235a3bd902c81e8444ee31bb86de3b88619873c102873605b020a059901c8c62309e0a01a8c3e12c64034468b69896d87289663ff01e83ed854ca4e85463fb12e8d2a88163f709c8619621c42610a80ae31e4b5777e8ba1037c0de10584a1269c4b232fa3f1266c99a2d589a5201c8061fe87ea5774807581880656c582760998858fcc4b21288c6e7705ee32c99ee127cc9f22e863ef2bc8af61b963c32bd8af28f086e98facbf63038ea9755c8167d458270c6832260947431d0938a1cb93790c0c6de1bb83021865d4f7219d4e3729d551b4c62a6a646cf1b486ce2c663e73ba8fa58f8caea2e858876219aa5830cbd683063df87194e58f6cc4a0fb63d78f587fa20295298f5d6061fc955d1d0c7321d094d98f4ca5228363cf16c93098f2cf463df63c735e81d628363c310580398efc18e285446323984618eec09e04561d73128ea956ecbf687554871dc947b12e87591f5c7d61f295b951cd47251e94858edcd420f54b632d68b6158bccb23329e71561db1a8129bfd55dd5863908e3e55d55875618e4a58b63b31368bf60fc63af) (ReplayFast.packedGroup 6 0x43490ba17e82e664086be1b186fa8b15de32f09fb29878e967965bd32f19de16ecdbd26b3863e6ec670f13285a59c2c2fa3f886e91a0ce221a067070be834298f91a19c0c2f60d066ff3b58caa3c966fb20391a16e7c68a8975b136b59c7e6f2843e6d15ad76e79b121139ad56e7c4421199b9d461c2de46166f720688799bcd0b276f4eef2f0a2963a08c1e474888a30f8ed68294c073018eee9bbc61a1b965831e9a5819bacbc22cf8e827c261673928702859621f0409eda03983320bba21d836c822863a0d99b9cc3a83766e33568d1d847ce9e95c5d93394829276486fe84766df8638f2532dced22d18cb63c9446f6f3846e6e466db1a783fa1be85fa9af9bb19b5c5fa1be9ce99b4ca5a27060df3b4a5de8378f9d480ced24809731990ced29905e2b01b9e299b3db9667e85566fb5f9f2269f9d9afcbde55298862e3a061810c3fa9af48c7165954901fc07e2315bbb874860e6ee5f132089f120488b9e8105ecf7b386b59b2c42a5528ee679e66c70e4838e2c58b9e86166c310a94661098c0a00489519afc7e66ee60ef43490ba1ad60b300c80360d8a0ed292ca4a82c66bb0e7933d3a9cc3a3a98c0633d66b78978f75792c7c279251a72f0a3c92f9ce6a78d408b022890203391a62f966b301ca6a61a1818205d89b200b82ce0afa6af2d09e59102c26210266ab3168c9930bcc2e0f066a71a28a019a8c0fe775669f7808abd9a6c3b650066839a0a1299a5de262e7a0319a4c1ce8a04f2b3b68b4e7d88f2a3c764af236895a92b89957c8c0fe093514b3b49f21422d08a452668f3d286099a2c28e2a866871fd94799a0d14e44da07d932c18e0e3619f2eba4c9813e19e813667f3a4a52599ec02205e4fdf3b48fdd289cbb60578a2599dcbc22e866732d39ef962ccc1e6d28c8662c60cb2cb8e3e83261830bca18197bc2f2771a5ee7b5666f2dc8b19831e0c626566432078b4e990666b14798998bbcd1e90d5bc70bb9e216d0c7f63538f3a27a59eb6d09bc610f9c79673c9fa36850633129061602cfba541517b3ec950d11cc43a110847611c99ce67aa2ee6024c9b101917a32648af2ef88ae26d604b20c81e63ea8b962e78a162c483950f2c6320f25e9f0428ca570ec2ee0a89e2162cdd22815828202e98b16d6c5fa1bf8612738580f18a9d1d5fec2f20e1562b08382065fe55832f79c3947dc2f647d55771419ae5248d576591962a3949581028c92202888f50f0cc360f0509b603821e6304c732c69dee31c4cf30be82f220d49f30bb9e9d0dfc37e27c4c6795e829e3e6491f3198c6a24788ce2cf892d33bccf233b8eda4265af36bca15e8129bed6bcdb0a6d684ee6bc6667074a285842c15a84266630ec9309997c35e0e1665b0608bc676c66570e69461896cf468965b2b99586321949b29995db3e18f9ce1994d4620e69381777c8163ba98067778f9d784d73230ea345362cb4e362474b38092010f2c74a78483c9993ceda1b9664b6169fd601882cd85cc8da85c65b720882f27f6a5b60e46647206886d96ce5b20e466433e99f3a3e78f263638c3a79c663f203887951ec3521df94791e0cf361e0947998ecf361e183521d5663746ca6332e79e2598bce321a6662b02c842d480d86a3d4a061039c2f60398ca51dcc77285b4eb74808eb5977ced23e965db15f8c6e78f50eb58c963e3ec9639397cc3e23348a72a688a643a8e5d975e5de975a5da3ee963d989ce6210c80ae2c666234a992e23f292dd987c932981661b55695563f295318e8cdd237e8dea76562df05d812e0e153db4f6a2da50a839e4ca53db4f6a2de52353db8e893d9985c0220058115984d34e3eb93490f2ce1a0f2440b1a98409983c30a95aa60b2e78395981cc3e33d643b874a43a06d66030748a5274c65ff15386b597ecec60b983561dc8f3a17e9ed197ddea2842e10a0da65f30bc8342749a5ef091a00f0d6838523ac2f60708385021c1022d28bbe22b91ca296808625082a623a816e80360bb0cea0ba0cc65eb4bd83ba4eb65e74c483ba55e613b4c8a13a4c4417f00c801e05f4c47311a0451a0c68218565e325b8a15977d6365a98fc25ad65db58ca5d73ef8fd25ab638700480260b3a385974e37a45865cf1839e5609d8335972c26e0d850c343092d1971c13e13765c33f195d1909cfc652a4f8321188792fac4b2129809e10d45d3174a425102d05e3e0840a2fa83c9400cc2a2408002400888196fcfae3f196ad55acebe3b0956996ec82221e5e770bc8ed279d65b779d8af204e65b32d3813b0d0833a026806204e65af019a5ab31083ed964e59221e65a71ed8871964c82220687be063a59234d95ae3af956e5468f3a27a921a4889ec6420a5a696a84ba15d65ab150887e1d7875a0d49401969c4ba15b65938ffa591968c13e1336593964887d967c716966c3fa16c9b91965e06a03f91f212865931d7882284c881a1ef956e546a12656b8f3a500835212e875a7b1921a27a8d4e56581d20779312133815a16e992a)) (q (ReplayFast.packedGroup 6 0xd49bca2d3888a8d18c1e7c38f1e6a792ea32183423ae92c602e8a7a2c889d20b9927a9d3881a12e8d4e16c8daa70049d32368bce33e911644692262da89d227a620b49f801e2ff92920fba58585ecb4e3b6985a9c1a70a7a561432d3a07a2c59f2d6f2d26e2ee8bae6f25ee77c39e2174ccb9e3dc49932ec8a7a2268b22830911e45389923d88a9d2b5cad61805cfb0a0a62d2b5e34e4b09cd24979c7e4ba8f3a2f8a35e4a692d20bc8bce49b876a0d49cfa4ad895a2ed9d324a49f5e1bd90da1af8ad645d5d332ed93ea78892c60a08a7a438902a88a5cfb73b8fb64b85cef8e0a369734cc123058c0a2ff98b571fc2f24bb5bcb22292e28a592c5048ced20485bbf2cf8eda8eb5b573a49a9f2d0a721655c5fa73e52736a5927218b863a6d5581b127a5ad5ffceda2f8830a8eb40f305c80f209757b35ec850e13d9bf15ecd95613899392d4cb7e2d456fb55787c658154d753596b5547e1423df55173738dd236d9cc1535e2ca58f54cf2f09e8e796888a30654cb2f09e59530dc823bf9cd152ecf06723502301e86860f8500f19ba3b11aac6aa1a0881a208a2f655746ab1a0881a55486aa20688223ee955d1aac6aa206955a2068eee55546ab1a0881a554881a208955e3ee86aa204881a208952254a930a55695567a9951a17e900e4e082f22d39e228149e5601893f20b3802e05685e605d9949403dea60c490212b8c8da237900d2b6cbce25690e292b4933619891308598111a0c81a54a8ae20bc8682204881a208955e55593f22448fae556491354894ba5538b422ae8bc254687027d785fa1dd86be4348ace2b690a644194c238c8efa7989e5a79588960d09cee02e8932244953d530c7027e2866152ee16674c95194fac2b67b95023548a74a5574ae31aa881a6a746831aa881220688221ef952254a955e4c28f3a3b1868221f875e1e993f2556815a2b8902a40c921240889ea34d8e0a3378cda41694ba534938217582f22d39e220d082ae1a1a61605d9283645994e11098f52b8c3522ee836a0a083b261f93811a0c822206955e54a8f3a1aa930a4a1881254887be5468ae24e082f2788887e0a086821d793f20d49ea2436903a9878d364a0955a9ba954e2eb815a0da528354a93f20d4875e54685fa2ee836a08a9c5a1be94d2407ccde3824ae3206952a204952254688229d0955d1aac81220688221ef86aa2b8952254a955e4a093ea555a74654a8ec62f48f3a0b7887e4fc94c2533901e48689ea34d94ba3078e123a48a622948a5e553953e55195422ca86ad52ec3521d782de3378cda534953e1c480c62cc9ed2532832617d82820a394ba1a654cf0d48bba1d7902e7b191fe98e875a3d985f638c8c1e81c8cda534953e1c480c6532869a0a0836a13aa23d532c6868c2a32260683665ff54c33b1952a3ce8f6234b95422978e16383a7323368d360a794d254f89ea1c48b32486a482328a3228679afe52ece9255353eb208881a5578fae2b85283206955220688225578fb22b850ab2f386ad2b8c81a208955e206952a1aa8812548955a4fca2aa7a995191abca1e2368a7a2e9889a44491662b8912243f914288246ab1aa881a4e046ab2068822557881a1ab955674c86a91abc6aa206928699c46ab9d48a960bc881220688229d5a6a22d39e227b690aa0d09e5603aa2f24a094c297ca73e07486aa1ab94bd1aac6aa52e86af6c4a5aa8f68c1d1aaca7a17ea6d66ef97b273a94ca53393ea53586ae1aa8b22236a17a7d754c300d82cd4a0c2f20d0a2f203a951e4a09516530a5f21be9b1271f9bca96a84565be6757206952a204881a548a75620695559d5c81a546a752859881a4fc67530bc9dc62069286466954d9d3c81a4a1a67255588225579d333eb9ea655650ab0bc9eda77188122068a1a9d4a74e548928654a953e5519d324668a1e070823e55395420cc83422c881720a08b4e4fc803a5558bae0a8951a1c08e4a42a675328682f207483862e6835a2828aee2239d259d3ca1a206a74e074928674c674f28682f27b69dc6206928654f95464668a2a287825e554954203aa09239789bd7e3df8e0fb674b4e0a747546a7438aa93f16a8e29e6a9581f9d09aa20c8981d9d0c31a0c5987516bcbe2073a19a86485ae2e4835e2bd8b169898c0231d84da16a45af073a19a16885ae0d79e999cfe5f274c5197128919612c66a30bca6a19cecbc67bb67377c18f4a46fa0919ccccde385672f488914281f64bf3d1a4bd83dc1e683d672b1109c819a3ce769a360773b6a0759c9c0160fc645b20b830a0e28b9e91667230ad8abd9c7c92e72f656320c81ce958671b0ada67d9c5e0be2308c3e30767130bc810a77564af447899d882c90e02ea4ad801cec620089dd01fc07e80183316f3e20a2805a1b6f39a1a1559c29805cb0e3b3a01595fd1d695f40d72c8889a28788da03565871be85fa9619b2610f9c59987cec63ce9f5e433d0ce27a46838fd86823b39b491b1cf3a1fb8ec67a89ec648689ea4369052) (ReplayFast.packedGroup 6 0x5cb9796133802a07889515ecc0165ec57e704c97b39bd84cd5dbcbc61ed52c304c92734b092715d2da3a634851e691572f005803204f8951405c3e60f88bf640556f796884ce0d7838d5bcd8e263a8632637426309888790f2cb4a03e8335098c6aa2068812134a5a2133829e2fd8c0e005802e0d7813218783860bc92c249ca6a60fc87a60f294920989ba5524d4926f885526755493153854a68c43cb0f2851e524854e15298cd524d92615498bd0f2c26269399166e49bae0d9831a3d89369098c3ca1589c8a6a39c6e0989cdd0f2d9b267d99f268182630c682621a98efe0f252c34b0851214a9916659856263052c34b09ba6735856268052c3143992215399a949cd2724b0948b6b29b1e15899bd4b0c51e63b854e64352736c69ade15299c5494c6a6652524f0c28ee148fd4965228e3e52443ab48f974a0ea942948fd3de8c6948d48dc83236481e6813523336482f220c81e681283962c39ff1430cb4e8144b6b0b3803a0bd91992ced55a9b6950d277cb3a4b842d30b492e1275c15a48f490b2988cf5065c1964a746033b082de45941ef48c83b648d419706581ee4b744df2f789d507bc1ee30490c10b4ce3e4b141ef18092c22f381ee49b925e0d4839a0ec927a49282d24ad895a2ed924e96e92ea3ce8ebe27784de4b18a7a2428b6a48691566d09f1e4a192921e9a645493d2e2497839a49392790b4c2d24b8924f96e8b3b3eb92e9277c7ee1fd929a9a49285137c4de2ce8af64aca1922779285275e5ba2754b3b2ce84df2f0888a00780362ad924e79641fb0bca19107bc60207ba26e4b0926e4ac88da2cb9272137929a5bc92ea61b927a0b987ea3b0926e4b08bce4a181ae64081fa49490455bcd27249e84463eb92e1137d2c218081ee49b927249e8c1200c8c0a00a887a205880e4ba84de07f928636a81ae35384ba67b52738ff82f2864928696e929a1f98ec24ba8f3a6d0921a494dec651e41ef1808c1600d924a19292724ba9252187929a07b96f1494c64a49486015bcda9e180527300c802a49c54cf2089fd949cc8227c481f29b152532049a9d29bc3fa16c9b71278d80a54446034a98602278926e0ed925e0e89fa249e46033058bfe3048c0a1808a6d493ce9e0af4ca307397f92b5c83207385a9278d2a649283ba49b46034a981964b08c1230580323028bfe00a924e18092de3efa6224ac92ea7dd90ee49b84de4a184364a6876a0d483b60ee925e49280fe0bc82d24ad89e244e902e42891223288ad60d9a12a4b18b425338e9e38c90e64a44ad72ed8a1e0da89960a0889a0cd8b424b149e3287895a236a07e2b589e1180c6024a9524f06592de49381962ff8c0a33d92a63ef92b249f92ea325873a85f8c1200c8c0a00a84de4a1842e07f9a19493c1962ff8c0a33d92a600a92de3efa6224ac927e4ba9f7643b8c964a1842e4a685c260a522329588ad2b5c562154855e6dc49d73d1a0b11a0c356840457720ba60d148c82e46c830a98242c316681f107bc2024b08c1200c8c0a00a86aa206819a3538daa07c84365bc41970b092ea49b819607b925e0e6a5ba49e447349c9a9618c863e14842c32b592a611c82c249e85571aa887911cc1966e042c33e181964b08c12302853e3538daa0b08472155818e8ff8d4e1fd8c1600d861e4948ec66d0922242084ba304803214f84de15d86827054557304803214f84de3058036302802a8a1861e49484365bc85567059b8a1a0c6a670c455715585466ea44730659b8249342c33e18c0a304853e36a92c206582c26e092790b0cd4e1fd84722f8801e00d830a2049bbe74e82c20c69aad11cd29a3b19b424869ec61fd8f3a51e926d065c47249281ee2759e7600d8c16065869e18784724b08c1200c8c0a00a92ba6a7a6f61a0843607c8daa06696f235392e95bcda1268786a667652bb3048c163028bfe29bd8b64b449d711c864b8e29279189d7b26c39af613a9905171c6261929b2907bcad64a941972b592a611c8b4e4b08c122a2888e00c8c0a00a972e275929a560a35e3b697fe203a07a07b84de36a85c629ca26606545c70428ce68e341975fa96f25db85c61578195275c4725cb929a2d392c2222801e2248c123058a8a00d888e00c8c0a00a82fa560a35e3b697fe1b986ee2db81ee186840e6248daa05da07a2718a6e4ae97ee5bd89d65f95a9f00c802a0bca6f607c83915cbd29a6a7801e30580362ff82fa8d78eda1b9861a0fa972e19c98596a7cc1600d8c0a00a82fa8d78eda616880e10b86ea186867219e972d445c68e21f44734b08ad64a99bca734801e3048c1600d80323028bfe00a926e4b4835289b92b221f887a1efa14249fa17a187929a10ca20a7a992e213683ea3cd91163a4868e4b19e22748833261f8a7a2c882d65cc80ba49e8c8627492ea90281fe4a181ae12e85b266f847267849d33b189d1445d2c22b592a63029cd24b4887a850a17a00d8c16187929a00a84328829ea64b88f363048032136927e1efa26e4ac926e)))) (q (q (q (ReplayFast.packedGroup 6 0x4e893221bd9fda2d3a6a220c9886539952a0fe9bc132dcb8a1e38f4621287ae3d48b9e32d9e2618483b64809e4a7f69399480c3b63d48b9e78986121e393c63e48b9e78985fa4e6929a3f392025744cb72e28f4621287ae0ea927a32d93ff3fe8f923134cb71e38f521848cb651d53c721a9c5d4e1c84a0ea53770a493614dcc0fe4684ff32d08ff1213c7be3d1884a1eb884d4c7cb9e7f652fb8fd98593fecf522d38c570be98068fd83392e2cc562e28f463c0c3a252c4b8b2e28f465804b8b3158f522e79e261848f462e2884a1eb8f0217e95d93c0cb9e7898f465768f563d18f2e1bd87c27a89cfe4348f9220c90ba74086b65568e1b158855a683a5c67034cb71bd8949315cf465124c4f3d48f562e38bde0be8b4e7d88cb6480a05e31a8f292e2c762912476f1e5876e4ff494f1bd876e252c5fa738492b81a83a9241c58696848ff3cd83529148759229c57e9684747162829d102cc76160831f10b82cb0088da5086cc7631540476438039010da425c480428c29a425c4976201082ca5de831e01197665dc974e2a18afe2b9975a3c884823c0821a1a196fe2a6933e54080fe0c693c5086da425c497620b2977a5dc975a3c08ae62bf8f2208696da01197662e28b725dd89c6431898e5d4863256442cb2a38a862bf8ae6312868a0b2431f08696da08a974d0b2cf263ac421b010974e68c96ee0b2821608642cb690971201080665d8a6a65de80465d997722a18afe2b99a965bf975a3c88a9a1958f02567421b690971201080665d8a6a65de9772011976630a8a86188868619b975a5bf97523c08a9a0168e1a4cf88a609288fe5da40475dc9a425c4804201997625d38a862bf8b022b99e06313892a5da82ca68c9e2e0faa6a65bb866e12481065de8f2208680450b2ca866909712781804224aa05a2e28b7227040475d697521ba97423c086a64c740435d696c25d89a425c48b022b982ca5bf833e0c780425dc804610296da01c894a241a6a64e186565de440b01097725b09a425c497620b296fe0c78ae62c0833e5d38a862be8222102a05a781894e2958a5a5dd8de24be440b5d396c208880425dc9a425c497620b296fe0c7847e5d990022639775011c0425dc96c269097125d882ca5bf831e2b98b020cf974e2a18afe1a2977a3c88f024f18a9a5d99e0625296da1479775010d6c269097125d882ca5bf831e2b98b020cf974e11f8b8a2a18b7201196da01084964dd840a1a2977a2a697668169e0624989c1102d6da69097122e28b7278c9766271977626393710b2ca862a48b022b9807a1a182c9010d74202380425d3822211f831e0328ffa1d190c65d4862e10250c72a38a9218647475d3847e5d89a425c4862219b840a5d44047690971231096c25d3847e5d880728c883f247c8496188866e5bf97425d480460c7840a02386a63fe90c603285de1d15a9f2c08ae60d0494b2a18afa2b9894a25389ae81657635d3976214697750b2c3420b259f3153a4a1241ca8624154d753599f258d43c724083c5583c902583490723e8902241976682397696a5c06e9635a4f2a38a9219d8619690d776144974d68cc05e2a28a9204aa479687cae68f84d5745f8d55686c4e66675a1314684ee64d91f263544ff13f9a1264a85026545a1314b85066fb44ff6589bfe13f9ca164ce48264c84ea70b5a079209c85642d90a143851e13a9af9642d8f264284e265058f313b851263c5737143851e5cd580f194980d680cbf22fd8d99535cef253541eb00a803207a54d753599f23eb9639592cb227b04a3b5928a3a4cc59f72c38f9628159f35358fbe3ed96b167bd6763f29611676c83690b8841675ddda20d45cb67585ca17b9551675d30a1739341671c3be4eb932a0ec94290efc3be97a9361656e39e65659bf66f9cce3769cd566fcdb63709cc966ccd7e81942c304a824227e80a60b043c701383c5400c04e40059ab1faa5f9246ca32246598b73b9f6903cca5a03c40d72e980d565cc7ee98759273d5a6e1648c8229b1590f038a50d641cb2a9a258ef3ba8c65396c63e39658eb3b49e11215ca92215500f1a8900d637cb2a86758d30199a411a8c66e1a850af42b8195052c14a8ed51ef2ef91ed633e36606558c38db8195351c57e78f8c028ab41a335181a1269e52a26943732878371409cb32409491b2c9891962fdfd29384ad32f38ad160acbb294748572c08855475e12e10d80ae475580b31b849a9bea2f95ffced631b97315fbc2f289f81b55fac05e82d57db01781325f657c76e7a69d5ecc59a5f1427b19d827a76951af46b9ded5cbd34a0ec94494b0d3424f283b2510517b7189b2e143997122ecbbe22e4477541917a544446f073a5a10e0c44e098db4e14798fd078c1e22df82620e383820e2444b11b844a662844e1179b1511bd2c211b846611d9ba14b0dace6b284826b6444b10f844a9ca4263098843a1aa881a96884ce0a7a32a4b041e377e8be25ec81e2206a57a96884ce0d78ba22c08385078e1d2) (ReplayFast.packedGroup 6 0xf583461de87861db8f521a786123908b4e3b482f21a78b9e7f68f562e38bde3e48921390c3d60d1877a1e18f521a786123d187ae2ce85fa5eb97aa19a83522ee876e2e58f2e52387ea85d93da4a99ea23e488364369d024149176640818e276961e8f4a0129458a0e2859632582961228688d623b8dc28358e4279c4e1b2f7a35e4ff497f386876e2e7897d390ced22de91aa5894e1b3d4869e18483d60d1877a3d187ae2ce876e1e191424eb466b1db957a386866a1db8f522e786121a7897d386c66a3d187ae0f583461de87861db8b9e25f85fa4509ce21c093b125fc3aa78995bd1e7c016454466b1e78b7a3d18f523fca3f60a08b422ce87ae0f583461de87860d4876e3cb897e4f69636390948e87195be3f1a39258c94ea844872e54c87f2930866a42790ca521497f1e18f562e78b8e2f782f27899fda3e48f8e248c83231395be54c85fa7408e1a6ed479f2ce8f461eb83d60d1877a1e183521db8f522e78b963cb8b7a2488eae5f897de25f9e26184879e741497f4f696362ee96263f1829a7c79632453916245590e240f92060da8f66054897e7ab99ed2cec76e55e479f17e95bd1dec76e578877a57e879e3b483d63d4929e61a97324e8839a2ce948146acb3e46a479f0d183d655b879e3aac39a488479f57f93a2390879e2ee8b9e2e58f2e2de94ce5208bd60d38eaa57d8a7a0a69f1e453916245590e240f92060e7836a3d99322054897e7ab95ed3aacb9e5338b7a520834e4a78f523d18b423fc82820a99dde56c8ec21c082e60e793223aa952a1ff938e0de904641290a242e866a7bd86c20f394e60fda4654e3cb9606381ae8f495f13aacf562de881e3aa531f0e793213aacd76504a1ed07ac88e06598c207a8d72285477b55b876e578929e3aa931e0f58f523d5839a4e89a4a2d3a6421dea05e416952a56c94e61be9f6d4c7c76e578922396e948146ad3a63a28f153aac346315cfc657f494f0e693a10f5d41e2e7894e0f594ce3d48c5618494020d18f563aa91aa6928b4e977881e49b940e4fca05e9b693ed46ad44691393dd0f5c3d64d84eab4e7894d315e48a253477b3d4881631543d750083461db83d6506877a3d187ae0c48f522e783aa7899b5a50243d750083463d48f2e61b941e1dea48a18483d63e488223aa51431bf89493aac7be4fc940e4f786fe17e835673d87564349c5a42ea5fd0f5e48a0f594025078ed20d18bde977926e50391aa764943d2cec8223d1a5a50f5d4020d18f520f594465078e421cc8b3a98c8612655940d2cecb3a3d48f46875894e0f5941e208a632184940e17e87e67429b2e1449c612cecf523d18eaa30e834651193f285f8ff90f5c94e0d18f523d194464f7941e0b6a1c65038b3a4c78eaa30e83d63fe504f0e992fd0f5d41e0d58b96844a4fe4fc8d3635c87f250e81ae0de904e4508e16286a1720f5942e48894314c7c94e0d1941e51193de871940e20587323908fc6510a1124fc87f274f4ffb3f194412cec94e0d1941e51193de871940e2058e420c48f460b18eae50f82926ac8fc61fc944284493f1253c76e50a478f1cc82923929aa91c8caf62539f0d0d1cf465128b9e1c88b3a533878e1db8f4657a87761eb87222ce82f23fe8f523d58f2e2e38bde9a5861257185fa740931e1ef8f8e20c834654e8e1a4349bb642e8c4e1ad8b4e1c096454c7cb3a4c787212cec7223fe878e1db8f4658e8f523d58f463cba4fe184938e57696024b89a4a2d3a6428178b39504ce0a4e9cc3e30e9e591c8c7224e98f464f1c39a52c47234e9878e1db8f464f187ae57a87763d195ea3d48b9e7898612571872225253c71e38ffa4e98f462e78f2e208a5de58096b21dd83521cc93c68669e260e2955a57682d61f985fa3b09ed14f1cf465cb53a73d193d146acb9e2de8b3e4748f2631891a94e7cf9221e538f58094b25ac95da1dda1953fecf921db8f4621e9639326cb0e3e9478f3d195a91dbcf461e395aa1e3876e3268fce3f295a254681225694c9b1e38cb6500476f3f28fce1e38c9a14f8ffa1db8f4621287ae2e38bde5689562569a5562d3988653683fa1709b953fec78e4e2878e9a64c9b2e79e26326878e3fe8fca5014ffb1e38cb70e89469326c84a2e79e263268f924f183a9326cb9e7898ffa0ea4c4f31e91d52e2c096316854a326494f30e8f25213d4e217e94e51e3cb8a3f28f4621287ae2e2884e3138cb61e38f522e79e26184942225394111e3cf522e79e26184878e3d58f2e3f2938e7f68f9220c955657f95d688b86f67a89d02386a0ed4e3c84a4e39ce20ed93a617e939d32dcb8a3f28c4e32d92030e894ad32dcc4e2e28fca5114c4f2e2878e3d1884a1eb8f5232d950250783aa3138ffa1849e4a5034c4f49b884a0ea8b8a3d187ae3d48f923138612480550332d941e3d48b9e789861232d8b8a3d1884a1eb9203253940d32dcb8a3d1884a1eb95020db8cb648055030e88cb652053c72f7a35e31352030ed8b9e789878e2e38bde0ee95b2)) (q (ReplayFast.packedGroup 6 0x3b593a68295d930bca5ba74287a67749d921aa839296495a5764dd928ff9561764c7f60bc853e7459d91774e5ba773c7a656b5d933b195a63ce84ba964a132500929251e9ec64869b4227a959634da60283c93120609d3f16e9d3b0569929745c4ce96881460e15d0b1e9956d741c0668c28a023075bcf2f09e926f394c9740cbc22b05c1b1479be569bda6e6979c361909c0969bdd0269b862e7065d0319586326965cff18c9cdd73dda66738da5614798d5737dc06651851e71558e712d993218b997613b9949636d8da13a85066a258db63684ee6395cd378b9bbe7875bab47c8bfa8fd5b5b13484ce681cbf69c946a36d686a20fc593364c9a0563dc4f655dd8f614a957563dd8f613e99296c3dbaa6c35cb3721a37614a9f021335aaf8dd9aad6d3d73a13b97156a8cfe26a85aaf6bb84ee6d35a4765584ee6915aa38fd827238aa55288c57cf138a37614486526ab9c555e0c7a63db8bc26e884715b5dcb25e096d55edc5128a786d31b49aa15e3c51265d862a66157835e085125ed862a5f357835e3862a5e05cb38c49cb25ce851e5c75cb318a852a5ed5c5f11c82c61e78bc218d8f7170ccf4a7f78635705c9668085c0f68e974a691a25613b9a356f8cc7a31a84496f2dbca6f89a7618e9c596f8c64e18a9a716f2db068a89a396efc02e00681756ebd8f6653862a194864e652996a3f898d96eadcb213e9bf16e8c016745572318c97216e2c0620af5b831479789658d0c66585a4312d84e26905b671479b4d6d4c64e6a485126b0465b3bf9b521969a761449aa56d4db066d49b4e14784ee63fa2566bb5b5b2fd8bfa7f784d96cbc4ba1fda251396cc4247c4c2f30b8e596caceee0b15b233998e7e337a5756c5db166d984e27125b1713ba1d96bdcc4a78b5aab77e84d213395ba0519aa96b7ddfa062c18a1335adb1259e896b3c0660f85acb2d39e956acc6121838c0e00b84d92e1cb6e2e18f716abc3ce70b864e18a99563f89ae96aaca862e85a43683864e6959a3313e9a89683e2226fa59ef6c1971a68e971e8a8996309e8ba1655da66695851268d590f69d9aa613b9a5d01dc0763974ca731b91a2329589338c9f05329c2fa7f58ca624b4ccf1b78c7633357e33ba830a1bb97df9a597b20e451470ad8331278c9e254241df0779145333c42a10b8eea33354f353c94595ebc07a8fd8bfa0fb43030c09f515eac3d6543524f874830a0e4924e3019e3d5daced23868f9d53cd3ee0e793053e4cb963e48a1549fc2f296c9fd935fe5ba0f5c3d65164abf43791610f5d4e65388f5e0db83d64fb950a2afa2b63eb95123f195060e894ea1e18bba1fa83563cd82e649f8d7e47e8f660e7986e4c194d234b878253d90da2979052383990235ca2e135fc7ea0d590ca35f527f3b08f3638c8e3e3bf94fe7b482b617d86972d0869535fd86e1e094d10f5d4e253993ee3d7976a8ad83d635f91171ed887d35fcf5e11d87ea3cd8bba35f9b4a3079f0e3218cc233694f249f8b4e9bf8ece3068b0e544834e0b9836e0e79c3a4fa9d22815930653f82ae02e8a7a2c8887a274884653ea342071a5e135fc7863cd8e9253f97aa53d911635f57ab38c8bba0e7930634b887e3d9868e483a09a457964a53c4d7f49f8d7e0e79c3a74883324c197325deded605ba28a91757773079f0e1a68cc28c1909535fdb563a4a67e3079f0e62090950f5e34638c98ea1fa8f3649fa64253497765368e1a7a8a062436905264081ae53e8d7e39a94fe0a683d55ddd27e99094d28d18e321e187ea3cd834e2ee919254197731e08d2643291fa3d946971a597c61a6576b4fb83a253a4abf53694e2543a3de516496b2ef8969232c8ca2af576703fa5961288c4212b57632818a0a34d818e77489e926ec61234c8e266d243db00483da465406b2e68b7e05c8a4607489ba01a82515d6c1d209557532589f8155cde465915423891833113dd90a6c69bfe13d9961501e57e1ba4763501878a1d89421501d4061da9571213c84e536574f61b84d15d0ddce2d557134f383b651156ff76c919d5b6d6da5bf9c7218a9b215bfc65218c9b015bbd94a18c99695b6dc8e6c1863e71656c32f0a41d591cb463b49fbd57ae05e30755c777aa129567cb4e624458f163809a27e824604f81f1032c3160325593595889a5a4553b2f78bda36855032f189c1521d5325548fd2555541b3f39559504cbbe7bb540b3c4a66d4ffdb4a0ea53b33df8bc605e539f12597b133bcc76552842e02c8ced4e3cb962dea28d46acf523d59e5287b51534f291433f193cd429c39a51d4923248936d0c0cf523ba830293f8c7610b80260c3a6ed3fcc39a52a4f8f3d48f5678da1ed3abe0b6004a1e5390ccde2fa4e1b0d1887e3d187b51dec77a51a4b3b004a02925fc39a248c39e4bd477b0e693891dbc3b24c0466b0a6a169199c7e60fe9ecd0f5c7860d48bba17e87ea1d590d243690ca429903a47e86660da852a3d9434719a897e1db834638695bd0d1cb3a19a897e3d187ae) (ReplayFast.packedGroup 6 0x2988a52563958a56586ae5668bc24e996ff7e186e12c0c87a1e995a61de8bf63d38e0e2978a62294958e5628cf65658b2e81a97667cb86ae1648b022c2959a7c88bc25bf546f1e984461de8f862d3887a9ba88ee9bf959a29e946e55888463b18d623838e0a2978a622948c86563958a565889a2c8837151bcb4e8e4a1793cad80a1ba48ef2d3a6fe608a5226d246cf68d80521e9a24903cda3601487a689287a656887a6742805222a9a361de8f3a3e1946a1fe80f214f84ba51e85be51b8d3e4359ec6211908248682fa924856a15b89ea3ee83f606b8eba56988565d995961ba8b4e3ca8bda23b86cd03cda361e980f25465273924887a20389060a7a3261348e0a7c88c0285ea395313d86e21e9fd2241974e0a7a3261339b5a300802210d927122ac7a663d94011b5c87a61b9fd23d18bde1e9a06a03f976681586d679e8c4e22a821a2d09e2a7c858f763d9dcd645c7a6014946963dc0521e9991663d8779645dfd21e9956163dc87a61b9fd23d1805274287a6892951a12e98f6645a06a03f976681586d679e9f2e0868b4200980120b35917536a6ca29b58f761b887a7f489060a7a3266d69f229b292715b0cb4e7a582fa6168fe2993556b0a68bae9749f1d532dc5a6c9851273c546f1fd9b2e16f8d3e0a79cb54a4e3d6520522f0768951411e6663b8c19606d4eb76839b05370e69216b81ce91f4c4701b807211c4a230f485da6c149a32d09bcd13dc2fa48b840e3b886ee09c9d2103cdd0a01487a661b877a89280f22f18bc25668a2237042536c59b0d03cc7a6014a24a094929251a877a74283521d784f692481020218b4a03c8a5a558825a566a38609782e61fa818e04a8bae054837a00e90460bb902e0cd82820da44f701487a689282521de8dae742835256289a256b84f6054887a3118a4656588da34e8eb67c897662418592546a24e67385be7004eb71e99d0a014946a1fe8c46286887a1d794da1768c923908eb663d52532e891c76e8a5c93adcf3a12d89061d6824e4349ec602e910648689162b289e9390c3e2408a475311c87a1e9825e09580fe03a890653683e217698f5268c0521e9a24a51a877a7429fd221e986e558951a89382e61a095962588a4667d81ca79e821a0a7976674e44f71e9805289282525628dae13d8a1a28a95967f180521e9a24a1de896207281724a4816e00e82ee2a4a1325698b4e7888342972823e7bb8a0a3da8b0e3c744f701487a6892877a36b84f605b8172268a13256949a34a48b4e21e8c465369e421768c9239083322688341390c24a72f980a6c44c472d39f2e81a89a30bb8b6913ddd0a01487a6892946a56b87fa2688a4665784f666949a301487a656b877a36ba24a5658d3a84c95a621e84f6659994e3688596203991655889ba49444f71de85be176951a5369f221649765094c05274287a6094877a56384f656689a2546986e288cc46563959a34a958a28c816a4568e322ad911e56b8f3a07583522884c472939f312adca322268999288d5ae2f4959a29e958e2ed877a36b90e2255a0125628a3284c98b256949a334a816a742835201487a61d784ba16f853641d907e432903a457a22a0a089a23dc8f2e3d18e4251e49a32ed80521e9877a38c964a47144f71e980525638d2a05a877a2f69d0a0d4875e2a18b4213d951a12e85be14d907e40ea22a0a09e827988ab63da9aaa6509db27ac44f72d08d2a05a8bb6742835201487a61d781d613d9e625328282225a22a40d912a268899a2558a32804958913dc1d61e98b426f38a862f68f6a82c8a220a996fe13d824e5d084ca7b54a232d08ab628881023ad4a23075a152311824d094c7a656380521e98dc21de959674283521d78bb605a8d2a288895a094899e44c903e88a8282471425328c88fa34a816a2ed8dae256899e447913244d903e802a22a06382821de8a665668b425b08ab63ada0460944dc32eb9d0a0d480521e9875e1de95965638a2205a8d2a256899e44c903e88a828237091c78269589370ca222c888da2eb8d2a256889a6298dc24714e431fc87f651b40531e980525699d0a68d87a696e8e4221e881a4e286aa12e88121ef956a7748f3a764947a5589ec61c6921a6fa9b4274584ce0a795962c481dd764d56a3ce947a55890d27b182de1c690ba486a1b968dc7a650040531e98e423bb82c60149a36078887a20688127459b5a78e83064655a3701487a63908eee742887a1aa84ba0b1938a605d8160c5831a6145817605832269740531e98e423bb82c696e805268d95ad014c1e2027887a206881201484d168ddd0a3ce8e423bb87a61d7887a74187be1aa84ba0b19402566938a0d4947a2eb828e4369a5668d903a14383694a3c05e5faa2dd390dd0a1e982f2764887a1aa881a12e9d1661f90c20188b4e0bc928e0b3a00e430887a1aa88122068e428bc956274eca6e536590b64298f5390dd062d3a6a25fa9d3a568a6fe3905d3b16f940274e93114a3cef22a58bc23a091d24a38c1e))) (q (q (ReplayFast.packedGroup 6 0x259958d281c6323ad444721f87a64a480a67a498ae28184467a29022824a4463164c9f66b864265d444721f87a67a4a15628180a662b9292111806601ea472316c05231698da73d4c5b64c831a327a39a0d9935a4d58c5a226a2964d74c9f64c862e639992d316d3521c09365111c87e1e98a0602998ae4a483f22808bf22fd8bfa2ff8c423828e1657a8a52111a5ba7ed8c5a0b18c9d111ce0a36a875e1118051327c05269b84ea63998d9316cc5a530982d316e32e64c4a0721f87a602980727909e2e3108e0a385a0920928186008887a086a4b5215ca023dd452f004802206145270238c5a327408b0138089146c892215450322388922818195139daf21498502139851a6be45036c685026b945276bca15e1499585145d5c2145994e1469985145c52e1459c85570dc7665f851e74b529359296de029887e21e875e1e99ab25f389065bf82c6382929201495c2337906e21f80521d7887a11c9e461118845592c88e224819629496495f3c87e5b780a61d787a63bb8052570d7ce21e89066ac84b663186fe570941e57b844605a829e6d6a3265f99529631d7ce21e890650395ca575844605a87320a79b5a8c995225f9d8c66eb55c321e87be0b785fa1bf9a0a1d39c5a43490ba11195c21ad854a55557cf6ac939a4e893624ee938a4f385fa05a84461c0a32665b56ff0a7858a21e430f04c830d5b7ca5e77e8e0e895a4ed592ca068588d7a0528a09565d83e093558b383a16289582554a4c0a611b81e28be97e60934d0f2e9964930fc39a5294b033838c623854857223894e065485335e81968d044ff4a4a3d651887f652d441732c9f85050c4fe050841613a9a19105c14271085166504143146851e13b9935029dfd221e880e7a980a6050906e10580ee8c283f23858e0a2fc8bf62948da9105c25a0938a5278b8bf22fd8c428b4414321f8052050887a7a9880e1059fe28c984ce0a7a57a71796d65e08e0a3379aa9105c14221e887e7a980a6204990a8e084160b1879e79b9aa29729a9601b8bc247a8a5e824825a3838cca32c980a56386ea2c19ded105d90a8e08eb6014865a105864e18b8f6e3da9aea69386ca09e8e2212884a60928cca32c8e0e3068d0e77b9b4e67b414321e887e7a980a62038b020148142096824e2979e6e3ad8416196862e6ba9da61d0c02e0068185196d95669081bd105dafe215865606fda4668e414321e88122038b027a981423ad874260b4143050887e21e80522038b027a9a5460b181be3ad430f017818506fc8566429afe09286567038e0d050c87a204880e2c09ea63ad990a092805e385980a1d0982e3b6a10e04680260c39da61ba40df1529b79029c87e21e8812203814210589067f4865a07f802603780a60c3990a0908e163838c6206f8daa3b68c0e214465b04a990906fc87a204880e050a33610589067f4990a0908e166428c627ff8daa5db89662fd8c0e8e59e8e22b8eb1050c87a10589062048a5206f887e05080528838e0e6428cc230e8c3e34d982e6bf9bd24678659357d3ee4de839a51641432948bda21e8416241887e0148142562a3827ff976e2588eb6383a292357958e7e19f066589bca6ba97ce18b9c0d563d6fe0b1558b21e8416546c906642414321e8416241814208f9909050c87a2418416294887e014951a06f88120068362007825e05c806e05048571949b51050cbda3ada20e3838c625ec9f8621581423db9afe1958652703551b03b84a209786ca01b841b6f28eb66ba97ce18b9a45105c80e2049fd221f87a65468416294841a78ba2160fc441b310a20d105e3360fc8c425468e0a385824612b841610681fe6818da9546de8a0f98e0a8838bf22fd8da951bca8699d518352990a70e693c141bde420f880660934b1f99493f12c0e326133a5a2095824e00880162988119274c7f61f995dd253ca52282444761b884a21ea6f6203844622ad41e2539481111c4461b3d3d652d839a513444736b8f5e11193de50393621bf99a9111c4468aa90a5111cf3a4db939a1b1a1963f5918241b40f32989f31014c7a6742805222a8f3a68d80f21b399161fe946e5698ebe111951a51e9ec648689ea6d08d36565877b2948e0d111c8aa1e99a3664580f21b3805251b95a63af9d0a1fe877a0d48f3a2f4887a20395620b996de1118b1e2d08b4a566958a29e8bae563880e5588b023218e0e1678d7a096959602e89d1563ca5e294958e1ab95955b7d91668d87a603c86ce21e880e55882e622a805251b95a63af877a74283523ce8bd23008d6e3828e0e32c8cae2978a525368e42562958e56587162cb8bb605a88da2568eb6900800a5b7444703c86ce22a87a668d9916014946e5698ebe74287fa3ce84462c0e092563a4463858e0a5628a5234d95969cb89e9111d91668d87a603c86ce21e880e55882e622a805251b95a63af84461de8bd22c0859e165858a38082565d99e42536974f1c58eb76ab8eb52c0c7a65698b02383974e2988b2e562574f3838a5e) (ReplayFast.packedGroup 6 0x1aa927d4d4d5f64b1a642819954e0a785be12e9be5445d0a604e95f650f92c63d7935265095ce5dc969e5de87ee529927e445987e1aa933e0a099371e18bba0d4a10a1e0577b65097725a795ce57d92c60b9977a56686be0e786fa4cf94fe297a7315dec36e6509c3a0e7933e297977a3a38e6e94c8f815dedb4a307977a81557735738b4e57d92c69909f92955954e67595994d4d0a657d943e1e18bba04e83524b196923ec969e79da6428d194a65538e321fc8d7f3cd977104ed0a650f95f65a58d7e5a699365a78fba5a480864cf9a0a529813a573877e0569ea656687027d785fa435907a9bd954e12e85ba14c83ce4d494c9682d69664d969e3ee9692021a6b964dcbc657da5ba7f4986e52995ce553877e12ea16e014a3c935fd5f65a58fc65a48fae5a78f5e4298d7e21f50a74f0943e68d9a0e68d9a0a50f95f64f092c63cd90a65299a1a5a7a1a229799361fd947a4349ec642e921a384a3fe5734e133b1918638489e9429d0a650f5a3768293c250f969268d969a30f95f668ee3fe96e95ce5a7a2aa7a9959968dd43e4b18fb25a78c3e686ced28365a0f0299699682d3c250f9a0a68380a7029a1a1683d6965a68fae5a793c268292c60e694a6868a2122978172807a471682d6965a49a073ee99f65a74e1334d94fe3378e1164dd54e1aa993501dce1626d807627059d726ea6da53f4f8f50f808696e99ed35fd43e4b1969a1ed8f36464a48a61ba5b65a595ce55394a664490d2436839e42e90524cf9ef66408a5e6758d7d25dcf8e25d59f796e8c3d67be6ba52956c395ea0613cac2fa2d39fd63b6985a5cc8f1e3f88f2a5b0511799c9115675c18e91859cf2f8a35e99c58f773b98f5669c7aa6fb58bf768991662f406b0d6806a00e413b7868b9e20482f20e4a1d273ba5827c1813a769a3ed659cb4e8d89e965b08e66203996565fc1026f757e72d3a35a5f959673b69f620be8b4e8e49e22329a3f61ba406361f90c20188b4e9bf8be22f19cee80fa58e0b3835a7c288ee39f9c15658d9423e0595f7e198b9650df623378b4e9bfa17964dca5e2d7819606d81ce21356a33ce8f365a8558f2f19cee9a38e8656359179278e763a68f462f79cee2f1998a25d9e362bf9eb667589669528ba20d784cd644c7e651e58fb38c9b4963dc8ee3d38b4e5f398e71ea98b9631ce1a818580f2979f553fbc82e3ba9e160bc83964628b9203d82ae3fb95815f9c8162d3a0e25da57cf2f197833a19f095bfc42e46880120b3833d5b7ca16065558f46f8c1d4d6c16e7d24d8f3b4a5de3e78d8e3608f524d6536720897694d6de4e57a52937f2976949cc0fe8144d6b0aca47531ac2b22da4c5b35aa4f12d9c07296a49cb5138fb651248a36088f75213c25a01782551b5d54a39888a1111da76723864271643835578fbe555432f35c832b0748a5228388a22e68b65028c74288c408721f80a25b78c5a8248e5a0299ea66429aa26ba9a960148a5e2c08e0e73b8bc6021887a3ad86326bf875226d9bd225988ee11186d65d940a331680860299ea621e929201489ca49c935a2039e56563958a592858a2948e0a57093665b580ea0ca832e9638c6a0288b1a5bf84da8e58f0e5b697425329bb221383d20e057435d0935e144980d5d0c62a18c99115bfc32e1329ba223b9de1570c132467558f795990a3ad9aea8e0874201ba2327ff8632213a6ea1699afe1128c623a58cf54d6c0a67a98c5a21e92922729272014935a6428eb68e087424679a966a8a2325e09aea2d0a3aa18c9d266bf88463da82fa1ba8b0676c535b2729ea60218c5a4a4887a0a784d2133a326382a3966e89366620a29549cd58e570990a49c9359570c74214ba232109842e2d08b02092a0ad563c80e165857a382990a561c52e5d149cb0299ea6316929221e80fe5d984b231b8cca4d9a3821d0919e88c89ca7e1813204d859634786e14d9d51a09349cb1d0852e88c89ca10d5293029887a3169ea639691f2390807a76b8e163828bf25d9a58e29486d716586d636a4c5b3168e0a5bf92914d7d8fa6c0851e6cd52934a480a67a9a06a390935d316d292029a06a7a99e8a31692724d7c3320929909316c0a67a9a06a7a292923808a520658086014935231684728dc80527a9a06a7a28f6a3db887a0cc9fae74896d697b974279e8846132a3966f19ed5316c0a67a9a06a7a28c5a4d4dab234c93526425293029a06a0218e162c0958a4a4844633d8bfa7a99e8a21e8332748980a4d782fa1ba861a1d099094d7de8a1848c594a4dea67a2985a26e8c5b1068051111cbc633da60630ea1dd021c0a60408332029a1ce1119ea605c80860b382ee7b6444703c80a711192920299909196e23a88d40a7029887e1e9865a4d480521119292281dafe2819ae9196c87e01484461e992920298d326ba8c5a3ad862e196535b519a2f209353534d486114d5c1961468bda074a0b14d4c60e3d2802e0069f060614c5b21f8f6e3daa3821e982c679b8aae8868a5e26d8b02)) (q (ReplayFast.packedGroup 6 0x3dd41ef07b938507ac89207a460b3078caa330986a79c860907bc0fa23481ee1d79f7e0ed8775234c82e9a59292172cd7206541ef03e81ee03e8e8681985ca0a7a1c20658f76307a072330a4da78386723ad88d22b3d37a1c19399234c28e1c2873665594de12e94bd07bc1ee1728ed20ed93d24e0939a4e89f920d48f362bb8af62348e8e39b8f1278da0624078b9e79c83865198c81234cc1e81c986a4de9e6a1c185f619941ef63081ed17bc3b64f445cb21281220ea45773799c9913ccd920659e510bac2f22f785761bb40fb0ba80fa108c3ba4d040fb0ba88d22128b5a4f680fa172884a0d18b4e3b482f2108882e95a98061bb9efe2b3843a21287ae197834695a8a9672485ee0a69a7a6e882720b3a232369807a13c45ef91087c655b44232d3884a2eb83ba97993224c6829a1e286f62b28e327ce40fb03e884a4f640fb2128a967fe883219787ae03e83ba979a1d24c8931a1839e4903edffa21287ae3b4834620c8faa48c9c7e0bc8b4e2f79f2660186ee17b97921088582166a57e4629dca03e833e88c97ae13c4c371c186f653646630a68e521984b5b0ba88d28d283ba3f3934915dcace80c85762e38c7a78f4acf20b82f231d97b210b839602c8b9256045ef17b85ea4c142eb0ba88d22128c360d195a22b38f8e1734acf0a695fa1da8bae5aa83a239494aa9a8a63654195d21c78ac9173c3a252a42eb2d688d22d38ed22f7884a2a58c360d1976a8188cf24bb82ea3f588367d89aca61c8e6639f997e66c833e3f88cb638486ea1738ace33b8a925bf4acf2d38d8a125a57e5e2977e18a97192b2c5fa439a16a4278ace2b2a6f13f5c84a0d18f8f8d18e7e9a88b4e3b48f267e8a06d0bac8d22d68c36212865e1eb8fce56a829a3c095aa580955a2d3a6a298da6be54382ea17e83fa6ed9e566944c372348ed25678c362d39c7e7be4e130e894612d6c8d221a83a29588e122d6948251d946a1bd85fa3cfc9ba7164e133b4959e30dc3a21314b5b2f79f628d7882a9b99ac9274c3d6517494321299c5234c8d24e148e712e9a61234c8660ed85aa4f29ffa4e085ce4e89ffa4e084ba819829e6fa478707495651ddc76a1e593a9197c78a1e595a916ad3ca3f393d1131d4b23f394a90bad5d23f395d90b8d69216a9695015c76a0d487d217e9dbe7a8865e43986b61d382e20ba8b5a3cf8f4230d8402131836a0158fe902de3922bba06a03f82fa771a46e0a881b68f0803a1b281c202d45ab3f48062589446301896260ed93c1018c06250f40a704088d1018d5f6029846216a87868ff806259a80864cf815e96e83522ed969e3ce95ce1fb88e65a5987e0a0a03e566877697d48e716a878696e969e118a3fe57387ee3ce806259a80864cf815e0d48bb69bd954e239959a1dd870217e9ea265c90d243690ba40e86b60da887e0fd854e15682820789be9239dea61e1c8e6029846216aa5ba018966a1e1a6f661f82825a8969a5a795ce55389d225099364cf49434b182f27b6a602594a00659f478716aa5ba1e148e78ff85a91e1e1225a645ab11885aa02199ed16ad5f667b969a0298462239969e5a885aa018966a3eb94a65a587fa21f994221e95ce21189421ed8e122ed816a34b878660a4e13255895a59f8b63294a3c51e1c786447913244a9042432903e482990298e836a3d9818e17d828238c8b625dd4943018966a2868e163369652287967e35e8e0d239d69a52980a6118986e018966a1e1a48a16a8bb65dc8f8e573954e5a5816a1e090d243690ba40e9ef60daa49653f44635a495f60298462239a5ba5a78fba5a592c68ff927e57386aa34f997280f9599239c8e6118a5ba5a7487303aa469118d9ee5a495f652980a625084623e18e125538d3e3f5996621195ce21c99720144fd73ee9695384c0a6018966a3ee969698f9ea657389ba56699aa65c85fa05a86fa37494fe65280a281a4b6381a9f220a081521df8369250d69211888e73ec9699118d5f667b9692529969e4298fd616a806259a954e21e87be7f492c657382e6809967e118816a1df8d2a12e85be14d907641f90ca44b8b626444463029806259a8a1a3848b4a04088e6118a21e25050a757d8fd65a7969202985aa018966a9228bb65a6954e3e387863f196962d39f3a419ce3235f4fd761b969d3e3d4a61fa95cd384ca325944c3f004a67916ac34e0d4947d04ec1d677e85a9029d43e4f095f60299a3a46040a757d93c2029969a04e95ce0e694a630f9692384959a8aa93665a74e13573839a5298f364b18f8e5a787ee3b183b29bd933e553947a4349ec642e921a3849b42294967d3e3c8227f24c3f4b18fb2686969d04ed3c28ff8c3d029d43e04e96965a693c268180a51b1ce1a75540a7029969104ed43e5a58fae5a799f64f04063429943e21295f604e8ef2445969a3ca95ce80f959a4d496923f580623e3922a529969e41986c54d4cf2a57395f64b1a03e56685fa26e93525a7997234d8d3a34f967e553a5164cf839e529977b) (ReplayFast.packedGroup 6 0x10888c23c094767d6a0865679d22815945a7df86868be870667a48c33ed87951f6ca165a247970e8800203a94b50ffde7e8ae43bf4e180eb10880020ef83fe0ee80e9099cc36538871e55841f3226998103ac0ea09981f20bc8b4e2f88a9621287961f698f63b69aca76da07a38ca0be2eb931230a93364cc93060a68b22226871e85a97c217d84011f6c84a1f689ba20ea13a4c693121bd9ce51e5c0ea07c82f22d38be21e58eda2099aca76d86e61bb9da6431a57e0799dc91e5e13a4c693121bd886a3cf476b2148892841819503ac1f22a5884a03a45ef05a9335099c1f217b876903ac2f22d3833a81480ea0b3803609945ef39581f32d39f6607c8b4e3a182f270e9e220ab86ae49287967c243ff0ef80020ff83ba2a5884a17b92e24d28267059826517bc5ee3ed876b2a592ea557934e0598fd517bcfb621292ea3d0934d07cc2f278882ae2d3a05270e884a20e8392473809a07c81d2492803907cc5ee07c43ff0ff83be3ed92e299c82711abcb4e81482f20739dc61469ed50ffc0020ef92ea99c83fd17bc19699c43bf108800217b83b621288e61ab876a3a1938a0a683be3c58a960b193ba4eda0be226886a6a0476b3b693ba2a5884a81c9fc24de93b622683be9a49382170a6924e08eda7f0830a4e89d1630784ba33088c26fd46af0ed93a21da8bae4e68ace21283b631e93a223983be4e68ec61f38bd281c8ee21ab8f17336a4453b8d37a4e693a24e0883a12e83fa9b096f66df46af4ee925e07386ae384cf72253cb9e3d2838646f8af62c58f151abc1ce4eda1462dd8b7e0e182d62c486ae25393bd239c3b64e8876a2a5884a384830a56382c64e2829a0efa692771938213387aa2394e131da8bae4e68e122b3ce323a18ace4e24e132f1925e2129f063d291be82483bd17bc00217b4cab34d832a4ef47df1f787ce54a45ef0ed85ee2fbcfb64f5442332a80022fb8e1217392d22a58ee205984213b8cee2568878a5ab95d21bd95fa0d48f3a17e83ba19993429a895053b8cee21734e132fb8ec932acbee32a95512fbc0022fb8fc28c74bef2fb8e1232a80023f08faa2a592ea3f581660ff4fd758195ae2f88b4e212883a57785fa0ee9fda874934e2e4860e9a8988681095113eacfc255741670bc8be22d39d26059835a84d4bef3848b4e00083ba0e89c3a3f08bed100c4021ba4e130008e113e3cfc24f54f5f2f1a0a532accaa00085ce3b2884a4b483ba4d08f439a482653b8c3ba4d092d299c4ecb0ed93c932ac3ba0008fc232a8e12395d34e8c792ea2d38a9638ec2f20738386771835a7b5833688c8ee1384cfc231e4cab31e934e4baa6728c74c7b0ed93d530ac76a1e2956d2fbd34e4ba9d2652d47db1f687ce4c54adf0bd80da0d0414f093814e03ba1ea7fda00d2b2cbc679747972df81da0e146639978039100cb1a31ea6290ffc3ba4d342730ee9349099cb4e81480ea06da5f27d58839059c2f22d38eda673985a9929fa22a4827250140fb8b396aa3ed96ad000c0fa48080fa00080570ee9345000ce121e58e1a46c80fa57586f64b7878a0a6866232a8bae212a5625558c2a57f83522b28e3238e8e5621a9f0659c80020da805605496a68738ee2394918e596818e4539686055c8da28791367fa400388b95fe08095d64b592da0a6831240a903242c90ca45586b67a8a12a10083fa3d0965a2fb8b4a0408ffe9738002617405703e8796386866232a8bae384878a46c95d61bd829a57f8aca38c9f0659c8e5638e835288ba56230a95564b792d64b68a7a0da815205981563b8818e0749dba5a19472256913a44f916e4289ec642e8f4201586b62b78eca0ff82653b8c2f277183860d69ed60934e9b338a445099c2663fa4e131e580fa569466319883ba384466303e8662480879639fce1a46c466303e92021e58caa03ea56230a876257f886688b95a65ac8662921a639384c0fa4d147970ee80fa4d1879632a80fa4808cef0be882e2d683925f781d206580b530bce9a7c1479703e920232a80fa1e583ba4d195fe1da8866958955657f96b257582f274584ba7078c2e542a6ca0fe9b7530bc62210e80fe81a98521a186721a39aee7028c2e70d45cb1729fa51e5ccaa0bc80fa21287960ee93469588cee3844e532eb836a84a81528739659384d55657f8f5e1ec9d1687c4cef16d955532dcbf23328be930acc2a56d87d254b4cab03e9711320c1d23b84c2b1f187c25494b5b3ba882e8d547bb20c9236874819648b44e73e98fa22c5a60907bcc2a2e240fb03e84e607b47774a390f60cd465f1dd860d139c65e0d1ced221283468188d5a35d8d729559732330819623b84e51ddc0260bba0cd139c7ba0f984e683e8509197c65e46498c2192465f71f919107bc3ba07b976a212865e20b83a9197c1ee03e8bae19783b61dd8e324e2939a4e88acf2b3829a2b24acf4e286f64e647770ed884a0d1a06235d8a960b1a0724e293824de8ace0a685c269d465f21283468188d72065875e1979e46))))) (q (q (ReplayFast.packedGroup 3 0xbc9dc697595fe0d48f3a108883a90e44234b78a7a7d5980e0738a1a2948a6297b96720939686596895a054889a83143bf03a80025ad40eb23087960ef80ea10880020e88ace1f59aca38c9f623308b4e9bf8eda76d884a26e945a0be8bd22eb8a7a51a948249e949a239829a0d48f3a23b9f862c885f62a986e61ba914e210859615e90e22558d1d2b3cfb652c49bb3b68b4e337a33e3c88e224be47d7212883e1f5946a52094760a685fa21a9c627959a7d239cbae51a949a0a6878a1c78b2285a48c30ef88c23b6959e03a87963ed8f01230c3a203a80021f5884a20f83be) (ReplayFast.packedGroup 2 0xee97124d1a5d621a84221e5967223990e2256a6025a148e740a914e394479755595fe639a57a1eaa1f1015c0ea48080ea1e58055230cb7e2e7a2ee3dc479703a80021e5830a219886a9a4838203a95fe745a5051f5d68634d83291e5c3be2f480ea0008bae21292de0ee97124809346)) (q (ReplayFast.packedGroup 1 0x81a82a203fa46e217825a03ac19607140572f3a095000c0ea48080ea01595a60ef95fe3ed96b23ce83520a692de2f487620008bae29e884a) (ReplayFast.packedGroup 0 0x1e5d60612e955d1d8cb3e3a09f39108ceda47643bf))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,16128442909),(1,14315832778760),(2,61429389),(3,256661320673644413977103364),(16,55399466),(17,936821056259771334202500),(20,34007775796),(21,7444245411029359130),(24,55673428),(26,1912937800038806262918),(29,4349225199144899784),(31,14595962014361),(33,34020360849),(34,1108825956161721212425),(40,14595956746893),(41,1996074709655455343236),(42,32130567823),(45,3501244511881605777),(50,4757210026645654532),(52,14661586334353),(53,4088545417140809),(55,1737062235410834150415),(57,52769415),(58,7260026192600708),(60,16588827079313),(62,34157486145),(67,5922471102452356),(71,13766483845257),(72,17556950048415),(78,8388132784922257),(80,49370252),(82,53304491),(83,1866621937733729590412),(85,28391767314958),(89,4493057671925936785),(95,27431608461),(96,53551245),(98,4511425704497863851),(101,105667),(104,80637207133469539620634987596804),(109,13357121610372),(110,2309849960699274794632),(111,11704361568276),(113,6837813727534724),(114,14321487258247),(118,6837815472627332),(119,16383070518923),(120,6803594789076628),(122,17555864247454),(123,1108825956162935475727),(124,3535753771460358156),(125,14179607584911),(126,13286388871825),(134,16449638321798),(148,25546016830),(152,11288799371812),(153,12531148030521),(156,17336668029469),(158,32932980379),(159,23932512403),(167,62741675),(176,16452050296461),(177,28501422229),(178,32123737735),(180,17345813475957),(184,33349019732),(186,1206476300460533611576985),(192,4600475285040749736),(195,27425315465),(199,8424893807677607),(202,16593392058001),(203,17555867385489),(204,40183944),(209,8989158426096193),(220,558200063828077570197535),(222,10066995192540174),(223,1182643179880373492203151),(224,17488078733870),(225,21381065870),(226,25543128214),(227,25543128206),(228,25543126158),(229,13078081645710),(234,50412696),(239,4348800851937407633),(240,10281883818543625),(241,3699591022661129),(242,13833189533829),(245,12529534827048),(246,6416017343713413),(255,4494080773550343349),(256,1163753641889510270259350),(257,10351220965264902),(258,32122949799),(261,4566490693019731113),(262,12254926940213),(264,33476144821),(273,8597238735465008),(274,31182112809),(280,28494047261),(283,22992986767),(284,16791486146613),(285,17488632959016),(286,34017217212),(305,17349561844254),(311,17557481424577),(313,17555460275854),(316,17556010027183),(317,6697630566273689),(319,34136996927),(320,62496963),(322,49367180),(325,49354808),(326,32397664910),(328,34273574542),(329,529875304121149771747844),(331,53549703),(341,50675246),(349,7331283851311152),(355,16452051345033),(362,17349560271384),(363,3483476473503891089),(369,8597929985077813),(370,17557486929598),(371,16513910211101),(372,23397958193),(379,14038108217357),(384,3811435706829984263705),(386,4602449328517770933),(389,16654588274325),(393,13079560656958),(397,65885834),(401,16797136153241),(402,51199120),(406,12254926936114),(407,305090405902624119503430182553),(408,3500397953556221060),(409,576683178055931193479706),(410,548644650502140644844573),(415,64317093),(416,2038411621419466262),(421,4403019969728688788),(424,13012187305637),(426,25954172462),(427,4494076709823653009),(429,10911423485731878),(430,1173419843942752261320854),(431,2289908344344033814),(433,34276208308),(435,34132799614),(436,3212343356702345748),(437,2226568056908965290638),(439,25549431974),(440,8918857475009218),(456,33484819095),(464,53552781),(465,62750379),(466,8989158440018626),(467,11052161512006698),(468,32935873173),(472,34291970773),(473,33341),(474,4367979567635062431),(475,10877012556313),(476,4261370867766303),(477,605513308206869499799478413),(478,32408968849),(480,11056491107474970),(481,14252498304657),(483,8595173534886425),(485,34136980523),(487,24199113355),(494,34271477380),(501,4476061209914826318),(502,4548016212893300814),(503,23387210303),(504,8988599809297550),(513,34139045407),(531,27955371141),(532,16662522611887),(533,17411307817604),(534,11289895118860),(535,16589222912648),(536,6977933679333511),(540,24333591173),(544,11406618723912196),(552,8918788755522748),(553,44912271),(554,41496634),(555,14665219675337),(556,6133578140294794),(557,8072368135432852),(558,14872049166469),(560,2337808658482515498139),(561,16449638322343),(562,2254617674341779843204),(563,15696547383940),(564,17556950052511),(570,10947106513543),(573,15833181032070),(575,302676207383063020954211357),(577,50157199),(578,2291745948975602421905),(579,5911824375046506504),(580,3391712454533980680),(582,5912987796862439944),(583,581386839519579392987704452),(584,10878116182552),(586,13216863824017),(587,17074703667368),(588,6624438387745288),(592,39919681),(593,4565151208675299985),(594,3392973869116583477),(595,1197078280734077411212942),(596,13357121608836),(599,13834752984389130),(602,14664814631051),(605,17555872908478),(607,20438859293),(612,1154455548531271038495),(613,5984022775561750540),(614,11688643994617868),(616,17414663260825),(617,2264094093824456214664),(623,27971127436),(626,34157396508),(628,8878991301169182),(629,14044983474701),(631,34157463161),(632,17488096088104),(633,11759150178274318),(634,13449173917031486),(636,2309849959596811950724),(639,17557488263855),(640,32930613892),(641,16791487727669),(642,14321487285390),(643,16383207117966),(644,17551302418065),(645,16383071587470),(648,11285175495209),(649,11686650724760081),(654,7191375158485576),(658,16593392080073),(667,5992758082556969),(679,11970670340647492),(680,11969020535539732),(681,11970670340647444),(684,32805067465),(685,5984763572326273548),(686,34013014681),(687,174907),(688,16797136160916),(690,8915898636247692),(692,3811454284453059009050),(693,8988393650863761),(694,577126495305366597022732),(695,29031211655),(696,276136581428261460399113226),(704,63295184),(711,23395381294),(718,24199113351),(724,66418843),(725,8811378329081498),(726,34273578143),(727,16589230792337),(728,16589230005905),(729,16035841395341),(730,1792582160349298758788),(737,66447583),(738,1108825958293239254543),(761,2356454091391522417346),(762,8178604277584548),(763,17475180986904),(769,8140671262207122),(775,65399016),(778,24176261661),(779,17419642182325),(783,27418237575),(785,16791480109621),(787,8989426861561391),(789,33318822458),(790,16592452526734),(793,34290097323),(794,1968079380881999471242),(796,305114664754767349611251709078),(799,32122949258),(800,13078079282820),(806,34288012990),(807,4401785689781578252),(808,12047289496209),(809,4331666200034627225),(810,4347074820798454808),(813,8495194906907300),(815,4511425704498371204),(819,4602093766156311720),(821,8988951878158530),(827,8984614882062993),(828,13219820810903),(830,558200063828146558086152),(831,4402418735362658889),(835,23380213668425),(844,32931145907),(849,22995357327),(850,5448761681855140902),(853,5318195852086909998),(855,22590074920),(858,28628558469),(863,591367760383243285454362),(866,17144220045977),(867,4602445885695418025),(872,17487022103726),(873,32123737738),(880,3483475990314031237),(900,2338007312130881699470),(902,66975412),(907,8989433311101073),(909,3728498226572526126114),(910,1996074250605862662801),(912,6662238422512273),(918,31322360469),(919,16040144767620),(920,26757124263),(927,34273585311),(934,32399250065),(936,8489417092144156),(937,4548371016267698344),(938,17549385808409),(939,14179603914381),(941,44648504),(946,16513104904733),(951,4294759445659458692),(955,66450133),(965,33483494033),(966,16862759955090),(970,33470901913),(983,8918444620749506),(989,66447548),(990,17419637979317),(992,17480698911902),(994,17555867407561),(995,17475177841176),(996,8989291306385038),(998,34291182830),(999,34291182782),(1000,34291178686),(1001,34290130110),(1014,207685),(1015,17556950848169),(1016,64317077),(1017,17414668774036),(1019,1206199202736232042672782),(1020,16513910192665),(1021,219983),(1022,32245084700),(1023,207625),(1024,1894190602793263113),(1026,207631),(1027,13012050987658),(1028,33191962760),(1029,24204103845),(1032,25411275413),(1033,491865409691184547768328),(1035,213789),(1038,219933),(1039,221981),(1040,211743),(1041,6803665117323908),(1043,19335493657),(1044,219935),(1046,16036111405223),(1047,199463),(1048,32927468181),(1049,1158134748675932404080154),(1051,12392097718926),(1052,221993),(1054,217901),(1056,217903),(1058,171823),(1060,6415535634980488),(1061,17131724417160),(1062,5005819829559822),(1066,1339517746444584129046),(1067,17487010552974),(1068,211767),(1070,215863),(1072,33461973640),(1073,55404723),(1074,211771),(1075,11091820987079742),(1079,222011),(1080,7444245549811274778),(1082,17488632971328),(1083,34291936927),(1084,8742249091680424),(1085,4511425704483954829),(1086,14389802781321),(1088,251891841387050181184489501),(1089,215881),(1090,16799557019761),(1092,7498148007314492438),(1094,7588219999861902358),(1096,213837),(1098,217933),(1099,219981),(1101,211791),(1104,17062864151064),(1105,28635902600),(1106,4602449328523543730),(1108,17074682395160),(1109,215893),(1110,2093475991198667276),(1111,219989),(1113,7444104811786046486),(1114,7786378383466204182),(1115,7516303143849202714),(1116,215929),(1117,7732475925962986522),(1118,6697284812176434),(1119,188199),(1121,10915890115400217),(1124,8989158429780633),(1125,6415535634976902),(1126,7507623408116362),(1127,27419548298),(1128,15828877659785),(1129,34291952316),(1130,8989294123908271),(1131,4313724856513947827),(1132,34291150495),(1133,32122949261),(1134,8460704588861608),(1137,14592729757333),(1138,28642218644),(1140,33484826837),(1141,2273100447004600392871),(1142,33484810933),(1143,34290903733),(1146,13356179985540),(1147,33480354509),(1148,30651271829),(1149,4439367835569164935),(1151,213885),(1152,17063668122141),(1156,211839),(1157,4348943173466542737),(1160,34276144158),(1163,6838848415671428),(1164,17551295594137),(1167,2328764796420014506014),(1171,6697630566011039),(1172,1182643179950810281884821),(1180,14866131530385),(1183,17137237835417),(1184,5851894564016652),(1186,8389851422707792),(1187,10946567281289),(1189,3537448471198988335),(1198,123075),(1199,6909075001735224),(1200,32252174448),(1219,17349578948672),(1223,19342573085),(1237,17212273428113),(1238,7226147490568838),(1239,12254115292196),(1244,8104385223926409),(1245,10456782878741),(1247,4600475349566381080),(1251,17279380463821),(1255,16455271533199),(1257,16042431721685),(1260,4566451854547162244),(1265,17338547059225),(1270,50412688),(1274,28635902614),(1279,17144231329950),(1282,2301059815422825958550),(1284,8810758510844570),(1286,17340691677742),(1288,6837402350986378),(1305,12530342776463),(1307,8918855859934362),(1310,11056284949044765),(1313,17074692906030),(1314,4293278740089167396),(1316,8385307077534255),(1326,16783823131184),(1328,16798722609200),(1330,23933775922),(1331,17549412349081),(1333,34157490368),(1340,22590070824),(1344,17413998744716),(1349,54583919),(1350,25678651020),(1351,8917688704402620),(1358,32275021486),(1362,16448428265639),(1370,2182737021564630028),(1372,8989434393760450),(1373,11704359508528),(1376,8986886527348377),(1377,8212001941704333),(1378,32401086097),(1379,8918789688487605),(1380,8458844703332933),(1381,7189385120652424),(1383,17419512408729),(1390,17075375286452),(1392,27425319565),(1393,19596479599124),(1402,8777708744574121),(1411,2291005908501770043401),(1418,9638992945679),(1419,8989295878964393),(1425,17556950868681),(1426,32397678225),(1455,29976250409),(1456,17556949261483),(1457,17065817471534),(1458,17478133776942),(1461,15348377131061),(1462,16791486097968),(1463,16382399448718),(1467,4401785682936487948),(1468,4401786243832358924),(1469,25547069087),(1470,17478134039103),(1475,15346766471721),(1476,33325903937),(1480,3807312189445138980),(1482,29974153257),(1483,33860679705),(1484,33484820633),(1485,28362957325),(1488,4401787343345052209),(1489,16036109831814),(1490,11289895127060),(1491,11704354500137),(1492,15146121791633),(1494,14321475986060),(1496,257992979207228885844251915286),(1497,13010707493521),(1498,34290891956),(1499,29715954356),(1502,8774266174386734),(1504,4566420322527577269),(1507,6272446084958732),(1509,11770662554756),(1511,8171104562339369),(1512,19364384388),(1514,17341779885096),(1516,32122162831),(1517,6274108104139301),(1521,7614487031007892),(1523,4566420321987822773),(1526,28096404105),(1527,4600369248871464598),(1528,17549015994527),(1529,17556937469593),(1530,19364911753),(1531,7507628376535697),(1534,21381067406),(1535,33480855193),(1537,17549015999641),(1538,16037592256137),(1539,4348696192171717265),(1541,11702210941977),(1542,31320001161),(1543,12939161532441),(1544,8918790232984770),(1545,19899930649),(1546,11689812225725452),(1547,33327493240),(1550,3428585057472503337),(1551,27425327757),(1553,5916926727877332036),(1554,13766475702889),(1558,33468265108),(1563,66945711),(1564,34291176167),(1567,33461973652),(1568,31326309001),(1569,4006810749039628455),(1570,2254617815286635663541),(1572,34022726261),(1577,261619953289292855430646852),(1578,5318192614606393360),(1579,24474904229),(1580,4494180741160147529),(1581,16661580728433),(1582,34022726332),(1583,8989433310576823),(1584,34288797329),(1585,34290916532),(1587,34288804035),(1588,13766353039497),(1590,19900945940),(1591,23380213643801),(1594,34290911897),(1595,34273582251),(1596,5992632068366860),(1598,33484780149),(1600,19661703626254),(1601,11969020128410137),(1602,44648588),(1603,22855839764),(1604,11056284545343005),(1605,4602589855015332526),(1608,34276195982),(1609,17555874747562),(1612,44636216),(1613,2253985305519728657),(1616,17143546867353),(1621,11704361571348),(1622,4402419562538360844),(1623,8917482273604796),(1624,4584434717402152089),(1628,4475982331013661),(1631,4331669437093847689),(1634,8989433991109301),(1641,6767791779635242),(1642,4472477235046943),(1647,32004694576),(1649,50409616),(1654,8812474077633694),(1660,20218437193225),(1664,17487022115502),(1668,2105997087206264809484),(1671,17209454072986),(1676,10176936299028),(1679,51133977),(1682,34290913433),(1691,8597241712372266),(1701,28367202957),(1703,55390856),(1708,24474904235),(1714,33484271257),(1715,24203315849),(1717,7329778860323369),(1718,31320002213),(1719,8811378329083051),(1722,23935404082),(1724,25277581372),(1725,32930613901),(1727,32793774196),(1732,14315974336553),(1736,4566420600218279593),(1738,17419495092373),(1744,13449173369910831),(1746,33484826777),(1749,17139789556377),(1750,24204891813),(1753,11277523240973),(1755,5992621180473892),(1760,28348542989),(1762,12389946041481),(1766,33734350474),(1767,32932974757),(1768,28501420683),(1770,13012187302549),(1774,1755725652146899149862),(1775,38609037),(1778,12254117390896),(1779,17415074572453),(1784,4169151857929825321),(1798,6274515185718285),(1804,17419763541675),(1806,33467740819),(1809,16792829880380),(1823,17556937981593),(1836,23368589349),(1844,12393574113421),(1847,16790406096938),(1848,5991532556735508),(1851,34020367043),(1854,12462159096341),(1855,4401504207959778858),(1856,17418832677012),(1857,33467484809),(1861,23398792854),(1864,64828052),(1868,34021161115),(1869,3537512990064802872),(1871,5990970301102609),(1872,2291077966096344842253),(1873,64309909),(1875,16386403653688),(1883,1921998830070982023740),(1890,4331210318522949772),(1891,4602237942708659886),(1895,16798735460456),(1897,32930621074),(1898,30648912533),(1899,31588436629),(1901,33484825289),(1904,8742592823282888),(1905,21380014731),(1909,33460399240),(1913,16589229743775),(1914,174877),(1915,8425243860378778),(1916,11759150178277958),(1917,8460704180427947),(1918,104107),(1919,22183746186),(1920,51728549),(1922,27432946341),(1926,25952075418),(1928,33460399252),(1931,30648912525),(1933,8988677405264066),(1934,12530343563431),(1936,24203315853),(1939,8777776389260469),(1941,24474904213),(1944,16797136956052),(1945,16796599294612),(1946,34289608370),(1947,14042972367501),(1948,17557215627458),(1949,17556937457305),(1950,34291969262),(1951,17144362944706),(1952,34022468244),(1953,3897949133695955606),(1956,51734693),(1958,62740106),(1959,27022144150),(1961,66421429),(1962,34291940535),(1965,17556679805122),(1966,7444104398663094806),(1967,8989225404431535),(1969,213819),(1970,161591),(1972,295535712162958065967576086),(1973,6836301899043977),(1974,27017948305),(1975,11971292707437081),(1976,23381431069204),(1977,33484255892),(1978,28636441241),(1979,8811239547181722),(1980,6697630292061332),(1981,10915477798539807),(1982,7613180284842641),(1985,34022746317),(1987,65398935),(1988,17555863723679),(1989,5912387943743627784),(1990,11548799724179985),(1992,11634164964492),(1994,19364385929),(1995,14866129955985),(1997,16588409740424),(1998,34290919640),(1999,4494256488447059094),(2000,34022468117),(2001,3645993771343584320),(2003,8386961865527950),(2005,7331704502825617),(2006,34022478005),(2008,33481125529),(2009,17419504545461),(2012,17557084266143),(2013,17557486919327),(2014,13833995626641),(2015,34022455477),(2017,17419776673986),(2018,29031214101),(2019,6415949295078020),(2021,14868009003144),(2022,8460291861991589),(2023,850138490570293909512),(2024,27019522705),(2025,34291965118),(2026,161567),(2027,55390868),(2028,8742729321386152),(2030,5588619561984085017),(2035,28628559496),(2036,34291942071),(2037,33468265096),(2038,25543128217),(2040,24206204075),(2041,1135576492943257451977882),(2043,157513921144741622433232223254),(2046,17557489016479),(2047,27417975428),(2048,16588827087505),(2050,11757088458445326),(2052,14252096430734),(2053,2301077688878490558146),(2054,20036262538),(2055,27971097221),(2056,1196884210842746260915354),(2059,5137909820337460236),(2061,17278170400908),(2062,34273584287),(2068,29032788616),(2069,64828040),(2070,28507736741),(2071,8777570231616681),(2072,34291184366),(2073,34291970798),(2074,22722979985),(2076,33484300969),(2077,17143552896681),(2078,17144230531737),(2079,22967089928777),(2080,16864778488452),(2081,17419511098025),(2082,17143540560532),(2084,32407394961),(2086,27017947281),(2087,27022144148),(2088,8460704180426383),(2089,8918444620757186),(2090,7507624214211729),(2092,17209723291294),(2093,19364911748),(2094,3898158517912150148),(2096,7444350964144305695),(2098,1155104243006303408652),(2100,27824827531),(2103,8989157364958398),(2105,17556538491567),(2106,17555867409094),(2108,16593392081550),(2109,16589230792351),(2110,32123737741),(2111,32408968909),(2115,33483494071),(2117,27025822361),(2118,2289908344344033817),(2119,34291952309),(2121,34139075191),(2127,34018282172),(2129,26883437141),(2130,2039292057778137096),(2131,32245609018),(2134,41756302),(2136,62740111),(2137,4263158111562269),(2143,34288816303),(2144,13286388871822),(2145,17557085586079),(2146,34283553439),(2147,34282504863),(2153,17486997156368),(2154,17486999253528),(2155,12527383637021),(2156,14038137640073),(2157,19873933325),(2159,17061789055513),(2162,34157425180),(2163,16588411839116),(2164,49888915),(2168,8988604113454249),(2170,6837401410671753),(2173,15146121765516),(2174,16589356881546),(2175,13237654550507049),(2176,6993531675988217872),(2177,11697505984042),(2179,32407395983),(2180,8985372406915716),(2182,34022738645),(2185,19342572045),(2186,9997661133616148),(2188,14592727393421),(2192,21221620241),(2197,62740109),(2198,4602590340760041640),(2199,32930615461),(2200,6624298947344396),(2202,11699117913647),(2204,53577357),(2205,28494080647),(2206,7472853366680201),(2207,14657823253125),(2208,24607800974),(2209,25952075406),(2210,31328406153),(2212,16592452820682),(2213,34022468292),(2214,14045646463567),(2215,12254106905109),(2217,3507137474295717975565),(2218,4472477100292633),(2220,29974669352),(2223,8177159421108877),(2224,10351839440555529),(2225,20218434833935),(2229,17557488230047),(2230,37782047),(2233,66436796),(2234,16035036089990),(2236,12530342776457),(2238,31320526473),(2239,21223454745),(2240,4204719950711295108),(2242,61164169),(2243,8777842682063509),(2244,58486797),(2245,114241),(2248,31316855437),(2249,45700749),(2252,17488096091182),(2253,14179607584389),(2254,16513914171934),(2257,34290919577),(2258,17557489019545),(2260,17549418652825),(2262,17552508808857),(2263,17140997254809),(2264,17419495893657),(2270,7803475643905615884),(2271,22830933541),(2272,34020361869),(2276,14868013200017),(2277,17074032578728),(2278,26351273997),(2280,31998403121),(2281,14167104066076),(2284,12392500368516),(2286,7048441742037636),(2287,999698563033873587408498207),(2291,11976529170960),(2292,8988604112642702),(2294,16860475116164),(2297,34288008375),(2298,17350658479796),(2299,29175148210),(2300,4476207521075644552),(2301,32527967893),(2302,11697497863727),(2303,50687647),(2304,295536007888346133676176406),(2305,14595962014377),(2306,17556950057647),(2307,16383071522319),(2308,17074703667395),(2309,2051487103507484191878),(2310,16860475116173),(2312,4602590134457166511),(2313,16513913647646),(2314,32257901105),(2315,34291178679),(2316,17557084270255),(2317,8918513877615797),(2319,12529525097017),(2321,32407392913),(2325,17557085580975),(2326,34273582751),(2327,16588959982220),(2331,24337789573),(2332,16588946610312),(2336,22853769784),(2338,66945719),(2339,14316374139532),(2340,27025814161),(2342,16589228957329),(2343,34291968205),(2345,32408967825),(2346,17555866869393),(2348,24203315861),(2350,12527377613369),(2351,4602590340760058056),(2353,7659993914521965582),(2354,25543128079),(2355,34291948220),(2356,11972938083379780),(2357,14867740567176),(2359,12048769031279),(2361,3500960628496994436),(2362,25786612253),(2365,8988604112669841),(2366,17555867409097),(2367,34288009911),(2368,3027448872040132006408),(2369,11690244595759),(2370,11690244595217),(2372,16383207119502),(2373,16383072362129),(2374,17555867409038),(2377,17143954774676),(2379,17551303466641),(2381,31320001173),(2382,33481150168),(2383,17557086397103),(2384,8777846453816024),(2387,34288804015),(2389,17556950045337),(2390,8458018987737105),(2391,12531150970023),(2392,17546996429457),(2393,8988394725660298),(2395,12390349482628),(2396,34291968213),(2398,65887403),(2402,2328801178442146092186),(2403,28367202948),(2406,11414963772969),(2407,11423687925289),(2408,45700751),(2410,16035841395332),(2413,17549555482265),(2414,66945695),(2415,34154281593),(2416,16517134873142),(2418,21247109770),(2419,7612355522146952),(2421,34156437696),(2422,16034633436815),(2424,16386830994574),(2425,13218336499741),(2427,7366886725853833),(2436,17488607769104),(2437,13766481745545),(2438,17350644554798),(2441,2273100658525699920039),(2445,66940575),(2446,11056491107476509),(2447,50687663),(2453,11978407426585),(2454,4566454199868529291),(2456,11976528378393),(2458,6624015867451912),(2460,8774264563774097),(2464,3876132708717076),(2465,11056636599492125),(2467,34020880053),(2468,24607800977),(2469,34288004767),(2472,17133874262673),(2473,32932973188),(2474,1108825958292836601350),(2475,16797136160921),(2476,3771918435577307277),(2477,17411307819173),(2480,6697561039654559),(2482,8989425383592103),(2483,3392699689545523247),(2484,7754676517020300),(2487,8989159110836895),(2490,17419511114434),(2493,50683551),(2496,29031207047),(2499,8390053165866123),(2500,17138171854489),(2501,17139657445573),(2502,17139791915673),(2503,2291727052898125783088),(2508,33483497641),(2509,2338007312130884600977),(2510,8918854247750298)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29252,get4 s29252 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29252 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c39c7512cc0fe0bc9dc621287aa1eca46e81a9e9e0a8868612ca41292f803a2df88e9174cae202d8792000884a98d89f21ea88c221a9c75101c40645f8d510cbc33e0bc81220cb85d220b8eea33b80aa0e497de1bc865f19782e1174c12200082f21e486ae90f85d29b288ed25cd52212e95b123bdeda6e4892e26e984a72046af21285d274589710cbc33e000879298d8ace0bc9d161ab832e2b5a6ca2ae800290f85d22129eda6e4991623b4ad7000a43e1749be92b3c5d20bc9d161e48002048884a25cc7b22b59bed23bc97200088ee2b394d2551954e250953d2b3c4ba56c83fa53946af174884a1ea8acd02dd55e16d87961ab92ea0bc9d161e4884a2c08b1a02d99a52c6c002544873a6fa4b0320e9bf12b8c3ba0bc80024d38ae24c29d164c887c612e9bf220b931a1c39be92b9c23e04a9dfe1284ae316d85de4c245ef05685ed2b5cfca98684ba5804acf90f9c75197c5f6874884a30a861a1979d8e074a5e52acc94259849f381a82a249c8ae603fa46e0bc9dc62f898c200e88ea0708b7e2e7824e0968a5e32f49432c98c962268a1e44047273f49341191cbbe191465f2eb80022c98726197491f3f48fca5aa48c31c9870e558466b3f293490cfc84a0ea80023ef833d197ce4a19a433f1e4833e21293d620b90ee91687b24e093a216d87c6724433f27c833d118c16a34a85350cfc792250884a4f593ca4e693a21f0846207388327dd8d760cf93d21ec9d6612d9dfa2ee97d65f49a222d8891e23f44634e8939a000a4ba4978942212938212e8fca0cb93d24ef8f462b399164ee816a2aca0024ed846244ea07e1978d360638f9a2c58ee60e19d162e688c1118ca1e05a8bb64488996226a11e1184acf4e8800221287aa4e291a685984612acd3824e6a6ca4de83fa6dda32664649f33f48001247c9da4ef407792980762c08d622e5891d25ccbae2ed9669247e4363dc48d31408edd232c82e5f8488719e9ba91f7d5761ebc51e63c478b40897c516bc81a16b40fb03e90e91dac08638b45ab22385a91d3c672795423f08f97e91c8cb161c8471f2eb9905048cef204841ab3598d5a35c819630641a306a81a11bdc8862b846c32fc891d1afced680546b72c289f10dfcbda0df46032cd860116be69216b46af1f796f9199ca1e83245eb472868e2ac42eb0bc93e90aec2ba22e40030ee81224d1812248085ea00081220ba9695197c95a3cf45eb0489711173cbc22979f064e38b0282943473b18f3a42c90ca48486c21d6834627a45ab2ff8c161da45733ba9e7a3598d5a3d186e1131c83235d81ce139433f35d8ad50bad2de09cc2f282a426722388925b740ab9a58e7e3ba82fa20b8a862d095828d682b60cf82ea04280aa3fb416746a9ebd048c4c60e8800221285722d381224f694a6395816609c884209994763b682fa6169fd68e486ee0a98c0646842670e88e5651a816652d948221282664f642730e89482395946a1e2816652d8a8649e884a4f68b4e09994763b682fa7f5a3923a2a27e9ba9eda46680da51683ee1eb871e5ef8b1a6f888f625c8b61099c7ce212869e1bd86be17e883e21a82d6718a27e232416749e884a3f585aa5da9aca20d41230ee83b60598266048924a9ba8fb609c41230998f8604882f22f8884a771a27e2b3883a7f6a1d20e48b7e2e781c24d58039099ce562a18be22d383ba099934e4928ed223498c62f985ce35c8d66197426704882f22f88b4e2129dc689f8ace232826671f85cf16a9149099c83a4ba97ed048c3ba099924a0488fb609c8e827a08bc231e8e11099cca20d686ad048ce5630a81220bc8b4e4d392ea56b96065fb9f569a8a692073980e0d487be2868a62294a5ee09995de59e96625a3833609385fa2ed88da0a081520da902a42c90ca44d86b61d39df20d1c3f612da4dd059cb4e21292c64cf816699ca6a2573959a53f8e3a55387d20fe834657d883a17ea6c26ee457313183b600093c249785720ed8bee2cf925e7ce85ab3b48e8a3a48e6a78d98c515ce6ea4f444c700083a20ee83b616a85720e885ea17384c63f094b5131c3a217a876213145eb17a86660bc9dc63f092d246646670ee8fc24d045eb0bc83ba17a92ea82a934d17ac76219985e9232ce562d3861234ca5ce7958bfa040a52623246670bc9dc671f919917ac3ba3ea45735a494a64cf816615c8fc25a745734b1a672566878a9a894fe17a826657382f295895f655383521f085fa0fe86661ad8f3642f969a420a0669b28d3615c818e0e1835a1839b8d16ac3b64f08eca0ed8f8e0ed876216a4fd7386a53d30dd3ca30d96ad2f9ced26318be65914fab4d28fce4d04be73a28be53d0c19629485013a2cb3e3a2a5413cfca1e8024e573a49f0e3954f23793a0713c0d69e3ed96993b8c58236a4e573a482b66d5a71a42598823074e5379a84f131ec2a60ac81d930dd5d2568a11a57e41674b181664f04acf8d79199282c4d26bc49bb57495520fe950523bd54257283fa53d48e72828195) (ReplayFast.packedGroup 6 0x6f584826f04457115843e8c28465115c43e6e58ca2610445387e8d76535443f114843e11684561139d2a8c29b3d116c43e1169b090d9c366654445b8c2845d089c8660009ca26199c9a654822626285464409325114c452619845a71d44531148d15119db966b484666f0443f110843e71d421f08798ca08398013e3cf8e5544feb3fa8f7544ecb7a80d51370009631445c3320ea510362e8b9654050f33dd8e869ad507758c80025104a3f975a25a247ca3e2474c6b41d8c6943ac63662e447b65798ba2f1847a2e589b5439d53200093f142cd3ee42bc00253a4f5779ea13e7ec4f533d58f5262d50ab50695310c7cc760c750a731091b9428d3d23ec93d541dd0765ad8fb25ac50773ee8fc65ae4fcf4d18fc64d24f8f5558fc65564a3f28f96363f396b128fcfd23e34a3b28f8a393edd076582498754394ea3ed9511105e13e105421f081821e60449832609d7a261999d427e57a3e6508f95e8fa141dd65e3ed966141ad5325b295593c0c8c22268f01261c98675d498375b898a2609991367cd123188c423e48d9d376cdda727445f727845e71d50337289caa3d89c763bf96b112ac50a09284a92c0cae23c18b0105ec03273b8179407cfd250a4fbf5118fbe5134fef3dd8e863188b6696a81420078fc93face868f64fd79ad9af13f2cd122284fab3609af200285093e4cd92065858a837494b0088016046422339a91d1001c22200143830e0953124fc06624f8c1e793a3d924fc06696a894a24f9e4e7ce4f8f3f19639282daf23448a0937ecdea37e9d793decc4243c4f5b37a8df275f45df17785ba17594c53b8d60a589a682587486b3858a6a883886a4ca82163b84f3f664820a6894ee7793a4193b8c22a6324c2b3c19d41151cc2a4ca40df03799e615099d1037c546037423b6048546615422308e82226654beb1298c762fa4e8b3448c763b8410f019810d247d63224796a5100d1ea1004d533a29611219c87e3549c7621994292c6cb1a53a4c5f4ba92a63ef92dd101cc5e101408301c80822714b8f2bf8b8e3e64edf668854e6474ecb20aa3e522cc13e22c49cb27294293a2d67a3ed967539fe1ca5114233600989a263988d001d80208c8005354c87e3544e3b99a980138be6124d14e13045811e2d391f5355cd5630184867604d6761584ee6264d573018f621219d7d354c86a50a4d171139875328c47e6f04c7b55796c65564c6b5a9a5be5aa4b1b2c69509314d8121219a2930ad34a3f29345301d89a3d898a12fbcbee625847e74a4bef121848261d491308d89112f9dd6a3d89d612c6cfca5434b0374b84ee7074ae370f84ee75f4ad760d851262648b315f88b1032e2c641a8ffe060919e08080ca69e45f33178d568b042130fd8ad668b9492761821217ca2c52b5c5126d799c267c854e08485f3417908e21a85f127cc9f26b44acf37a8dd27614ab37e193b127cdb961449bd9126cc4a214405f027849a01749bb1d088d125ce05a3de9e91249c926782405f017824a8c0494b318849e7e6492356f95320fe94e9242cb2242a48ef27ea0a123ad612230d6262269609139c83235d84e5212cd723e48f991f4e29a5938a32599479328c93351dbd60657787e6557473b57f84ba55546f31bc96aa34a96751abc6ae24847273458f59138de028c889bd06fc1be65584e268c46f33498d2e59b46af0e6876d19ac39a52d465f1439b65174c0521ed45c36b383e201e833115cc39e4d244b318a99490f7c002056816a4c943cb05b919a0bb82f64d643bb34b91590edc2f27a143a30e793450cfc39e4c641bb0e7934d048c98e75c40ab3a082c5000c3b60008fbe0e881220f283ba02a94b64c08f463baa45602a80020f784b23d180aa49e884a15c876a62fa42e52994a25278d363598d5a0cf946a9a3921690d81aa90181b90cfc0aa0cf829a9a0a11652643df02a9462000945a1ce85c2520946263ba505048c3a204841bb0f78cca31441230f283ba02a833e00094b64c085d204884b203fa05627f412302a833e0f281222ae94a62eb800252d83ba4c085d25168fd252a8d7692a876a52794a23838a622509499048c3ca02a94b60ee93021748f462f7947649e833e000946a04880fe520a1665298a862f081ba03f9fce31aa069048c0aa51a83ca52d83ba4c085d23d194760008122520a1665298fd252a8d7627fa21a3b9a17e2428e0d174c00202a94761c3884a51887d220d85b671e44b33f494a90f2c0aa00083a23f294b102ac0023ef80a90e5c2ae0f2432f06581d214690ad02ac0aa0cf832e0eea56200083967dd87250e5c00295886690cbc7920bc80024ba83ba4d39dc632881ce2e6835a7b5832e09c969e2eb80465448fd25ab980e2d89f3659e8ab25a34047328835a07382f2771927291b8aee011432f328835a000a692577870e581884a56b87aa183894902dc35e0e540ab0cf82f20488ae202d832e17484b220b8cee02a8392197980512ce42a0cf832e0bc9d161e4800204884b26fb8972)) (q (ReplayFast.packedGroup 6 0x42489f6097c30a0e283321b686b9091e13e33094d5084c22600188660008e0a383a5da0178095013c04e29589860849329089c0063829af2125a321088ce0a0018e0e017821f0238865084c0c23ed420b7f583a9081c0fa3faa5d507bcbc6547417b14893d904ac0125e8412314883a9001c87e0019bda6e5812a0019bda6e58dea41d81ee04880066f68e160928d16044817907bcdda048c00610f81226f69b9637a8cde41d417b6e584ee6de412321f800621980020489bd60f79bc1048c122001843e12789f1048c43e12b80066f69b96048812b147991d048c0066f69b9637a886644d843e12880066f69b962b984ee04a9b79044c13277f404f73b995d001c87e001403f58b8f99001c43e001803e142804e127846641d404f001803e044850a0508866000843e013845611984823448c6233480ca23b98b62a38c1608888a203e930e3679e723e489ee0488bca29180dd048cba20518da5044c50a219800210fa5d62478f463df8bc62f0a05a044849e119898a0489615044c866247a5d63d18f7e2dd850a3dd8c4a050800241d845611984823448c6223b8cea62d8e1e3e7858a77da012037c21e4ca403f001843e00f80de0138456119849e32e8cd26bc8d1262d8c163f280fa3ea8a09037c03e001843e044804e11584661208c6233480ca0908ca205e8a4678b81967df80fa79c8f9e36780de42a8d8220c9e4e4ff417b10f84663398cd21158c6212088660008a6660f80de05e98b630588a203e8d9242a417b3619531044c03e0018866000843e013845611984823398a7227e80970259329032cf0e3b48459023c08e025c91224c404f001907500fc00600f804e092848241d404f10f84ae00f8006247a5d63d18f7e2f18f7661ca13e770804e01c983e0258456120824229380de06594863608df9025cf463df8bc660f8bc23dd807221982e22dd815200092aa26295e60d4956a55fa43639d9ffe34784f20378525013daf241d845634498b63878f9e162a0f900fc006247a5d63d18f7e2f18181001c86610f843a36b803e050850a0018e9a0258ef2337a7323828a5e2948d12782819601380fe03b824681c8c4a79f8f262bd80ca089851e75f9a2e07b9d75032c3aa0d983861a4a56d013c202117a1620134097001803e1428dae219800210f843a025849e3858a5e09190fa05e82260008516147816a0e09d7d025c43e02584ad013c04e38e851e05a9d7e68b9d7615283c5013d99a66798020139991025c00600fa47200f850a10f80063a6820236b8866000843a782825e3808096032851e0449d86417854e88040cb3b798aa03241130328e3a14799f276140cb60099f2668409721980027289952725898e584400700f850a0508dae219843e10e80063858e0a34480ca019858e025a07231282062958a420659e7e3c9a07a2cf811289d8366089822a0234207142843a025a0723128e0a0508e161638d1236b886600090fa08182260829e7e48e815e4a8420b76d8869081c8660009ca265499fa725898e0819325025ce0a0508e161638dae21980020848a42025932a089820a68a9a160f7cf0658d4227666999e632a2623088b89025dca271d9c9e67e8c223c180964cba6aa0669621084c50a219800243e817a0848f3e089820a0579a2a68583833c19619089d99a632a26207b42134c9932e048d2be3c19d7e048999905edca271d9c9e6548c2a72540cb0018dd9023c0024ca400710f803e142849e3388cde3328cb236b886610e800638080ca290819665794d61518f8658b8f9a0569eb665498026688d023b7808e10140cb0f78a6a654999e60099a22738ede34185f1001c50a1278cde2198002089800648e8546440841625c89824c9403f05e803e385824a376403f00f817a10f8cde032812b04c845260f40cb00fa30a10f8cde32c807205e88660008d6603281862978e0e04a87e20848542707832258d93ae3bfa06a7519c45084ccde71d90320c89d4681a93ad04ae38211e40cb10f8cde32c807200c812a04d80de03285a61f88d6237e40cb98683826498df900fc17a10f803e12a8e1500fc17a6bc964a04c843e33784521d0a25687a8e0e0909af204c843a2b5821267e808e061803e0329ca5114ca5e43a8452383417b05e8d1601c8e0a385843e060817682d8a56008803204c80de376811215d8d6235b8dfa1f88f227414dfb3dda4362154ddb12b843d359cd666194d17129843d05ec43e05e8d152b9c43e05ec07205e47e35358d76986417b3378cb20608ae605d817a04c94d603787e29864d176bc81327ca8ca3128843d244c91208399f92b5cad66194acf3dd8c1e247498b5108002590457715da4ce955a61915dd06a0e09f5a21545274fd800254d448337e857672840df037a6cd119cf5a3769ca1117dca26199c9e725804f30889020138525115cace1159ca1084c50a36b8e0e090821105ee13e05e995d10fc43e21f90ae219445b3dd80f90d9c36669e445736d9ca510fc43e6e58456) (ReplayFast.packedGroup 6 0x88a8d2a80b41572268b22057821e289820e055911d0b2cf360d490e10b0cec66d0425f05a825d09dd0ce51e425f28780564478995091c89a0a3871e77aa229090c95a287899108ec7a6515423705883b9059c82a059422b3ce8759085c21658a9099085c236085822a5fd4233874922d089cec27ee422319c86e5087cba67e742133fc9441082c0023f49445081d3ae1c695bd07bc94a093417b09d860d048c086060411722388922394113006860d043ccde3368115037c002032cfc251340b33f39341025e1aa4f3408b5828a1e58740734f583b2513405f4d393423ec9349013e1a64d1400721f805e013800601c8456119848202284964e78c4228f90a63fb8a4e03e819683785962318ca6048408b001807207b8455017c0060178142142808a21f8071023c40a93f9e39022c4561198496102405f21f805e001808a125846601c408b022800646d9af101cc04e41d405f001808a31d805e04a842d017c072001805e0224073001808a5ec8c760138072552842e004831e6bc817a081407302280061609af201c804e02384661208a3e3108b6642980ca3fb893603e8f1e39b84f1023c0061609af21658c76013886600094ee4aa80963fa80fa360816624f8c42023409700185826bc804e3de891e9758ace9088fd5023cbee7279c761229865022c87e013845641d405f1658875013c87e001805e02c8e160138096297808a858808e1249595023c04e02c8e16025a2be142408b02c8e160258a5e9118202017808e35c8196356804e10e800631d8dae21980026bc8142124807278282c2037808a0438f22280a071043c7e20439295022c08a619410f2b88b025838239037c00601781426bc80720238d720658d5a043408b67e9c767259c9e3c18089025c05e0238d760018c76025a1624f685220b28435023c04e02c8e16001805e31d8866000808e0378a529118a5e3a29af2050849201c9e0a0b08112535906a354a0724a588c23a48b3e81d8f2610da05600993ae0af981d044c0de02c8e16001805e2948e8a050a4462979af201c804e0238c7636a8d0a3038bf63dd8b523df8b6e2dc8bc20449f7e21541131248eb21a4852e81a843623d825e0ea40df001805e025808e858804e2198002082849204480dd082ca0a017409701380b2385805e21980020019af205084920b08095023c04e02c8e160178d36219800200185823588d7a6bc8196124808e9118a5e782820a5358d5281c8c4a1268e6a79f88c23b8a07a62383164eb420b017800616081426bc807235e8196358810f31d8df9023c006013805e1609af2124859a087404f02c8e16001805e31d97b20138d7610b842a0c7852205093da297852d013c00601797b202c8e1631d8866000804e05085823a291a229480dd013c0b238580060178c7601385823a2842e2908a5230f404f001805e5ec80b23858c766bc80720138a529118a5e0929e0a023842e10a8daa02b8bf60fb810e535906a3ed8d521088f024a5410f6bc8f762d490620e19115023c0b2013a4466bc8e162979e0a001805e5ec851a0928072219800216589520238c4a3dd89863ed8d6604384863148d567578376525410f7258902727408f0178d6200197b2013851a02c9af201c808d013daf201c800601797b202c8e1631d8866000810e468842e008802a30f8a4236a8bf62ac804e41a823a619410f001805e5ec80b231d820a3128f76535821e027810e7d88431082c05e35e8196358807200180b2023cc760fb885202394d63b98c1d02cc05e02c800612581ef6bc858228240b3017800602c840a05040b3017800646da3226bc408f39d8f75017c0063828e0e0178142142849631081ee0238a62297892642c820a001850a1258c6e3108cf643c8fb602c8d51082c49631b8c4233da2fa60698d261686926b240b3001850a219800208c80c64eb8b4e31084960fa801201e9f965d1408f00181421428496976886600080de125893a019a3b9017c0063828e0e01782260238f42297983e02c820a332962e25da42e15e852e465420b02c822604c8e0a001820a9599059082c08e3d08e0a383800602c874a2988f562c6822607b8c3a297983e090805e219800215e84e63e98fa22bc8b7a4e9963a3018be60828f6248f837668b420b72a846a6d840b30898e0e0238a5e0908a622948f4204c8006382805e31b80b233794d62d4951e2db8b722f0821214b919e082843623d825d084c13215e838e082d19e24a40b33828246383808e0908a623d080060178c6e219800233d90b2082a2ea41680b202b8eda7f582123ed906a4eb80c6619989e1549811084cf768b9940a547420b0018e0a383824631b808e2988cf601782129a48209084c0063828e0e0238a5e561408f08981320018e0a383805e044808e084822215fa56642441ef976826631b9e7225da42e15e9059023c22604481320018e0a383805e31b886609182123378ce25358c5e2d4a2e654781ee2ac8b722f08a6a01b808e15f88b2))) (q (q (ReplayFast.packedGroup 6 0x96d94b100fc03e511803e57f819a00f81f608e42972d2a1ce04080e6935935907dc3524b7a5b652b839e4d18872922887a61b95d61ef95561e090da414990206381ae5a18a5235ca51a26e8255066c03e57f8f3600f823a5a992de349819a4d1887288494ae92281f6575428b1d782821a1836a054862507dc7ea5a9875e61b8f8e1ce85be64490d6436907a420905214d8462640815259c818e06b9f225a1950a29183fa352a511066c03e4b7823a0e7a5b652b403f08e803e066941e49ba5b64f7835607da48a21e986e50387be4fc878243490da42e90527bd99024fb818e06b80fe3a841f749ba5b64f7a48a4bf940e07d81931fa835606483821e041f761b93f1066cffa00fc28a488828a08e803e96ea48a61b8f362f7947651899124349172455819a0188a860ad8b420349d2262189d21e28c66102419b51d8e3e7b88282826a06a526a1fe274403f96e803d02cc646018403f08e80b29228f360a28bba1d7927a4c09476056986e51884ba16e99121f990d2435993645c9106455907a0a0853614c9d2234b949e06680622d083de79988ba17aa0ba39e81aa00f8e09066c33202e930261b946216ea48a51d927a2c98e3e2a78896066949a87f945a8789cb25288f067c5419b51894764c0a4fa295a09e52881f626f89d2066a3261c599e102cc23a02c88720a588220bc8c820e442bb1f98d7d0a5c28a90940b30ee828a08e80b201893ea0bca42502cc0b20a09d2290988223f18f9e52a8b9e53340b30d48bba1d79ee202c9162056a3790a2c23a0ae828a4c7887a1ef986e92295b254a82e60db82820ad8296018436f54a95b281a8332539a2f296742970d3875e7b8914e458904240f837a88a818e06b95ee94695f10a2c36e08e8bde0a2a48a61b82962a182b62d080d282698860f5878a112a396134840a5d39521102c4ba16c9b6e6fa84426dc42970ae823a0a2887a1ef986e9228f360d38bd60db8bba1d7806229e8b2638f82960b98ec20fa8282826a06a0f583ee54fa1fe47882ca4599eba25588d693d95450fbd9127b29ef50face3e3cd8bba7b8914e4589156432903e481875a8a983690a5c06238f8f362ee875e54884ba51e90d2432915647e9ee23d9828234ba09a81a95ca0f58a5e16c8e165628ea6701428b3cd82ba08ea48a61b833e0a280620ad93ea7488b120e7930a64490da414990206381ae4ce884a21e428b1fa8f362f58bba1d78a7a38f839e49092464c284ba64488fe43490da432915641491fa7b899023d9828a0a581a606b819e34b800f348800d0aec2ba0eecfc657e42bb08e82ba61b8f363f18f8e92295d264490d245590ba7bd950681a80d20a09ee201842bb0e780b108ec2ba0ee84524da823a4f983ea20894267c4a6364fe96f60fb94150fac82250992765cba21210293fa5bd84ba0fa941680e88ca19c80ef03b9815102d276884945210f840a34a817250d44530ae93620ee82ba114a5ba4f8445311483ba0ae941e4f788227c4a6364fc96f60fb940d114c2ba51182ba3fe443f16b840a03b806e60943bb0ae83ba4d844071fc87810eec2ba51282ba50783ba0ae84063cd83560b68bde1d7986e4fc84ba1fc875a43690520de818e06b943a2948d72946a3d2095884e2e38b762e58cbd101cffa51143bb41382bb0ae93d20ae83ba101843e96e936d10fd3a23cd83521d7986e4e084ba1fc875a436905210fa48a4e6443f64081ae4ef8a5235c8e0d101d1520aec2ba101442b8fe95d1102c81e37087b9101c39a96e94b10aeceaa1018d2e0ae8bba0ee875e0d48f3610a843e40a91fa88a8f6660b82820a38e32102806110fd0ca10f95560e6991252ba636575443f131839a52b442b3cd83521018d2e05a8bba1d7839a21e87be20788162088b1e51d84ba51e82de1c68ec243590da4329ed241e903a47e85f614ea22a3d984170f39cf9102e18a8639e61101c3ba0ae84060e6a5ba52b44073aa8b366308f360e68406297a54e21e87be205882251d8b1e0b7871a3b0991212e90d245590ba7b7822601883fa17a89d2526a1e25288bce236911a5629755101e5ba52742bb10282ba0ee8f361018d2e3f18ff2208a636648a5c2073846e3e384ba1f99c490aec2ba102cc5657e42bb0ee8f360ae84075a9982e98d9922575818e07381d2555873a5a185be64487e6350a4c643542bb1018f363f192d23fca21298da18e648a5c20ae81ce5a48f8e7b78abe64444073f1966d0f1c6728fb43bb10183ba25e81820f1816a4e886ae7c4a6362089382087840a4e643c710193d210193ca10191410eec4064bd84060ee93ba05693a21ab88227c4a63664883c64e0821e4e68eae102c4ba1f99939101c3ba0ec93464c886ae2089f1298d930a087931a0fbc4ba0fac71a1f99c210f7cbbe22d43c735c8c9a83a43bb4b083ba45093d10eec3b202c438f63780610e2cd923b243837ea99010d9c4ba1dc431f3ad831a06f43170fe9ba50b8ccce93f421f0a7908d083c35635f415f2ed816a) (ReplayFast.packedGroup 6 0x778b160bd872207d8f25077c05e5979c3a2d396aa4b89e220d082821a180ba7b5a14a59d816e64241b34b8977a31a412701780a64f4803e0ae8c69029c05e51293c6017803e5ae96aa51280a657680fa9bd955903ec7ee3b18f3a34f8275029c05e512a3fe4f1405f00f80a6581803e02981b200f8c6a029803e5138bba5ab8d2603e8f364b992ea1d78e560ae8b4e5a795de01794b6201839e4d388720f69c3a5988f8207181260b88f662c58ece8158e327cb861e0368c1e11d97461769c866e986a671a41270f682e62f58a7a2d383522ee8f361d791fa48391fe41090ca830903a457990298e875a04985fe12d84c2077a06a0ce9d220bd87225cc81f75d191ba16941df2c88a7a2ee875e0a0868e2a9a22a6d28e4e3ae86f6444405f61fa67249f977a0a0805e1ef993503ec03e02980fa06cd63e053c00251340fb029803e4f5944e19a803e31a80a600f944e2ee96ae3cd8d2603e875e3d98e327c3a6f65578796745a20503ec03e51391fa432a3fe9bd95de644955d029c0fa00f8c6a3ec814e08493ca57e94aa0d587fa51092ca4b38f322f4803e1d78b4e39582ba5a495d229e8ec60b9839e4d0887270e80a60f696562c881de486921e4899ec607d911a414836e08a88da23788e264084be13081b2401900a2578e3602c41df59595fa52a95d20e793423b1969229e8b4e2ee87fa4b48f322f489ea34d8f8207182fe44783825a0a51607743db8269eda0eec68e7c343830b98a7a0d58b22236911a900904a27699010bfcd3657483561fe8f322f4875e41090ca438990208a89da12d9682169a3be2c49f2e39840a70e793423b1969229e8bba0d587fa3cc8bd247e920e41090ca48490e244b99020db89ea063955234d89da5a0a51602981df23486f259b8a1a05a9592266414f3ec90763ec814e57e94420778fae5a941df4b4987e99c927e0a0823a4d0414f03e8fb24f2803e4b08c6a57e94420d492d23cc803e1d7a6f655484ba1fd822a4349ec642e921a8ff95d23b191866d089ea11d968234d81d20538b120bf9f0e077a5e287a8e6e1a289a5053c1d27719d160e18b9a0d68a0e053a1ea29183da061437799893810c5c81221c90450aedaca1a3985908ec7be64d86a9083d35a09540fb03e803f08e87b200fa3466929e7663a97e61a3986e083948256c941e54a929e83791920cc980a4c795fa16f9602349a06a0c594e5083c23a1ec803e8d1986e39580621a38ed22d38382083a07a76d837682e420f79d97e68d18e321d782ba512940e4f794424fc8baa1fa820d0aecbae0d482ba15c83521d7833e0e787ea4d08d7e4c242bb1d794b252a94760ae94610e0c23a1ec803e8d1986e1a2868e5f99e7621ca06a8269e2270e83325ea82f60e09a4a5f9905a63a8ed265f91ba302909e6428eb6102824a08f935a6b5955223487d10e0c1ea464437700791910c7da8a72e8a9a73642e33cd8d2663e8f6508ec31e1ec823a0dda40a96e81ea0e0860a20586760b843831eca5ba22a87b208e8376902a5ba0e0831e5ea83ba4d8939a4e0936e0fe839e12e85b26dc92f651986d667781ae4ef43bb5ea823a90283823b49db64778b1e12e838b16c83236fa83220c6984e89e9a550ddc3760e288a90ddc7b292287b20c7875e0e2986e2c783764d893d24e693ca4de8bba0d48d261f990660ee4377107821261b8b1e08e91de018875e0f58baa3cd8d260ee8e323d991fa43283760db94750eec23a61b8b1e12e9f3a3078b4641683ba0a790a670b9b861109af90eec23a5b084110e2e5ba1ec43830a796c10c7c31e92287b10dbc3561014167059838a065431f1ec823a0ee838222a823a0db83ba30783823a38e6e38c875e0c793624f4939a4db93822ee83521fa8d7e0f793c90c7c23a0db83ba307868a1a3831d0f7c1aa382431f2fa96c20c743bb08e83de08e8cde3348cba0db83ba818829e22a841310493d24f2a26a4e044132c784ba0848412107d3c65124413349a2050f7ccde3348cba3b4a1860eede723d492d10e0ced29b743773cd90ca0dd93f24f787fe0d587810ddd0ca644a6550dbced2839881e0658d8d094d63a000944907dca7a2ea916d066c29e7458b1642740b334b8bb23d9408f38c8e3e02c403f00f96b200f808e51240e781a80fe1a19092465825a0938022297919d023c03e08e96024b880e696d94b20e7934a922986e576955a12e808e81a80fe5d986721a38686815919679a8cb610781aa335408f556950e1c585b20fe9b920239be9039c03e4b8823a5aa819a21ca21252c81f6576825255685be0dba06a03f955a57682e6580868642491967c8825a00880e64678a4659786825a2436f55695da54387160fe979e4169b91094d60221c92e288494b21fa96aa207836e543a06a0a88686094436f176871671e425303f9766104a4e600e813209441f700f823a21c92e288494b25aa9602205a4928d48eea0be8222597860681a8c8a543892e1769cae1fc837655681c667f419b4b88572)) (q (ReplayFast.packedGroup 6 0x8ec05e003811e077809a65081ef07b940d026c09a86041df2d3887221e9c3a2b784060f7980a33081de2d881d635e9dfa16941df065819300e81c60ff8d629c3411f003811a0179942047823a50393f206493de61f868e077423b017800e046811e39580622ea8a7a6508f322f4803e1d7815a06784fe07b8ec60e7946216e84ba9a1993623f90d67b18282255907a48685366d089ea34b94a234d949e0f79d228229fae2f68a4a290a01e38441ef0cf9475067d87e0bc809a0a0823a0e4411f39580622ea8a7a6508f322f4875e4bf930a4c683529a187f612e8ec643490da7b188fe40e905248689566d089ea4ce8d3629293322c8811e4c082e6640a40e446411f4bf875e61f809a0a0a0f288a9335046c05e650803e21e841e21140bf9b09b7d003c00e00f82c2272400f0b0805e4d8800e4bf819e50380be1a2811a9bd93f20c9940d02fd2fe4d8a07230793ee336871217580be0479861067d2fe4d8a3fe046c3a64f7400f0b09362507805e3cc803e1d783764f78356003811a38c8e6e3a38e920188a7a2ea8f82214a4a650c80b247ea0c201589562d89439046c2c2003940e4d883764f7805e00fa07230793ee3368712067811a3b182da507875e1fe8f320d5a0724fb87127b485f63078cda50b80c62cc8cc2321926e50e81a60188b3e1e283fe1a68d620a0a4a6409a3a650c41a71fe8f322ea8381046ca5292681d6217884e23c8119067d3ee50388464fc905a60e400f0b093620dd93de017926a499941e1d78422843806250b81ee38c800e98f93f1003cb2a2ea8a7a1fe83560b68f322f4836e43490da4329156414917647e8d0e2a78aa60de8f66016828606781ae069800d07be10e1089362507a0724fba63e4fc84ba16c832296884ce8c981ed0ddc05e9bda3fe4fc940e077868a0c9c3264fb8cde2fa8e090c9c71216c9cb26c141df50793f212e940e81c8c1e7c381de4fb42cb34d8d4e0ca961d0b0c7b201782c20b28f321aba1ae9bd8ec60dd88020c983b24c8a686434915642e91864c1a07238c8e920e343273cc875e4e892f612ea68605685ba4359ec641e921a14d9b4227a8d2e4ef8d3683f93b90b2c2c28ff86ad0b0c05e3cc803e1d7887a1ef82ca0e682c252083520e294762118ec60b783260188e922cf91da81c8c1e2c38ece0f5878a3218cc2336a49a214871252694a29299ed2031949e17d8a1e1a68282409432752083521d7828e0c98e3239b8e8e6378852458a4a640fa22a52743270a38b2a29e94760b794820d4875e81c8c1e0f58cda1c4949a09180c652783262d7901a7ae94a10e2c39a52083521d78422843a63e529949a518824612ea68652790d2297915656298de38ca0720e294590b0c2ca017887a1ef8f322f8a6f68ff86aa0b080622a18e922cf91da81c9f0e6218eba1e29d16100a6861029ec648689ea6d08d360ca94f90b0c87a1aaa3fe9bd87be2ee8f321d782c256c8ec61008e32637914e455921248189ea02c8d3692995ed100d5b281c8c1e539905a10b42c30a38a9621e86aa8ffa6f61d7835212ea68643490da7b1915640e921a637836a38c815281c8c1e7c3843e3369d160c885b253882c253e42cb017887a2ee8f3200f875e495925a4e88352110936e0b280623a484224768c1e4e688462c38ece3218cc2336a49a21493b64efa4a623693ba34b816a2568a1e60a8ada447912a2b18a7e2a090422b4920a629990202c8c3222781a10b2c05e3cc84424db93a20d4887a1ef8bba2f4803e1d78a7a100939a211845238c8e6e3a3885292993ba02c91fa0b280562558b624ef44534978c1e3308cda85193b60e093be29486be9268aee3c743830b98ec629e8bd20e09fed100ca7a0178f3211093a2497887a1ef8bba2f4875e3b6a10e98fa1462c784ba9a188fe43490ca255915647e845238c867602c8a9e4ee8896297958a917a73238589b6010817205b8f122db8401114cf324e8a686435907a12e805e1d7a0724de85b211493ba34b816a14d4453017a0724de85b24e884ba297958a7018f626ff44434e8887a1efa3fe1aa939a9a18ec67b1921a27a9b4232a443f2949759083ca5e083442f1c4a599043c68a1a18c1e7c3a30a425409b430987e101809a0ab810d107c32e99c44130cc868642444075cc8c1e1a39d210f7cb4e815a30e0cc43c70be82a21819ef10eec2fa1a1866e7bc42ff0bea05608883310bdc2fa1a1866e74886e90b8d80a10b8c7638242bb8e483c681a42770bc928e806833107dc6de1bb867274840b796880b613341df41681b37458a6d04ee3fe1ec4127441984630740a735e813a2d8405f0179602017825200f8c6a017803e02993d204995da5ae96aa51280fa06c94b20e7934a01780a64f49c3a395969a29e8b4e04995da00f96ba1fb96aa51280fa06c94b20b9955a3b183524b888720f681c621e965e2c881f60779f2e0eea069077c05e59796aa00f847632481dd07dcbd21d784b677e858a08a90d244688d623687d9077cb4e) (ReplayFast.packedGroup 6 0x71e46e1ee41b35e69ade6fc414f3a1814d069c00e927868e7489989068ccda7d6419f0039cee2f18b4e5e0414f2f1a735029c1ce2f8a49a2d88d7a31680a62bb8b0e2be9dfa1698826989413b2f68b5e9268a522d881d62be8b762e582562138cbd047cd7a0ca411b0e48b168b540f329e890a33e9432321a091039c2f2209a2820bf81f60ee88a64a39909035d01279e40d33d199da7e9408f0bc9dc60e1835a7b5800e3d18c2e7be8aee2bc9e7a0cc82ae1a3803a2188c763d7407315b908a279405f0d2a4c900fc962291a1f60729359003c00e094800e01c803e512934a0e7a6f652c403f003960200f96ba01780729bd94b21fe8f3a51292e20e693d202395da0b8968a02c965e034969a2eb82c1034c00e01780724b8944a9bd94b20e693d204796b202c965e2cb808e57682e600f96ba3af887258087fa0d48f3a1d782b64fa80d20bb950e071871632583467b491e217d8f0a38c869502cc29603c408f003805e01c92e2512a6f652c839a4f4811e5ac8872203a4927ba82fe02983c60ae965e5a680da5a281c65438bae250820e59d4073003960255684ba00f96ba3ce944a9a190d641e80724d285ba1d7815a14c83ce436839e52c853640e83525cb93d20bc82ea745969a2eb836a0a083324a387dd01cc05e003803e5ae96023ce944a556a6867b1921a1fd807252c839a4f499625ac8ebe27a9b4234d877a5a24073003803e5ae96023ce944a556a6867b1921a01780723b1813a57640731fd8f3a27a9b4234d832a5a2400f00f800e053800e00f944e01c94b606e800e00f811a5ad963e039944e01780b203582e25a3808e59e80f205a895a59886662cb88da287806260a80d2451912654480ba441a501023c03e003805e58f80b203980d60b8968e01c94b657782e604696b684988062f5944e2ee96060d48f364ba875e0238a5e0a583be59895122cb88da87f871647891e6432916647f875a5e184ee3d940d702c803e003963e0398872017811a5ad92ea2039eea0bfa4920f182ba029969e036966207195125a38e3e32580d6083967902cc03e003963e039805e04696b601c94b651396060d48f361d7955e13f81a60db969e4328e3e0fa91fa02c828259ea09a81a8a5e5628e161388ea66bf411b039800e00f807252d963e51392ea017839e4d3811e04640e7003803e1b38073003803e58f819e5ad80e601c82ea5a78e3e9bd82f2513934e05696064ba955e1e59d1616e81a21db8285068c2f220483b60bfa3ee4a386766514073003803e58f80e601c934d039c00e00f819e5ad96063cd944e017a6f655781a20c59fa20ba95de03996625a799125448e3e434917287f41a300f800e9bd8796557819e5ad944e58183523cd875e4f5a3fe577a1261db871a0b799127b490d643690ca17d907a40e91fa068967a05a8d2e02ca22a1058539068c05e9bd800e00fa3fe4f595de1db819e5ad871a581944e5578f3664490d242e82264559ede01890de0b7a1262cd879629785ea56296626fa975e5d5854a45a99e223681d25a3419f003803e513960601781a24d3819e01c41a30178be200f800e4baa6f68ffa672557879657793d606880622a18e922cfa0727c3988606c9511068c00e00f960651395de3cd955e64490da40e90d2455805e2ee83521d7828e1c7a22a0da889659e805b054a45d003c05a00f800e535405b003803e3eb8e7e07794ae016839e38b405b3eb800e07794ae57f803e39f83522ee92d64b68f32017875e60b887a08e880e57582da03c9672596816a34b82e25a1824225688da287806260a8ada451911e449913244a8ac629f8a8202e90422b4910640f920a245890e640836a02c8c2601681a10b8c85e2d8a49a0758d7a03f9dfa39885a50b6c8721fe92de2978b5e0a5968659682c201883ca4fa82560bb81c50b0cb220e0423b21e800e3eb95fe0d48bba3cc803e1d78c7a1ce88469a190d6436907a40e823a59c816a34ba22a14d828216ca06a542423b017887a57f83521d78a5e562823a0a086860da815291ca48e036950a0b8840908ec05e21e95fe81a833254280da0b882f610241df0038fae57f803e39f8f32017823a38b815a07782f29bd9d1631e873a1fd85ba0a1d9360a083324a39929077cfae077423b9bd8c7a1fda6867b1921a8ff95d63b189ea6d087d508bc3a252b41df86f93cd069c03e7ba8f81064c2f270e8661003c00e1ec410f49b80024a9409b56f8002503400f003805e026941e4a7810e14f977a520931e047cb4e21c887a70e8ade10183de6028cc2064410f026929e017800e650941e00f952a047932216ea242507a226043994243082f2101a2fa4a38cde4a094e5047cb4e21e9efa211409b08e805e003811e077809a395806204399422d3803e70e84060f7887a3378cda8bea6160f5864a7ca83625ca82861759282056822e058942e4f79b1250c8b220698a4250e42873368cc24c093320ff8b220698c0e358933a25b951a169a5e283c87262bea589)))) (q (q (q (ReplayFast.packedGroup 6 0x57890e612e907616f804a2ae96262eb803e0d4875e0668042584816a34a846241f903a44b836a2ad82825829f7a0609929010c00e1e9800257890e612e803e066804201282f241d85be3d18bde2f180562d29eda4ca815a1dd9929015c00e1e9800257890e612e803e066804241d85be0128f462f7960a015932a056992a9968275016c92e6fe405700387a600095e2012803e33b95be1f984ba16f810e7be8aee1e1961e35088da28a8072063808d012c03e00387a600095e20d4810e1d783aa67193ae01290ee7dd9916439819a58484ba0159626091960a55ca00258d89229b282066dd4057847800d012c00e1e999c60ea803e01288320738119012c00e1e9907600093ae57883521d790e616f84ba015804a5848bb605a846241f903a0da82820a38fe6589404b015800e1e9800257890e600f83aa67193ae06684ba01195be25e85ea589805a00387a6671810610e8a7a23e800200f83aa4eb804656f820218898161a386863f79636081975e70d98526bb8e4601283c24158fda3ff8882033871e0248602453405b57890e612e907616f94ea1c49be9015c00200387a641d803e0ea99c606693ae57890e612e80460159626477963608185be6fa4057000800e1e9960a4eb95e243984ba41d85be0d4875e091961201596360819be9015c00e2f18f463a18f71011c00e1e9810e3ba882e0c28b5a06d822203b97dd00fc00e1e98002578810e58f8f3a01d95be1fb803e0168aba5898bae011948e4f6883e015813a58780b20b09609015c00200387a602796362ae96262eb95e256f87ee3ce8352439a6860fb90da53a903a81a80fe0a284128c9824d011c00e1e980020168aba5898bae29e803e58f95e201d95be3ce83521d782f202f80460309612047960a2d29de6587805640a9f8a88a411f00387a6000963e01d95be00f805a02f804603096124ca82f22ae962604381565878d7a079a0d20e18b9a0d68a162bb88f200e82ae0ce40c300387a6000932a05682f22ae962602796362c98bae29e8ec657887ee3ce8bd20d4810e1d78bc60308b4a2959e9e53a871604791e648689ea34d8e063218cae3318f0a7e19891047c2f240b916e0da89560a089c24a38335030c00200387a683d961e4ca82f22ae962602796362c98a7a3b195e21fb8f3a0d4810e1d7960a03094ea91b8232047838616181da82d82a2642866e09f411f2f18b9a2e7835e7c1827682089c5030ca2e1c59f1a32580c217590fe4438cfa43290721d586b2123404700f805a02f800200387a602796362ae96262eb810e7e8980e04780465829612587894253a40bf0bc800200387a60279636094963d027c00e1e980022ae96265788352043875e5678b4e74897ce0688282584960a571a229016c03e000800e1e9963e01d95be3b195e21fb83521d783aa67193ae0b7809e58d820602f90e604781ce587834640a911e453805a5898e9e2f081265848bb605aa22a0a08ac23f988960228995049c00e3a787a604385cd016c0022eb828e1c7a22a0da8896016961102fcf3a000823a9a1409f00387a600095be0b7963e57887ee0d4810e1d7814e821961253a871202781ce3c58346582902a091a22a7d09625027d63e57895be1fb90e620e89225bd84ba02f403f00387a6975800e1e9800200f8aba5898bae58f807656f95e241d80fa43987ee3ce810e3a18b4e70e809e52393da0f68ade58282c258781265848a3262c41272f1935a87d409f70e8b4e00387a641d800204382f299ca0520ce932a4a382ae1a1815a17981da064809e038928253a403f00387a641d800258f807656f83aa671a5d600387a600095e24eb8ec61fb8f3a0d4875e07d96267a0a2960a0889600f961205a8d2a88a902a40d921244a89ea373899900fc00e8a588967a082aa1e98bc23a193ae3b195e21fb8f3a04385ea5828b3200f961e34e8a2a23689ea049921d07dc00e1e9800257880fa43981ce3ce8bd20d4875e29e8bae0a381f6584824688a960a40a90e201589567d141f700387a600095e203e90e6073800e2f18e867c39d320e1407700387a600095e258f8f3a0d4820e58d8ebe08982422ae82fa5898a7a2eb81f603993da04e9eda587960a01d961223a825d01dc00e1e9810e2f18a5e01d40e79a480e507dc00e1e98002578963e08396363af82260908aba5898bae29e82fa3ce8bd20d490e69a190da7b1917648689566d0961e09493da2108a520bf81f68a49371094c0024398ebe5788f3a9a19ec64869b4258787f627a84ba74582ca834932a09d9d3d090cf3a00083aa671a692439a6861fd823b0b290cd089c00e1e9a5d6083c00e1e980025788352043875e3b6820e843958e9ba959e582961258982464eb420f003a36200387a641d8eda00095e258f8f3a0d4875e0ea99c64eb830a9a484224399d1658985be9a18d3e12e87f62eb828e43490d64369f66455908240e8b461c7856a0da889623a83f60548aca1ba8da219c9a69077deaa00341d322f9d01) (ReplayFast.packedGroup 6 0x3858cca78b41a700a808d068cbbe9ab40eb07580e9032c0ca4cc87924d0419f5308efa52e404f013839e049416305895fd032c0ca5958a3659b419b1848d323898f1d064ccba94e40e3038a701063c1ba52d416742893c9058e14e58141130449f8d057c22e511414f053897e4139361055c2124f241530e79341053c6ae4f7413b511944e3ee9441049d4ae8ce94b5047c0c621f411b06598ce0df826500fc09e00f410700d888a8a582cd040c62203540f32068231023c012009808d03bcdb273140e7029887d035c0c600f40d32a19411033c7a200140771478075032c20228e40c700385d1030c00249b40bf3a581d102ecaba26840b7003976d02cc00e18640a700387b5027c00e1ea409b0039a95024c00e790408f2da82bd022c00e41b407f0038e4101dda121eb40733b59f3d01ac8160c0405f43191ad015df4e1039e9a168404b8c9a6d20104047003886d00fc77e001400f00387a600f804650c80560178aba50f804a01a93de01c8f4690c809a0b989fe3ae8b1650aa2da7b6876a50b890a50e4073507942a4f787ca3d190e6034807216d84ba34d8d7250e81ae15ba2da4219eda3fda07e50b406b015800e012803e017a34a511941e1e9942a43b9f7602690e61c385b612e9f7601a404b00f800e012805f00f800e4d887a650aa2fe00f9362017800e1e9805643b809a00f942a1c29f76003803e50787a643984ba50a85b6015806b0669be9017c03e00393621e9942a41d820a00f800e1e9907650a85e20158f46507a0667fe91b20a790e602684ba1c29be9015c03e00387a650a8fbe00f800e0178aba50f805601d941e1e9942a51387ce0119432821a3624fb81a2026883e1c1942e9c59d35017c00e01587a60ea405701d800e00f87a650a804650c805e4bf8182058806a015809a3ef803e0038aba50f804650c87a650aa0864fb81a21c1942e9c581f1015c06a039805501ac00e01787a6671405700f800e011943201792fe058818250787a650a944e1f390e601584ba0bc806a20e80b664e406b015800e1e9803e50aa3623ef405f003803e1e9942a043805e003803e1e9942a3ef803e00393621e9807e02682de5138ec601a81ce01d804650c810e3a1a0863c593ee029942e031943a2cca3a603c943e2f08b3e253a21a622407f9a4806b003803e1e9942a0438056017e6723ef4057003803e50787a643984ba50a85b601d944e1f3875e4d88fbe82193ee01a809a20e91860fe90b642f9ec64208056017856501ac03e00393621e9942a82193ee1cd941e43984ba0119432108a10e50f942e9c5889a031987a709894a133404700387a6011806a3d199167dca4aa4f6406b003803e1e9942a011806a671819e3ef406b011800e00f87a650a810e0538fbd012c0768d294461e9901e41d404701d800e1e9907600f942a01a800e1e983aa00f800e4d8807601187a650a9076178941e20c9ffa511873e012809a1f09c79012c046012807700387a600f942a0329075011c00e1e9803e50a90761788bc68c5941e43987c612e8fc25138f4601192fe06c99c601d940e20b83ae4f7407700f800e1e9942a50790e63f0944e8d294463d184ba178a3161c39bea5e29add011c00e00f87a650a90763f0944e011806b8d28209010cbc677e8041011c03e00393621e9942a50790e63f0944e12e83aa0668046026800e1e9803e50a870a00f800e1e9942a50790e612e85e26fa405b2588a460729eee0d78069015c7f608a404b20c81dd010c4d2133a32605189c62fd801651b88cd00fc00200387a600f8f460128aba010805a7dc89fe4f681a62c59eda58488ea015405b00f800e010804a3d187a600095e2439991601c84ba584816a01d9eda7a7932a4f68182177805901dc00e1e9800200f8042645961205a95e243984ba0128aba23a80564ca93da06085ba016c19a64a4057000800e1e9960a05a80420128aba589803e8d296362c98bae1da961e022894226594ea449a06a455a4d1010c04a00f800e1e9810e010805601693da0bc88320e58231016c056010800e1e99076000804a2ae96262eb803e8d296363d195e20d4875e2849eda040961e2c58f9e79e8d36167825a0938a1a29681525848d2a256815e2678282448a06a47094ea1768c8e37f4057010800e1e99076000803e012a34a58d960a32280564ca93da179a55a48c81c629ca71d015c00e1e99076000803e012a34a58d960a32280422ae96262c98bae29ea562523805658488ea05a8d2a28c8ab645691263bd910645583722468aa258780ba0a08d92035405700387a6958948e8d296363228aba5898b2629e8f4694b8c2e587816628a95be3b082e633e80ba0038332815868e19c8e5279e404300387a641d800200f804a2ae8f4657890e612e80424f6805a01c9eda0158bc658488ea34a807e71340732c58cf23e7405700387a657890e612e907616fa34a58d960a92f8c8a015405b63b883608740570169c2a81a8efe1a39c51010c00e1e98002)) (q (ReplayFast.packedGroup 6 0xf4800e036887a10e807e06781366428eb64d6872e1be8a920bb806a20395d65748b4e17683425c79b1a092a4163799b1101ac0a6014843a01f8eb61cb83d2003819e01c8f2a01aa3326db95fd01cc01e10e807e5af819e04d800e036990a4d682ee7b68a9202980523ad86fa0f281720f48bc65748106176844a6c6892e3978db62d39e2201c97526c7826e7f9408b0f8a336022419f059887d063c18e0e799aa4c8418706197225cf418718a86525ee416b2ba8b063c7416702180a5050d93208a84ee14196ed01ec0a6007813605a91f22fe807a396800e76b80920508166031821e57aa3b2061819e02e806208b99323928f0676742173929d9e33f910a595419f007800e04d816a47c8bfa0249dae05095ea06782c695c8095067c16a00383121e7813676b84da04d816a0c4800e0b19e6e05980c67a499321cc86f28a5823105ac01e024814205980c604d800e089806205a878e0a482220679e2e2fd8bfa57a8231067c87a0039e920459b5a084874698f96f2574851e36d9a8d05ac2260188142059800e04d9e9205a819e0459b5a98f95d234a95c9067c01e05a8092029887a05081360039e2e060983e2fd8bfa81a95ea0259fd24df939210a939505ac01e024814205980c604d800e1a798ae05a9e2e060983e2fd8bfa310a06a69b95ea02584ee96e819e60b416b00381361a798ae0898062024814203182160a696f205a85ee81a93b9085c00e04d9e92059814208980620459b5a61b887a24182167418139085c21609383324bc42230a486fe643983e0884227050800e04d9e9274080a5045c22673781162a69ce1089c4ee1419959024c13600383e200683e62fe809292c814205980c6405861a64c822669b4233059822f59c8d2a5a941430078136751a6a60059b9e003801a50880666bd822e6d6853e21e86aa241814108bc136751800e059867e6bd8c4a031a48201dc22608a862e01d9a5508adc1a64b422763684ee141862e652422369d851e638416700781360599d469a980166e7800e00694220199af6031867e609887a0838906085824e4bd416721e8222031800e04d9e9207c98ae08488162038166740806208981628cc813a12e829a69942270038136031822207c98ae20382127418f2a60993824e893ca8fe93b9059cc6a7419aca6098165088c136031807a00380a608781862219dae1368209087dba202e879d082c20a64c420f64c820618b81f507cc1f20839cf21909d59084c00e1a8420f07c865618b9d1d082c20618c9cda66b84ea715420771a997613a9c1107dd8da69941f36b09a9a18c9aa5051d35e71a850e65d413703180b302c814604d800e02987421869da638a8f722f080a207ac1be6bf86563ad40b305181360028c0e1d080b1051c00e04d990a6ac814621e41e786d8859077e3125b941472039fe104dc14664281460039aea3ada37e18c862e6bf81be028919e029812e04d8f6a51b81db5c5973a13b971d075c1d618e864e8a784fa70241d71b484fa697862a69641ab36d9b1d051c87a06a9dfa0298f6e3da81da077814607487428c9830e04c857a206833212883620758ba25c3a2b1075d7265c2844e35741d34d781d65d241470769dfa57096d60748145077ddfa5c6971e6f281472e88146972881a13341db07695c207781e614a84b265341e771a862a72141df143978d076d7b66f241d718b8261074d71a5cd96d106ac47257081975b69742532865e663863e63f417f6cc9b6a18c9b45050c24e053411b6ca8471045e39a64f410f2f88ba102bc4d20789d1630080ae10d410703a8425036c0da00d833103ae06a03f803600a919610d8bf276a408f0239579033c05221f408f000940100dc01e008808d00cc5be12e9e926d69ada6fd984e8fe90026fe402b12ba536128401f4ae802a0658bda3058a8a2ff81d62f0801e00d8f4606a85ca046a0b1007c1d673b808605f801d00acc0a3058bfe30498b600c802a065889222392de4b192e20b492d2277a4f63e2a0ea633924a4ac92b62868235030c0a603340334ae80c2043a5ba00c40c349b92ba00d80620219cee275802a4b7929e1df835255a80d500dc02a317403361b81e900ac0c289c801f007803600c802a5e58141030c10e0308106065801e30480363028a46045850203a8d9a0758bc613740c32238196041a49a630832e0309a3e49e40c3030888e065810692698c20cb81d249899624ab41d3030888e06581069269286630832e2948bda224925e49e92a68d7880a021929a07492e249b82e63cc834e5d841074ae810607685aa05341db3048032135801e05d81430078bfe050990a00383f1041c10e075864a007987e7a98105075c0e604341d34a68ec64ba41bb06e81c5072c1ca6b1855e66d41cb158855a66e40ef03b9cbe7328dba73340ef03b8dde3719cd503bc0ee73041c74a28dd637b9d9906ecdca37d9d9506ccdd237a9d99011c80e01184f5010e57a010413f04f814a6e68ba106bde92297a45e) (ReplayFast.packedGroup 6 0x5c086565e940b33109e2d01dc67a8fd4067052a57a06240432fd8041015c80e015405b02980173db801a019a6a6005800e7a49af66e7808e751867e027820e0399dfa016401b02980669a980160039af60239d4619f801a083406701d80a6031a6a6005900e6e7808e75180e6019849631f80be00c4067031a6a66e7806602c84ad031e6a6005801a9a98016003a3ea136401b13384da14f801901dc0c60039af60239d46312867e01d401b3dba6a60058636006800e34695ba6f39a1e02785560d840b33dba6a60059b9e39980e602c8d1a020807a02740c79a980160039af664c863607780ea03180a63db8b5503ad6e26e097c9039c0e63378da638240c7027a6a6006801603184ce9bd8361031c00e6bd993100dc03602785c500dc62200d80c604680a617140c703180ea11c4037031847200d80eb00a80ea4d7403703180366ce8472188887a1e79b8a1ef8efe60ba15a08f810500dc5c602780c600d80ee4d7847218898325b68c466ba95c211f818600a82c695b8bbe096813e15f81ce1288d5d03bc47203b80eb80681326ba4037188818611c8036031935d00dc0fa00d80ea5709ae903ac16e26c89aa03a9aea09b810318d8ba103ee01a0609ba21e789ae06840ef5d096d9031c62a19496da1449d1d028cf727c18bc202840c3545a3a27229b1e18a9c6d02fc0be0309c8671a862e6a240c303080c618b9a8e36c9a85031dc8236c9c89030dc6e36c9c6502fc0be36f8de26ae9d1218b9d5102fdd4e02f862e6ad8dca6af40bf7438dca74640af73a9b4618f9d49017c00e6ac404730e8e2254e8c62017804500ec2a600e408f00380c6023408b1d9a4ea50a403f00f95e101fdcde736850665a406b03b81ba37881c5010cc02259809100cd44200c80c25aa4033010803241d404357e8042510810241d404356894421e6800601a907651080425ab8822022404341d95fa01a801251095a202b95d201fa2aa1c093ca5a9802a4d0815a0e794aa2f8881a1aa987e9c4804212e85ba03e992902bd076204808b52a839a4f2802a054407f57e8f3a3e183521ef9076568879a5748c3666a8ec617e9ed200a94aa0b5934220686aa745a50901ac87a41d40534dd9401004c00e014806a0049e0279083e60f8a4b2897901604480be0458061004c07e021802a01a80120148d5e0228a22055408b1be872a4e6407f01a801201494f20f481ee1be9b0617585b24bf93024c2986e063406b0048052003806a53c814e0f485c23ca887a057880e1cb9b06175a3cd01ac08601e801200a8d5e00386c6014a63e2c7806a7809e422b2808901ac5b20f49b061ca93d64f293a234f9b6e0a79b1d016c9c601e401302b80220048879008c12201e40131aa80ae0039e42047a6f60498052008801296e80b60169bbe00a808601a861234c8f4a3dc406b003827e0b18eee02589e21ca8eb5016de4218380ea03e9bca16c85ba4c1401396e800e0148012009812a14b8306183802a021807e07080b62ce86aa0e19bca2e48b9e01681d63688069008c11e0039e42109a55e008812a0698419049c00e204a6f6493411f8c9800a04c801e16b8c02806801204781e102bc05200380ae78083e60f8a4b289790167408bfa00680621868117045831e08181f6327864213a9cdd02bc00e642a6f696884ce745a286005802e0bc82be02b411f351a28610c4107196917a16184cd03edbbe01ba01a82d82be04b97f903cc1e65d2401f00780f1016c01e01640eb0079359039c01e6c840db0078f5d035c01e1ad40cf00786e102ec01e25140b3007a05d024c01e808407f00781b501cc01e7e1404b0079821011c01e306403b007803900cc07a21f402b04780e621f862201f808601c80fe81a802a0128312080807a21e80922d08b4a0189ba202c9fd201186ca13380ba39691f27a49a0200c9d4608540335a995fe00c955502ee3f228140b301ca06a188808601e887a0248b426e88b4a2ba80da1ef80b601f80fe00a9a9e815821a1d380ea79ea51607e857a164a5ca7c8825a26a89ae2e88f2e3da80b26b68a0502cc062085806204e812605895d62eb96b659682c25a14093007807203680fe81a802a8e49f2e03a82ee164935a7c8407f01c80fe81a802a6a7a0562d38f2a775887a3c99b4a5ff82ee6b68e82475a23215e990901cc19e01280e601c94e23ca9fd22784073012819e039950601f94d216f93ee01c80621a7809253980d612e85fa188a1665428c4e2d3819a6f94093012819e541951203e94e501fc04a06780e654193ee98f986e21f94e254480ce02494e665c8d3634ea51653e407300780e6012819e033827201c807e02e8d6a007879a2a1800602c89e23a091ee8a5816a7c38c1e1b08f5d01fd86e7f4876251694e653494e20d9950901cc04a4fb406b0729ae215299c9012c87e10e807e06781360298bc6014887a003806a77e807295e96be01240730f4880e1629ab201c95d21be94ca17e95f901cc5da06a9b1901ac01e0298052))) (q (q (ReplayFast.packedGroup 5 0x2981063bb80220128f6e12884a68a280e1006c0a6041800e21e801a2f1803a019805600b80367699c323dc4037023800e065803603e4057029801a2f19dfa041887a01989c6003803a241808e18d84ce01584da7c1805e2fd8c0e3ac8aae03e406700380a62f1803a77e8132002a2568c986362fd8c02303857a7c184a61288eb25f68e0e22b9dc100eddfa7a4808227181328ec401b029887a241810677e807a0088086006803a203881a162805e3828e0e3328cb2338807229a8bda2858afa0198e5a01d4067029808e003819603e8f6e494403b029800e1349fe295e9b5a56e8049006c0a6008808e0038a862f0801a7f89b5a5b58065006c0a62f0807a021802221e8106023880e206858a0178e0a3328cb201c8f72033801a13280fa00e814d01ac00e02c8c1d012c08e11c800e0288195010c01200380aa029403f6429aea3ad90f618a81d900dc02e6e88f1a25a401300480a5000c00200c40172df9d31004c016004809d005c0167b9809e00a80162d3808e003805a0298f6a03b9e220cc9fae03e8b0a03da65a05d4017005a05602980163b3800e3b686162c1803e02380fe04280f6010a0723078cd212780da02b8a7600d40432c18afe0038f0e3a08f6e01282ce09b9dee0108e0a29d8069005c0a63628b4e3c7875281e803e003a2963db804a3da9ba2005a232026806e035826e77580fe0329eee2598a7226d40172d38f1e3da803e003804a3db8d8a1d4a29681e801603f80f60319d8a96382ce642807a09b8d1a04393d9005cd8a2d38f1e1d4a2960039ba23db8b4e7759a9e8148b0a005990a4719dfa04040e35f689b5037c0ea07c40770168076023403b00e8b420384077037821201d407f082814264c80e618c851e01f40eb03a84ee69b410700480a500ec2b200e40cb03fa1b100dc0ca00d862a05f40ef0ce82fa05e40df07c80de14780eb03b844501dc05a023993201d80e903ec0fa6f240df03796f102bc08e29d80ca02b40fb074850e144998618a814503bc0ee195862e71c40ef6a4863269c40eb01f86566369a55039d93208296ee13b9cfe08a40df037997a18b998d037c656190996d01dc05a023807603998da13b80de66b40e701680760239cde63580df195993101dc08e13a851e1889c560379a6676a8bfa64c863201d9c11037c65670b406b01a8031000c0de000942900fcb4e0644003000803d031d81a3c940bf03a80c602f96ce19596e9031c0ea5c186565fc40bf14780ea) (ReplayFast.packedGroup 4 0x808a0014003000887d001c006000c00a0088002005805a0039e92002807a008801a31a8bc67c1803204e8b963d3913a02080b278b80122fc9a02365801e5d4804d006c016016806a005805a0068075008c00e3868016027805a002807a7c180a5006ce5a307400b005805a002808e027801a01d80de00380160599cd1006c09e00380167a48e5a4088e16006a6b200a81ae79b401b005805a47c8bfa003800a023a3f601f4017002800e023809e04180a621e801a00880b60058f6a3ad802606f806e02680423f8803e00a80860b182be95b8e9639c8aaa2ab80ba034826a8fc823e092838626d982e0558b821cc80c202584f23e58c71009c00a029809e0058eb63da801a00880b621e8106023800e18b864e0c69aea431827a34c9da6786a73a20386ca009802e6ef84a612881fe00a8086011824a4e093ca8e89489005c00a02381ea00680a6002808e00380a20058a05006c00a64240173d2a3f5004d9be37c81b1002c09e005800a006805a004808e00380a60108eee03c80620a68051005c00a0068012003808e77e80a60418eee2e1801681c8c1e0b1807a3348cba02f8091002c00e21e800a2fd9e2e8c9801a98f805e15e9dfa04c8636)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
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
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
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
  have Z565:=m.sepC 11 (by decide)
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
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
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
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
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
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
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
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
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
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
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
  have Z2666:=zu 51 1 [49,55,35] (by decide)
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
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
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
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  intro h16 h22 h48 h64 h78 h81 h88 h92 h93 h112 h118
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29252 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 3 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z954,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z954,Z954⟩,⟨Z1590,(zp false [3,5,29] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z185,(zb 35 1 (by decide)),Z185,Z185⟩,⟨(R u22 Z1104 22),(zp true [19,41,59] [] 0 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1853,(zp false [5,17,29] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2681,(zp false [24,29,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z353,(m.conC 7 (by decide)),Z353,Z353⟩,⟨Z1278,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1278,Z1278⟩,⟨Z2041,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u88 88) u118 118),Z2041,Z2041⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1417,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z1417,Z1417⟩,⟨bk107.1.2.2.1.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 14 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z991,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z991,Z991⟩,⟨(R Z1622 u93 93),(zp false [3,18,29] [] 0 0 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u118 118),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 38 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1149,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1149,Z1149⟩,⟨Z1885,(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),Z1885,Z1885⟩,⟨Z2797,(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),Z2797,Z2797⟩⟩,⟨⟨Z383,(R (R (zp true [7,47] [16] 0 0 (by decide)) u48 48) u112 112),Z383,Z383⟩,⟨Z1317,(zp true [31,55,59] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2078,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2078,Z2078⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1433,(zp false [18,20] [40] 1 0 (by decide)),Z1433,Z1433⟩,⟨bk107.2.1.2.1.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk45.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 22 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1007,(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1007,Z1007⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2626,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(zb 44 1 (by decide)),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1187,(zp true [25,31,59] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1955,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),Z1955,Z1955⟩,⟨Z2828,(zp false [29,51,57] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z459,(R (zp true [22,28] [32] 0 1 (by decide)) u93 93),Z459,Z459⟩,⟨Z1343,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1343,Z1343⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨Z767,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z767,Z767⟩,⟨(R u22 Z1528 22),(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk109.2.1.1.2.1,(zp false [18,20,33] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R (R (zl 61 1 [63,57,53,45,29] (by decide)) u118 118) u128 128)⟩⟩,⟨⟨⟨Z160,(zb 26 4 (by decide)),Z160,Z160⟩,⟨(R u22 Z1051 22),(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1778,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z1778,Z1778⟩,⟨Z2665,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u88 88) u118 118),Z2665,Z2665⟩⟩,⟨⟨Z331,(zb 55 1 (by decide)),Z331,Z331⟩,⟨Z1206,(zp true [26,31,59] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨(R Z1993 u118 118),(zp false [6,17,29] [] 0 0 (by decide)),(R Z1993 u118 118),(R Z1993 u118 118)⟩,(R u64 (zu 55 0 [54,51,63] (by decide)) 64)⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1385,(zp false [3,20] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨Z2206,(R (zp false [9,53,57] [] 0 0 (by decide)) u118 118),Z2206,Z2206⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1573,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z1573,Z1573⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(R u64 (zu 63 0 [62,55,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 9 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z968,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z968,Z968⟩,⟨Z1604,(zp false [3,6,29] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z189,(zb 36 1 (by decide)),Z189,Z189⟩,⟨(R u22 Z1108 22),(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1861,(zp false [5,17,57] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨bk113.2.2.1.2.2.1,(zp false [24,51,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z359,(zb 62 0 (by decide)),Z359,Z359⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2047,(zp false [6,24,54] [] 0 0 (by decide)),Z2047,Z2047⟩,(R (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) u128 128)⟩,⟨⟨Z565,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z565,Z565⟩,⟨Z1421,(zp false [17,20] [40] 1 0 (by decide)),Z1421,Z1421⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 59 1 [57,51,43] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 14 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z995,(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R u16 Z1631 16),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2574 u118 118),(zp false [20,51,57] [] 0 0 (by decide)),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z247,(zb 41 1 (by decide)),Z247,Z247⟩,⟨Z1158,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1158,Z1158⟩,⟨Z1889,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z1889,Z1889⟩,⟨Z2809,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z2809,Z2809⟩⟩,⟨⟨(R Z401 u80 80),(zp true [11,26] [32] 0 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1322,(R (R (zp true [35,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1322,Z1322⟩,⟨Z2085,(zp false [9,18,29] [] 0 0 (by decide)),Z2085,Z2085⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1488,(zp false [20,24] [40] 1 0 (by decide)),Z1488,Z1488⟩,⟨(R Z2294 u112 112),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,bk109.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 23 1 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1018,(zp true [14,31,59] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,29,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2647,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z308,(m.conC 10 (by decide)),Z308,Z308⟩,⟨Z1191,(zp true [25,37,59] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1964,(zp false [5,29,33] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2833,(zp false [39,51,54] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z475,(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u112 112),Z475,Z475⟩,⟨Z1353,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1353,Z1353⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨(R Z775 u80 80),(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u22 Z1533 22),(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨Z166,(zb 28 2 (by decide)),Z166,Z166⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z1782,(zp false [5,9,17] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2669,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z335,(zb 57 2 (by decide)),Z335,Z335⟩,⟨(R u22 Z1212 22),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1999,(zp false [6,18,29] [] 0 0 (by decide)),Z1999,Z1999⟩,(R u64 (zu 55 0 [54,63,23] (by decide)) 64)⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1399,(zp false [5,17] [40] 1 0 (by decide)),Z1399,Z1399⟩,⟨bk43.1.2.2.1.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R u22 Z894 22),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1577,(zp false [29,30] [40] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R u64 (zu 63 0 [59,55,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 11 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z979,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),Z979,Z979⟩,⟨Z1608,(zp false [3,9,39] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z193,(zb 37 1 (by decide)),Z193,Z193⟩,⟨(R u22 Z1112 22),(R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1870,(R (zp false [5,18,53] [] 0 0 (by decide)) u118 118),Z1870,Z1870⟩,⟨(R u22 Z2743 22),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z365,(zb 62 3 (by decide)),Z365,Z365⟩,⟨Z1307,(zp true [31,38,59] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2052,(zp false [6,29,30] [] 0 0 (by decide)),Z2052,Z2052⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u16 Z582 16),(R (R (R (zp true [7,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1425,(zp false [17,24] [40] 1 0 (by decide)),Z1425,Z1425⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z999,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z999,Z999⟩,⟨(R u16 Z1642 16),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u22 Z263 22),(zb 41 5 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1167,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1167,Z1167⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u88 88) u118 118),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2817,(R (zp false [29,30,53] [] 0 0 (by decide)) u118 118),Z2817,Z2817⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,62] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1330,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1330,Z1330⟩,⟨Z2094,(zp false [9,20,29] [] 0 0 (by decide)),Z2094,Z2094⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1520,(zp false [20,29] [40] 1 0 (by decide)),Z1520,Z1520⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 25 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1754,(zp false [3,29,57] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨Z2653,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u118 118),Z2653,Z2653⟩⟩,⟨⟨Z315,(zb 51 2 (by decide)),Z315,Z315⟩,⟨(R Z1195 u88 88),(R (R (zp true [25,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1968,(zp false [5,29,54] [] 0 0 (by decide)),Z1968,Z1968⟩,⟨Z2837,(zp false [51,54,57] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨Z488,(zp true [31,37] [32] 0 1 (by decide)),Z488,Z488⟩,⟨Z1361,(zp true [41,61,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2177,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2177,Z2177⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R u16 Z780 16),(R (R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u22 Z1539 22),(R (R (zp false [23,53] [46] 0 1 (by decide)) u88 88) u118 118),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u109 Z2328 109),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z175,(m.conC 5 (by decide)),Z175,Z175⟩,⟨(R u22 Z1096 22),(R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨bk43.1.1.2.2.1.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨Z2673,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z2673,Z2673⟩⟩,⟨⟨Z343,(zb 59 0 (by decide)),Z343,Z343⟩,⟨(R u22 Z1216 22),(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2018,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),Z2018,Z2018⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R Z1408 u92 92),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2225 43),(zp false [17,18,54] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1582,(zp false [29,57] [46] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [18,53,54] [] 0 0 (by decide)) u118 118),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 13 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z986 u81 81),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1618,(zp false [3,17,24] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 37 5 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u22 Z1116 22),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨Z1879,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z1879,Z1879⟩,⟨Z2755,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z2755,Z2755⟩⟩,⟨⟨Z369,(zp true [7,11] [32] 0 1 (by decide)),Z369,Z369⟩,⟨Z1311,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1311,Z1311⟩,⟨Z2061,(R (zp false [6,53,54] [] 0 0 (by decide)) u118 118),Z2061,Z2061⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1429,(zp false [17,51] [46] 0 1 (by decide)),Z1429,Z1429⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk45.2.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 19 5 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1003,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1003,Z1003⟩,⟨(R (R (R Z1674 u80 80) u92 92) u128 128),(zp false [3,24,39] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u128 128),(R (R (R Z1674 u80 80) u92 92) u128 128)⟩,⟨bk113.2.1.1.2.1,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z286,(zb 42 3 (by decide)),Z286,Z286⟩,⟨Z1173,(R (zp true [25,28,59] [] 0 0 (by decide)) u93 93),Z1173,Z1173⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,24,30] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2821,(zp false [29,33,51] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1339,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1339,Z1339⟩,⟨(R Z2100 u112 112),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R u16 Z729 16),(zp true [11,19,37] [] 0 0 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u22 Z1524 22),(zp false [20,51] [40] 1 0 (by decide)),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R (R (zl 61 1 [60,63,57,53,45] (by decide)) u118 118) u128 128)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 26 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1772,(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),Z1772,Z1772⟩,⟨Z2661,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u88 88) u118 118),Z2661,Z2661⟩⟩,⟨⟨Z323,(zb 53 1 (by decide)),Z323,Z323⟩,⟨(R u22 Z1202 22),(R (R (R (zp true [26,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z1984,(R (zp false [6,9,23] [] 0 0 (by decide)) u88 88),Z1984,Z1984⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨Z500,(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),Z500,Z500⟩,⟨Z1374,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u112 112),Z1374,Z1374⟩,⟨Z2202,(zp false [9,30,57] [] 0 0 (by decide)),Z2202,Z2202⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u16 Z788 16),(zp true [11,31,59] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(zp false [24,39] [46] 0 0 (by decide)),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R u64 (zu 63 0 [62,61,55] (by decide)) 64)⟩⟩,⟨⟨⟨Z180,(zb 33 3 (by decide)),Z180,Z180⟩,⟨(R u22 Z1100 22),(R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨bk107.1.1.2.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2677,(R (R (zp false [24,27,53] [] 0 0 (by decide)) u92 92) u118 118),Z2677,Z2677⟩⟩,⟨⟨Z349,(m.conC 0 (by decide)),Z349,Z349⟩,⟨Z1226,(R (R (R (zp true [28,38,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1226,Z1226⟩,⟨Z2026,(R (zp false [6,23,24] [] 0 0 (by decide)) u88 88),Z2026,Z2026⟩,(R u64 (zu 55 0 [51,63,23] (by decide)) 64)⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1412,(zp false [6,39] [46] 0 1 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.1.1.1,(zp false [17,20,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1586,(R (zp false [53,57] [40] 1 0 (by decide)) u118 118),Z1586,Z1586⟩,⟨bk113.1.1.1.2.1,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 6 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z959,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1591,(zp false [3,5,39] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.2.2.1,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z186,(zb 35 2 (by decide)),Z186,Z186⟩,⟨(R u22 Z1105 22),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1856,(zp false [5,17,30] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk49.2.2.1.1.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u16 Z355 16),(zb 61 2 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1283,(R (R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1283,Z1283⟩,⟨Z2043,(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),Z2043,Z2043⟩,(R (R (zl 55 1 [54,53,51,63,39] (by decide)) u118 118) u128 128)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1418,(R (zp false [9,53] [40] 1 0 (by decide)) u118 118),Z1418,Z1418⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 14 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z992,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z992,Z992⟩,⟨(R Z1624 u93 93),(zp false [3,18,39] [] 0 0 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk113.2.1.1.1.1,(zp false [20,29,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 38 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1151,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1151,Z1151⟩,⟨Z1886,(zp false [5,20,57] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2801,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z2801,Z2801⟩⟩,⟨⟨Z386,(R (R (zp true [7,47] [32] 0 0 (by decide)) u48 48) u112 112),Z386,Z386⟩,⟨Z1318,(zp true [31,59,61] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2079,(R (zp false [9,17,53] [] 0 0 (by decide)) u118 118),Z2079,Z2079⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1434,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1434,Z1434⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,bk109.2.2.2.1.2.2⟩⟩,⟨⟨⟨Z87,(zb 22 4 (by decide)),Z87,Z87⟩,⟨Z1008,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1008,Z1008⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (R (zp false [3,27,53] [] 0 0 (by decide)) u92 92) u118 118),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2628,(R (R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92) u118 118),Z2628,Z2628⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zb 44 2 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1188,(zp true [25,31,61] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1956,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u92 92) u118 118),Z1956,Z1956⟩,⟨Z2829,(R (zp false [29,53,54] [] 0 0 (by decide)) u118 118),Z2829,Z2829⟩⟩,⟨⟨Z463,(R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u112 112),Z463,Z463⟩,⟨Z1350,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1350,Z1350⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨(R Z772 u80 80),(zp true [11,25,35] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1529,(R (R (zp false [23,27] [40] 0 0 (by decide)) u88 88) u92 92),Z1529,Z1529⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [18,20,53] [] 0 0 (by decide)) u118 118),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 27 0 (by decide)),Z161,Z161⟩,⟨Z1056,(zp true [19,22,31] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨Z1779,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z1779,Z1779⟩,⟨Z2666,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z332,(m.conC 9 (by decide)),Z332,Z332⟩,⟨Z1208,(zp true [26,31,61] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨(R Z1994 u118 118),(R (zp false [6,17,53] [] 0 0 (by decide)) u118 118),(R Z1994 u118 118),(R Z1994 u118 118)⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1386,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1386,Z1386⟩,⟨bk43.1.2.2.2.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,41,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1574,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z1574,Z1574⟩,⟨bk109.2.1.2.1.2,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(R u64 (zu 63 0 [61,59,55] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 9 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z970,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z1605,(zp false [3,9,20] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.2.1.1.2.2,(zp false [20,24,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z190,(zb 36 2 (by decide)),Z190,Z190⟩,⟨(R u22 Z1109 22),(R (zp true [22,25,28] [] 0 0 (by decide)) u93 93),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1862,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z1862,Z1862⟩,⟨bk113.2.1.2.2.2.2,(zp false [24,51,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z361 16),(m.conC 6 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1304 u81 81),(zp true [31,37,55] [] 0 0 (by decide)),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2048,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z2048,Z2048⟩,(R (R (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) u118 118) u128 128)⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1422,(zp false [17,20] [46] 0 1 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 17 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z996,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨(R u16 Z1633 16),(zp false [3,20,29] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [20,53,57] [] 0 0 (by decide)) u118 118),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z256,(zb 41 2 (by decide)),Z256,Z256⟩,⟨Z1160,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1160,Z1160⟩,⟨Z1890,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z1890,Z1890⟩,⟨Z2810,(R (R (zp false [27,53,54] [] 0 0 (by decide)) u92 92) u118 118),Z2810,Z2810⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (zp true [11,47] [16] 0 0 (by decide)) u48 48) u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1323,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1323,Z1323⟩,⟨Z2087,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z2087,Z2087⟩,(zu 57 0 [49,41,25] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1489,(R (zp false [20,27] [40] 0 0 (by decide)) u92 92),Z1489,Z1489⟩,⟨bk45.1.2.2.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk109.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 23 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1019,(zp true [14,31,61] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1731,(zp false [3,29,51] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2648,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z2648,Z2648⟩⟩,⟨⟨Z309,(zb 48 2 (by decide)),Z309,Z309⟩,⟨Z1192,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1192,Z1192⟩,⟨Z1965,(zp false [5,29,39] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2834,(R (zp false [39,53,54] [] 0 0 (by decide)) u118 118),Z2834,Z2834⟩⟩,⟨⟨Z477,(zp true [25,59] [32] 0 1 (by decide)),Z477,Z477⟩,⟨(R Z1356 u92 92),(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2155,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2155,Z2155⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z776,(zp true [11,26,37] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1535,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z1535,Z1535⟩,⟨bk109.1.2.1.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨Z167,(zb 28 3 (by decide)),Z167,Z167⟩,⟨(R (R Z1091 u81 81) u86 86),(zp true [19,22,62] [] 0 0 (by decide)),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1784,(zp false [5,9,20] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2670,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u88 88) u118 118),Z2670,Z2670⟩⟩,⟨⟨Z336,(zb 57 3 (by decide)),Z336,Z336⟩,⟨(R u22 Z1213 22),(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2006,(R (zp false [6,18,53] [] 0 0 (by decide)) u118 118),Z2006,Z2006⟩,(zu 55 0 [54,39,23] (by decide))⟩,⟨⟨Z512,(R (R (zp true [47,59] [16] 0 0 (by decide)) u48 48) u112 112),Z512,Z512⟩,⟨Z1403,(zp false [5,17] [46] 0 1 (by decide)),Z1403,Z1403⟩,⟨bk43.1.2.2.1.1,(zp false [17,18,39] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z907,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z907,Z907⟩,⟨Z1578,(zp false [29,30] [46] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [18,29,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R u64 (R (zl 63 0 [61,59,55,47,31] (by decide)) u48 48) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 11 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z983 u81 81),(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u93 93),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1615,(R (zp false [3,9,53] [] 0 0 (by decide)) u118 118),Z1615,Z1615⟩,⟨bk49.1.2.2.1.1,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 37 2 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R u22 Z1113 22),(zp true [22,26,59] [] 0 0 (by decide)),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1875,(zp false [5,18,54] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u22 Z2749 22),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z366,(zb 62 4 (by decide)),Z366,Z366⟩,⟨Z1308,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1308,Z1308⟩,⟨Z2053,(zp false [6,29,33] [] 0 0 (by decide)),Z2053,Z2053⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z589,(zp true [7,31,37] [] 0 0 (by decide)),Z589,Z589⟩,⟨Z1426,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1426,Z1426⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1000,(zp true [14,22,55] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u64 (R u16 Z1644 16) 64),(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨bk113.2.1.2.2.1,(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z265,(zb 42 0 (by decide)),Z265,Z265⟩,⟨Z1169,(zp true [25,26,59] [] 0 0 (by decide)),Z1169,Z1169⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2818,(zp false [29,30,54] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z429,(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u48 48) u78 78) u112 112),Z429,Z429⟩,⟨Z1332,(R (R (zp true [37,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1332,Z1332⟩,⟨(R Z2096 u112 112),(R (zp false [9,20,53] [] 0 0 (by decide)) u118 118),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨(R u16 Z682 16),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u22 Z1521 22),(zp false [20,33] [40] 1 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 25 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1755,(zp false [3,30,39] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2654,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z2654,Z2654⟩⟩,⟨⟨Z317,(zb 51 4 (by decide)),Z317,Z317⟩,⟨(R Z1197 u88 88),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,(zp false [5,30,39] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2838,(R (zp false [53,54,57] [] 0 0 (by decide)) u118 118),Z2838,Z2838⟩⟩,⟨⟨Z489,(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),Z489,Z489⟩,⟨Z1362,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u48 48) u112 112),Z1362,Z1362⟩,⟨Z2178,(R (R (zp false [9,27,53] [] 0 0 (by decide)) u92 92) u118 118),Z2178,Z2178⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨(R u16 Z782 16),(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1558,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),Z1558,Z1558⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [18,23,53] [] 0 0 (by decide)) u88 88) u118 118),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z176,(m.conC 11 (by decide)),Z176,Z176⟩,⟨(R u22 Z1097 22),(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [5,9,53] [] 0 0 (by decide)) u118 118),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2674,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z2674,Z2674⟩⟩,⟨⟨Z346,(zb 59 1 (by decide)),Z346,Z346⟩,⟨(R u22 Z1217 22),(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2020,(zp false [6,20,29] [] 0 0 (by decide)),Z2020,Z2020⟩,(R u64 (zu 55 0 [53,63,39] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [47,62] [16] 0 0 (by decide)) u48 48) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1409 u92 92),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1583,(R (zp false [39,53] [46] 0 1 (by decide)) u118 118),Z1583,Z1583⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 13 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z988 u81 81),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1619 u93 93),(zp false [3,17,29] [] 0 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 38 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u22 Z1119 22),(zp true [22,31,55] [] 0 0 (by decide)),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1880,(zp false [5,20,29] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2787,(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1312,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1312,Z1312⟩,⟨Z2062,(zp false [9,17,20] [] 0 0 (by decide)),Z2062,Z2062⟩,(zu 57 0 [56,61,41] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1430,(R (zp false [17,53] [40] 1 0 (by decide)) u118 118),Z1430,Z1430⟩,⟨bk43.2.2.1.1.1,(R (zp false [17,24,53] [] 0 0 (by decide)) u118 118),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk45.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 21 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1004,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1004,Z1004⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zb 42 4 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1174,(zp true [25,31,41] [] 0 0 (by decide)),Z1174,Z1174⟩,⟨Z1939,(R (zp false [5,24,53] [] 0 0 (by decide)) u118 118),Z1939,Z1939⟩,⟨Z2822,(R (zp false [29,33,53] [] 0 0 (by decide)) u118 118),Z2822,Z2822⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1340,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1340,Z1340⟩,⟨(R Z2101 u112 112),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R u16 Z732 16),(zp true [11,19,41] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1525,(R (zp false [20,53] [40] 1 0 (by decide)) u118 118),Z1525,Z1525⟩,⟨bk109.1.2.2.2.1,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (R (zl 61 1 [60,63,57,53,29] (by decide)) u118 118) u128 128)⟩⟩,⟨⟨⟨Z139,(zb 26 1 (by decide)),Z139,Z139⟩,⟨Z1042,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1042,Z1042⟩,⟨Z1774,(zp false [3,39,54] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2662,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z2662,Z2662⟩⟩,⟨⟨Z328,(zb 53 2 (by decide)),Z328,Z328⟩,⟨(R u22 Z1203 22),(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R Z1990 u118 118),(zp false [6,17,18] [] 0 0 (by decide)),(R Z1990 u118 118),(R Z1990 u118 118)⟩,(R u64 (zu 55 0 [54,53,63] (by decide)) 64)⟩,⟨⟨Z501,(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),Z501,Z501⟩,⟨Z1381,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112),Z1381,Z1381⟩,⟨Z2203,(R (zp false [9,51,53] [] 0 0 (by decide)) u118 118),Z2203,Z2203⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨(R u16 Z789 16),(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (zp false [24,53] [46] 0 1 (by decide)) u118 118),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨bk45.2.1.2.1.1,(zp false [18,24,29] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(R u64 (zu 63 0 [62,61,31] (by decide)) 64)⟩⟩,⟨⟨⟨Z181,(zb 33 4 (by decide)),Z181,Z181⟩,⟨(R u22 Z1101 22),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1833,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z1833,Z1833⟩,⟨Z2678,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z2678,Z2678⟩⟩,⟨⟨Z350,(m.conC 1 (by decide)),Z350,Z350⟩,⟨Z1254,(R (R (R (zp true [28,41,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1254,Z1254⟩,⟨Z2029,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2029,Z2029⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1414,(R (zp false [6,53] [46] 0 1 (by decide)) u118 118),Z1414,Z1414⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,20,30] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u64 (zu 59 0 [58,57,63] (by decide)) 64)⟩,⟨⟨Z936,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1587,(zp false [3,5,6] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(zb 6 4 (by decide)),bk1.1.1.1.1.1,bk1.1.1.1.1.1⟩,⟨Z960,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1592,(zp false [3,6,20] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z187,(zb 35 3 (by decide)),Z187,Z187⟩,⟨(R u22 Z1106 22),(R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1858,(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),Z1858,Z1858⟩,⟨bk113.2.2.2.1.1,(R (zp false [24,30,53] [] 0 0 (by decide)) u118 118),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z356,(zb 61 3 (by decide)),Z356,Z356⟩,⟨Z1284,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1284,Z1284⟩,⟨Z2044,(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),Z2044,Z2044⟩,(R (R (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) u118 118) u128 128)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1419,(zp false [17,18] [40] 1 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 14 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z993,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z993,Z993⟩,⟨Z1625,(zp false [3,18,51] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 38 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1154,(zp true [22,38,55] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1887,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Z1887,Z1887⟩,⟨Z2804,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z2804,Z2804⟩⟩,⟨⟨Z392,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),Z392,Z392⟩,⟨Z1320,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1320,Z1320⟩,⟨Z2081,(zp false [9,17,57] [] 0 0 (by decide)),Z2081,Z2081⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z618,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z618,Z618⟩,⟨Z1437,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1437,Z1437⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk109.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 22 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1009,(zp true [14,31,41] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2645,(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),Z2645,Z2645⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(zb 44 4 (by decide)),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1189,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1189,Z1189⟩,⟨Z1959,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),Z1959,Z1959⟩,⟨Z2830,(R (zp false [29,53,57] [] 0 0 (by decide)) u118 118),Z2830,Z2830⟩⟩,⟨⟨Z466,(zp true [22,62] [32] 0 1 (by decide)),Z466,Z466⟩,⟨Z1351,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1351,Z1351⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [9,23,53] [] 0 0 (by decide)) u88 88) u118 118),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1531,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),Z1531,Z1531⟩,⟨bk109.1.2.1.2.2.2,(zp false [18,20,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z162,(zb 28 0 (by decide)),Z162,Z162⟩,⟨Z1084,(zp true [19,22,35] [] 0 0 (by decide)),Z1084,Z1084⟩,⟨Z1780,(zp false [5,6,29] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2667,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u88 88) u118 118),Z2667,Z2667⟩⟩,⟨⟨Z333,(zb 57 0 (by decide)),Z333,Z333⟩,⟨Z1209,(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1209,Z1209⟩,⟨(R Z1995 u118 118),(zp false [6,17,54] [] 0 0 (by decide)),(R Z1995 u118 118),(R Z1995 u118 118)⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨Z509,(R (R (zp true [47,55] [16] 0 0 (by decide)) u48 48) u112 112),Z509,Z509⟩,⟨Z1397,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1397,Z1397⟩,⟨bk43.2.1.1.1.1,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk43.2.2.1.2.2.1⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1575,(R (R (zp false [27,53] [40] 1 0 (by decide)) u92 92) u118 118),Z1575,Z1575⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R u64 (zu 63 0 [61,59,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 11 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z971,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),Z971,Z971⟩,⟨Z1606,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z1606,Z1606⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [20,24,57] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z191,(zb 36 5 (by decide)),Z191,Z191⟩,⟨(R u22 Z1110 22),(R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1863,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z1863,Z1863⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [24,53,54] [] 0 0 (by decide)) u118 118),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z363,(zb 62 1 (by decide)),Z363,Z363⟩,⟨(R (R Z1305 u81 81) u93 93),(zp true [31,37,59] [] 0 0 (by decide)),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2049,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),Z2049,Z2049⟩,bk49.2.2.2.1.1⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1423,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z1423,Z1423⟩,⟨(R u107 Z2241 107),(R (R (zp false [17,23,53] [] 0 0 (by decide)) u88 88) u118 118),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 17 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z997,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u112 112),Z997,Z997⟩,⟨(R u16 Z1637 16),(zp false [3,20,39] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u22 Z261 22),(zb 41 3 (by decide)),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1161,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1161,Z1161⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2815,(R (R (zp false [27,53,57] [] 0 0 (by decide)) u92 92) u118 118),Z2815,Z2815⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (zp true [11,47] [32] 0 0 (by decide)) u48 48) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1327,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1327,Z1327⟩,⟨Z2088,(zp false [9,20,24] [] 0 0 (by decide)),Z2088,Z2088⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1490,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1490,Z1490⟩,⟨bk45.2.1.1.1.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u118 118),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 24 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1025,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1025,Z1025⟩,⟨Z1742,(R (zp false [3,29,53] [] 0 0 (by decide)) u118 118),Z1742,Z1742⟩,⟨Z2650,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z2650,Z2650⟩⟩,⟨⟨Z310,(zb 48 4 (by decide)),Z310,Z310⟩,⟨Z1193,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1193,Z1193⟩,⟨Z1966,(zp false [5,29,51] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨Z2835,(R (zp false [51,53,54] [] 0 0 (by decide)) u118 118),Z2835,Z2835⟩⟩,⟨⟨Z478,(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),Z478,Z478⟩,⟨(R Z1357 u92 92),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2175,(R (zp false [9,24,53] [] 0 0 (by decide)) u118 118),Z2175,Z2175⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨(R u16 Z778 16),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u22 Z1536 22),(R (zp false [23,30] [40] 1 0 (by decide)) u88 88),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨bk109.1.2.1.1.2,(R (zp false [18,23,33] [] 0 0 (by decide)) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z172,(zb 28 4 (by decide)),Z172,Z172⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2671,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u88 88) u118 118),Z2671,Z2671⟩⟩,⟨⟨Z340,(zb 57 5 (by decide)),Z340,Z340⟩,⟨(R u22 Z1214 22),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2012,(zp false [6,18,54] [] 0 0 (by decide)),Z2012,Z2012⟩,(R u64 (zu 55 0 [53,51,63] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [47,59] [32] 0 0 (by decide)) u48 48) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1404,(zp false [5,20] [40] 1 0 (by decide)),Z1404,Z1404⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z923,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z923,Z923⟩,⟨Z1579,(R (zp false [29,53] [46] 0 1 (by decide)) u118 118),Z1579,Z1579⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [18,29,53] [] 0 0 (by decide)) u118 118),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 13 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z984 u81 81),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1616,(zp false [3,17,18] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 37 3 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u22 Z1114 22),(R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1876,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z1876,Z1876⟩,⟨(R u22 Z2750 22),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u16 Z367 16),(zb 63 2 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1309,(zp true [31,41,59] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2055,(zp false [6,29,51] [] 0 0 (by decide)),Z2055,Z2055⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z593,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z593,Z593⟩,⟨Z1427,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1427,Z1427⟩,⟨bk43.2.1.2.1.1,(zp false [17,24,29] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1001,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1001,Z1001⟩,⟨(R u64 (R u16 Z1645 16) 64),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u88 88) u118 118),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u22 Z267 22),(zb 42 1 (by decide)),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1170,(zp true [25,26,62] [] 0 0 (by decide)),Z1170,Z1170⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2819,(zp false [29,30,57] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u48 48) u78 78) u112 112),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1333,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1333,Z1333⟩,⟨(R Z2097 u112 112),(zp false [9,20,54] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z696,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z696,Z696⟩,⟨Z1522,(zp false [20,39] [40] 1 0 (by decide)),Z1522,Z1522⟩,⟨(R u45 Z2312 45),(zp false [17,39,57] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 61 1 [60,57,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 25 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1038 u88 88),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1756,(zp false [3,33,39] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2659,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z2659,Z2659⟩⟩,⟨⟨Z318,(zb 51 5 (by decide)),Z318,Z318⟩,⟨(R Z1198 u88 88),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1973,(R (zp false [5,53,54] [] 0 0 (by decide)) u118 118),Z1973,Z1973⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z495,(zp true [31,55] [32] 0 1 (by decide)),Z495,Z495⟩,⟨Z1368,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u112 112),Z1368,Z1368⟩,⟨Z2197,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2197,Z2197⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,28,61] [] 0 0 (by decide)) u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(zp false [24,29] [40] 0 0 (by decide)),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z178,(zb 33 0 (by decide)),Z178,Z178⟩,⟨(R u22 Z1098 22),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨bk107.1.1.2.2.1.1,(zp false [5,9,57] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2675,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z2675,Z2675⟩⟩,⟨⟨Z347,(zb 59 2 (by decide)),Z347,Z347⟩,⟨Z1219,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),Z1219,Z1219⟩,⟨Z2021,(zp false [6,20,51] [] 0 0 (by decide)),Z2021,Z2021⟩,(R u64 (zu 55 0 [53,63,23] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R Z1410 u92 92),(zp false [5,57] [40] 1 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,20,24] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1584,(zp false [39,54] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 13 4 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z989,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z989,Z989⟩,⟨(R Z1620 u93 93),(zp false [3,17,51] [] 0 0 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 38 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u22 Z1120 22),(zp true [22,31,61] [] 0 0 (by decide)),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1882,(zp false [5,20,30] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2795,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z2795,Z2795⟩⟩,⟨⟨Z372,(zp true [7,31] [32] 0 1 (by decide)),Z372,Z372⟩,⟨Z1315,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1315,Z1315⟩,⟨Z2065,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2065,Z2065⟩,(zu 57 0 [56,41,25] (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1431,(R (zp false [17,53] [46] 0 1 (by decide)) u118 118),Z1431,Z1431⟩,⟨bk107.2.1.2.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk45.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 21 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1005,(zp true [14,26,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128)⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 42 5 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1185,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1185,Z1185⟩,⟨Z1943,(zp false [5,24,57] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2823,(R (zp false [29,39,53] [] 0 0 (by decide)) u118 118),Z2823,Z2823⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1341,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1341,Z1341⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z750,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u112 112),Z750,Z750⟩,⟨Z1526,(zp false [20,57] [40] 1 0 (by decide)),Z1526,Z1526⟩,⟨bk109.2.1.1.1.1,(zp false [18,20,29] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z141,(zb 26 2 (by decide)),Z141,Z141⟩,⟨(R u22 Z1044 22),(zp true [19,22,25] [] 0 0 (by decide)),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1775,(zp false [3,39,57] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨Z2663,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u88 88) u118 118),Z2663,Z2663⟩⟩,⟨⟨Z329,(m.conC 3 (by decide)),Z329,Z329⟩,⟨(R u22 Z1204 22),(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z1991,(zp false [6,17,20] [] 0 0 (by decide)),Z1991,Z1991⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨Z505,(zp true [37,55] [32] 0 1 (by decide)),Z505,Z505⟩,⟨Z1382,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112),Z1382,Z1382⟩,⟨Z2204,(zp false [9,51,54] [] 0 0 (by decide)),Z2204,Z2204⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u16 Z791 16),(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R (R Z1571 u78 78) u86 86),(zp false [24,57] [40] 1 0 (by decide)),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨bk45.2.2.1.2.1,(zp false [18,24,30] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(R u64 (zu 63 0 [62,59,55] (by decide)) 64)⟩⟩,⟨⟨⟨Z182,(zb 33 5 (by decide)),Z182,Z182⟩,⟨(R u22 Z1102 22),(R (R (zp true [19,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1837,(zp false [5,17,24] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2679,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2679,Z2679⟩⟩,⟨⟨Z351,(zb 61 0 (by decide)),Z351,Z351⟩,⟨Z1255,(R (R (R (zp true [28,47,55] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1255,Z1255⟩,⟨Z2032,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2032,Z2032⟩,(R u64 (zu 55 0 [63,39,23] (by decide)) 64)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,11,55] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1415,(zp false [9,17] [46] 0 1 (by decide)),Z1415,Z1415⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z941,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨Z1588,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z1588,Z1588⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 8 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z967,Z967⟩,⟨Z1603,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z1603,Z1603⟩,⟨bk113.1.2.1.1.1,(zp false [20,24,29] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z188,(zb 35 5 (by decide)),Z188,Z188⟩,⟨(R u22 Z1107 22),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1859,(zp false [5,17,54] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [24,51,53] [] 0 0 (by decide)) u118 118),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z358 16),(zb 61 4 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1301 u81 81) u93 93),(zp true [31,35,59] [] 0 0 (by decide)),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2046,(zp false [6,24,29] [] 0 0 (by decide)),Z2046,Z2046⟩,(R (R (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) u118 118) u128 128)⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,22,55] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1420,(zp false [17,18] [46] 0 1 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 59 1 [58,57,51] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 14 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z994,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z994,Z994⟩,⟨(R u16 Z1628 16),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.1.2.1,(R (zp false [20,33,53] [] 0 0 (by decide)) u118 118),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z244,(zb 41 0 (by decide)),Z244,Z244⟩,⟨Z1155,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1155,Z1155⟩,⟨Z1888,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1888,Z1888⟩,⟨Z2807,(R (R (zp false [27,51,53] [] 0 0 (by decide)) u92 92) u118 118),Z2807,Z2807⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zp true [11,14] [32] 0 1 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1321,(R (R (zp true [35,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1321,Z1321⟩,⟨Z2082,(R (zp false [9,18,23] [] 0 0 (by decide)) u88 88),Z2082,Z2082⟩,(zu 57 0 [61,49,41] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1487,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1487,Z1487⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [17,27,53] [] 0 0 (by decide)) u92 92) u118 118),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,bk109.2.2.2.1.1⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 23 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1014,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1014,Z1014⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,29,33] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2646,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z2646,Z2646⟩⟩,⟨⟨Z300,(m.conC 4 (by decide)),Z300,Z300⟩,⟨Z1190,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1190,Z1190⟩,⟨Z1962,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z1962,Z1962⟩,⟨Z2831,(R (zp false [39,51,53] [] 0 0 (by decide)) u118 118),Z2831,Z2831⟩⟩,⟨⟨Z472,(zp true [25,41] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1352,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1352,Z1352⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R Z774 u80 80),(zp true [11,25,59] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1532,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z1532,Z1532⟩,⟨bk109.1.2.2.1.1,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 62 1 [60,58,30] (by decide))⟩⟩,⟨⟨⟨Z164,(zb 28 1 (by decide)),Z164,Z164⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(zp true [19,22,38] [] 0 0 (by decide)),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1781,(zp false [5,6,54] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2668,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z2668,Z2668⟩⟩,⟨⟨Z334,(zb 57 1 (by decide)),Z334,Z334⟩,⟨Z1210,(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1210,Z1210⟩,⟨Z1996,(zp false [6,18,20] [] 0 0 (by decide)),Z1996,Z1996⟩,(R u64 (zu 55 0 [54,63,39] (by decide)) 64)⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [47,55] [32] 0 0 (by decide)) u48 48) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1398,(zp false [5,9] [40] 1 0 (by decide)),Z1398,Z1398⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z883,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z883,Z883⟩,⟨Z1576,(R (R (zp false [27,53] [46] 0 1 (by decide)) u92 92) u118 118),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R u64 (zu 63 0 [61,55,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 11 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z972,(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78) u93 93) u112 112),Z972,Z972⟩,⟨Z1607,(zp false [3,9,29] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨Z2522,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩⟩,⟨⟨Z192,(zb 37 0 (by decide)),Z192,Z192⟩,⟨(R u22 Z1111 22),(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1866,(zp false [5,18,29] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R Z2731 u118 118),(R (zp false [24,53,57] [] 0 0 (by decide)) u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u16 Z364 16),(zb 62 2 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2050,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z2050,Z2050⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z579,(zp true [7,26,59] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1424,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1424,Z1424⟩,⟨Z2242,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z2242,Z2242⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 18 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z998,(zp true [14,19,61] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u16 Z1639 16),(R (zp false [3,23,24] [] 0 0 (by decide)) u88 88),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z262,(zb 41 4 (by decide)),Z262,Z262⟩,⟨Z1164,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1164,Z1164⟩,⟨Z1913,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),Z1913,Z1913⟩,⟨Z2816,(zp false [29,30,51] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1328,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1328,Z1328⟩,⟨Z2091,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2091,Z2091⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1519,(R (zp false [20,27] [46] 0 0 (by decide)) u92 92),Z1519,Z1519⟩,⟨bk45.1.2.2.1.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(m.sepC 61 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 25 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1031,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1031,Z1031⟩,⟨Z1744,(zp false [3,29,54] [] 0 0 (by decide)),Z1744,Z1744⟩,⟨Z2651,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z314,(zb 51 1 (by decide)),Z314,Z314⟩,⟨Z1194,(zp true [25,41,59] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1967,(R (zp false [5,29,53] [] 0 0 (by decide)) u118 118),Z1967,Z1967⟩,⟨Z2836,(R (zp false [51,53,57] [] 0 0 (by decide)) u118 118),Z2836,Z2836⟩⟩,⟨⟨Z483,(R (R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u93 93) u112 112),Z483,Z483⟩,⟨Z1360,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1360,Z1360⟩,⟨Z2176,(zp false [9,24,57] [] 0 0 (by decide)),Z2176,Z2176⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨(R u16 Z779 16),(zp true [11,26,59] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1538,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z1538,Z1538⟩,⟨bk109.2.1.2.1.1,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z173,(zb 28 5 (by decide)),Z173,Z173⟩,⟨(R (R Z1094 u81 81) u93 93),(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨bk43.1.1.2.2.1.2,(zp false [5,9,24] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨Z2672,(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),Z2672,Z2672⟩⟩,⟨⟨Z341,(m.conC 2 (by decide)),Z341,Z341⟩,⟨(R u22 Z1215 22),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2017,(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),Z2017,Z2017⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1407 u92 92),(R (zp false [5,27] [40] 0 0 (by decide)) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [17,18,53] [] 0 0 (by decide)) u118 118),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk107.2.2.2.1.1⟩,⟨⟨Z924,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z924,Z924⟩,⟨Z1581,(zp false [29,57] [40] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [18,39,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 13 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z985 u81 81),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1617,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z1617,Z1617⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [20,27,53] [] 0 0 (by decide)) u92 92) u118 118),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 37 4 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u22 Z1115 22),(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1877,(zp false [5,20,24] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u22 Z2754 22),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u118 118),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u16 Z368 16),(zb 63 5 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1310,(zp true [31,41,61] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2056,(R (zp false [6,29,53] [] 0 0 (by decide)) u118 118),Z2056,Z2056⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z606,(zp true [7,31,59] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1428,(zp false [17,29] [46] 0 1 (by decide)),Z1428,Z1428⟩,⟨bk43.2.1.1.2.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(m.sepC 60 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 18 5 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1002,(zp true [14,25,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨bk113.2.1.2.1.1,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z277,(zb 42 2 (by decide)),Z277,Z277⟩,⟨Z1172,(R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1172,Z1172⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2820,(zp false [29,33,39] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1338,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1338,Z1338⟩,⟨(R Z2099 u112 112),(zp false [9,20,57] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z724,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z724,Z724⟩,⟨Z1523,(zp false [20,39] [46] 0 1 (by decide)),Z1523,Z1523⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [17,53,57] [] 0 0 (by decide)) u118 118),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zu 61 1 [57,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 25 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1768,(zp false [3,39,51] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2660,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z320,(zb 53 0 (by decide)),Z320,Z320⟩,⟨(R Z1199 u88 88),(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1982,(R (zp false [5,53,57] [] 0 0 (by decide)) u118 118),Z1982,Z1982⟩,(m.sepC 55 (by decide))⟩,⟨⟨Z499,(zp true [31,62] [32] 0 1 (by decide)),Z499,Z499⟩,⟨Z1369,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u112 112),Z1369,Z1369⟩,⟨Z2201,(zp false [9,30,54] [] 0 0 (by decide)),Z2201,Z2201⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R Z1568 u78 78) u93 93),(zp false [24,29] [46] 0 0 (by decide)),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(R u64 (zu 63 0 [62,61,59] (by decide)) 64)⟩⟩,⟨⟨⟨Z179,(zb 33 1 (by decide)),Z179,Z179⟩,⟨(R u22 Z1099 22),(zp true [19,31,55] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨bk107.1.1.2.2.2.2,(zp false [5,17,18] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2676,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z2676,Z2676⟩⟩,⟨⟨Z348,(m.conC 8 (by decide)),Z348,Z348⟩,⟨Z1221,(R (R (R (zp true [28,37,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1221,Z1221⟩,⟨Z2025,(zp false [6,20,54] [] 0 0 (by decide)),Z2025,Z2025⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [55,61] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1411 u92 92),(zp false [6,20] [40] 1 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z933 u81 81),(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1585,(R (zp false [53,54] [46] 0 1 (by decide)) u118 118),Z1585,Z1585⟩,⟨(R u49 Z2505 49),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 13 5 (by decide)),Z35,Z35⟩,⟨Z990,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z990,Z990⟩,⟨(R Z1621 u93 93),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 38 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1148,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1148,Z1148⟩,⟨Z1883,(zp false [5,20,33] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2796,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z2796,Z2796⟩⟩,⟨⟨Z380,(zp true [7,37] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1316,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1316,Z1316⟩,⟨Z2068,(zp false [9,17,24] [] 0 0 (by decide)),Z2068,Z2068⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1432,(zp false [17,57] [40] 1 0 (by decide)),Z1432,Z1432⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,bk45.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 21 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1006,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1006,Z1006⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128)⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z296 u86 86),(zb 44 0 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1186,(zp true [25,31,55] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1953,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z1953,Z1953⟩,⟨Z2827,(R (zp false [29,51,53] [] 0 0 (by decide)) u118 118),Z2827,Z2827⟩⟩,⟨⟨Z455,(R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u112 112),Z455,Z455⟩,⟨Z1342,(R (R (zp true [38,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1342,Z1342⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨Z764,(zp true [11,22,26] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R u22 Z1527 22),(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨bk109.1.2.2.1.2,(zp false [18,20,30] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u118 118) u128 128)⟩⟩,⟨⟨⟨Z158,(zb 26 3 (by decide)),Z158,Z158⟩,⟨(R u22 Z1050 22),(zp true [19,22,26] [] 0 0 (by decide)),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1777,(zp false [5,6,18] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨Z2664,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z330,(zb 54 5 (by decide)),Z330,Z330⟩,⟨(R u22 Z1205 22),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R Z1992 u118 118),(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),(R Z1992 u118 118),(R Z1992 u118 118)⟩,(zu 55 0 [54,53,23] (by decide))⟩,⟨⟨(R Z506 u78 78),(zp true [37,61] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1383,(zp false [3,17] [46] 0 1 (by decide)),Z1383,Z1383⟩,⟨Z2205,(R (zp false [9,53,54] [] 0 0 (by decide)) u118 118),Z2205,Z2205⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1572,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z1572,Z1572⟩,⟨bk109.2.1.2.2.1,(zp false [18,24,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨Z184,(zb 35 0 (by decide)),Z184,Z184⟩,⟨(R u22 Z1103 22),(R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1849,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z1849,Z1849⟩,⟨Z2680,(zp false [24,29,30] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨Z352,(zb 61 1 (by decide)),Z352,Z352⟩,⟨Z1267,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1267,Z1267⟩,⟨Z2038,(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),Z2038,Z2038⟩,(zl 55 0 [54,53,51,39,23] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1416,(zp false [9,20] [40] 1 0 (by decide)),Z1416,Z1416⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,20,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨Z953,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),Z953,Z953⟩,⟨Z1589,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z1589,Z1589⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u88 88) u118 118),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 3 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
