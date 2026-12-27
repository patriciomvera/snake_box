import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s22986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 1008911880453079184) (lf 7600977402648716738632) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 15503794375) (lf 15369543845)) (node (node (lf 84122371432581) (lf 3482023) (lf 84122371432581) (lf 84122371432581)) (node (lf 12550758539) (lf 1004417075643023374) (lf 12550758539) (lf 12550758539)) (lf 100948774286038799349235726) (lf 9298240007368016167116)) (node (node (lf 26939175854089) (lf 1245208) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864341) (lf 130856850522222) (lf 64325255864341) (lf 64325255864341)) (lf 134704470204565) (lf 139104664330421)) (node (node (lf 31337759285257) (lf 113260972589096) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224218816401005428890) (lf 936852086518841364) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 6241820749) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682362613892) (lf 139651802185806) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 128107132035269) (lf 15503777959)) (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 129754989887628) (lf 122608701145156) (lf 129754989887628) (lf 129754989887628)) (lf 53331750412361) (lf 16175194319)) (node (node (lf 114909770817673) (lf 8264898036627138740254) (lf 114909770817673) (lf 114909770817673)) (node (lf 101716973625493) (lf 7674485120582419595272) (lf 101716973625493) (lf 101716973625493)) (lf 1777875) (lf 8523833403)) (node (node (lf 119309428007049) (lf 109963242962996) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216705567) (lf 855785095008075832) (lf 69823216705567) (lf 69823216705567)) (lf 1040479) (lf 3293453))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 1004393985495842824) (lf 57727649128487) (lf 57727649128487)) (lf 12175328513094859710474) (lf 1080992018976014504)) (node (node (lf 9887797105876965343236) (lf 1179664) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416572945) (lf 1004403883113906214) (lf 35737416572945) (lf 35737416572945)) (lf 114912858317001) (lf 13577312605488510795824)) (node (node (lf 5704425491) (lf 9371783745845017919518) (lf 5704425491) (lf 5704425491)) (node (lf 35737953443865) (lf 936823494652854280) (lf 35737953443865) (lf 35737953443865)) (lf 6510288969) (lf 1711436585663037532)) (node (node (lf 12550627467) (lf 138550948364346) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028280) (lf 1044925280483147812) (lf 175926223028280) (lf 175926223028280)) (lf 876645) (lf 3490077))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 1004392886252634124) (lf 128104447385737) (lf 128104447385737)) (lf 100344827939107644646129676) (lf 68727060930667)) (node (node (lf 9731956875) (lf 86871619387416) (lf 9731956875) (lf 9731956875)) (node (lf 133603213615283) (lf 122608297689136) (lf 133603213615283) (lf 133603213615283)) (lf 123709085524113) (lf 16846315699)) (node (node (lf 954862087250813074) (lf 116559507521576) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 67624193450027) (lf 8560036924712169029644) (lf 67624193450027) (lf 67624193450027)) (lf 1827037) (lf 17114833137)) (node (node (lf 8191210140627843104910) (lf 1835104) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11953940565911115702276) (lf 114361826410544) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7047258149) (lf 3227943)))) (node (node (node (node (lf 155655) (lf 3244351) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 8855365006862502707272) (lf 55528894308389) (lf 55528894308389)) (lf 1035941177416278150) (lf 7047274567)) (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906201765) (lf 1004396185324437524) (lf 15906201765) (lf 15906201765)) (lf 131405666967695) (lf 62129856897103)) (node (node (lf 44533509398541) (lf 109961363914776) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973740197) (lf 1062972120357503038) (lf 101716973740197) (lf 101716973740197)) (lf 9002984002601856041108) (lf 1135041812513849524)) (node (node (lf 84628054252196339615170568) (lf 131952670539816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 139101174472891) (lf 882795697656070180) (lf 139101174472891) (lf 139101174472891)) (lf 761933) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3424585) (lf 2483200005) (lf 2483200005)) (node (lf 1324114368224616454) (lf 139652204838996) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 128107132035209) (lf 108807456308923179341512744)) (node (node (lf 5033517067) (lf 83572547584016) (lf 5033517067) (lf 5033517067)) (node (lf 12819193999) (lf 130856850292846) (lf 12819193999) (lf 12819193999)) (lf 53331750412305) (lf 16040911055)) (node (node (lf 936836693155233928) (lf 7084360459103108497438) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702859460773) (lf 103364831543304) (lf 134702859460773) (lf 134702859460773)) (lf 1777815) (lf 16980598971)) (node (node (lf 7969822186296669536392) (lf 113261777895476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691405471) (lf 127555966599272) (lf 106115691405471) (lf 106115691405471)) (lf 2089183) (lf 3457297))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 1004403881100640264) (lf 26940786647049) (lf 26940786647049)) (lf 1053955576194228362) (lf 7315742763)) (node (node (lf 9731940485) (lf 7527172381168909221904) (lf 9731940485) (lf 9731940485)) (node (lf 1369129474381381648) (lf 1044957720237375526) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 123709085573321) (lf 132507192107217)) (node (node (lf 5704425477) (lf 113260301500446) (lf 5704425477) (lf 5704425477)) (node (lf 1405158271937216536) (lf 7674674271766769500168) (lf 1405158271937216536) (lf 1405158271937216536)) (lf 14564368585) (lf 139104664527037)) (node (node (lf 156136825372692) (lf 116561118134336) (lf 156136825372692) (lf 156136825372692)) (node (lf 12953575613) (lf 8560118002699601379364) (lf 12953575613) (lf 12953575613)) (lf 1594336947366314084) (lf 3440927))) (node (node (node (lf 40133852274697) (lf 3342691) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279962468488) (lf 1004410478438940684) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 114912724033677) (lf 13429788193594314408036)) (node (node (lf 10671497359) (lf 9297870665461944008728) (lf 10671497359) (lf 10671497359)) (node (lf 133052988022930) (lf 129757338239024) (lf 133052988022930) (lf 133052988022930)) (lf 8265082710607389065360) (lf 68727329415221)) (node (node (lf 1677910035) (lf 139649252048936) (lf 1677910035) (lf 1677910035)) (node (lf 11585104751532957843482) (lf 7674674273965792755724) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1827019) (lf 17114734785)) (node (node (lf 106113677910169) (lf 2064508) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111478853765) (lf 882808893406216248) (lf 117111478853765) (lf 117111478853765)) (lf 7852564549) (lf 3309867)))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1138821) (lf 1138821)) (node (lf 10773348927599102173188) (lf 139651399532616) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 57729259970569) (lf 16040927463)) (node (node (lf 6198790635083801870468) (lf 3391869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12684927117) (lf 1062972117538930708) (lf 12684927117) (lf 12684927117)) (lf 8781650092566125297806) (lf 13503584177088541573222)) (node (node (lf 10035389090457605734408) (lf 123155503644696) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103915996995733) (lf 1062977070374420584) (lf 103915996995733) (lf 103915996995733)) (lf 729111) (lf 8523800679)) (node (node (lf 84122774184073) (lf 113261777895476) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 936839992696242214) (lf 12953559221) (lf 12953559221)) (lf 16980386013) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3375437) (lf 10000343173) (lf 10000343173)) (node (lf 126455112851590) (lf 138554572243056) (lf 126455112851590) (lf 126455112851590)) (lf 8560262138234951729288) (lf 132506789388489)) (node (node (lf 13624254603) (lf 92368640737296) (lf 13624254603) (lf 13624254603)) (node (lf 16040583335) (lf 1004403882979688484) (lf 16040583335) (lf 16040583335)) (lf 44535388905489) (lf 62129856946281)) (node (node (lf 10134659219) (lf 102265185058846) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 738665108900970504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2023623) (lf 16846315707)) (node (node (lf 253979) (lf 131953475846196) (lf 253979) (lf 253979)) (node (lf 140200686117023) (lf 1071961175657136190) (lf 140200686117023) (lf 140200686117023)) (lf 1585320401457348696) (lf 3375385))) (node (node (node (lf 10134560903) (lf 3490139) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061833) (lf 1004417075240370184) (lf 31339370061833) (lf 31339370061833)) (lf 42336231399437) (lf 16040960235)) (node (node (lf 918813498284261508) (lf 7600977371862391160848) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 1004410480452206634) (lf 1466419) (lf 1466419)) (lf 132505178595473) (lf 16175177937)) (node (node (lf 117108257235091) (lf 9371954882630858309662) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288604825) (lf 7674728314962298044424) (lf 106115288604825) (lf 106115288604825)) (lf 14564270233) (lf 14093884496544902398014)) (node (node (lf 1302559) (lf 1638472) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 8560118003799113007142) (lf 12953559225) (lf 12953559225)) (lf 1925351) (lf 3178789))) (node (node (node (lf 79791760605864921497911300) (lf 3178861) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 163834346553387) (lf 122606285078542) (lf 163834346553387) (lf 163834346553387)) (lf 8707854109071898132676) (lf 15906726093)) (node (node (lf 13892706443) (lf 98966247473176) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 1004407182856798264) (lf 31339638579237) (lf 31339638579237)) (lf 1745107) (lf 13724936101522781798452)) (node (node (lf 2080563207) (lf 9371783751342576058408) (lf 2080563207) (lf 2080563207)) (node (lf 138001528627387) (lf 103364831641620) (lf 138001528627387) (lf 138001528627387)) (lf 2056395) (lf 16980385985)) (node (node (lf 123708011454623) (lf 113262180548666) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026932878649892996) (lf 7674701319752812838968) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16443580645) (lf 3244337)))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 15369314469) (lf 131955086458956) (lf 15369314469) (lf 15369314469)) (lf 99135754527527676485877768) (lf 16577847527)) (node (node (lf 7379454317793767399558) (lf 3506557) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103365502861452) (lf 14966587440) (lf 103365502861452) (lf 103365502861452)) (lf 44535523156041) (lf 132507192058063)) (node (node (lf 88520417992841) (lf 92369580261406) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702322573461) (lf 6124949611188743929864) (lf 134702322573461) (lf 134702322573461)) (lf 974919) (lf 2056315)) (node (node (lf 101715631349909) (lf 138550545711156) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564735) (lf 127554087092272) (lf 1564735) (lf 1564735)) (lf 1135030266232471756) (lf 3293449))) (node (node (node (lf 11074117765) (lf 3539277) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 1004380791356112904) (lf 22542605918217) (lf 22542605918217)) (lf 5302231115) (lf 1080992019110461640)) (node (node (lf 1155085) (lf 8855193839290336739344) (lf 1155085) (lf 1155085)) (node (lf 130854635782310) (lf 1044957720103157796) (lf 130854635782310) (lf 130854635782310)) (lf 62128917192777) (lf 62129856716849)) (node (node (lf 12013756563) (lf 138549069316126) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 7674593206973476683784) (lf 1515577) (lf 1515577)) (lf 1777753) (lf 14020088513050675347548)) (node (node (lf 10671579283) (lf 112162668904506) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 747687701318516772) (lf 17114325151) (lf 17114325151)) (lf 15101272225) (lf 3375389))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 1099000913752653832) (lf 128104447402149) (lf 128104447402149)) (lf 59928551661581) (lf 16040943787)) (node (node (lf 43432789794823) (lf 123154966773776) (lf 43432789794823) (lf 43432789794823)) (node (lf 1378164161628233746) (lf 1099000916034355242) (lf 1378164161628233746) (lf 1378164161628233746)) (lf 132506252353741) (lf 8255348851)) (node (node (lf 117110136316053) (lf 98967321215016) (lf 117110136316053) (lf 117110136316053)) (node (lf 864792845361676440) (lf 9002947931467330224136) (lf 864792845361676440) (lf 864792845361676440)) (lf 1007691) (lf 17114816759)) (node (node (lf 10551960982613777367054) (lf 131955220676686) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 936846584397054000) (lf 1613893) (lf 1613893)) (lf 1876069) (lf 3309861))) (node (node (node (lf 110510650499207) (lf 3162479) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400971) (lf 1004400582968360974) (lf 1400971) (lf 1400971)) (lf 8707854107422429315212) (lf 16175177933)) (node (node (lf 7600770206283894702214) (lf 109961363914776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64324987412517) (lf 122608701374532) (lf 64324987412517) (lf 64324987412517)) (lf 64327135043605) (lf 139104664576181)) (node (node (lf 10671546515) (lf 8265042157312772997160) (lf 10671546515) (lf 10671546515)) (node (lf 7010609527555859234970) (lf 936830091722620948) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 6510321749) (lf 139654889996480)) (node (node (lf 123708011454609) (lf 9298239979323086733370) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302198343) (lf 1062963873886077008) (lf 5302198343) (lf 5302198343)) (lf 15906676933) (lf 3506485))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 8265006124671624741008) (lf 8265060189303468556360) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 13490512007) (lf 1892455)) (node (node (lf 92918464454789) (lf 3178869) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772115115) (lf 1044957718626762766) (lf 15772115115) (lf 15772115115)) (lf 100949364644900102929465358) (lf 1957999)) (node (node (lf 44533509398543) (lf 138548666662936) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987297813) (lf 134154580099188) (lf 64324987297813) (lf 64324987297813)) (lf 9003002018649834406084) (lf 134705544077493)) (node (node (lf 10330428896601853558792) (lf 9371873823335123632168) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227823600260169882) (lf 1098981673104474132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8389369941) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 161630893957126) (lf 123159530176596) (lf 161630893957126) (lf 161630893957126)) (lf 114912455598217) (lf 1908841)) (node (node (lf 5033271307) (lf 3473791) (lf 5033271307) (lf 5033271307)) (node (lf 12819194023) (lf 122609506451536) (lf 12819194023) (lf 12819194023)) (lf 62127843434569) (lf 17114718443)) (node (node (lf 720655664502898824) (lf 92369580261406) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702591025317) (lf 720657313366704136) (lf 134702591025317) (lf 134702591025317)) (lf 1827033) (lf 17114833147)) (node (node (lf 6789122479188201341064) (lf 9371846808334429126708) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1432179870104240158) (lf 1062950677867495480) (lf 1432179870104240158) (lf 1432179870104240158)) (lf 778271) (lf 3211535))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 1004396184519131144) (lf 57728185999399) (lf 57728185999399)) (lf 13893214411) (lf 1925227)) (node (node (lf 9731940491) (lf 138548129792016) (lf 9731940491) (lf 9731940491)) (node (lf 62126769446953) (lf 122608164323366) (lf 62126769446953) (lf 62126769446953)) (lf 123709085573325) (lf 13577312604388730732592)) (node (node (lf 3556974613) (lf 109961766567966) (lf 3556974613) (lf 3556974613)) (node (lf 11511056563710483300376) (lf 1044909887320358920) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 6510288921) (lf 16980549869)) (node (node (lf 1812111373) (lf 139650460008506) (lf 1812111373) (lf 1812111373)) (node (lf 175926223028272) (lf 846774597486788644) (lf 175926223028272) (lf 175926223028272)) (lf 942181) (lf 3522845))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 828755251310133384) (lf 1004393985764278284) (lf 828755251310133384) (lf 828755251310133384)) (lf 100344827939109294114897932) (lf 68727060930661)) (node (node (lf 87420906365063) (lf 6862900447727854010392) (lf 87420906365063) (lf 87420906365063)) (node (lf 133603213598867) (lf 122608700391472) (lf 133603213598867) (lf 133603213598867)) (lf 132505178546321) (lf 9224480056519836713138)) (node (node (lf 954862087049461892) (lf 123156577386536) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11584834533905444192282) (lf 882782497342357516) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1810635) (lf 17114833121)) (node (node (lf 8191210140627843072142) (lf 138553498501216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 134153036005424) (lf 117111747322053) (lf 117111747322053)) (lf 7852630117) (lf 3162411)))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 1315079681179164676) (lf 113263120072776) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 1646665) (lf 7047274535)) (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684976269) (lf 122605479002132) (lf 12684976269) (lf 12684976269)) (lf 131405532684431) (lf 69826572574799)) (node (node (lf 44533509398537) (lf 112160387203096) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716973740181) (lf 1062972120760156228) (lf 101716973740181) (lf 101716973740181)) (lf 9003002017000365523092) (lf 1103514964915290292)) (node (node (lf 10330573028832560988168) (lf 138549740404776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12685107381) (lf 1098968479770247204) (lf 12685107381) (lf 12685107381)) (lf 1024093) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3539273) (lf 4630683653) (lf 4630683653)) (node (lf 11342766215) (lf 131956428636256) (lf 11342766215) (lf 11342766215)) (lf 8560262142083443769540) (lf 13282128667113555558440)) (node (node (lf 9597722763) (lf 83572547584016) (lf 9597722763) (lf 9597722763)) (node (lf 16040583339) (lf 1004393987374891044) (lf 16040583339) (lf 16040583339)) (lf 62127843434513) (lf 17114718415)) (node (node (lf 936836693155217544) (lf 7527082316872943042590) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134702859460757) (lf 936836692550746120) (lf 134702859460757) (lf 134702859460757)) (lf 1827015) (lf 17114816755)) (node (node (lf 7969822190145161576584) (lf 9371873829932193398836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200686117051) (lf 129754989854828) (lf 140200686117051) (lf 140200686117051)) (lf 1826975) (lf 3522833))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 122608164077576) (lf 57727649128485) (lf 57727649128485)) (lf 1679437) (lf 7449960523)) (node (node (lf 112709673787525) (lf 7600959357463881646096) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369155863667154984) (lf 1062972118746890278) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 114912858284177) (lf 16175194345)) (node (node (lf 5704687637) (lf 9298086841542593069086) (lf 5704687637) (lf 5704687637)) (node (lf 106115288703145) (lf 936852085713534984) (lf 106115288703145) (lf 106115288703145)) (lf 14564368537) (lf 9335178535360133824700)) (node (node (lf 156136825372684) (lf 1572928) (lf 156136825372684) (lf 156136825372684)) (node (lf 106115691389089) (lf 1098981674178215972) (lf 106115691389089) (lf 106115691389089)) (lf 1892581) (lf 3473695))) (node (node (node (lf 40134926016521) (lf 3178857) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044936279962452104) (lf 1044957718492545036) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 130306155323533) (lf 13429734148749317144652)) (node (node (lf 113810124972175) (lf 9371657641756916432920) (lf 113810124972175) (lf 113810124972175)) (node (lf 1089973376486105234) (lf 130856849883184) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 8855446076609906966672) (lf 68727329300565)) (node (node (lf 2080579607) (lf 7084387486198430908456) (lf 2080579607) (lf 2080579607)) (node (lf 11585104749883086422042) (lf 103364831592462) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 2056415) (lf 17114603713)) (node (node (lf 123705863954585) (lf 2080894) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377247941) (lf 936852088934760504) (lf 125908377247941) (lf 125908377247941)) (lf 7852564517) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1204357) (lf 1204357)) (node (lf 1315106070263537668) (lf 8265069198701746569292) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 57729796874249) (lf 16577798375)) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906349221) (lf 122606553661476) (lf 15906349221) (lf 15906349221)) (lf 8781650092566125265038) (lf 13503584177088541573198)) (node (node (lf 79724190736521) (lf 131951596797976) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460787) (lf 1099005867393450088) (lf 134702859460787) (lf 134702859460787)) (lf 974931) (lf 17114783987)) (node (node (lf 101715094462613) (lf 116560312827956) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980123837) (lf 93469226172458) (lf 16980123837) (lf 16980123837)) (lf 14832804045) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3391821) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 139654083887216) (lf 1384489) (lf 1384489)) (lf 8560262142083443769480) (lf 132506789388457)) (node (node (lf 10403045515) (lf 7527028265980833103888) (lf 10403045515) (lf 10403045515)) (node (lf 16040386703) (lf 122608164306980) (lf 16040386703) (lf 16040386703)) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 10403094675) (lf 105563719991326) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 7674584199774221926408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1630359) (lf 16846250171)) (node (node (lf 221203) (lf 138550545711156) (lf 221203) (lf 221203)) (node (lf 12819325087) (lf 1044949473497514064) (lf 12819325087) (lf 12819325087)) (lf 1585320401457348688) (lf 3408153))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 57728186064937) (lf 1044957718224109576) (lf 57728186064937) (lf 57728186064937)) (lf 59928551710733) (lf 16846266603)) (node (node (lf 1171471) (lf 8855355968876922372112) (lf 1171471) (lf 1171471)) (node (lf 32439150206995) (lf 1004417077522071594) (lf 32439150206995) (lf 32439150206995)) (lf 123709085556937) (lf 16175145169)) (node (node (lf 117110136283283) (lf 131951999451166) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532881064) (lf 8560226073697495678984) (lf 105565532881064) (lf 105565532881064)) (lf 761931) (lf 14093884496544365527102)) (node (node (lf 10551960965571011592206) (lf 139651399532616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559201) (lf 1098981674312433702) (lf 12953559201) (lf 12953559201)) (lf 1990887) (lf 3195173))) (node (node (node (lf 79791760605869319544422404) (lf 3195245) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 163834346430474) (lf 1004392886386851854) (lf 163834346430474) (lf 163834346430474)) (lf 8117504253868195217548) (lf 132507057823949)) (node (node (lf 10671480967) (lf 98966247473176) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579221) (lf 1044957721445335096) (lf 31339638579221) (lf 31339638579221)) (lf 1990867) (lf 13724904574675183108148)) (node (node (lf 10268893331) (lf 9371810772940340330536) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648939) (lf 738671705970737172) (lf 103916399648939) (lf 103916399648939)) (lf 1663131) (lf 16175079617)) (node (node (lf 106113677861009) (lf 116560715481146) (lf 106113677861009) (lf 106113677861009)) (node (lf 1026937276696404100) (lf 8707800052675719594040) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638241477) (lf 3162419)))) (node (node (node (node (lf 80273610948740) (lf 3178821) (lf 80273610948740) (lf 80273610948740)) (node (lf 99517145063557) (lf 8855446074954330406990) (lf 99517145063557) (lf 99517145063557)) (lf 99135754527527676485861384) (lf 16040911047)) (node (node (lf 7379454317793767399556) (lf 3539325) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 129754989936804) (lf 14966816928) (lf 129754989936804) (lf 129754989936804)) (lf 53331750412365) (lf 16175194343)) (node (node (lf 88520417976457) (lf 6862945487022662680606) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916265447589) (lf 630578717843881992) (lf 103916265447589) (lf 103916265447589)) (lf 581655) (lf 8523849851)) (node (node (lf 119309428007061) (lf 139650057355316) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356244511) (lf 129753110380592) (lf 35738356244511) (lf 35738356244511)) (lf 1826911) (lf 3326217))) (node (node (node (lf 13221601413) (lf 3359055) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 1004384089891045384) (lf 57727112241189) (lf 57727112241189)) (lf 7181279307) (lf 1080992019110461608)) (node (node (lf 1140957195) (lf 8855247882485865283600) (lf 1140957195) (lf 1140957195)) (node (lf 130853293572238) (lf 1062972118612672548) (lf 130853293572238) (lf 130853293572238)) (lf 53331750363153) (lf 62129722695729)) (node (node (lf 7748434236364146507923) (lf 139648580960286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 8560036922513145774088) (lf 35737953542185) (lf 35737953542185)) (lf 6510288981) (lf 1711436586065756268)) (node (node (lf 10671579275) (lf 113262180548666) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287689374) (lf 6789149506826970382372) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 15101206689) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 1004380791624548364) (lf 128105521160359) (lf 128105521160359)) (lf 100344827939109294114947140) (lf 15772246187)) (node (node (lf 9961376916589078724614) (lf 131951059927056) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11289920815357093109778) (lf 122607492284464) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 123709085556881) (lf 7852679219)) (node (node (lf 117110136283269) (lf 102265856147496) (lf 117110136283269) (lf 117110136283269)) (node (lf 1531963) (lf 666609713886167052) (lf 1531963) (lf 1531963)) (lf 614427) (lf 17114816703)) (node (node (lf 88521357582479) (lf 1687630) (lf 88521357582479) (lf 88521357582479)) (node (lf 46734412161093) (lf 103366441500720) (lf 46734412161093) (lf 46734412161093)) (lf 7315726437) (lf 3326245))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (node (lf 1925291) (lf 1004403881503293454) (lf 1925291) (lf 1925291)) (lf 8707854109071898083468) (lf 16980484325)) (node (node (lf 1187857) (lf 112160387203096) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 122609506680912) (lf 64324987412501) (lf 64324987412501)) (lf 102762089264516544363790356) (lf 134706483601589)) (node (node (lf 10671546503) (lf 8265060171711282511912) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150620029098) (lf 846777894947979284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 6510321741) (lf 1144052859925168320)) (node (node (lf 864779649745617040) (lf 138550948364346) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 6912860231) (lf 1099005865044639848) (lf 6912860231) (lf 6912860231)) (lf 15906676901) (lf 3178809))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 1008911880453030032) (lf 8855355999663247949896) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 15503843527) (lf 7449944167)) (node (node (lf 92919001325701) (lf 3277173) (lf 92919001325701) (lf 92919001325701)) (node (lf 12684976293) (lf 1062972117136277518) (lf 12684976293) (lf 12684976293)) (lf 100949364644900102929432590) (lf 69826572574827)) (node (node (lf 26939175837705) (lf 139648178307096) (lf 26939175837705) (lf 26939175837705)) (node (lf 11363716797751741530132) (lf 134155385405556) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 8117540287063797563540) (lf 1135041812513980628)) (node (node (lf 10330573011789929414664) (lf 116559507521576) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115557187765) (lf 90170691289124) (lf 106115557187765) (lf 106115557187765)) (lf 761941) (lf 3195139))) (node (node (node (lf 1409392645) (lf 3375433) (lf 1409392645) (lf 1409392645)) (node (lf 161635054714919) (lf 131955623329876) (lf 161635054714919) (lf 161635054714919)) (lf 128107668906181) (lf 62129453998121)) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 11476983951) (lf 127558315409512) (lf 11476983951) (lf 11476983951)) (lf 44535523123217) (lf 16040943823)) (node (node (lf 936828446616682632) (lf 9371702681051725103134) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025301) (lf 7674512142180183867400) (lf 134702591025301) (lf 134702591025301)) (lf 1777863) (lf 16980599027)) (node (node (lf 7969714099905612644488) (lf 112162266251316) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1432213955031851066) (lf 104466222415934) (lf 1432213955031851066) (lf 1432213955031851066)) (lf 1843423) (lf 3244303))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 122604673695752) (lf 57727112241161) (lf 57727112241161)) (lf 15772262603) (lf 7449976939)) (node (node (lf 112709673787531) (lf 139647641436176) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695639569) (lf 1004407181648838694) (lf 62125695639569) (lf 62125695639569)) (lf 132505178595533) (lf 132507192107241)) (node (node (lf 5704458261) (lf 112160789856286) (lf 5704458261) (lf 5704458261)) (node (lf 1405158271937314856) (lf 7674647250169005228040) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 5973286937) (lf 16980549821)) (node (node (lf 156132396138508) (lf 112163071557696) (lf 156132396138508) (lf 156132396138508)) (node (lf 175926222979120) (lf 846777896021721124) (lf 175926222979120) (lf 175926222979120)) (lf 876647) (lf 3359007))) (node (node (node (lf 13745036271623) (lf 3195235) (lf 13745036271623) (lf 13745036271623)) (node (lf 1044936279962468516) (lf 122604942131212) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 130305886871749) (lf 68727060930637)) (node (node (lf 9731956871) (lf 7379409281792660979736) (lf 9731956871) (lf 9731956871)) (node (lf 102266662445202) (lf 122609505796144) (lf 102266662445202) (lf 102266662445202)) (lf 132506252353681) (lf 2007157)) (node (node (lf 954862087250813060) (lf 1376296) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104751532957909034) (lf 1044912086343614476) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 2056413) (lf 17114833089)) (node (node (lf 8191210140077751713934) (lf 139653010145376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 846777896961245234) (lf 112713432342661) (lf 112713432342661)) (lf 7315693637) (lf 3195179)))) (node (node (node (node (lf 1161938600137375748) (lf 3375425) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1315106070263562277) (lf 131954818023496) (lf 1315106070263562277) (lf 1315106070263562277)) (lf 57729796874309) (lf 7449927751)) (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906349227) (lf 122608164175892) (lf 15906349227) (lf 15906349227)) (lf 8781650092566125297862) (lf 69826438324303)) (node (node (lf 10035389073414974177288) (lf 113259898847256) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702591025331) (lf 1044957723055947856) (lf 134702591025331) (lf 134702591025331)) (lf 729159) (lf 1135041811574325428)) (node (node (lf 10330573028832560971784) (lf 102266661453876) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 139100906021045) (lf 91270202916902) (lf 139100906021045) (lf 139100906021045)) (lf 15101305045) (lf 3318163))) (node (node (node (lf 4630814725) (lf 3244363) (lf 4630814725) (lf 4630814725)) (node (lf 15503532199) (lf 138553498501216) (lf 15503532199) (lf 15503532199)) (lf 7969930299079227113608) (lf 132506789404841)) (node (node (lf 10403029131) (lf 86871082516496) (lf 10403029131) (lf 10403029131)) (node (lf 16040419471) (lf 1004396186398179364) (lf 16040419471) (lf 16040419471)) (lf 53331750395977) (lf 9372026984762366017742)) (node (node (lf 1204243) (lf 7600869293167915466782) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 1044923083607834632) (lf 134702322458773) (lf 134702322458773)) (lf 2023647) (lf 17114816747)) (node (node (lf 7969822190145161560200) (lf 116560312827956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953575583) (lf 134153036365940) (lf 12953575583) (lf 12953575583)) (lf 1843297) (lf 3277077))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999397) (lf 1004407179635572744) (lf 57728185999397) (lf 57728185999397)) (lf 44535388921869) (lf 7449960491)) (node (node (lf 13758505101) (lf 8855337954478412857360) (lf 13758505101) (lf 13758505101)) (node (lf 1369155862660448272) (lf 122606955397162) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 132506252353743) (lf 16175177961)) (node (node (lf 83418980840614172431630340) (lf 116558836432926) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288703129) (lf 1098981672299167752) (lf 106115288703129) (lf 106115288703129)) (lf 15101272265) (lf 2089087)) (node (node (lf 1279072873453092876) (lf 138551351017536) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12953575609) (lf 828753594659766310) (lf 12953575609) (lf 12953575609)) (lf 1925349) (lf 3490079))) (node (node (node (lf 40134926082057) (lf 3211625) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 1071979316256817164) (lf 1400875) (lf 1400875)) (lf 130306960629957) (lf 16175177963)) (node (node (lf 13892722831) (lf 92369177608216) (lf 13892722831) (lf 13892722831)) (node (lf 133053390676114) (lf 1062972119552196658) (lf 133053390676114) (lf 133053390676114)) (lf 8855446076609906933904) (lf 68727329169461)) (node (node (lf 1677910023) (lf 7600896320263237877800) (lf 1677910023) (lf 1677910023)) (node (lf 105016045559987) (lf 738678309751390228) (lf 105016045559987) (lf 105016045559987)) (lf 1826971) (lf 16980517089)) (node (node (lf 106113677910161) (lf 139654889193596) (lf 106113677910161) (lf 106113677910161)) (node (lf 117111747289221) (lf 1044938479991849016) (lf 117111747289221) (lf 117111747289221)) (lf 6778560549) (lf 3178801)))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1138823) (lf 1138823)) (node (lf 12148088997) (lf 8855365009061525962828) (lf 12148088997) (lf 12148088997)) (lf 99135754527527676485877828) (lf 15638257863)) (node (node (lf 7379454313395251101828) (lf 3441021) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906152589) (lf 122606687879206) (lf 15906152589) (lf 15906152589)) (lf 8781650092016033906830) (lf 140203907735787)) (node (node (lf 88520417992845) (lf 138548666662936) (lf 88520417992845) (lf 88520417992845)) (node (lf 99517816152213) (lf 1071986468652433516) (lf 99517816152213) (lf 99517816152213)) (lf 679959) (lf 17114783975)) (node (node (lf 101715094462601) (lf 123157382692916) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091061) (lf 12617777200) (lf 16980091061) (lf 16980091061)) (lf 16980353237) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3457357) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 139654889193596) (lf 26940786663461) (lf 26940786663461)) (lf 8560262142083443753096) (lf 128108474212521)) (node (node (lf 13624500363) (lf 7600815242275805528080) (lf 13624500363) (lf 13624500363)) (node (lf 16040583311) (lf 1004407181514620964) (lf 16040583311) (lf 16040583311)) (lf 53331750395921) (lf 62129856913489)) (node (node (lf 12013707411) (lf 123155906297886) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 8560027915313891016712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2023575) (lf 9372081034555501134010)) (node (node (lf 483355) (lf 139650057355316) (lf 483355) (lf 483355)) (node (lf 17114325179) (lf 1062977066146562152) (lf 17114325179) (lf 17114325179)) (lf 1585320401457315920) (lf 3424537))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 1062972116733624328) (lf 57727649128457) (lf 57727649128457)) (lf 59928820162629) (lf 15906726091)) (node (node (lf 17043571204103) (lf 8855364976076177129488) (lf 17043571204103) (lf 17043571204103)) (node (lf 1378133375302656018) (lf 1044957720505810986) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 132505178579145) (lf 1085498367919587536)) (node (node (lf 99516071190661) (lf 138549069316126) (lf 99516071190661) (lf 99516071190661)) (node (lf 105565532881048) (lf 8707800026287440527368) (lf 105565532881048) (lf 105565532881048)) (lf 1007709) (lf 14093884494345342271550)) (node (node (lf 10551960982613777399830) (lf 1671244) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953526433) (lf 801734195516145706) (lf 12953526433) (lf 12953526433)) (lf 1990891) (lf 3227941))) (node (node (node (lf 84122371432583) (lf 3244397) (lf 84122371432583) (lf 84122371432583)) (node (lf 1342130966965346314) (lf 1004393985898496014) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 8707800064226900869260) (lf 16175177957)) (node (node (lf 13892706439) (lf 102264782405656) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864371) (lf 1062972119954849848) (lf 64325255864371) (lf 64325255864371)) (lf 1728659) (lf 112434676543674628493180980)) (node (node (lf 10671562903) (lf 7527172394363048755240) (lf 10671562903) (lf 10671562903)) (node (lf 103916399648923) (lf 846766899831537684) (lf 103916399648923) (lf 103916399648923)) (lf 2056347) (lf 139654890127584)) (node (node (lf 123705863905425) (lf 123157785346106) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026937276964839556) (lf 936853188714823742) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15638241445) (lf 3227955)))) (node (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 123159127523406) (lf 12148056197) (lf 12148056197)) (lf 128106595147973) (lf 16040911015)) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 129753781928076) (lf 104464342736958) (lf 129753781928076) (lf 129753781928076)) (lf 62127843434573) (lf 140203907735759)) (node (node (lf 114908697043081) (lf 7084306415907579953182) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447573) (lf 7674476113383164837896) (lf 103916265447573) (lf 103916265447573)) (lf 974871) (lf 8389615723)) (node (node (lf 101715631349897) (lf 102266661453876) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956091) (lf 103366039699506) (lf 69823350956091) (lf 69823350956091)) (lf 794719) (lf 3178765))) (node (node (node (lf 11074183301) (lf 3408207) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061863) (lf 122606285029384) (lf 31339370061863) (lf 31339370061863)) (lf 5167996939) (lf 1049465172316979368)) (node (node (lf 1140957189) (lf 102264245534736) (lf 1140957189) (lf 1140957189)) (node (lf 130854635782286) (lf 1071979317867429924) (lf 130854635782286) (lf 130854635782286)) (lf 62127843385361) (lf 62129454063665)) (node (node (lf 1220629) (lf 102265185058846) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 7674611221371986198536) (lf 35737953542169) (lf 35737953542169)) (lf 5973385289) (lf 1711436586065756252)) (node (node (lf 12550660251) (lf 123157785346106) (lf 12550660251) (lf 12550660251)) (node (lf 1581121) (lf 8560036937906308562980) (lf 1581121) (lf 1581121)) (lf 8302034753247350751392) (lf 3440925))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 1004384090159480844) (lf 128104447402121) (lf 128104447402121)) (lf 100344237589254090412032012) (lf 9224444023324234301610)) (node (node (lf 9961593089371192508422) (lf 139647641436176) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1378164162030886930) (lf 122607894986800) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 132505178579089) (lf 16443662515)) (node (node (lf 810731505810817156) (lf 112161460944936) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576115755) (lf 103364831576076) (lf 34638576115755) (lf 34638576115755)) (lf 1007643) (lf 17114783983)) (node (node (lf 8191075032088930599054) (lf 138552290541646) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953940561512800755716) (lf 1044936275599491120) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7852597349) (lf 3162407))) (node (node (node (lf 110511187370119) (lf 3408241) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550758539) (lf 122608164126734) (lf 12550758539) (lf 12550758539)) (lf 61028331806735) (lf 15906676941)) (node (node (lf 9346855575561) (lf 116558433779736) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 127558315638888) (lf 31339638464533) (lf 31339638464533)) (lf 102762974726248130400632852) (lf 139104664461525)) (node (node (lf 711652314142883974) (lf 112161460944936) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227824150620029082) (lf 7674674278363839266836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8389402717) (lf 139654084690112)) (node (node (lf 1008894837821472912) (lf 139650460008506) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 6912794631) (lf 16443547845) (lf 3211577))))) (node (node (node (node (node (lf 90119) (lf 3162431) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 8265069196502723313736) (lf 1351717) (lf 1351717)) (lf 13893165191) (lf 7986815079)) (node (node (lf 110512261111941) (lf 3252619) (lf 110512261111941) (lf 110512261111941)) (node (lf 11476967565) (lf 1071979316391034894) (lf 11476967565) (lf 11476967565)) (lf 100949364644899552838074382) (lf 69826572574823)) (node (node (lf 44531361882121) (lf 102264782405656) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447603) (lf 1044957721847988286) (lf 103916265447603) (lf 103916265447603)) (lf 9003002018649834406036) (lf 1135041812513980596)) (node (node (lf 10330573028832560988180) (lf 123156577386536) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559227) (lf 103365100175396) (lf 12953559227) (lf 12953559227)) (lf 8389369933) (lf 3219847))) (node (node (node (lf 2483134469) (lf 3408201) (lf 2483134469) (lf 2483134469)) (node (lf 1324114368224616454) (lf 138552693194836) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 128106595131529) (lf 13282160193960349040680)) (node (node (lf 2885902347) (lf 3539327) (lf 2885902347) (lf 2885902347)) (node (lf 16040419495) (lf 129757338665068) (lf 16040419495) (lf 16040419495)) (lf 62128917192783) (lf 17114718439)) (node (node (lf 936836693155233932) (lf 98966650126366) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103915996881045) (lf 87970057420808) (lf 103915996881045) (lf 103915996881045)) (lf 2023641) (lf 16980599019)) (node (node (lf 7969822190145161576596) (lf 9371864822732938641460) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953575611) (lf 114361827065936) (lf 12953575611) (lf 12953575611)) (lf 1827023) (lf 3408145))) (node (node (node (lf 1006706695) (lf 3490133) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061861) (lf 1004400582565707784) (lf 31339370061861) (lf 31339370061861)) (lf 13758980235) (lf 7315742795)) (node (node (lf 13758472331) (lf 102264245534736) (lf 13758472331) (lf 13758472331)) (node (lf 62126769446929) (lf 1004417077253636134) (lf 62126769446929) (lf 62126769446929)) (lf 114912858316945) (lf 16175194349)) (node (node (lf 46732801155093) (lf 9298077834343338311710) (lf 46732801155093) (lf 46732801155093)) (node (lf 1405154423310975000) (lf 846777894142672904) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 15101272277) (lf 139104664527069)) (node (node (lf 1279072873453092876) (lf 113262583201856) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115691421881) (lf 7674674287159932289060) (lf 106115691421881) (lf 106115691421881)) (lf 942187) (lf 3408159))) (node (node (node (lf 22541666230281) (lf 3228003) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044928033423917192) (lf 122608164110348) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 112713566560397) (lf 68726792429645)) (node (node (lf 113809185431687) (lf 86871619387416) (lf 113809185431687) (lf 113809185431687)) (node (lf 133053390684339) (lf 127558314950704) (lf 133053390684339) (lf 133053390684339)) (lf 8855446076609906966728) (lf 68727329415253)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 1098955282677366796) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1810587) (lf 17114734817)) (node (node (lf 88521357598865) (lf 1966192) (lf 88521357598865) (lf 88521357598865)) (node (lf 125908377215173) (lf 855787295641944120) (lf 125908377215173) (lf 125908377215173)) (lf 7315693605) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 1315106069458231300) (lf 138551887888456) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 44535120437257) (lf 7449927719)) (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906201741) (lf 1044957719029415956) (lf 15906201741) (lf 15906201741)) (lf 8191291231262545068174) (lf 69826438291535)) (node (node (lf 10035389090457605750792) (lf 116558433779736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 103915996995749) (lf 1062972121565462608) (lf 103915996995749) (lf 103915996995749)) (lf 974937) (lf 8523800691)) (node (node (lf 88520954929301) (lf 105565196386356) (lf 88520954929301) (lf 88520954929301)) (node (lf 16980091067) (lf 103365234393126) (lf 16980091067) (lf 16980091067)) (lf 15101305037) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3293515) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 139653010145376) (lf 15503515783) (lf 15503515783)) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 11476770955) (lf 86871082516496) (lf 11476770955) (lf 11476770955)) (node (lf 12819161231) (lf 122606552743972) (lf 12819161231) (lf 12819161231)) (lf 62127843418185) (lf 1974385)) (node (node (lf 3422724115) (lf 98966650126366) (lf 3422724115) (lf 3422724115)) (node (lf 6936804533563976614036) (lf 6125057697579801018376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1826967) (lf 17114816699)) (node (node (lf 1269787) (lf 123157382692916) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 936853186835775550) (lf 17114341567) (lf 17114341567)) (lf 12986944728738600517712) (lf 3293461))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 950373879711924232) (lf 57727112224777) (lf 57727112224777)) (lf 59928551710789) (lf 7181262891)) (node (node (lf 13758472325) (lf 109960827043856) (lf 13758472325) (lf 13758472325)) (node (lf 1369155863667154960) (lf 122608164356138) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 123709085573265) (lf 132507057856721)) (node (node (lf 99516071190675) (lf 123155906297886) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973658265) (lf 7674701293364533772296) (lf 101716973658265) (lf 101716973658265)) (lf 15101272217) (lf 14093884496544902529118)) (node (node (lf 156136825323532) (lf 139650862661696) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953575585) (lf 1044926379994775590) (lf 12953575585) (lf 12953575585)) (lf 1990885) (lf 3522847))) (node (node (node (lf 79790579942186610048679940) (lf 3342697) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 163831125205002) (lf 1099000914021089292) (lf 163831125205002) (lf 163831125205002)) (lf 130305886822541) (lf 16980484331)) (node (node (lf 10671480971) (lf 92369177608216) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 122608164470840) (lf 1482805) (lf 1482805)) (lf 696403) (lf 64328208916533)) (node (node (lf 2080563219) (lf 102265856147496) (lf 2080563219) (lf 2080563219)) (node (lf 105016045559963) (lf 87970862727188) (lf 105016045559963) (lf 105016045559963)) (lf 2056403) (lf 16980517057)) (node (node (lf 123705863954577) (lf 112162668904506) (lf 123705863954577) (lf 123705863954577)) (node (lf 1026937276964864197) (lf 1098981675520393272) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15906709733) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 11342749829) (lf 123158993305676) (lf 11342749829) (lf 11342749829)) (lf 99135164195684672269221896) (lf 15638257831)) (node (node (lf 7379454317793297612932) (lf 3473789) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906349197) (lf 122606956314666) (lf 15906349197) (lf 15906349197)) (lf 1712209) (lf 16175194347)) (node (node (lf 114908697059469) (lf 139648178307096) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573477) (lf 1099008066416705644) (lf 134702322573477) (lf 134702322573477)) (lf 778263) (lf 139654554599654)) (node (node (lf 88520954912905) (lf 1474612) (lf 88520954912905) (lf 88520954912905)) (node (lf 1135012671898730676) (lf 114359947362352) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 16980353229) (lf 3227913))) (node (node (node (lf 10000375941) (lf 3490125) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 1004379691844468744) (lf 31338833174565) (lf 31338833174565)) (lf 1663051) (lf 132506789159081)) (node (node (lf 7453250302387237781643) (lf 8264898028930557345808) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 104465014505614) (lf 1004417077119418404) (lf 104465014505614) (lf 104465014505614)) (lf 62127843418129) (lf 62129856913457)) (node (node (lf 12013723795) (lf 1294366) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 747672308155727880) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9076798002143725928598) (lf 2072701)) (node (node (lf 3959676955) (lf 105565599039546) (lf 3959676955) (lf 3959676955)) (node (lf 140200551866527) (lf 1099008062188847212) (lf 140200551866527) (lf 140200551866527)) (lf 15101304993) (lf 3522841))) (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335525) (lf 1071979315988381704) (lf 101716168335525) (lf 101716168335525)) (lf 59928820162573) (lf 15906726059)) (node (node (lf 43432789811215) (lf 113259361976336) (lf 43432789811215) (lf 43432789811215)) (node (lf 1378164162030895155) (lf 1062972119015325738) (lf 1378164162030895155) (lf 1378164162030895155)) (lf 114912724066449) (lf 1990771)) (node (node (lf 117108257235077) (lf 139648580960286) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716906541208) (lf 8781587002582412951560) (lf 101716906541208) (lf 101716906541208)) (lf 761883) (lf 115457101795695841518534718)) (node (node (lf 10551960982613777399822) (lf 139651667968076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 869299194305118368) (lf 7674674290458467172394) (lf 869299194305118368) (lf 869299194305118368)) (lf 133056612319460) (lf 3260709))) (node (node (node (lf 92918464454791) (lf 3342701) (lf 92918464454791) (lf 92918464454791)) (node (lf 1532075) (lf 122605076348942) (lf 1532075) (lf 1532075)) (lf 8707854109071898132620) (lf 16980517101)) (node (node (lf 13892837519) (lf 105563317338136) (lf 13892837519) (lf 13892837519)) (node (lf 29140480991253) (lf 122608298721342) (lf 29140480991253) (lf 29140480991253)) (lf 1744981) (lf 139104664576213)) (node (node (lf 10268893319) (lf 7600959370658021179432) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393267) (lf 103364025516052) (lf 138001394393267) (lf 138001394393267)) (lf 9224371956932425629850) (lf 139654890127552)) (node (node (lf 123708011454617) (lf 131953878499386) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 1098982775300456510) (lf 1630279) (lf 1630279)) (lf 16443613413) (lf 3309875)))) (node (node (node (node (lf 1409359877) (lf 3260741) (lf 1409359877) (lf 1409359877)) (node (lf 15369412773) (lf 131955220676686) (lf 15369412773) (lf 15369412773)) (lf 128107132035271) (lf 16577781927)) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 129754989936780) (lf 122608298491966) (lf 129754989936780) (lf 129754989936780)) (lf 44535523155985) (lf 17114734831)) (node (node (lf 114909770817677) (lf 7379454321087469649950) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702859493557) (lf 8559919828922833928200) (lf 134702859493557) (lf 134702859493557)) (lf 103367511432038938879508502) (lf 8389615675)) (node (node (lf 119307817394313) (lf 9371783757939645825076) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956063) (lf 103366442352696) (lf 69823350956063) (lf 69823350956063)) (lf 778319) (lf 3244301))) (node (node (node (lf 13221666949) (lf 3457359) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 1004392885984198664) (lf 26940786663433) (lf 26940786663433)) (lf 5302214667) (lf 1080992019110232232)) (node (node (lf 5167521805) (lf 123154966773776) (lf 5167521805) (lf 5167521805)) (node (lf 130854635749518) (lf 122606686961702) (lf 130854635749518) (lf 130854635749518)) (lf 62128917192721) (lf 13577312605488510992464)) (node (node (lf 1677893651) (lf 9297996769550045495326) (lf 1677893651) (lf 1677893651)) (node (lf 31339638497305) (lf 103363220209672) (lf 31339638497305) (lf 31339638497305)) (lf 5973385241) (lf 1711436586065690716)) (node (node (lf 12550627475) (lf 1523770) (lf 12550627475) (lf 12550627475)) (node (lf 35738356228145) (lf 828752495148138532) (lf 35738356228145) (lf 35738356228145)) (lf 843877) (lf 3473693))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 122606285062156) (lf 128105521160357) (lf 128105521160357)) (lf 100344827939109294114947084) (lf 1941613)) (node (node (lf 87420906365067) (lf 6198817661073102192664) (lf 87420906365067) (lf 87420906365067)) (node (lf 102816485367955) (lf 14966816816) (lf 102816485367955) (lf 102816485367955)) (lf 132506252353737) (lf 16577880243)) (node (node (lf 954846693886673028) (lf 113260972589096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115739) (lf 747674507178983436) (lf 34638576115739) (lf 34638576115739)) (lf 104576584825608356753915930) (lf 9408965512754617893054)) (node (node (lf 8191210140627843104918) (lf 1736788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940565910847266820) (lf 104466221613104) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7047258181) (lf 3211559))) (node (node (node (lf 110512261111943) (lf 3457393) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772115115) (lf 1004407180038225934) (lf 15772115115) (lf 15772115115)) (lf 100949364644900102929465414) (lf 16980484301)) (node (node (lf 26939175854093) (lf 123155503644696) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 129757338894444) (lf 64325255864357) (lf 64325255864357)) (lf 121510330671253) (lf 139104664461493)) (node (node (lf 1253401) (lf 8265069178910537269288) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 9002839851673342902292) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 794717) (lf 138554573062336)) (node (node (lf 1008911880453079192) (lf 9372080998813587701818) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 13893181639) (lf 16443547813) (lf 3227961))))))
set_option maxRecDepth 524288 in
private def p22986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca411982250fbe1e1c3f28c6996960a441498b1d16aa0284633c64904e531863ee87e3044e0d16003827284eb318c59e82750142319a13ac3291672183c5ab85c518c62cf411982730fca1e1c3ef8223009a2c8415a8b4f18c62cf419482330b8a09cc3f187830ff62d2413a8b41077e0d1262dc7810019313e07f82c8989b06fc1be48bb8f0a003240dc12501fe22ea3dbc2250446183c0268b57055a2c823c9c46f07e90f862f484f907c111b62a4850688cb11b4232857686530ca45a5478b91161fca32ac18b0f261eda313c2af1641016e02d85368bcb017c29b445990f62212194c291163a11641938b25061e2d14097832916b21b6c13a828505262cf45aa8649014209cc2edc7e70f161fd416c445986522d645a08c6516a217a422c85f50bf62d4c5aa86bb05222c741428b3d0c92176a22cc32916b231945a885e904420a141488293003a00f459e8b1d16aa2c94050864908b213e413983e10fc6222c40d432998c60ca21a4c88d0fdd0ca65a58b3d18d22d5432485ff189a0ca41488c65163a2d4405084590bca31aa13ac2750c4e2d6463483488c4f0bbc13a8627044200f45928039163a00746328b510bd22d2c1428293167a2d5463080a108b209cc23d8c4e8c4f319c13a85fb18c62cf45a085f516a62d5435d8c610bb20bbc6328b510bb7028422c8c6a84eb08cc5a08c63167a09d45a4825704be2ce45a9860b16960a441498b1d16aa028432485db0d76189c13942758caa2d1413a835b05de316c5ac830118e22c9262dc655168a09d41ad82ef18931b74173465598c62cf45a5829105262c745aa80a10c9231245a482f516b20bcc5928c6304ea2cf45a58291163a02841498b550c920d745a782171682195462d825916a6176c35d8c6b8cd621c43c187e304e5316e59e864904662ce413987e50f0e1f7c11282230c1e01345ab82b51641312659e823304ae097c59c8b530c16089462d82728f231e4443b42dd91161f7213acc6905de0b746328b5116aa0d245ac85e318c2318c59e8c490442007401c803d163a2c940508459189e11ec13a4c4985ba0d245ac8c63167a31845aa85e305de31945a88b410bea2d4c35d8c4918cf2c741488b4a9893028422c8c4904e931960208601044131866308b5486932d5417785ff0442007401c8041007a2c745a88b25189a0d24630c64918d531365aa8b410d5e1aec6008b53103b184431d434996aa179422c866b10ea1e2c40e8c4c85bb0bbc1198349168a319c5a482f305ea318c5a58b2516b22cf410c821705220a4c6328b1d16aa1f8c3f287e70c921e0c3c3878b10e21f7c3fa865505ba19ac2df85db044a2d4c12c8b3885bb08cc5a086bb16a609646308b390dae0b74004822298cf318c633486b90e219aa434cc5f0c92219e3f585c90f2221a232ac44b08b230dc5a8448b80b6122c30d84088bbb0dcc59e434990d62c9409a803d04660bbc6318b3d18e60d245a4825704be2ce45a98c650c162ffc3f287e70dae1b7439887870f162d643ef88670bba089c62280451642172400d864d0c9207045ab8b5505260ad41bf436d965606641aa434998e6318c59e886b164a04d401e823305de2d045a5829106da2c745a7815d01420efc0bf826f0fc61e0c3fd83488ca71a0432986550aed31ce4358b25026a0bbc1724c71826a0b92637c3bf0595319e59e823318cd31b63ee888b0fd921ae4358c6b967a318e1428b4a90d708cc5a08c631692095c12f8b3916a6182c6348b550c92176c35d82710c4f1f8c3c1886b0c4d31a61498b4a98cf095c12f8b3916a6182c11287df0f0e1f94632cc5d04e22c74324829516a9318e10c82ef06022d2c5ac86dd18c31d143834c5f8c9209c262ec0a104dd316e3ef8c59911a1f9262bc12f05a91e7623d879c98ab010430083f08f5f010430083f28f1b05343c687ae88f7222c3f1447588f6158c23a47a190a61e82175c6dd05d5314e44387d498a3179c014821286e70dcc5a54c4f903631360a583e098971e2c43385c8989319ac3f1888b10e1311e2c685470b793116026822691ab227c3e248d18be618e2465c6dd062e1c2a21ac8cb11a210d4257849911a9232e6228435119a12744654c45988a281424f8a08988b12dc2558a0091a312f425884a5142910d646888d309462322024c0490869310e13482630bea18e2620c0b50aed30fe36e85f10e091b4e2d2854d09c216f2320c6d30c7f19042e5863e987b169427885470a6d2cd61208235166910962d284c30886123a20ec425083a14da399c7330e62175a61dcc1303ca30e60dd801a886b182c114442f886a14942174c378a0217f41fa4c358aa206a2619c551035530c642b8c2f9126210a616c1bb016d30ae42288890f7930a62bf81c70b5e309e3dd8c259126215a611c5a90a6e1d642bb4c21869e05640d445178a3a145c3a84c1f8b4e0ffc22184c1091d307613b82bc98371ca413b838f06fd3066394874a982f0d444914c158b4606dc39081d70f9b1d441bdc7cd10be22920d6c1b506cd068e0d6852903450de61bd857506f1304e0bc81b903c930462f88638981f19bc33d85d6981b06f40ef4c0b834a069c04483529813167429d85790b61301e48089cb067a265a602c59d0b3e2872601c57b096a1172600cb5716aa1acc5a040b1815a02c42bb4bff826a0ba25fec03701a1) (q (ReplayFast.packedGroup 6 0x2d1412f8b3306e22d6417c8213004e2c7414b8b4a86e3097c5998c7304260bbc5a583c706a50d16175823304be2ccc2f58b5916962d041238b49078e0c7c1a942eb81622d1412f8b3305d62ce415182b1055e2cf45ab8b210c9a1bd43f387eb110e202c3ea887704220bbc17b82f9164a2d645a583450bb217b42f3836f96a22d542808c62868b02c45a2825f1666084417c8b5905ee2c94107801d005a31cc5a88b55180230dc225866a85d7097c59982eb167a0d145aa85e70c92000444387e704e6000c003820f0652088a000c7d50fc2083c0008222868b2d2c1ba837106de0d6c1758b3d01622d1412f8b33068a221417b82f911162c945ac87d108ca31cc107437581622d1412f8b33068a0bbc17c82f116b22d243a483c7072d0d161758b3d04be2ccc10882270fa22c8444582b518c10bae1558b570c1e08943ee888b10e21f445ab80b1168a097c599821116960a345aa8c010bce1914335820f089600b43c1421184be2ccc105820d003a00b401480270bce17ac5a88b25163a2d545ac846f186d02c61bb8b3906ea0bac10887d111161f8c3ee80b11692097c5998b41048e1edc1128223167a17141a2437786ee2d3c1ba82eb04221f4444587e305460ac4157881b16790dde1ba82eb04221f4c44687ef0fa2222c3f180b11692097c5998b41048e0efc1648377163a03fc59082b3054a2d5c59e864d12510dde5a0837501622d241df82eb04be2ccc12382110fa21f4c445888d0fc61fbc16585dd167a293c59082b306ed293e1ba82eb04221f4444587e3014a2d2c1398649149d1776153828f18010dde5ab8c010c9a09cc5a580a1052e2c721a4c3490fa50dd62ee8b4b06b60ddc1ba8c7518e2084263acb4104be2ccc0588b49048e0bbc17e82ff164a2d6463a8465041e31c63e8888b0fc6317462f8b1d149f0a5c5aa446584be2ccc5278a5108c908465a580b11692097c5998b41048e084463844658bda179c5a88b55007e119461b4c7184be2ccc106820b0bd631d45ac4929814209ca108c25f16660c4c1888b59164a17ac014821085d702c45a4825f16660bf417f8b2505d62d62410c5fd0e0d206e5ab8b210deb193436b4227809a1bd411385bf0b8a1e0610684ff0dad1bd63ee87df111622343e887e5041a170436b42eb826a0c6417546d7814a09ca36ac58d0a0d13fe23d87d088cf0c3420ec6dd05d10dce429882086530b743e842e5841e08cc1a9419b83320d6206ac403003502c612f8b33149e29445a080b1046608d41258b3916a6185c118801700ba035417282ed05de0c2c18685cf0dbe2c945ac80290bd6084c3ec863d10a6102c20e882116a213e41ef40d59682097c59980b1046a2ce4119824b16a6185c118805d00be005c5278a5101aa066a096c0a504de1f9c44387d5042503562e786df05c214dc1ab85510c7902c623380d506b60dcc59e812d0daa08c45a5825b060e31dc1bb8b530dea1b5c17186dd16b202c43e8888b0fc6218c137881b014a0ca45ab40b184be2ccc5278a51041a083c181801d005a009c592801b16a22c7405884ff02c51bd612f8b3317fe1bd45928b5700520acc1078b210fa2029444587e304dd1b5612f8b330ba6187430b8b5716a6178437a412d86b6293c528800f002e017c02e80590daa2c8436f86dd05c214dc0968b5886e70dcc06a46f584be2ccc32682710fce221c3ea820d041e0bbc0148bff16491b5600b819b98e20ba209cc0a504dd04b612f8b330bd6029413787e7110e1f541068303164a066c0ae40d5825a035400b86f4825b174c63882e681ab2d04233825f16662944118825b16a6178436a8b3d16960c1c17382e50dae1b740968139026e04d45ac8b2500520c0c10587d10fa6222c44687810fc6218c3f7881b16ae0ac41598b4f03ca2c84052826f001a31e416480d507a224a263cc39b124d206e32686050b911b5623382a7054a2d2c5a98b4116ae1adc590825f16660c1c17382e50dba04d45ac8b25051a0a2c18186d510362c7237acc7105c9119e12f8b33149e294437a888b0fa22d2c1838c77041e00740168029004e2d445928b1d026a05740b1819b032613fc5ff85cf0dc21b7c05885370036100c1f884670aee0dd41724c77860e097c59985eb16b21b7412f8b330bb2179c5aa87490e0d31d612f8b33003a00b40148b51164a140409a816298e717dc12f8b33003a00b4014802716a22c9458e85010f251bd637a8c71860e2d2a630cb570c1e193463046f596721bd4172835b0bba22163f187dd04e209bc2e28007044d1bd63f18b391682097c5998013026e04d4592802918e231cc17385cf0dae1b7c36e8b590bd60c0c10887d50fae221c43d8875110a31d45a5828d16aa31dc37a873707a20e5a63bc25f166617ac5278a5109ee13e45a883f307ea10742258b530d7619aa63ac7e30fba2cf41398007044531ce1ad82710bb931c63ee8b390b8a0892635c5490a6d31a62f7863a98c71d2438647838f062d423c3c05f04611e0e12f8b3305ee0be45928b590c4f00fc61b425f84be2d2a194c2b31641097e194825f04b22d4c12b8b4918c62cf41198b4105260a445aa8b1d0c921aec05082730fc61e0c3f682cb059a0efc07f8627169d09d60e081bf0035097e59c832904ea097c5a9860b046608943ef87870fca318c6348b3c84eb09d46318b39167a) (ReplayFast.packedGroup 6 0x13cc39586e2925316a439783b70ebd221627885930a0d21de2788506908b0f8c281484389e2140a40dc85f10b9201e2a186690b611fd60da81c88fe707243f2c2d50f65097e0d8816b04be07523f1c16b078d026e1cc83c281330264007809a8fc31f1444f87df901a0f0a3eec5110b611f5635186a70bad1ede0a282e589de0b923d2c71f0e791e162d087848f0f227c42a42eb8b420baa3c2c5b110aa227c175c7c5113a0baa232c5a108c90bc62c582f08f07217c3e081c8837706ec06f81dc868714fc27783428e933024334c3c110ba217c40a462190aa177644f889c8b8f03f40e345c582960db2178c39f05e1170e2a185b08b7f1d4444e889f101a0f02232c57d04de0d64448850f1126215c2d8441b912622421e3c5a3073606dc0ea43a3912a0dbc27e437790ae30221bac84710be226439e43718836210c449882686df2224422436d8b0a13bc29d84fd186230221acc5a10e3609bc3a88891112622821a1c4fd030e0bde42188930f650bc62d0871b04de224444987c711420bae0ea851d0ea10b9627e884511121ef40e442db8e7a16c416bcc2511210b5644987ba85a70f04167c7c5051b227c406426f8e361cf212fc1c904b71f14112c89f0f7108460ba8c0c825b169462340db805a083a058c59307c61412004c6210c3e14da002c6210f0d000606d8b4101622d1412f8b33000a002459c812d16a6092c2f082110fa2222c3f187f310c6000416d800b04de2cf41538b570c0a1724322828d16a900060028b4104be2ccc0968b53049608443ea888710ea1f4444587f30fc6002459c80db01622d142e38271167a0a9c5ab86b718ae2c9400280091672000407d80db1682097c5998271167a0a9459080ff163a00dc05780d1051e112c5aa82098bce19aa0cdc27b0bad04b65a58005000203ec06d8b4105d62d3c12f8b33025a2d2412383bf04221f443e9888b111a201c3fe83a3068607440bf8b2b07a607ea096c00501b602c45a2825f1666066c5ac85eb0db604b418e8b25005204bc112412d800a002459c825b0259066e00280091672096c18f812d87a20d4a002c25f166602c45a282f116922d2c17b8b2505de0f441b6400196820bac5a78001077a0efc5a48b2b000a2ce409680099682097c599823501622d1406d82110fa2222c3ee87f30446002416a412d81622d1412f812d1665001600082cf05d62d3c5a08b2b16960efc5a483bd01b602c45a2825f1666066c5a98209110e0014096c2ef05ee04b41aa420980020b3c06d8b410fce1fc416686b716ae0a9c1598b3d02722c820cdc0b1168a096c104819b04222c943e8812f11161fcc1a982db063e1b6c5ac42cf85d62d3c5a08b2b16960efc5a483bd01b602c45a2825f166608cc104819b164a00a40978353063e2d642f586db044b084c16d878b0fa1066e18e819a841302c45a2825f16660bbc17b8359025b0664592400181b62d040588b4504be2ccc0968b2100022ce415982a516ae2cf432682710fca22343f782c9059e08cc12586af05a5000611a82c90fe2221c1048000825b2d0412f8b33025a2ce411a804d059231b4111412d825a08945a480b1168a097c59982d7110e1f5400282ef05ee0be45a58b2516b21d141a48b510bda00b417243498bfa140438642d781b62d0412f8b330fce1fc409c82c9059e2cf4119824b0d5e0a9c169cb531802185c634400581b62d040588b4504be2ccc3ea87f50422092c5a98617000a084411985f10c761b341b88b54844b2d040588b4504be2ccc178824705920d24108400596b217ac36d8213000a0b6a096cb4104be2ccc169812d0fe2221c3ea8211048e0892096c2d301b62d0412f8b3305920b3c119823504961abc59c8b530c2e18ec2ec85ef0be630045a882a7005a04b459e42d381622d1412f8b3305e208965a583d11691036e5a0825f16662d2c16b824716920f441758b4f01622d141ae8b3d044a0a9c5ab82a505a62d0412f8b33163a2c8407f836f16aa19142f38c01004e2d2c1ad80db059e1fc43f78887111a1f5443982130cd20bbc39b839681b7097c59982eb044a2d3c0588b4506ba2cf415282d316822c7459080ff05ae08cc1238b4904962d4c30b836f16aa179c04f8027073608c41a9804505de036c1098c530f490dbe5a780b1168a0d7459e828d851a2d2a16bc2eb169e02c45a2835d167a0b4c58e825f1666009c5a582d7041e179c1468b5485af2d041758b4f01622d141ae8b3d044a0a9459082d3163a03fc1538b4b0fa622343f782cd051a3002169c2eb169e02c45a2835d167a0a2c5a5422585d62d3c0588b4506ba2cf45a58b4104be2ccc59c823505a62c841568b570c1e08943ee888b0fa20b5c1458b1c85af097c599823501622d140138211041e0bbc17b82f90bb217b42f38b2506de2d62169cb4104be2ccc59c823501622d141758b4f16960d7459e804d04461f743ef888b111a1f443c2821105a60a2c58e8027013e0032104c5c30b7e1f843fa822504120b5a1a2c35d18bd0bae175834516790bae175825f16660a8c5a0823516710d16175825f16660d1444387e7168208d459c82b1055e206a1b8c25f06ee2cca1a2c3450faa0bac119825f16662d041238b4906e22d541ba8b59079a0dde1a982ef064a3144592437581622d1412f8b3305f231445a58b25079a0c741a943718162))) (q (ReplayFast.packedGroup 6 0x146c689c55b03a534462ee818d0e361a2c3a785190909343e02982649a1b0b540e3437187b616041b88c929a170e846514d0980760fc2683c6e117fd341623f8c370e9d324664884fc882f20a420b4d038b06051c37684fc9a03117c67fc8350f7d33f60498cfb802e057267cc83f0f9533de38d874e99eb11c401d83f299e715643a74cf18aba1d42677c28106fd33b60de81e499d700c40494ce980320572673c5f1182233962e98704993b1b9464e4ce387fe123a670c44708e521b61fc8480909b21344364cb7908a0f8c65b4cdf81da04a266ec16b0362074a66dc6a1092133662bf85b10362335e42a88d503a5335612d81d299a730bc42b85b099a3324c6178ccf90ae16ba666c1790035332e38d8750999315cc24a4cc7816e006a386c5fd07e11c2638685cf0e1133162ad8480986316bc61884fc998705e409d4cbf8a16315419b4cb38b161e92648c2f70309316e21c847e98770b5443c4c298afe330a610c03f07e11e7e3cf80c0982b027c42887fa96a31a2c23f479f8f121e7a5a2c13d11092cd601880350a092cce372865f0e712c9624e86651177116c23f818d1061227e2cf8cbe9127152c659488d867a3242172c58505c90bae2c582ea9117167459948878b3a2c9212fc5a304bd1ede2c287b68f8b16743e248818b5630ea43dc59d185121e62c58b5090e70e8460a486f8b3a2d1206dc5ed01b5219611f8b3480930914024485f8a9630820ebc5a303ad16d62ce85b48903167c24044fd89de13f22d9c59d0b651d462d0875083a7168c0e941d98b4607623a9c5a10ea51d3e2d0874e8eaf16843ab44878b3e121a242c59f090911fe2cf847e8907167c241455f90be157a3e0c85f0f811e2644387888f2f221c3cb47ff910e1ffa426c88d1099218e44688ba8fa722343e94853911a21ca41ac88110691ea644087a8905b224c4164833912620ca417c89f105d200644f88009017202c43748239016208a220c85308811e6642987988f5b21ec3d645c991161722428c88b18b5213e44588788b93218c2e4484d90ca17222afc8510abd20be426855e905b213c2af4441905e11023c7c82d088100363c7800c8f131e2400641d58b460752661c5430b5f16742d748458a92164c4224b3982ea077a3aac5a10ea90f9e2ca83e687c3169459c402b80560f82465c5ff11951b8e27986e2827713d409d45bd8b4a16f2285c4f10a15141627885048a1313c4284448f8b4e123a248c5a7092112362d3848c8927169c24944958b4e12523afc5a90ebd078e2d581e283bb16ac0ee41df8b56077a0f0c5ab03c132c62a68cb0949f1c4c5274c138b56304a660c173034907962d581e4997f074c2ad8480997b110c23b4cbb8caa218265cc02f012132de3a18474996b174c31d43e789e21bf41f3430386020c0c5e24cb3834e06ac0a8884a837716ac0dd43a38dda0e8a658c5a50b1e134c2de4caf8b161fd2653c6ed194d32b644c883790be20da1d1c4ef0b160e8a655c1b1039132a638d858b0e790b6e2ce82da87471cf40a583a28b8716742e140df81be038c00d4ca78b160b92652c17516ad16c62ce85b08fe71fcc0c148919126224439e4ca38b4605ac0ea4ca18b0a05143fa4c9f8942323264ec13d10ed1c9e39387250bad22262b385750e9520a6444882889f713bc0a287f5185613ea595cb2b0305206643087f50f8720643e1489d913e168444e8750993715fc64cc721192f06d41d087858f0a144428787cc992b05d42d5856701d207725aac54b16a9324e27784fa9923050c43f83c4868716140a28342991f0b544074c8d87f2106263bc58918ed322e0fa86d29913052c0e442e582960b9259ec57f0362168c59e4b558e022d520c3c16b030d141e27885950a0d321e04584e302511eee42b88930f76072a423c13d0172071a41dc85f108d1eae40c87aa831b227c41d4183831a14440c142118b4a07ac1084c858aba15540e442fb85f6072243fc18710231ed4408484589e22112058c4f10161140e440887e87cf0f9c281446d89e21654380846c980314fc6004b5589e216545aa485d90ba217c40a83c485a7168c1694c8389e22d52167c39b02d60f0416783c69903106c4074c7f8b16050c5a887e5030d1f362d087cc8b7f16842df4c7d82b6054c00d4c7b836a2d4263cc5950e9531de05f81c698eb110c2bb4c7382a2006a638c69f0efd318e0aa801a8c4316742be871b0c4131863e0885f11311f363e681d498bf15942b3837c851b0a341e14c57827a0722628c08b1865212e04080750035200e44988028a3f227c425851e988f1c4c38a85d68a0f152c28348179032205a61bc8a3107f220441f4c03980630962ad81ca981b0b1c1e24c01828a061a5acc34d034518863a886210b612d5e2d583b718192d560ac850696a713cc2bb4b51828607225a7c06903090bae0d8871b074208960e4822505d52d26112889c968316ac5a04b458a8212ec2d74b41875230322e1c57f0b851f7607482048f8b203440a889f10be1f1442e87dd03a91b5627886d4967b170c0b5886103aa1f3e40c87ce9673163c26d85bc966715fc2a185c3030e2cae42c87b591121ed2592c80d102a227c42f87c510ba07542ab85b085a70b4c0ea428d851a2272590c5ab07663032403c5a10afe201a108c3b304211e1e3c387c4963b1cb439585d6949f) (q (ReplayFast.packedGroup 6 0x15ac3dd839906fe256a3ddc5a70f7614740ec88d510aa257c40ec50f095216d23ddc96f0ada15ac2b0852307020c5418b874b10ee259c310853b12c11e6e10a85ab1231007e70a82911c1e08542b6856b003e046c3cd810312da363c40e89830b56169449081b50afe1eec2d949838b4e16a42d280d71306326c4bf496d9c1e16942d58200903b169c2d5891b01ae25b23cdc291052a16942d5879b0401007e7078e15003e0ef40528291052a085410f879b02022954324827308f61fb416586af0d661aec52b881d14a51e6e1de80a50f36192457f401f8b4a16ac1008291052a085410f821d0b4a16ac2b0852301f6047c06681ff1c2e0c8c190887707ea2bfc5258afb160a2be4546804708aa007a70bc52b0a5e148c0d481591b2e10b457f8a4b15f62be4207845512e938561488ace9c27013c07c48b38b4e169445b88b5093622ca708cb1505622b2a3cdc79b0591383e52f829115353836013820a979716a42d28af38d5e1dea0c8c19115e62b741258ab085fb0bf45e5419183222b9c1268aae8323091c1298ab882fb06440be405f80be01642474e0b8c0a083a704c0a11045083e2f08dcd004e083a636cc5507e200d41354c5988463152411c64d059a1e6e62c827280570b346368228803f007c207802b00e2208c3cd4daf875a36ba1f0c54f03ea0f826d7c1ed1b5d381e0f983d69be315045064a15805e044c6f84a09941228142508a14940312cc5004a03893a128c5014a01894e12e45004a09893612b450446998ca21a02202c699080a1232339c593088613143398e0587d611c21f9c4270be600d41f94d1b8a8212842d740b3826602cc00d4b378a8216d2452c4a70d1622943a7850f0a3216bc68d847e914b228c452883f103611fc28685ae9663152c0408157034919a62bf86690b612cbe01a85f3084e0fc23fcc7f90496090412a8b2e8ff31fe4127823b166d1fe63fc8b309c070cdc09a82ec9c031b146344c318a7630c26ffc1e903bd37f64d683569bf706d41724ccf85aa333a3fcc24517711e0e6b78c7a860b1b9418287830ff1073e01b8162838b07142ab81ce9bf3184c38b4df78af616ba6fac3b101bd37ce01d8df181560342601c85710660b542bf8c029bdf02bc0684ded807a142a6f5c03d008214126cacd9510ad34363e380bf0b123432257c8a3107e12ba6f4c5470b1a378c36e8bff0bf9379e2fb87069bcb37140de8de49bc3210c6f088769bcb09dc6c783790e620ba22fec7070bfa14126f1c877108604d46f0c03f02b9377e2b2856706fd377613b829a9bb7138c31b84329bb313b405884ea9baf124c24885330ae60792058c5490161375601b803b0a09037e6e280de9a0f0dfc683837881bf037c61ccdc503c607840bd8c389ba70384072801a8107020c03b801a9ba30d2c4cb4dcf8a8616c26e6c62910161f6a6d4c1ed1b51372e0de81e09b9314a42998430925b101c073848e925724ac24d892c9b8f004c1744dc5837205e40ef4dc38dda0db2669c57919a537066ac83dc9b7f138c0954cc38372330a6dec16b1b0136ee13b829e801b02f40064db990ae170a6dbc48909d536d601780d09b6710e42414c25984a117a4d6c3d5135936c613b83789b3b0de4666c1bf05d126b66ce8351069624041e88ccd135a050c5b84ccd828a2dc2370c6e105d12d460bd8ccc895f12bc21c83f916a136be07481e09b5b27a46d5c6ed132d36a61d68da781d2078a6d2c3ad03c5368e1c38d8e994706c46514d9f8cca367a6d0c0bf0b12072a6cfc71f0e7d36761a8834b02c1157e2af889886eb0dd427e4d9b8e5a1d7a6ccc677054105f6098817c9b2f00fc1fa4a238aaa16c230ac6150c2614da1b8c4af06e1243e487854314453656419845e973b2e745d64d9387b6324a6c8c16b126d2e765ce82f9170d363e1d38d8d84ee0dfa6c5c2770531362613b83809b0f09fc2eb4c5998b21fba6c2c1b50b16072a6c1c4bf0b6532ae2bf8caa9b03050c4454d7f836a072a6bec7c110090596033818282c30594009816090f712d405f887a9af705144454d7985aa32ba6b5c5851ad630226bbc4dd0249171e0b581b10a7e05142c28c9109fa210442488d50f86171c0e94d75905e1ee2006c0bf01760f74411800c8f1f312c3c748678e22219a6b9c71b074535c66578d6f984e170a6b6c1450b0a170c6b5c85705aa32aa6b4c2e10bad359e2bc85ae8d3b1a742464d658dda1e926b1c53503c9358631786350bad357e11582629abb1cbc1be4d1381ae344c2414d5b81ae074a685c1b71a15356641187da9aaf17e41f84d55831a1202688c68b0e361774688875301a60e640f14d5383620752204c4090a6d354638f882e9a9f1bb40a58b829a2f345c0e94d4d880e03d42124d4b8be230446a4c5d30e0d351e61385b09a8b206c2d84d438e5e1d7a6a0c3ff091934fe03d8177034934f62ac845e9a77226440d85b29a7310e44174d378a4e14d40d24d3590a221c2699c0d703ad34c61fc8c5a99a315e429d84ad07b63342669ccd309f934be1f985f908ed34b60f28d2b81de03cc00d4cdb898a110c66d4d298e520e343a5486b8b9221aa693c647105d349604481a29a47149429981a89a4318dc271842f04d600fc68fc60107e930fe1978c3f066d347629a81aa9a3720fc42d4d1982ea06aa68bc51b0901345634584850906) (ReplayFast.packedGroup 6 0x169c2d2846b0d92047427541038bc208343e987ef02060b3435e8ad31502089c56340a78ca2169c2d482b30c3a1ab435786c902060b3200ec00b06360bbc00e828f14da1b1453585e1041a1f4416e80a7054e298a053c60b045201341568a5a803b002c56f831b05de029c3e987ef0039029e10685e715fd007600e80fb014e0b3200ec01d014e0b2a101cac9188a2a0a053c6af0b4e16a457f8b010d761964356861115f9007600e8b0105562bda00ec3bd0b4a16ac10482031495002e56f831b05de169c2d58a670a02002c14780af003a029c13880f9009e292a138c2ef06362b7c533850100160a3c00e80a704e20b2c1de85a50b560dcc52584130412080e1018a9a84e31acc1388a5488272b0c1518af6814f03ec05382cd0d662952207c5e70f2d0dce57f8a7d0bce22c4194820c820729f40818afa8407067410140a781f6047405382cc84e3169c2d286af0d661adc05384ed08522c42104c3bf15dd007614782ef0a02007405382cd02162bea053c6b90d662c3a00ec2ef0042082c3ed87910fb21e641b980af051e140400e840b014e082407d8117059a01c4359804715090826177802104161f4416e85a70b4a16ac27586af059a040453e80f9054a011420940a78042169c2d5844b019a11a405382cd00e21acc02280470411029e01085a70b4a16ac08080a7040207f41de817f059601cc3598045041303e454240a7954e2a842f383dc803b169c2d285ab003a112c06684ed0d5e0b2c1de8201154e1914104401d8b4e1694274842709cd002e177831b15be299c280801f053600743e887d905ba11ec42783730f32002c57c85ed005a029c13884ff081e2bec235842a89ff169c2d583dd089610ac27f80fb0202042c54080ab01f2011402c860f158d13fe16680710d72001c569864d04e510ae2d385a509ce13fc213c6af01f60b32138c0630b4e14ac2d28523081610b4218846b0d9e13ac07d811f022e01c40238a70814f2be401685ed0cbe1404053842b07ba166c35c827108d60334213459b8856169c2d282cd01f613fc21384a50976286c33c8a1289ff169c2d2846b09d1109e2d385ab084d10ae2d385a50b56112c13882cd01f613a41b0842795a6294432686f504e62a0404e8e1286c3169c2d284b5093e12c450342718b4e16942d586af0d72139c5698a510c9a1bd41398a81013a05360898e12814f2be420583df07ba13bc2c0844b0b362b3c32686f504e209cc00380a9014e183c0a686b908be20c4417836115ee29f41578ac2829b166c2958523059a109c24b814d0855109e22f8831031a20bc39086930d221834240414d8b4e169425a849f0f7618dc50d400b803a0bbc01d846f0bf20fc420584270c52002a00ec2ef04160074106400b8bf200ec23783f1029a19343c982ef0b4a16ac3e887d708f61eb4139809d0006002c3f6815901a203ec16482cd077a1ae40ff8aa5165e1084528442785de102c314814d0c9a008421384ff0415053656a87f1029918a62f086b70c0a3734106442788160bbc010820b0fb21f6c3cc880b084e178435b86050c51109e2138ad50fe3108456986b902160b32213c40b007609cc04e800700e203ec068400b807611bc3c983f109ee002c0a6ca43084e2b52005c5a50b5609cc04e800b029a05fc06880fb05920ef42ecc1ff153500762f585e10bda176400e802100522be423783f10fda189c5898b2f14b11fb651d8427151d14063f887ed18a611ec06d820b041a000c01080290bb217042f085eb0bce1e5c147827315a22a2456c846f0a02365a3cbc79716210fce10583f3041922d63a1877487e717ac53785e114d617b45348021005228dc1f98a5c856b16a42d28774856322d457582b1056a2afc1138a76916b193437a827314ee001c157860f157d22ce3e882dd05520a8c1558a77157e2bac458c04d0c1d21ce4b5891b073e25c23cbca5515222c5c58583f38a020fca209c60f15850c6e00f8a611162104c18d8abd0d8a0a6c1c883950d9616a42d2877a8d8b18442d385a90ca21b14356431b90e61e5c34185a70b560af415c80ab00b20c6c07c47978b5216ac559838b0775183e307822888271e5c00f8a610b4a16ac459841315251e5e00f85a50b561e5c45a887387222aca3cbc01f14c222c40bf8ab9155a2abc45b80fb0c921aec16687f10fda1e5c23d82730006001c052806f10e629ca209c5a50b56104c0fe834b023609aa4aec6710bad104e55c85a70a5616942d58523152607f4066811f02362adc2198a3f082625e44bb849b12e922de00f8a61116e2aea45cc6770ef922de14b8ab2916b080454948b383fe2a4a458c01f14c20a2c5594873822628fa18dc1151525007e00f8285050e299a015c60f0d6600aa00fc01f0636299a40ec1b10afe071a3ddc5a70b4a25fc24f897a864f169c2d288b5116e22cc253867911710c6e18d801f1c1e08742b685690b4a14bc2d58391061e0c9c0ff8201027601d43cdc119198d0c6e70785a50a5e16ac29187bb07220c6c193879a8f77007c533479b835207fa00fc29115be383c10a801f0f361eec2d388b112be047c066811512ba126c54047bb842a16944b1479b803e08542d2879b0f7625844b181b70742075c46a88550b4e257c40e887292c316a44b449218a76359a3ddc2150b5225a410a85a512c60a4414a82150ada)))) (q (q (ReplayFast.packedGroup 6 0xae2b585690d2e1972010c01d1536008402485a90b5600ac1dd8ae08057029c0108049000e08cc2b5852d0b5216ac092802b033a0eec0268a4d0c2e09241188ab500b2087c18483230c761b8c2eb827b0d2e0af2092c0a7004201242d485ab0776001c562823f149a067401540a78042012400e8007024a08cc2d485ab07762b84578823d04a2029a09cc01d15bd049656f8aef04a62bf2090ca3d04922a4a08ec22f0035045629585230c2e1b3c216863c804300742d285ab00421762080c053009e0aea010c1150ad600742b6827707020b7c2d2852f0b56148c0808315034e06a40108200820315ac00e856d04ee0e0417080070b5216940c8829b020217bc30b8c0f0bae19b43bd41158ada15ac00e8277070216a42d2830d022a1de208cc24b15f9012600e856d0ad60e646c68048822b15ac2d485a50ac222e43a540218ada15a408d8020809301242d485ab1266273c1d089b68203040456e8aaf046e2afa080c1011556091c5604101847a08d455840a7958a2934052c617013b014c118407384aa28fa026ca4d04aa2c1a022c035157e291411c8aae806b00d411a823f147d00d65208249155500ae2d285ab03fd007e5598adf046a2b0a003c035003a001c05c801f00560a6410a856b0ada363c04e8af6806b007400f83cf153500ae01a801f003a00ac1e68af6805700d413c801f003a001c177802b008a2abc57088b31c1901161de82ef009a0f3c022404d8b4e16ac55a8e0d0fa61fbc62782c914fe03ec08280f9009e2932022c3d715260aa415182ab1c1a29c454a8073155100ae01a801d003e001c1448af705520a8c15583cf153229c45538a95155203fc026802a806b00d42d58919014a00d402240a5803e00742b5856d1b1e00d44ad409d8b56256c48c80458b520e844b44035873209e400e801f042a0d2c1eb8045006a2aca022c5a70b560a9413181191c2500d617780071c1a1f4c3f787d90f42009c00e801f06960f5c10a80b9054209e41de85a90b4a027415380a504d6029c6278aeb15ce00d40808197116a0cda01acae70c0a1abc33c86750da2083c022840b006a0fc2080c09f0b4e16942d581010182112c0fe808d02422b9435a8a0908fa286a080c5a50b5603ec0fe40a794ee2a0c54386b7059502961778e0d0fa61fbc3ec87990f42009c12e86cd014e029453b8a39020a0b22052c5a50b5602940fe40a784ba08ac29785230352053c63140a5813e02e42d385a501f6049416480c1148a112c02380710816139a04ec2650d8a0afa039c329116100a6115801a803f007400380b9003e00a2024c5ab009201be1cf839d126101262d485ab13860e6c49d4045955e2b945738ae3081a382a014c5a90b4a1de46cc877c803f00742b6856b003e00a41848d888053007c10e801d000e02e42b6856b008a0e0418a82df153615b42b485a50a5e16ac29181ff040200a43cd81a8808b09dc00f40298b4a14bc2d5852303fe080403a81a8804304644258279016d007e10a801f003a16a42d583bb15ed007e2d485ab10e616a42d5801f123a0e844b9401f8b5216ac1cd839d124900761c883950b5216943bc400b8b161c7c64b400785de0c6c0058391072a001c00e8297051600a43e882dd08f60084022801f14aa2b5c5848103150a089c37a8e10808b2b341588ae0803f0a5c01487d30fde1f6c3c887d108f60a2c022864904e602945e5809d0bce0b3433580fb08960344007802f003e28e2022c5a50b560122010c2ef00521f4c3f785a50b560084022804997960b3407d8201152d011617780290fa61fbc3e8847b0b521694022810314aa0d14523830700922922022c0450b521694542834514f20c1c53d8049877e2bcc165402981b6082c10680290bc217ac207404585de089c2d385a90dae1bd409c86430b8219241ae820d162a2b2c57687d30c3a0c1c3f786ad15ea1abc6374021948a2ba456681030bce19243c08a76803b0fcc3e987ef003a299200fc5a70b56027400180f9041603ec3e987ef0599001e00f8a65003e0bbc18d802104161f4423d82dd00160e541c8829705162ba456682b115c219242f382ef0042082c3ed87910fb21e643e8847b0b4e16941398007179619ac225834515b60c441838a8b15ba0604039806f081603ec1b084e915c9007e177831b0042082c3e987ef00160e541c8801d05de008410587d30fde1f4416e85a90b4a007c57982cc803f169c2d285ab01f604041008a71015603e4022805904462a5200ec01d17960b3200ec5a50b5603ec1008a5e8017007c18d8adf00160074177802104161f4416e87d30fde01242d485a5014e0b2416683bd0d5e1df2053c10114fa0ab4580404980c60a6c14c80a716021b141338115023a0404541804914e9047632886c50b4e16a42d282cd0d5e1ab4301820300921af4563846b152a047c27541158d8a018c2d3852b0b4a148c0a682cd0d5e04740668115022e10cc5518a01140625fa08ec3270239053607d810b023a1b2457d411d8b56169c05580f9008a19442d485a50d5a180c1148ac708d636da053c0a705662c02053cb010b4e16a4328861d0d5a1abc36482cd0202042c540401d80162b7c18d801f05de007414d8299014e2c02081c5a70b560532053c0a70d8a2bf2053ca4b0bc208343e987ef0b4e16ac053811d02060536055814c823b) (q (ReplayFast.packedGroup 6 0x36c2499cdd501a124b622d87ef0e71010e1f48b351baa37ac02147e18fc20752492c6650b1602fc25b81cb08fb1efc3e18835113611f248ec4991a61246e21c8cff08b901e61f1854901aa01e421648cd819a04aa274c71f09d21cf245dc2c701ae0aaa45cc4c30b790fae1f5820c882f105c42c48b78afa16c2410c505104221da45ac3bd0efd22ce63081ca916309dc14e487385860f12432c0bf1a02368242dc2771bbd1d060bb8740909b21342bb43ef8bf20fba427c3ff09960f9a37cc6ff0df2175a426c72f0a4a0dfc32dc65b0891202e399857688c31fbc23046d58a8e1b52264c54d07fe132421647f9843e0a6a3d4c7a9021d1fc6267892c8fdf0f64372820c841f133c0964147828e083a3f6c6ff0df21f5237ec6fd10ed10ce04684328fb704ac24481228fb305ac036818a8faf00e430647d38b9635223e8c009046117462e585d08f77185431c47b7811636fa3d6c423084209ac3cdc0411a3d1e661908797807a08823c9c4cb19bd1e1e10a83368f0b380c19847818b3601fc135477b8c2a31a23a0c40305151cee1358d610da11c164de83a113c91bd610a82988daf0b145ed46d184d6098c30b8c108d9f0b441b546cb87ae0eac3ba46c9842a0a82362c13506160ba235cc13506f91ad62f785d1014d17ee2fd82208d37195c34046998be2352431d45d18ba21a0234bc0d709011a4e31e8de68d2323141d088bc8cdb013c04846598b9a1754382460b8c7a182a291c5230aed192636e852e8c8717dc2fc850a8c7b173c2ea868086eb168c1ba462d880610ca314c49b1bed18460468d2081cf039c094460f8cbe0a7a306c5ff0441182e2fb87048c0b1b941688332880f101c24a460384ee0ae22cdc59b04d517ae16b87a48bcf1c245bf45e1843a0a822ecc66d0bad170609282150b37343c049458186960f5a2b6c71d109915a6183814c8a5f17fc383452d8d32366c34045258b521cbc620837e8a0321dc2a48cbe895b12b446644ff966a0692275c39b13850ca60378329128113a664083c289a32e942dd8bf489272e842dd8bf0885310a45cf447d88d61cfa215c42b174510d621a8baa88d7155469e44698cca01da231c5bb17c110d62dd8bf8885716ec5f944298b762faa213c62d0c662c72209c0c30192006a207c54b02a2330209dc2df027510365b384f916b504ee0b9813a80c305dc03043f38d9a0a5413543f189a2337a194c39b06510f9e219842d0be60fd21e5c3b518e2350a1dfc4ef0b0220b21bac1b71aa10bb619b832f0dba0bb21b9c17700fa06921b8c3b31b950d9607684cb19c50d8e38982e883c3078c0f085290ace16f21b0c0ed0d56124a1aec4cf0b7a1494294848f0ae607721a2c5811b250ca61ce893a864f161c6cf43238a7a0dc2092c34b02490c6e5008a08861f15e461842fd86020bf2178c1b105e10c1e3088e0085bb05d46ff417d80a205f2166c53f1a050a9e0ba82a68233151c08c42cb8a920f9a164c2e1149d0aee168836b04da0a7c187829c856b052c6b542b18e360e7c3c242ab8fc2075a153c1e916810a2e2788c6a84e310e445d425d8872161c5924181896a118c0c089208473329c2ae83a2845f079c0ba81ab0376212a114c7211149089e5fa83bf17d5088e1d383d6841f1bb41ba420d8a8e1634421420b8e860a6a0a6c7f9029a21945de8249167508261d08751040f14740ea4203874234ca0c0c83510b505363fc8b43178208e45e741399852309c63d4125842a09aa090c38b04ee0a6c18b8378823316342824115871609dc10f829882070d942ae8362814b14fc3db40778e7615543a040738b661e1c0eb4049866e17dc19786dd0e0900d601d85f90f2500ae03b8d5e80431a6c34b85d6803f0974052401d8ada15ac6c64007800e0084024801f003a0c8c09c83d50241007600e8adf003e007400382330056040c1508035009a01ca081c02b003e0084024801d000e15b42b5852d0a5e1584291821d043e0c2419086e3027621dc525823f04aa2b0c57e81030c2e0a7c11985a70a561694291823100b2175c33686510ce231a415e83f5079610c409184e7086a000412a8b0c820709ec13c811d0bad00ae00f8049003a001c0818115043e0c241438a4b04aa00ac11f8ac2805714b42b586e3003a001c1198afd0c2e18ec01585d6822b2acc1248a4a8207007c0248007046615ac29685610a460a5401a80730c2e17bc118863b001e045433686790bae0fd4371830b10ed01ce0398a5304922ae2039c24b00e5013630b80a6803f04e400f8737000e08cc0108049029a029400e856d0a5e0f3415a81030d960874184832105720afc09d8279009e006a00fc00704660084024814d014a046400f856b003a15841e683d5009a1d2c0928a92809b00842b5856d003a363c0268a9e829b053402483cd0041053608c8007029a09040108049069a007400382330ada14bc5598ac3043a0c241908053027608c40c082790239064630e82308303014c11880910c3a047407082bc829b007457e4119800e0084024820707aa053200fc049003a001c119832315be007c55980a5023105361198a93046a092c54a80a51549040e05286cd0d960a8408182be824b0a2436282b8814f1b346344049803a0124003404d938216a42d589ed074224e2024c23315be2bbc1298251047a2bf452580a51585) (ReplayFast.packedGroup 6 0x15440d280e7119a365c2d6808b0aa20f34053842f0862138c298828f8a5a1dd213dc1f318a20d3404588cd0aa206940738d9702c6006427a8133026a0b2c05c801704620884427813d0b5a0a3c1f484e307ce14ac3b78599079a37146ee827b089215dc38c83a393be14ec2078a6912560e8c41c440f8afe14ec4908a6910ae24f44978955083635921f4c0b903e6022c4668551034a039c6cb813d0b5a18ec0a6842f0862125c2988ac70e4e066c1b9c6e30dca0c3c4c242cb844207cc04588cd0aa2039c42787b705422a1c31d8657086211242eb86810a6214ac39286e30e8e15da073c1f30116103c46683e90192030c20980d506e605dc62883510f260b2c2ca8acb0c4e0e4c04581f30826039c0bb8c510192030c06a8dd3190e018408e87270e9619bc1478765079a1ab415e481d8362335440e48399296126c4a340e78996039a3c9c08b03e6103c1f4841306e603240bb813d017223346d487931ba604a4643849709c2285c4a289551292254c2c384390cca117c41c88350f86225c0e6855d0e7d285e05c8ad1145a287450b8a2b0362162c21c866508be33fc0e64ad181722b362bf881d05aa215c2d94ac7931625f44c08989130e161c56343e983e6022c20787b702462b34568834d06a20fa46e9469998ca08842fa843087d3022c2a883e91662055c28486991b912b4604581f30246103c0d181571ba501ce0d88072959f0e1c3654acd811607cc091840f0b2a010c6e9477b808a1dec0a64acb81161544216843109c6045c31d861700c12b260f9808b16b12b1e21c849b0cca36542d94ac583de1b4a2fdc5fb053d2b0e6138cae816706ac0d3804f006202ca560c17503d2369227fc54b02ae13fa55fc1751b511e5e2c380bf199e3612196c32d0f2d2af62548a84909b0edc0de872f0b52213220cc5110a36106255dc54b1905227638d839f03621f841e1851d11392ae60c685dd09052ade2c18a96948b162c16a841b195e29143d24ab58f72223c6578cb3148b04f452245fd8a96164c2fe888485af302416b8cb295672efc5e4824117752ac65c58b6d09f22e22204c00908112abe1de8c06955b050c12f4aab871e36ea554c38707ad1a760c688d50d392a9e2bd84b50b651d5e2cf857b1a711216099815c89071214241851919e5123e2e18861102e215c16a88550bba20042bf85430e420e740da875306d219a41e181cb06823822243c0eb06ba07bc2b18567091e14cc0ee41d983b2075c28d851d0ab615742438c370ead2a960ba81eb03c52a8e009800f05d2174c1184aa183621f8254fc1b9045d2a6e163885d1b050d662878358953315fc2d84a97828a097a54ac1b70736075a547c39f151d101e07a8406951f177446a8a8e94e7063446a8a72950b15f42d9455789522a1442a8556952737f41aa44eb867a0b3a194c4eb06510d760f7835c8867138c21943458a7a0d121b9c55106e50ac62be82b0805304d40144a8b8a7e32422f5c57d0bd622da104c1b70bba235439082088d2f1bb44f945b5873e1a2c511455781ae12a454585b50aae154c28681d719f21a5a538c0d709522a2c2d9839910aa1d7c46a818d0d0629c24b6c96d10c12a462548a84951f075c0ec855d0a2d2a3625d8b36951712a42d98a8510a92a261da8d4291232244407489d913a2032511c8d50bba1d4c3aa855d040d221e1cf880d102a221c2ee881b1446145a543c29f0bf60a62513c71b0e7d13ce27a84f305d103b635580ec8503220c37840b7850202da203c443080d15e62be8579144d2a160c688d501ae07640eb851b1989169e1a785a6950730fc135489f88f211d422184ec898f035c254889e81db03b42638a81888612424ecc67f0e9519ce25f84a913b1131622184c508ed169e0478c34880b13c42d38443098a10143394a7f8b4e31d253ec4a901ae29ee0c688d50aba156468b4a7987da141253bc0d71a2929d604c863f029929c653884a91a2529ce06b8d1314e3146c2424a6f8d5629ae22184c11a81202e254857b0b5e215446a818d14d519ce339880a94db175c3998b5294d710e434ec0d71a2d128622184c50d39105e25084171a3529a62bf8d47103925e61a7897894cf149c68e4a6584ea33bc00d4a63828a13f2530c1451955297e33f80cd072a1b223c3c3950f0d297643b850b0a92315252dc0cd1a1129661da8a57871e36c2386c5050e1a21da52acd451029294e2cb80cd0cfe25c209dc14f0275294613b82b6808715440ab8042949f0e3c6c54a4d98ae21da525c1230256034c24b848089d70e7c2754a498f8a0f02523c7010da9291637286d49487087414c48cd89ae2332520c70118f128fe33c82a094771b9451d8884947b0af402c82308bef17e42fb8842947704f46554a39806e057a51bccaf0fca061a31bc21504ee0e2c14d44338a62149c31b84329437318439f4a138dca1422504cd6f1b09281e6e98122828f160c0a34a0389ae0f8c2394a018786323c0e546cd842a09dc13286cd0535260e1de8778827706fc09d497f8036104c070812292f734bc2394979810a05540d1497789b604b2441c5c9110501d603a8413024d1e36097878c92eb0ed442d49738c8e19aa42dc38b10b525c622184c708ed25b640b83c292d70b1c1e149618b1e13642de47f7876a25023c6c78d0fed080e0db820292bf0ef43bb49418716))) (q (ReplayFast.packedGroup 6 0xc6618c86830ea9145e45087c70e42145c1e34669873a19a21efc5ed07be356406d470b8e160d12020c0411bd90806102820102ea33b23bdc39f04121f7a3abc08902451d1e0d887e107861474406880f0bba0b5464287508e6b051464940d58b120352392c39f1679011e023816d03091c2e420818d12391be60b581b1073e1f32379c0e901be375459a812288c332b439f40778f7e1f0c41a889b0e7e01dc2ac84608dc707b41eb469998aa355c150410b8b0a298a083c143067a041c0e287bd05aa1ed4407818302160f12083c109020e1a5e1e288110305195e0d88da08c870054068463b8b0a05140e346318b42161427781b519421c846ba42b183620ac2313cc611951186e46a8d528c231ee416a85dd10ae1d4428785b08bff05d41d98cec8beb09cc16087e70ffe0d1a2e6c3bd0ef916be0d8839f03961ee446a85dd1aa614746654085810a06a226bc37906fe06fc20e44738cbe286a04dc0d301fe026c0f243e5877a1cdc3bf41338cba1be2065c0e906e101e606585730ace135c0588a03032604cc24280c500f231f2065c5730ace135c1f280cb08e502ce0ba80b2865b17fc1964599837a1cbc1db837e8af317bc34045338b260f8c2384495877203dc3af85710aea125429981e48ad70d3c0478c328ac32cac2d8452d81fa0612056c0ad01a114ae1cd89be8a33267434b89fa89eb24bc4aa86ed1299132e1cf81b10e3616fc28e82d286070c0c5bd42f985f20bd417f8bc285f32f1417c8be486070c0c5f7448784ea33ba224c585191110c62c580bf144e22643e0883718490afe0c685dd18b614643a7421b810a086a030c07b0456018415f861b1885086e0aa821b150510b62c788b8883f0f545ca4417828635c2207c71f03590e060de8380880729541e143f78a1e35121f4c33d11061bca1d1c6e519510e061d98c1a86e703dc18cc4c3150102ce0f5854f154a02cc0ef430f901a221c3e285dd0a1e33c216ccd630ebd0b2e1cf8a230fbd0abe2a083f9082d0a8e59a870c8523031c067801a851f077c3ee81e4850f190c285887708de152468442318cf211d202ec0050462017429b427b874e250212fcb87172a08d45c74091802a004404842298db60b6206ac39f04bd01f62a880d5003601f4216420b8b121b54106813d07b2246c0e241d3899e121a071c17703ce038c0ee4193811615442c983e30162135c021842d02a203540628ce081cf0c645ff40a7814e039c1a6899681cf07cc05381d30116233407380290192082c1a6835107a2278404585510b4a1dc4270870907ce14cc20189df13d21bb40c9420b86a225920e9c08b03e604ac270802913c1064e5818b4d17c6095411f8bfb17a6185411840a7805207cc0458c3302e605dc209812b09c22782022c3a7155100a607381f3011623342d68045135a30cc0d181730c22029c06480c302c60e4410a83d704c60ebc01482a30eea082c19840a7808a07cc04588cd01ce26b40d18611186605cc53385ad024604ac3d68dc90c6a064c0538263055e0a94147829c832707cc0458123135a30cc0b981a307260f5c4d682af04c6029e10a821702c5011607381f301162334022816702ea05cc0bb84130f6e048c09580d3092e132c2bf80a70326254c4a28949129a14ec2d78855031a36cc345876512ad064e09584970246034c0e940a793d215e4069817502ce16b40f980a7070e2b3c1a681930e12074c4a68d4f125d074e0d88cd70b65029e069817502ce029c11481d3127908a638f859d036a08a44a28949129a0c9c21c84ef0abd08a666c853b13bd074e4f9853b19b1029e51289f7143e28644a984ef124210e41ba8854808b07cc045855118a2069402280c9007a029c1e882a0814f154404581f318a201140d280c90256132c3db803d069a039c466857f014e17bc63485d30ba22ffc38583931b52362c3b283e903a62e744da41d399362e744c640a7811615440f981a5008a00fc00780a7007a05344b240a7800a08c430b8430808b022c0f980e718a215440d2834d008a029c0b18da90b96005c118813d03a625940a68c650eca10bc24b834d13be36b418741d3808a172c0f98c51069a022c2a881a501ce058c00b8231026615fc05385cf17fe2334427813d03a6034c0948c870246125c05c8acd12ae25144a48c1712a610e40a68229114a0a1c14887190701074e2bf808b0aa2213c0f981a5027a314413d83a3036202e409584970b66215446a89db14f6074c28a875713a909ee1a68551128a252460b894d0872126c0a689210d3221541fb8d54814f07cc628834d011615440d280450b9e173446680e7109e04f42d685f50c6217bc2f88163003213d40998449014e09ec20f81290256034c05c82cb06e61d941e68dc50afe0e8c1f4c9530453255c49e8945129210e411443a394d2144440e4373825602e422485ad0b3215dc38c87351bea0e8a165c3871bb909ee2a881a5026613d42d685371bf21d942cc8c22814f16a43ba856b0ac20e4c3a5404583e631441a6808b0aa2069407388cd1b2e088405384010862185c1a6816309ea18542d5804512b2261415a8c16814f07cc62883d103e631441a6808b0aa206940738163002e08c409a84f5044223346cb813d04f60a6c0538727181e19dc31d877b085e10c424b853106e5029e0f98c51069a088413d829b0116) (q (ReplayFast.packedGroup 6 0xe6c5244707841a308436a434598560d122bdc3b70af504e64f08997120204e44df446187aa04b222fc55b0aba118422f4417836a24920c9c70310ed00c60188997032621d439a8901082e2782325c90f0a7614fc48845658ae2159470240318ed600c230dc1b50b1622cc65946158a8e3782300c7b90a22186a2f9c00f19f5064e01887690062064c2f8c76b13c1064e39a8875132e279c0da85f113be152c2f984b9096612fc4e889d5032623022f9c58b0b66219442b45f18a76329a23ec8651b7110460088ce8806300c44e543df8b16368433280bf08f90d7e2f985f110850d2642a8a988603309c54642e78afe1e0a0ccc1b50afa167416a8803083620b46d083690e7a1cfc32580a904e61b6c2f187e70fd21fac62584410f221a2433540318062265a097c12f004a1e34114403180621cd4391872f077a0e5c0cc84f70dda0f7a0ccc0310e461cbc1de839703320d24557819985ce00c439a87230e5e0ef41cb872b0e3215940cc87970e461c642c583010e7a22643e0835f07bf1c243ad8bf686bf1cac391872f0aca04c409e8caf137d0c06397830105ea26fc6578d7d081d066619c8199078204c4406880f13e6200416a841b036a0d9c2c582fb19650d261aa879685cf00c4391872f077a0e5c3e842698a8e2082098c54b104100c61cc87230e5e0ef41cb8575102a00c40988b39126d04c61de8355155e2e7a018c7230e5e0ef41cb87350e560b9c1cc8875102a15d42b28269082213dc1ef8355155e07fc5f2828f06be14a40bc882102ba04c40188348882310444ef814b1445104637689de87bf1c8c39585750aca152c410815102ae063c696893686932d1c5f783490e0e14bc2f88be9178a2fb4208824f07bd09a640a826903d624da17cc76713cd09a6391872f077a0e5c39a872b05ce21d42b28355155e2f941af879f0a8e208409e8a2302631594391872b104204f439782e70ade16a437282f910863784480860118ca04c42c587f3163a08b4031861504d11e7e55783bd06aa1c243cf86ed17dd24a642b8abc83bf05d40f581de91232244606489782ce360243ac72f137d21962c587190aca0b5420d81c9193a1cf240ac72f0a551f463ad8ba48f2f1d6c5f3478184320a6414d867d01a11d5e40783c28e6b1c8c4f4472d9002203235bc4c3088633d465e46b38c4a2ea232ec39f040f081c665465b83ea3492291c3b31a590fde390839d078216fc1fb88148a431abc3bb44bb866e1d0c02443038a42148a17fc4bb097e281217ec30305fa2dd417f8b828bdb04d40af440d881a2d8a2bdc1bd1ab90c3e1cf830e81b712d43cb402d805a036a2acc53b155114962c58a2689631cb432e43df805a0f7a1aec1f30ead099e29f8734821714fc08540eb81d60d7205ac0b50cb509362558a76848f003c3c041818af60602121c1c10a4908f60668a3e811b02346ed419d84ca0674133423b8b1208ec2ad85591436368211dc589017e117c43288350aba225c39f40db8bda370406d4213896212f4335400390e221d423d8c5318ce000c10942378b2629e211ac237046a2acc11e8243178108de11b87d1048e09345e7423797762ee41298bbc846b08d411d82368d631ac435986b717691ac65cd86b1173123f62e78cb480e715fc039489396ae14d4494479f91fa264c549816102862dea24ac6ab09291d66193879c85b30ee435580f7092a1d6416c442388f211dc2768423186907963558175077203dc24a81e50a6233220f0c1ef09b6078206cc09f01b21e7a0e3c163003605dc44940bd8b0a02f40a481c6864b085461f411982320c941064aab9282216c0738504955305146694a1982ea286254bc529051d11761db81bd079614d414741c3923a20f441985890872167c1ed870b077e070c22e41d78362075a3aac4ab0ea918a60458c3486e3150448e818d0c51043643087ab02190806100837095070e1c6dd4a818ace368a534c6251919299e066867f1555298e09e86e5144528760f38175143929566478c0c944b35bc6504a238b1632bc3e1889b0f4928761dc8da69433079c6d3455f8e3e167c21c855e942f34d43354a03877203a415e423189ba0334118498589aa19e4299495983de25da4a6c4e503de04b2314c8550c510b761d682dc8f3b1c7c2c58d85195e1cfc01280a101821e74633494b8e421a2c3a94947867a0a02439c34110e5051e29f81468d930e44364465785aa195a495c1b11a1a354a48dc541193d20263c48808827315fc09c48cd8b2a210a2ecc6750bb109761fc83db04b9062629e818906890c861908bfd053122e645b850f1995221e0f780ca8d2f050c34b488381ee336a11bc23717b90a0608587350bd20a02427c72105191f7e3ef8aa6908302fc5538c27038920e60ba81e7164120de2d88511078d0766255839f03b1157e2af8326903b05d407481dc83b31a2c3aa80d703b110c633284b708612046688888e851b0a343a947ff873a0f0a2f2c545169d10262f284088fcb06c4052425b836232ac12d81d48fbf309c6d047cd8b061f32073c6dd01cd1f760188cfc8d2b1f94600465d8d2a19723e8cbd104962f323e6c53d09f910162c9840485ef05d456084ff1a55062617b81888f6f161454b47ad836205ac63f41a183421f423c9c54b10851df619e8d808eab1f3c45387cb107e035c241c68b0905) (ReplayFast.packedGroup 6 0x7940ba82c7058201c46bf87f5021204f4070802d0ec2262a070c34f0b4e27a43b0839509da089a038c64500e227da047c08f0c8a000c50e81e507ca23043578c0505de161427789e10a7616c442a885710c2200416a841b102e0f1419c89bf036a1c7c06d80e11afe1fd43d2871d13aa1cfc05c80bb027a050437286eb0cd619e443882bb08f61e2c19a8c6704520a145ea408f8c8a000c50e81e502ea0f9446082c10b0a13dc4f0853b0b62215c16a841b00e21e5c6bf87a513b6259409e84f9020a169c15789d080e30ee434f81e502ea16a44f8896f09520d3c10a80710ebe15bc2ba842716720674135819f011e1022038c215069e0ee434f81750a4e1c4c38a80710bb2061c115888101a634ac152814f053a06a405c80630219061e13282b90c66066a042c2c713cd01c60aa8084808f05142c28ca1039206c449e402d858e1d6c4c44003800600b4479814b077a0d5455784f702c21b0402387631229011e27b87370dda179a016c4f7000605841de8355155e1b040168145004713dc39b87091b5a2dfa001c9010d82000c02387670045011e3cf87b7126d008e00186c1126e06c42d189e71b22051429f858509de1d8c4f481c90fca1ee43de87c30dce1bac46a87b506de226c66e8187030a099c38e80470e561cd4031802307b2290c4ea83db13a213244ed80d704ba01c434485c90f29000e36087670d82000c016c76313d1000e1dc8645028a14fc360858509ee13bc4f389bf036a328427d871f14461ee416a87c307b217a43728801101e226c193873f13aa197c33081e111820b1c60683390e561cd410a8adf00060cd40168213886e110c417859f13b500b62c7847908e200dc2dd879c80070bbc168831106d62dbc5b9882b0006084c0164adf96ee0a84568833092ff17e4217491b828a13dc487c797137d21764a7892f0b620cf442e46c18d8220d648089e11ada24da3ebc38d07951efe0a288f28d831efc27b89bf12021b0465047bf877a0e0422e479d87721e0e6e2890e83c70ee424a80f70a6a078a3accadf0ebd1b0616a88570f051afe1dc82bc8c131614304462b876e06f41c14609838a35fc0a2890682bf057c01b82a0848b2e345cc8245164d180614d87d7053d177e0d884490c020b922b6c13d1af1147e38f81b507862034407880105aa106c3ac83688a1b246c06e45038296370a1fdc4130229097612e8439093a19942cf84ef0f721efc3e1818d106a140c44d847f08b61b0435f84690e7e14341fd85df0586147c373856c8c0f0b443ce836a8a3f18ac30386090a3d00ae10a834f03ea196c044802b12f2053c4bf4123811207d42a7817501d2276468c81dd02460d3c0dc81ce95bf1c8c3bf47eb871e1faa56ec3b70401286e0a181c4905716ec5bc4361876a133c35583610a62350a097c803025d195650d806d0caa20aa56dc7870e8618da32bcaa70cae215a25dc4bb05352b562d68774870b0d341c28ad495b30e2456a4ad7869a2b561d38e068fd71fac60c4ad3842a1b24321cdef053505de0bb81aa801f003c3214165867e0592568c0370bd92b3e2b885731b45211e1998847053d078607481e095970eb45524ac7879e2f7a559c3ad07ad183e136860e9553197c36443e9873a0fa2396c72d06cd29fe6e28d2b03c51f162bf8d8280e706d42bf839b0f8a0f0c41b81cb021203fc03948378f720b5446a8857106d181603482ae81c3106c16a871f195e1cf430281b501c20daa534c85510ae200416a812f883604ba4b6c3d5174903861368a68818b0b1c4b68d82816f031422381c101c202da2f0cd2b071619e406785e094f31ba43234a77871e21aa534c2d50836072c39f8a498172183a521c6a70c6e1fdc33e86711ad108f63d7823c925b175c33e87f89197033c52144a7894e2ae2418c85715311fae465829a8e2f03346dd4645871609dc2cc458183da1602310c6e50cbe0e4415d833288cb0ef422e42fb86f6114a097c1b5081e162c6598caf1b0a0bec09743e98e3615f42a18465116e188442a885710c21c3c38885dd0836205c3a98a270782178c32283e88d370a6415085f70d35002620480090e2d0afe3b989e7057e1dac4f547078b1a151c6a5835f0e0d0afe50287eb03f204b4267849713b62754345871b0b0e199421c82bf1062223c4964a3f8742252a50dc54500da29a2502c77113d127ce2a386930bee1c1a4ecc54f03d605d40d249938b1e29fa490c129005e049a48fc1f306a2349234ac021057109560d8816b0d2a18ea11fc255048208fc58f4255963209545b0416396362d7c1228b64802f005c0078162921f34ac61c48b38b963392353c6a70e2a2a2244fc1a702e60bb2302c13d0c0921d6034891e8dc30de4370837e90d71ca4421c59713b120862e7822090330bbc1a68dd1013102060f9808103452056394838d14c9197633f8597113d191e2f1886a88a70e7c665870f0e22144c38d85a10b1606c4178865d0b5e1f1c20d882d0a4a191c2f1845310d519760d8865c89fb052c27e44b78afa0c9c2598d3a88bf12dc332845e8e3b1c74693873e821b0434490473989f21ce23f5c1f912ed1f4639783828f3f14ac49b479793c2277c3c8c57f0f1b2064604478393c230244ef475b85860b0446d437799560b541bb89de8e6b2594395c34112011bf62ca86fc810b0d3c04241b7836e))))) (q (q (q (ReplayFast.packedGroup 6 0x240204dc8c1008f061c08589010d5e110c04d806f127a027c02387210c621ee416a88010bba203c1b4875307860f0405483411045026e29f807109ca110c2d0858509de03a40f781d30eda049c4f480b90c1226fc4ed87b90f8606d427d86310872226c1ec89d50b1e026a0c3c8c10886042c0b4873703ba01bc473893d013e011c390818683bb01c40e989010886279c4df89db073a32845a4894a82d3000c4af410b80e2221c49b40658a9e05d409180e906a62a7c0ee400d867a14fc0a58585058e303434b888d101e01a4032816905aa30bc0e2810b04ce1bbc006409b8e3e1cfc417865f086e11c2038c1df00e2026c051c1ad137d01c64f081df00e2026c051899c835b1c841ce814b0b0a1fd43dc8801035a0b5440785dd0ea20f0428782f51bf5077e038809b0006161451789b506b227f204dc07113c2077c04d899683bf0e0403881de84030ef44cb8c071202067644b804a829306744f340dd873e24da051cc0910ae0b5442a85dd100216140da8721073a35fc1b483670fea1d443a980a10c9a09cc0a0870f0bb5027e0d881b5127901c6221858513c214ec604885510ae0b5403880a3013e24dc46081b1073e2a3c0e580ff0805028e03889e10886302442b82d510aa200429d85a105de1614277891b137e23040da8721073a0fdc6bf8369105e100c0518416813f01c44f08c0910ae106c2c283bd076608041c0894113d20b7c205407180e203ec4f0844318122164414885705aa215446a853b05de161427b893706ee06c41cf8725151e354c09e81490282072c2018749106a027c0b38171067218a4428886313a21fec3d1834701ba094412980d909361062038c9e10886302442b82d510aa20042d0858509de01c448d89bf036a1c841ce83f70fea35fc1b48367105e0ce4480813d017209b4168843703ce068c66180e9185a212a038c3bd00e1110e00189ea884f0ad44c640e581ca374c209821d1b15108e33c8716882f193c2fa440b871608a438c8d2b0e7e197c1f243fb821621241b787c3112a328465489c0868b0d140e243e584ee0e2c10e829a80e30e2c038435982961e320c3c1870c6102ce0da8721073a02ca19ac68b109d070e34581c2830f02943dc87bd05aa20042ee836f101e0da40c3836686470e3c5ca410f8e3a043a172c1eb08590b0e21882c70e3616842c284ef036a0e7442784e914020f0c34286870d161b9c37580bb101a1e3c41742b9873e052c3a342978b1e1ada142c38b042a362a063c0c7019e2d44696425d858e1ffa114c1bd07663632113c0f70bfd084e1ce80c48367203c4b541878c9e1b6c29f85850ea20f043888946821f1c4422786468117161437683591ae501c613b81bd01d220e41d9804b18260adc1bf82bd02f60fec30e8732809706f41d9828e8007012c3b18229000601c4045852b1b5a177a001c04b0ec608a40a58071011613dc0c3808b00e20ef41cb804b021e000a0c3c4f512aa288c49e410f89ee1c240f58dad1759022e025876700961d8c1148071030e06c422487c31136043c0c38229036211243de836f0f7223540a5808b00e236b446089e905ca1f3428889d114de356c4ed41878006012c0c38936811708a4001804b0ec60f843b3818700e2022c0d884490f86226c087c9e91b5a279c23489d4811713dc0388003009607d43b1870907c21d9c27a895512a625145d682390cca14f45db8943052e022c270812a809708a44f0804b01370ad449b404b8452052c001817504261614113828513c214ec604836d1082215442b88610dde063416a8c2f102e1eac22487f5038a324c0d7855b036602e41ec809b04ba27bc3b0867f0cba27dc23a840b058e12fc260800d021e27c40258480850b089c114814b0426161446c8c0910ae0b5422487f5035e231c12ec3b7183508a60388996844f2874001421380e2077e6d689970b8a27820cfc625064502ce39683c280e301c43b1819f13d201c417c89bf0e3e06d403880030b0a13bc059879f126e077c46082c7082e22ec15583c313aa276c069880d04261aac261849083bf03ec015819d0a3d02ce50e88c1058e07ac2a783b903be159c2de8497154a034c3ce80b302aa0ce44ec83c500c61ea4409419f800601c42a7872f07160ed413b876706fe06bc4f489e7033e23040f0892513a907863b389e7071625d4521896503c216f465886410d6627420f0c76713ce04cc1c582c708c5067e0fa802b172a06761618964833719f44ae418783d63292099c4bd0956274453789da811f1cbc1da86a712ea1fdc13b82e106fe15cc4f48c0f0e961fb4099407180e216144f0853b0b62215c16a808f021a23044df8073126d023e2c2800300e2278429d85b110b220a442b82d510aa235417784f701f604343cf84030e920ce448789bf126e04f40a081491afe0f1c54a808f02ce05c404f825304a218a443189d10f461432086c72f076a1a9c1c587f704ee0b841bf81af039602e408a82990faa0854070ca3d0c05023e001817f0b0a06c46558d5303ae072c0a08149068e05c460a40718c8a1614001808f13c214ec2d88861102e215c16a81e5077228740ba83bd118201c41e28339137e06d46bf87f51b4202e409e89d513d2165c3b0867f0e460e54211874b088a1bfc3f68c470eb101c60478003143a0ee42c289e10a7616c442b82d51182) (q (ReplayFast.packedGroup 6 0x12fc16387f5027a37645cb42ad840a2b74397845d0096224c15685950a5214d42cc862b0fae1d146f140a993c202a41008901068b26fc1738996815302a42e64341872a303c52040a993c222d41de800313be02a44df8701077215fc4f389010b86215c43082d5102e1fd41478873027a12543ac896508da276c34189d106e2297c4ea428f8a4e14d405b828e8153012c0bc817b0a6a14a422e8595015237843a2841d0af502a62ca81bd05b213c43eb87010152213219ec6651066106c22d87ef08d10c8e37286148633353413a8992841f07d41074301871e09dc30042fb872a1c9c42140a5873e2ab419e81430aaa029217ac33d14aa21e2164c57f157a215442b8a7d05aa106c51d873c85871b945a240e184ee038215cc49910d90aae0ab8236852f09d400d827d0fa10a061bc8ccd06fd09c6164825b8faa2a22129ccab04b60b54288883083670e7452281b284a3144c665423d830e279a118c18713ad070e55381c31082215c1ec813d08360e8c284422f81322ca20eec9ed13ae07743728a230bd604f42a080b113a507762bf8885108a04f44e983010fe9075e55388410fbe070c42b813d0aba0f6420d8a130e79075642b8a8c838702fc6018aa6835b05440ab8d2a835713c42ad843710ca15da0c3c0bf08be24920b4c39d095e252a091c39d0afe1c8430887f481ff1c6c2bf839d14d2184445c812f114102de2b381af149902a644280b718f902962df83c10a3a143c43f40a389e217dc329409b83ce15fc40e8a19035e0e640e482d5101e0f0419c822e810b02c4531884480e30b9c4cd40658006277a006c231196208f2001c443001a0e7c032800300e2021415c85df058e02946d6408580e2000c03285850886003401189b30eda26c416381d91352110c006839f0362019400180710b0a1f841e18a010556147440680bf01a6177418c89a480470e7c2d7889d01fe0b1c17d81d6801b110c03880850246008c2c8800d0a9e07ac3b685bd01460194001844300e216144ce89b1036a0e74163884f14021a2c05f89a909862692006c003088601c404d81ad120e00343b689f68137019439b809b11e5008e042812300ca110c01180a9136606b44fd412380ca110c49781ad127902a603883bd00ca0e5c27b870903d636ac5d64023810a0ef4032839709ee1c24221816101522e0c28c81ad004626ca042c071030e0214032800300e20e043b6892f11ce00344a9408b925e0cf4473408593d201c40c3802380ca02a427b8161077a301c1aa802280cb022c04280650886000c03889bf0ef6042e16380a58eda279a032c06513d102162c2808b00e2000c2218065073e06c427b89e90eda021416582ab14021a0c06b80bf13b602944ea40658886022c1cf81b100ca05fc17780030b421614277871b0b5e132c178889d017e03fc37582c70582075c1a387c70ffa106c416885312e6289a045c08b021624dc032807103d6153c00184430b0a043c4df89e9036a1c842c8876d02460a342de89e714021a2c05f89db09862752085c08b126e019403881eb0a9e000c2218585021e26fc0da8123058628044f380bf0215048e03881eb02ea153c16382c113ce25944b0834f0ad627540d389d1017e04f41a2410f873a26fa085c96113a902961c6886b0cfe29ac37f8296811701c40c3806585de01944808443073e06c40018585028a171c0b58ca3156e24ac3e387c905aa30bc3da80bd04ce17942f483dd103e116437886d90e1e1be2032c90105de01940458737013714fc2218585013626fa045c90100ca022a04dc1b50e420e7465080a50f721ef440085dd06de0da41b387510ea6193436d87110501022e29f8003088616842c284ef137e27a41fd81b5073a328427d863105861b9c3dc87c30bba226c665810f144d01960328381126d019649b83b302d20194001844300e2161427b890113d227540a280bf038a0d143de87c313a20dbc44d84df04ce289c32f8455071625041f285ed170101960b483b3037a0e2c13b89410cf20a7c16f80c6808f27a44f3843113a9000e460809b008e110c001839f036201c40fa83e10a9e161403285910eda322c2de8497099e022c15c84490f720b5446a880f03aa0f040b38339035602240a4408b934a26c44d089a90a7a0f6c2da868b07f209c441282cb0d761052032c44300060e7c4cb8443011627a2001c07103ea0f842a7844309ee0ef400185910eda322c2de84cf024607d40324003821601c40fa854f000613dc1de8709072e2eb43bb84f509ca32542de4123925e25144a989431292052c345870a8153052c3df4047888602a4023409b8136048c460807103ea0f84221839f036207442d080030b0a0ef40ee83bb038613943b68baf137e27544f487210a2e16bc22683be8387110c0ee81c3137e05243bd41dd80e207d409d81dd09ca1db4221858513d216bc05c812703bf0e2c07241dd80e207d40e184430292227419189e8838700ac03841238136077446080710a9e07d40ef812309ca1db42de8c9512a9048e0ef807103ea0f842a78443024624f44a2895312aa1c842c88c8b0b7a250c24b84cf03862522091c071088613dc09181d314320e644f389bf02920cd44ed41df80e207d42a7800303be13942de8567103a24da0efc73712bd0776038809b030f084449b409b8136110c054c39f0f6e) (ReplayFast.packedGroup 6 0x2882062c0f70d4213346eb40b38b1606c41cf82f10e361b9436a813d0449026e52b8c1b05a2378c0d78304811f1c6c2d0858b148a2ad44508251105d022e1cd8a450ead01ce52287c70fc5008e2c58022800f080c06b84a507f21f1c3e582d5107e1fd42a984808007278400189df000e26fc04580c516aa16540da80730a96026c04788c10fbe038c28283d90ec203fc0da87df0afe265c4ea89eb13b602c41ce872107ee048c30889d105e635fc15781050165031606289e881ff220c4ea40c581360314460808b0a9605fc00181b50fbe03fc0ee40e3818a04f409189ea818b038c0628073011e022c0f281e3036a1f7c045854b0afe275444280b10dca1e9444c881b10de2af450540e3818a01cc04581e50afe04f43fa82d510ae16cc25489da818b026c46040a589aa04342994073800e26fc04d893700e6230204dc007013602942bf808f137e24dc64c876113d5026e1de808b00ca02945aa854b018a04f40f3881d0372026a052c08b014a24dc07180070f3e15fc045817f000620dc4f48a690b6214441e3812f0f8d03be2a089d081c7001c4df40a5877a28743bc408d9baa37ac14e400781de001c06e808d011601942a5808f13c224dc46081b10aae1f7c4ed825313aa1a842028407027a08dc13a400793c215fc0038997011a2304077808b00ca152c04786af0bfe089c06989db095216cc42a88571572106c1c0868d0d1e27a413781c314f21492046c0ef01c6037404580650a96001c04789e10afe24dc4cb830f04a60f0409e83390676259404481a91a46059c0468d53014a2742071c08b00ca152c00383bd01c503be4f5808f0ec22784077810302f224dc32b88c082f30ef41e58531011e27840778103011601942a58937118227a44ea82c90942276a077c10301de27aa086c44701620f8c26a815100f903be39783b7077a2b7403280070116023c34f87610d4e0f2c0778713035a04c42fe856304ee03842ec862b09620ba462380130432034445841038116019400383bd13c2040c4f5808f011601942a583bd0d3e1d8435383cb076a1c4c49b80e1036214d42bf8089086627442a08a9910ae0b5465581cb027a02e430185d90352095c45841038a96038e0ba81bd03ce06ec06280e3166231ca021c4390571001e021808b00ca2d54003810313c1010e02189ea814b23542a083488087022c0328b55011e0ef434f86a707960ed429a838b04ee038460e86f510be290c50a40078116001c052874d00ca023c1d98042814b022c00183bd0c8a28a45aa8778808705642a584f1037a05d409d894104ee089c291885b05c2010c0c9800980121a52045c90102f2022c052821313c1029604581790006277c04786af021a01bc4f0857f0a861c9449e848f02460fa43348403058204f44aa83390152248a045c3bd02f207fc047810d033202942bf85430e4a170c42e808b125e215442b81430efa063416a85610a3607140e48063020a02e42ad88af14960fc44a440a5833204340bc89af014a253a0ccc10d033205e43928936833304340bc800313be023c357894f02d60e7c6a987cf114e114c51685950e0219dc694410d821a27aa0bcc901021a06640bc89e1068a170c42b82d50afe000c4ef89bf0fea27ac09e810f100e0ce4054873482f306644f0800313be16541de804b076614a40bd817904021c0440a815b10ed06664c1810d93c20434147825d011e2784147869f077a0ee43b089e90e3e0ac41a9840f04da0d1c35f820501ee2ec454e8359115624340cc892886b31c7c2e18857033223021a9c1b50e3e0ac41b443478d3e280a158c71f0afe000c4ef88051002206c3e0888f0b8616c42d98d7f195e1e9439f853908ae04f4372888512150a3e0da835b13c215fc00189df011e0ef41cc879f0d3e1d8448089e90b86215c16a841b0f4a1b94147875f0aea2a5c23e425d92022cf449b410d811e04340f1c76113d104364df890104ba27842bf85c303c6215c16a810c84bb1cdc23241b78ab621e2081c937056227a2047c08f0b9903160ba81e71815023e4f3825d0006277c04788b516aa16542a58353013e1e7c4f0857f018a0d1c09e8877137e265c4608937106e06dc0e5833906760bcc05c8965011206a40b38d530f8e1d143a18803053e09b4081434793c21e7c1a3435384ba000c4ef808f116a2d542ca854b143a07944f0857f132e26fc46084bf058e360c54d88610f861fd409e82f31bb221dc6248bd8868f094c49b425d8006277c45a825d011e16542a583470dfa21dc37b86a7076a1cbc2eb82830e8a0a021a3c15102ae0ed42ca872f0b5213c413b838f14b20a041218363083a173c3c98a7700361d0461042ad8a82250a12ec08f077a000c4ef8b550efd084e2bf809f0b86215442b88d505aa07240a1892f0fc62672047c08f120102a63808786811f278404780a90a562cf2054c0a9126d023e054808f13c2240449b872513d5023e480808f13c202a40f1cd910efa265a047c3bd0efe0e3439b808e8153078c05482ad13c209742bf89171156244c109890684bb02a40f182ad13c2170c4308817137e27ac460825d13cd0ab61de81e3015208141d98dcb01a603dc4f0890113ce170c42a85dd031a27ac46089db0ce6120a0f1c90113ce0ef400189df015208144f082ad03c6170c42b82d50afe000c4ef88c1137e))) (q (ReplayFast.packedGroup 6 0x1dcc2de8497011e265c4ef858513ce27a438d86ed0e7a20444ed40ff8002272a075c2770ba6175436f80e100ba1ab424482b681cb2ffc13440e3800223da06ec001139d03566e9822b14a1031633b8301071e19dc60c40c18d16129a05bc9bb085a26e203ac075025102d6399822d0d2902ce3938340815f361c1bf40a9862e1922050c58504cd026e2a582aa811f07a417b408d863a0c82045c34f043501f61c586cc80f30d2c2e040778b1a151c150829b015e24ca032c74104e9009e36e8130804725041c5827705be039415e40078382111c53640038d4e0ed412d85d70a6a0a0c0d4831f061a0de2000c06500ee000c000876d000e01e401389d513d626fc4f38589017e043c0da82c71401001e00180010a8e1db403c80270046001c4f589bf13ce043c39082c7051a1dec345893705ca276a003c027000201e401180030eda03ec4f589bf13ce043c3908007058e0a34341868b06e6276a03cc027000201dc4f5807913aa162405f8381000624dc06e81b10216280203cc0030002151c3b680770e52009c2788079055608444f589e7126e0c640ec89da80f30004001876d00ee009c48089eb13ce0b1c1c089371b22037455040778002008e3b18002800327a403c858b00460004013800313aa27ac4df80bf0e36043c0da8ab51b0a186c04788010bba01dc21d843d06ce0da466586670db6219c13940798006009c0008767008f162c11e89d4804727a40018023000201e41d98211004e275448089eb017e011c06289db093e08ec105865f0dca32a40908899132e1f0450d4079842206f42c684f10b4a1cbc16c80a10aee213405a862b06220c4c36a40738e060faa004c38b0451000601180030a8e0ef44f48009000207ac15589610f3a1dda000c9bf010a27440018ab50bba2004013871f036a03ec2c68547120201a403989e70ece136444189eb13b6043c252875306d20004341826d166a04040494073810a27444808545004e01a40018a4510fa1e9c413880f036a03ec2c68547058e0bd443983c5097a06cc4cb8965067204444f5802d042a02e43ce859b0c461b0c646865f13b616ec65e40098046009c00183b300f2279c0048679071609dc4a0812105360c5436a40099106000c26c83bd00e6084448083b3037a16342a384f10b4a301c1aa8de9132e041c0a18b7d082219e413b808d07062d442b887310aca26140044079877a000c011852100e70ecc10881bd0b1a151c27885a50e5e02842bb802d088e2d4469681530151008e0398027000624dc4f480230b1627ac03c89d5030e0be203cc02713d2008c4f5858b0362000c2c6854709e216943b382ab13ce04cc163808b137e09dc39783b503c20c644cb89db01ae01e419c833b12ca01f45c9809b027a07243dc87c314e629ec44d86890e7e1cf433186e910d1026e2c685470daa04c40d38d3f0dba05cc14b407d867213c4397854705560c641da82770ece1694059815101360f8c42284d300fa039c0e087d08167163436a882b02620bcc36e85bb17b1026e1da86a709e205440cb818f188608ac2048363052d01e606b858b03623034406880f0d3a29ec16a81ab11221b9405b40738006009c07d83bd03f604b424b8547126e27a448081b100e601e44df876713ce0f7c17a89d503c2265a013c8c10136000c01387630b1a2b14075894d12b2221c4f389d513b627444f58169137d026e013809b118102a616f8cc2814337a4050409b800616342a383bd129a07bc3bb83b90de5009e00180270eda009c001876700f3000c05989e8804f000c0138079013627542c489371182083c3b189eb01ba06c400189e713b616d4345880d0f720b2c1e081c902920ce409e865a813701e401380030136291c3b1813d126e24044ea80d513d5026e001858d0a8e0ef460389d50b1224dc4808997059e2ab40a189bf0732026a03cc02700f223044f483bd000616343bb8c8b03ea083c2a38937036202a455d81590e061bec15181a31a6e069419c816704b61e7c16940a98b16000c2c689d513e61c1c4f3812d092e1ac44ed89d10872247419e883c80f3009c46083bd0eee27a44f380a900f2000c1b089db126e0ed42c580030b1a151c48089d50cca127421c833d0f8e0e2c3fb8cdd086a0b8406985f70faa3072054c00313d202a4059c9eb016624da054c9d513d2279c0018de9077a0d5460380790b1a0d8405089db037e02a434986148153199424e842a804f000c054802711820ef4001876309b6299c52980cd06520eec65b8003077a279c4ed89d1094613441ca8c0706aa124a013c003004e02a61f088c0804f01e401388c080f327a44808003126e01cc4df4027804e0ef43bb83b50e5e01e407689db13ce274425180a880f302c442280e7065601e41be40a992020ef43bb80ed13b602a45218734815315146c8865514862592013c3bd00061ddc076858d180e0d546f4802713b6028403c89d10946279a050c3b504ee1f42013c3b506b6136c225842904ee03343e88bd716d215cc62e80a108ee1fa414987a1178e009c060406f86be18e2016c15b046d001e00185470eda027c1de81fb196210b4037839b000e00b407188dc805b1dec16388ab11ae1f8c1bd8a3e800f236c5198a1f122628343bd82cf09d6001c0168339136204f4054406f915e255c4a9894900de0b1c19a40e39176) (q (ReplayFast.packedGroup 6 0x13f20a4c04311e103760c1817b000203744f381c905ce05244db83811399072602181228293170c0a18857083630bc16a857f000221e4166871b0292156c4e481c5144e271445280b90cbe164c4b889c68307038c0bdcad503da010c1d6812915260e4c1eb417385ce26fa0b6c5c310ae0b54173887913f1044e6d781af0b86215c16a857f022631ec43c89c0822726344cc812903b2277a021c0ff02261dbc02189e8820b1da44f640438226041402180098696002431b817300f9010e480810504f60ea442d8277022606f46d7876902da010c4f5416d8b8621643da81a106720c34185830905360a6414389df028a05ec0c140439202170c42a818d020a09ec16f80090e6209dc08983a903421cdc1eb816d0086062e0d086c70ff20082021c2770b56038430182bd0c3e001406985e101ee076c14589d513b6010c4e8416d8b8621643da8543037a36bc4ef816d028a14740c2817b92ca019c460416d84f60b7c004871904ee0ea44ef8c0910aa17743a7868301c20af445981e71a55041608986af120226fc0ec89df025206842a1871f037615fc2e1885708361cfc2f188590f6a0b542ce8855039a04fc5048025036a05ec19c841f1182368405d8105031614540b6871d142d05ee2bf871f0b86215c20d873f0cbe21544008543039a04f450480b903761b940da82bb040504a60f683ad1b5204a46d7411199660444372813d05a2080a089c9e70392044c3b289e882270724322811302f615fc25f8a8510ae0b5420d81e3137d05ee08981a102f62594110c2c5083d05ee0e4817b0c8a26fa0f5c70302b608020f1cd850e3e1cfc05c8aa8822306d46c2871f0e7e04441b5417b822612fc542885708360b5442a88010afe06d46c28caf19661c7c39f80b9027a1882089c1a10392044c46083b11b5236bc0f681eb0dc614a40b385670dca0ce41a186f313bd044e0e483b102f6044c455417b915207241d881a11b5236bc0f6853502f615d43ce875f043a064412f88ee8393279c56a8381044224042e1885705aa078c0e4834b042a1e1c10d813d0b9e174c17d8225108227ba112c1b518ee27520e4c9bf036a28944b289df01f6170c42b82d5034215fc03382c503922cfc09e846d013108864808ad50342078c0f588c080a70d44029421b83421e12109c1a105d908460d08500841f068437a400d835a0032105c1a11195044e0d08580805f044c017420583422902101c1a1066508060d0833683ff068419841fb83420cba0bfc46f02fd071e0e3815c81b3068456940d781ae03620fac1a10649022e0d0808a8093068402441ef834230fa006c9770019058e11f816283d70eb46d78da90dc6159c29481670672222c6bd813d10ee277a0f1c6e50e02078a0f3c1a1043a0cdc01b829881bf248406f41e58e3606840da840f04de289c1b482d10dca197c136884683c715644ef41e1993627020ecc53b03b107761d0893483b305140e6cac3116d070e64d8936837715f416d41298ace04a20dcc13d02b20dda0dbc5870abd06a636881a881271edc45640558126014402a8c3c80eb374c03a418980da06220d9cb271732093c5c241ad835a03fa003c3ed000e006a0d6c1a1035716b43b580468353083413582630842185c46841a1872203fa0a4c665029106562d6804680a7014c0ca81a081fb2ca45ae80fd16d5066606684e6832f186429b4103820609aa02dc0f900b6015e02b80f8830f061c25a82fe830f061c25984ac830f234c25c88c882ff17e468441798d0215e44bf4173845a19d4399416984420a6a017c02f0cd901ae0b488e500d6237a0b4c06710e905262c38a26828f051427781b50b160c9c4478899105e1f0441d81cd08a20282086c15d090a1ae2081c02f0b3502de3768914814b026c0524047932e011c05b80ff13d627845028143021a0bac4ef817f020626fa098c4131b15040e1c38277074e0de43b88de881cb040c07240b7816e2782081c3cd12d9009e2a5802680cb1ca42ca854b070e0192075c27500361ccc6774027804e21da072cb9f079e2f9a05bc10301fe27ac4808047016e277c4f481b10262265a05bc9e9008e0afc460877303ee153c0d8813313ce042c49280b7070e16343b981f7025a13c42a785a5074e011413b835106f203ac072413384122ad2098c6ed0c4e1122085c7550d16356c126851d107e228c67b40478216011a097c77113c104a629486f2815f1ccc05741118172183a047c3ad0dc5011e04780ff13c224dc4cb804713d101a61d486e2808f011c034410f8e360442023c1f119621dcc087871b028e277c15f80471181043e2c5810f046228ca087c10f11ba0afc4ef814702231c7c4fe410f83e20e1c1d48de480d301a40f8871b028e277c3b982bf0a8e23044e889e70222011c21689da80d3050c0f8817f1422151411c89df0b1a0afc09688dd092e01a40878387079227f46e283231445048e000898e82230fe4088410f821e16ec59487dd16e1044625e81430d16044428e85e50f621ecc0c682d5036e11fa088c71b1a0a1d3c2ad8c3b1141043e5c087dd1695043629f8238811f023c085c10313c1019613b83a714ae306c00e82810b9e1b7c37b8a7710ee23340ab80651841041e27f83ad14fd040e3b880fe820306fc233408f93c203fc48089eb126e07dc2a7817505ba2b2c2b381b901ee) (ReplayFast.packedGroup 6 0x1c7c22580250a822a640e6885510ae04f440082d50836181c101402588962424076854302d6282450581cd19b2009409f80d6828317ac16181cc81e703742bf8c9b01e504ee37285410375043e64d89be81e7239c06dc543017d032e3948da2814300043b780a0817f16c442a8937041226fa050c9df0a76028406581b100021d9405f80db01e6052c1b6887b0dca27541c4886a81e702fc4cb40db856a26d464d899c819702fc4ef80dd125e032c0a581668197037449780cb127902fe4f380db02760e9c4ef853b014215fc2d8810f00021ca40d080fb12020d3413d82771b46216c07987eb0e8619ec0f383f5015a0a1414c831513aa259405f81408277277c09d836d0dca036c000816f00021ca405089df0a7603740a1416f8e52068442141678142277c1b686e50a76000439480dd14ee050e6d18945035e21ea09dc9e701ba277c05080db000205141d388e1069a04ec09e8945017e09ec13b8adb10b61fac09189230e860a543cd8141858a103209dc0db000203ce1d38a770cfe048206dc9bf0292326c00080bd8eca27aa05dc76501ba02ec0c189048177238c0e188ea8003277c00082b513be000428180f6800300044cc80bb000202f406d872f0afe02841d380f30d56350c3898387020f09dc14040f38e5e0e9c1c3827705021c4c538899081b702f405d80011336277c0d8853b0afe16c442b82d508360e1c0a040bd8002050a02cc41b05aa059a000c9e900021da40008107017605244f589df0a7615fc050834d0b62215c0d8841b074e04ec38d827704f6036c170818b0c060af402c801b01e202ac4ed8a83101619e44ea400181762b540a489e70142277c0d8853b0afe16c442b82d5017a215400080f3097e1a9c1d5874d06b627540b78a4313b61aac07040f3897e14ec2bf85b110ae20cc0794171834224b20b7c8d515221a746ad843f074a05c40b7880881e702fc332846b01e505562f7829a828309dc0b340f38a7615fc2d88857083602fc33281810e7221ea06dc155043a061205dc0bb131a05d405dc9e901e6041c1a689df014226fc29d857f0b62215c16a81b1017a106c42a818d10022354277859d05ae073438f80db06ea361437286eb0dce04f40a0871d0176080c168836b04e61f9c3f48789189611040b883fd098d06160d0820116660a6a079c0f7020e277c29d857f0b62215406e880110ae106c16a834d01e5041e08389df0a760284604810f1201060e64d88f4821f21643da885705aa215446a81b1028a05ac66e852d0c75041e08389df01ba060c19c810f11cd060e2d680dd014203ec094c1fd0089041e4ef80dd0252041c49f412981ba04a449e40f381e624c20b3ca271492072a050c9df02920ad40508996828703744934123834212ea050c8c1034202840a48ad713be302442b82d514c22402087c0dd1b2235ea07bc0dd12710286050876902cd02860a181110246050c0b389df022222f43b780f7181221542ee88d5034206c4050834d03e60f5c1cc8207138502860878c0910aa06c429d84ef0afe167441788590f6a215c61782d510aa23540d88907028a05ac66e863b0142061406980b908a2018c6bb89ee8287050c0bac17513bd050e0b3876f02ce1da40a18183069a277c64d8a351812215c20d82d510aa200429d80f28287060c0b389df0ed2050a0c1c1670ed2037449d817b81ba070a0b3c9bf13be059c0bac0cb132d059e4f3817502ce23040f981a10372247c564863f1752259431289d082eb059c0b280dd115e0ebc1a681a11c0d059e4ef8a25120105964df8149193627aa0a4c0dd126d050e64d8a25122d04a606e81d911cd048e21389de82270374470411181ba24c2083ca2511d103de0f089fe81e706842bf81110399037e2bf81d681bb010c07f40958c860a82021c043012a0a9c4df40c1858a0f4420f4095808602540f4817505ba159c4cb80cb020e277a05ac3ad0f0500ce019801a812b010c0f4809512f207a41d68dc50169025606e804b00860d3415381e902ea0eb456080f31b8a03040d38551012a004c019821281bb010c0f4834d0346053c060c155016b34ac560404b957e010e06e80c1008602d460385ad0002012a060c00111ee02d602180b5022600c406f40b582260e0405a40b787aa09aa05ac901016e010c2e188590f6a0eb408981bd024604a40a180c1118605941c3822904ee1cc44b386e10032004c3c080b4818324042e18123022606f41d6885500860e1c13b89ed13ce1b8460980d301ee03044ee41298246010c4cc4123822624042e1885708360b542bf80dd02860714642873f0172197c5414113920205cc06e40e984fa1b82071c0e305ce27f2071c5c310ae106c16a85430afe267c07180db039a361465989df134e04f405c86e50b2602142858679098a268c1ec86051355038e0ec899c81bf06f46d140cb82961e4205bc0cb016e010c2d68001180e037c025c2e71b02059c02589b681bf02dc07140cb8086048c05bc0b701ba07b4065817281bb010c4cb40b783da032c06e8765029204a42bf89df02f602dc1b7889512061e9447a40dd81ba010c2d6800101d2037c17389b7180e0672074c0dd01c5037e021812301bb010c06e80df03da1dbc065811281bf03740f68149075a03a409480df13be138c26e814b11f2334447d417b8afe16b44ef864b016e)))) (q (q (ReplayFast.packedGroup 6 0x10940074017870e0e9c13b83791bbe004c2d28037069a07dc2a78773003213cc2de801d00a6005c216848901c2180c2e585d1154605a200bc0f900ae384c00b81a480a70d3415e82b70c3a014c0c8805d002e34da03ac76b002500660e0801901d1004e03a8013070e0ea413b837904521cc436281bd1b5e0a9c01b835700760c2416f89df0532261c48888d9018e0514033800f19720f545914075870e01d413b8013074e0de419c8101008e00ec18489df053202e4051410180ea004c1a68046802701d40008013007603ea009c03b070e0e9c13b83791bbe00dc009802705361b142e987750d8e038207dc03706ad028e000894f04aa244204ec9df0e12058408040758ed20f541c383ab0e5e00dc051809d04ee00ec3538da301c203dc0388357037e1aac0ab80a700e9027605183d5070e0eac397803713be09dc3538da301c203dc1bc81bf0eba04141ab827103be0c2c184811514a20a6c04e8035060e2ac407d80f2820b0eac353803701c21aac3978da3037e0e1c13b837901ee1da41ea8015069a029c42582810b9e01d4551810501e501d603a8199150d04163b480370c7e277c1c3814d0f3204060508a2d1a9e26ba051c769075600dc1c380a3007600741ab40a38ed200dc1c380a1130e28ac11088d88027152c00980a2802b0054008848681fb2ac407dc1b30496092459640f38142258a01bc3a7006e0f341c38351069626b407e80f30696011c39780fb01e60e1c114894e81f70e9c01b80f3069603ec1d5804681f703cc1a580fb008d03f66f48db081f71cbc540872f01e60e1c07b872f06a237441a589ad0672038c29c854712221eb44f140f7870e09dc6d1810106f103ce1a88dd1067203cc06e88e11b223602079c3511ba20ce46de890081c7378c6268de0806f26b42ca872906a20d2c1c380e31832210c01b828901d900de39480f3021a00dc6c540f38b2a30641438d8a81c71ca437b810681af24cc34d401398ca0cb430685050026107462f40a38a9631943c9850918be055c4108bfe803b152c00e82771bbe0de405480e70dba107429786010a0a06fc14c846f014502a66ef854b0f2621dc632803f1a0e0a6406b829a804b02b4051400780160e9c071800b070e001c01280a101ba16b41eb81fd04ee108c1bc80f3015203b2079cd8b1bba046c1f940ed9bbe085c52e84851a0d038e00583a700160e1c0038025014203742d683d703fa09dc1bc80e30c021b743e985d881c709dc1bc8ddf00e2341c2f9813501c501c613b8ddf00e1001e0058387004a028406e85ad15aa0eac07683d703fa0e1c1d5872f04ee368c1bc81c1037e0d8c0418d430d4603bc01e800681df02a436e873a800f0eac3978da3037e0e1c13b837906c6350c35181c10106377c35385a90a16378c14085490b9e23446218c6d0456001a076c00b01ba16b4094800b15aa0094050838707561cbc13b8da31bbe0de40df841d00e200f62f9810d007a04c2038c50b18ca01c2071c275082601046c5402580520094050800b013f05642a581a1074e09dc13d885b070a0b8455d85050316048405482bd0cf237cc14c4029804a002c05085ad000705642a581a109e20e9c13d885b070a0b8455d81930eea048405480030d4e090c0cd8db500510096012800b014200ee0d083a704ee09ec42d830d06160c2443b850b05360a642a4817e804b009400585ad01ba0e9c022827704f607f4170818b004500962d680250016028404f83a703422b3c13b827b10b60c3418583090a161dd443b8299053600ec397830301af11bc056409f801616b406e8129004b002c1d38024810b2ecc5c88241172d0096012800b010a028204cc54302d632ec6e74085834209ec42d830d06160c24038c50b10ee362c6ee85f90a92296a014c299054209fc34040258342002c05083a707ae16b43ba80230fee0b8413b89750d4e068435586a30faa05c408a8703043e084405c811f0236377409e8acd02f20c6a005c9e900e206d4005802501ba15fc4a284b70fbe254c45780850052250c3b48541017e255a042c00b01ba01c4079876912ad01c606e800b126101ae03889168017009400589bf0ed2279c25b89d4801726fc00589ea804b26fc4f480d700d6009405080850132038c2a5809e81c7002c3b480e3122d02660508025010a03b42a58141013237c437287c5110a15b442b40ed81da0b9c48040ed80d6265a06bc11101ba24e406b80a10a96037404282ad0281035e03580dd125e034e17388e680d7034c03580ef01da03bc03580d701a503be07b806b80d602842a58159016226fc04f80a080d7034c03580ef01ae27ea077c06b01ed034e4f480250142164c035854b1576056437280b1137e02660a08cb31be2226440d87c480d726fc05085ad01ba009407d81fd034215fc042806b1202150c2e18a0902d6215c05c8cd905aa106c06981e3013203f2035c0a1004a02142d680dd01f607f40d0857f0226170c42b82d50836078c035822e81db07843b489fe81af326c082402582ca1da401289bf13d202842a58085013f03bc0a04025937e05940a480d7013e009448a82e7136500960508085004a16b425c8138804b0094467409f81ba027c489816d1361035e0b2814913d2230406e809f0142021406b802506720d2c2a089651532216448087b50fb1035e38f80250276) (q (ReplayFast.packedGroup 6 0xba409b87ba8043000c00781f1004e00340d680050ed616942a683a71b6200642dd84f30042011c0258219042e00dc00d822d080204dc0cb8602809706b400c827704ca09ac14d8299045a36d433e804c804306b46d88de9003209dc317863500960a6c14c804d00420342026c1ad0ce2033c02686ad006e08ac301404b8c5e06b46d884f3003209dc2a685a5042e098412c804f07ce180c15b83ff0095013e31a862f035a36c4279801904ee15342d2821704b2180c15b804b009b353401b404b8d5a016c2ea8df8808f01fc316403780321ccc13a801b06fa0b8c0574027801a009c001402d80f605da013c1f70089002638f800908e632ba004c71f036a08540d0800d0d920a6c05c826d0c36361437287b903fe20043674003803e009c00280030c8a00243ba4003874e009c00181a1000a003402587748007009c002802d0e5e07f4001808b050a368c52180ac80071da40014027804e00dc0138047001e013401380dd03fa02841c3854b01ba162c46080df126e27ac4ea8277036219e4052805903aa2742026c775004f278401885a9000a003400580a101ba0e1c0168769075613c40fe854b04ee36c46d18ddf0502009c0df85cf0e26055c0c78a65151214dc026848b00c101362d481bf14ca1d043898c4704fe0a02025cdb100fa18dc170822d0bb1010e0028215001a086c422863d01b100d6100813503fd00ce10c821701d5004e0ac889e800b259400983d30009007607880f518f90016009801d000a1dac01981f1126e1dcc4f389bf058a2b1c1d089ea806700cc00e876b000a004c0f888c5118622b445e81330d22024c4ef4005802600740f881f7001a0e9c567876b0b761dcc01989e7118200d419f899713d624dc4f481b1021600144ed4035803a00343b989e70dae2302019c01d002607dc48040058066001402f8191091900ce6d882df05c2180c35286a90bae00d4019401d803a00fe02189e0806b087c38181eb14ea08d442285ef012900ce10f823503de17bc0af401d802607f44f0800b01420e9c13b8db1003a377c04f80a901ce009a00ec003003900b600683870ed21b2a009c96500261dcc0d689e711820b145ca4013803e003e022800d801a0d446e8834b001e0ce4009802d01ba00d2016c035005a0b9c4708c9b0eca2412016c8f51b7a0442009c00f002600344d682bf003d00360098033057e277c007802d12de1dc40da84ef03f206b45ca800d0ee625f44c581ad131219945d586b517521af40db8ba7099e2602006c1ad001a136c658863f13122e9c35e8ba8805b004c01982bf13be00b401f87730ee201341a681f900a6012c3b5814513aa013c5188a0f00da067a027c53f028a0ce451b804f03a636440c4894280a707e43698cb10ed6158c1b289d513d2013e0da84ef0e3e013c2d0814713cd013e51981b7144101361a68900809706b426d80cd024e04ac0278097043a082c152825e807f06ac019c9e1002600cc025800f007726fc01cc1c313d500ce3b28032806f002c0234013806e004c1a581aa806f003c019803700260d2c6e881730069004e0098964806f004c01b834b069a23b201bc00f006600dc1a880bb006900de00780130066258c4ad80dd1232326c3b28968806b1d940234033801e007e00589e08027004c3b8801f001e00cc01a89e1001e03742bf80da806b0d3447a88ff01ba326c47340338026007c3b2834d0672241446e806713ca03742bf80991275007e00f802d13d605ec023401f8eca004e4f4802d036a2304009801f032a0d342c5890107aa004c3b9834d035a08cc19c80670fe62ca40a288190122277c2a68cb10b1a118408c8c5901ad00b600789be8047087400881ad0a8e163401680d6803f1dac009c0130046011c1ea8339001e06841a689bd006622fc20f88ff016a019c10e8b29170e097c125801f175100ce072870503ba2542011c0130ed222fc06089e68027002c007c3a70026003c39480f6801f0e9c0098387183622240df8a5704ee1ca400a800f006e008c1ab82e10612362c064803303be0ada019c11d181d008e009838718362224337877107aa06fc13b8729002a210c007876f0eca00dc1a680a70502008c1f785d301c21ab442587db039e0a5407989df0c7e03f2017c0c902ba0a1a011c729108616543c98507183205fc00bc03f0d31003e0098771002e003c01b803b01e5005e0078017061a09ea00bc3a700260e04007803b070e003c1a681fd00261ca400a8843006e277c60d827714ae22240468309053200d46da80fd009a0c1c301400f80261ca43b28037070e0e9c60d827714ae03dc1ab80150ace06fc14080a9018a210c3b885d30baa23f41ea80e10d5a003c15b848901ea29940798017053231940198163085e02141228109030e22fa00bc0391b6a0532007c1911546003c5434013806e25941c383a704ee0de45678013002e1dcc3b5802f05be0c240ef802305320a6c52884130ca218743f886ac805f004c1d3838704ee377c3b981f9057e0de42d2803706ae13cc2a783e100a616f408b8dbb150e008631e8dc6802f0e1c1d3827706f2004c01b8075002e015c16f82e106120a6414d8021015600bc051877300b9028e159856880bb09dc07086030ba2082c08e405781f6005e153801680430af402b86750041015e15e82b70c3a194400281910d5a) (ReplayFast.packedGroup 5 0x112000c001035a2784000838700150006001800d011e0004001800d0026006400a801103f20afc1eb89df13d224dc1cc801b1202051417589be80371edc48b40118016003400889f5145a253c51782091a160e842c587b9111e1f1c40181e48033004c000800303e6029c3ba802b12ca18fc4e886b313cd00560018019001a005200cc0130ee900560fc8222802700042f88029126d0046488802911cd00060d5801f0eea00c41d5800104ee135a000c003001a1b2c0f98775075600c40088001132a0034001801305fa085c6d181bf01aa09d2000c0110006003436581f30eea0eac01880150002368c13b86a70ace06fc14080e30106173c2a48c430c7208ac01980b68027043406482171b1500463ba8003001a1b2c0f983ab0062368c0df809d007a01c2004c54b18ca37ac30687928007000c3b88009007e24da004c003025e074400880090b5a07f2008c011025e000a008c00900061d940f480a100762d54032400980120034001839307ae0eb449b400980061dc40068045001207444df803913c100263b28002800b297417e400393d2003400180190042001410a80090026151c27885a50ee6008c0088073003600740f8812d196206a403c87bb00a233aa00ec0030032008400480250dca00142d28547001a0854009877300460044039801b027a1dac27880271446270c4f38931117a06c408589bb003a307a013c215001a01e43dd817d0da1009600287730046003410a8013041a086c02185d311a201e200dc4f1042a00340fd8213016204dc3dd80788027151c0d681f70025002600181ad001a00240f88ab28013277c2c18021000a006c09e8009003226fa00dc0030032008400d800d000a08543b989df0b0607ec10080490dca196407786c900c602e430d88f5028a2a2c0b58930803700343b98005042a06b40fb854f12f2227c016814f004a006c1488279041d00960028215001a036431e860b043500860d58002802316342a381ad004a004406b40198006009c00c8773000a08540068021006a151c2c6802300f201bc309861700aa098a01ac005042a003401a8125048e040c67580490d9100d610a81f519ce00d451c82848043001410a854d0042008c0128cb1108a0f8c1e78aaa804b16340d685a500ee009434d4021800a08540d6800d0042049404383a704ee36c42f68122804300340d681f5074e36c456882848033000c3b9800f004e000c0d685a5000a003401083a7159e09dc6d880190b7216dc2dd84f31bd200dc0238219042e012c068829f0ca618f46ce404b8f5e11c414a897a808f040c14c4037835a169401b821902a900de31c85d309e6))) (q (ReplayFast.packedGroup 3 0xe4c00a87290006299c06583a704ee06fc26b8c19005e293c07680410bf50026001800d00d10016004800500260014087800e802703740698110801f0014004800105de1d9403589fc800b003c0008729014200241778393000600341e78a67019609dc0df84d70e5216541778c19000a00bc0868041149d002600080a10b2a0bbc1c98003001a07cc1eb80a70026006400d80170f261d0c14f82a100120aa41ae401b8a96000c00680810e1900662a580c90e1a054400c401380060e4c0f98595019a19fc04d82a10012247c0448012802b005400040198186071a00ac003001a2b62009c151140d0046001800d03e6) (q (ReplayFast.packedGroup 2 0x16000876f0022002a001c773000300043b889e10006001400080a101ba15fc0078b55017a02fc4df8c990a86239a007c0dd001e267464d892e801f1d944da4003800202842ca87290726000c006800f0e02081453b82110cf6056c0a980cb074e09dc6d88dd303820adc170811d0165003e00080a10b2a) (ReplayFast.packedGroup 0 0x3fc000800313c10006000876f001600141c3800d000200243b78007126d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22986 : (runProg 6 (evenMask 217) (s22986,get4 s22986 0) p22986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h78 h87 h88 h91 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4501 u27 27) u60 60) u91 91) u124 124)
  have u81 := (R (R (R (R Z4502 u27 27) u60 60) u91 91) u124 124)
  have u33 := (R (R (R (R Z4503 u27 27) u60 60) u91 91) u124 124)
  have u97 := (R (R (R (R Z4504 u27 27) u60 60) u91 91) u124 124)
  have u14 := (R (R (R (R (R Z5135 u27 27) u60 60) u78 78) u91 91) u124 124)
  have u86 := (R (R (R (R (R Z5451 u22 22) u27 27) u60 60) u91 91) u124 124)
  have good : Claims4 f s22986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z827 u78 78),Z5789,(R Z827 u78 78),(R Z827 u78 78)⟩,(R u107 Z1818 107),(R u113 Z2558 113)⟩,⟨⟨Z178,Z3830,Z178,Z178⟩,⟨(R u87 Z1082 87),Z6148,(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2018,Z2781⟩,⟨⟨Z359,(R (R (R (R Z4999 u27 27) u60 60) u91 91) u124 124),Z359,Z359⟩,⟨Z1323,(R Z6592 u30 30),Z1323,Z1323⟩,Z2201,Z2991⟩,⟨⟨Z579,(R (R Z5400 u60 60) u124 124),Z579,Z579⟩,⟨Z1517,(R Z7259 u30 30),Z1517,Z1517⟩,(R u45 Z2334 45),Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z933 u81 81),(R (R Z5851 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1875,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u86 Z1147 86) u88 88),(R Z6268 u16 16),(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,Z2054,(R u87 Z2823 87)⟩,⟨⟨Z397,Z5203,Z397,Z397⟩,⟨Z1347,Z6742,Z1347,Z1347⟩,(R u107 Z2226 107),(R u45 Z3121 45)⟩,⟨⟨Z611,(R (R Z5622 u60 60) u124 124),Z611,Z611⟩,⟨Z1588,(R Z7354 u16 16),Z1588,Z1588⟩,(R u45 (R u43 Z2394 43) 45),Z3378⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z996,Z5976,Z996,Z996⟩,(R Z1913 u33 33),(R Z2680 u124 124)⟩,⟨⟨(R Z270 u22 22),(R (R (R (R Z4846 u27 27) u60 60) u91 91) u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1218,Z6364,Z1218,Z1218⟩,Z2076,(R Z2864 u64 64)⟩,⟨⟨(R u14 Z466 14),Z5267,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1430,(R Z6823 u88 88),Z1430,Z1430⟩,(R u43 Z2247 43),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u109 Z664 109),(R (R Z5661 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7429 u88 88),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2491 49),Z3456⟩⟩,⟨⟨⟨Z139,Z3764,Z139,Z139⟩,⟨Z1031,Z6044,Z1031,Z1031⟩,Z1968,Z2736⟩,⟨⟨(R u87 Z329 87),(R (R Z4925 u27 27) u91 91),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1287,(R Z6464 u88 88),Z1287,Z1287⟩,Z2093,(R u113 Z2937 113)⟩,⟨⟨(R Z508 u78 78),(R (R Z5357 u27 27) u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1481,Z6954,Z1481,Z1481⟩,(R u109 Z2313 109),(R u128 Z3292 128)⟩,⟨⟨Z774,(R (R (R (R Z5699 u27 27) u60 60) u91 91) u124 124),Z774,Z774⟩,⟨(R Z1756 u33 33),(R (R Z7654 u30 30) u88 88),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u49 Z2526 49),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3609,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z5798,Z898,Z898⟩,(R Z1833 u97 97),(R u49 Z2578 49)⟩,⟨⟨Z184,Z3861,Z184,Z184⟩,⟨(R u86 Z1128 86),Z6184,(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z2032,Z2793⟩,⟨⟨Z369,(R (R Z5026 u60 60) u124 124),Z369,Z369⟩,⟨Z1335,Z6616,Z1335,Z1335⟩,Z2205,(R Z2995 u124 124)⟩,⟨⟨Z589,(R (R Z5412 u60 60) u124 124),Z589,Z589⟩,⟨Z1549,(R Z7300 u16 16),Z1549,Z1549⟩,(R u45 (R u14 Z2338 14) 45),Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z960 u17 17) u27 27),(R (R Z5861 u60 60) u124 124),(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,Z1882,Z2651⟩,⟨⟨(R u1 Z213 1),(R (R Z4739 u27 27) u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1188 87),(R Z6284 u16 16),(R u87 Z1188 87),(R u87 Z1188 87)⟩,Z2058,(R u87 Z2832 87)⟩,⟨⟨(R Z404 u88 88),Z5237,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1351,(R (R Z6770 u16 16) u30 30),Z1351,Z1351⟩,(R u107 Z2230 107),(R u109 Z3141 109)⟩,⟨⟨Z615,(R (R Z5635 u60 60) u124 124),Z615,Z615⟩,⟨Z1601,(R (R Z7365 u16 16) u30 30),Z1601,Z1601⟩,(R u109 (R u107 Z2420 107) 109),Z3395⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,Z5992,Z1001,Z1001⟩,(R Z1939 u97 97),(R u49 Z2688 49)⟩,⟨⟨(R u86 Z285 86),Z4868,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1222 u22 22) u23 23),Z6384,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,Z2080,Z2869⟩,⟨⟨(R u14 Z477 14),(R (R Z5295 u60 60) u124 124),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R Z1438 u27 27) u60 60),Z6842,(R (R Z1438 u27 27) u60 60),(R (R Z1438 u27 27) u60 60)⟩,(R u107 Z2270 107),Z3202⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5666 u27 27) u91 91),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R u128 Z1655 128),Z7448,(R u128 Z1655 128),(R u128 Z1655 128)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3463⟩⟩,⟨⟨⟨Z159,Z3774,Z159,Z159⟩,⟨(R Z1040 u88 88),Z6076,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z1982,(R Z2756 u22 22)⟩,⟨⟨(R u87 Z334 87),Z4935,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1304 u81 81) u91 91),(R Z6480 u88 88),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,Z2097,Z2953⟩,⟨⟨(R u43 Z516 43),(R (R Z5362 u27 27) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1490 u30 30),Z6995,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 Z2319 109),(R u128 Z3299 128)⟩,⟨⟨Z809,(R (R (R (R Z5705 u27 27) u60 60) u91 91) u124 124),Z809,Z809⟩,⟨Z1772,(R Z7734 u30 30),Z1772,Z1772⟩,(R u49 Z2530 49),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z907 u17 17),(R (R Z5815 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,Z1853,(R u113 Z2602 113)⟩,⟨⟨Z188,Z3874,Z188,Z188⟩,⟨(R u86 Z1138 86),Z6220,(R u86 Z1138 86),(R u86 Z1138 86)⟩,Z2046,(R Z2809 u23 23)⟩,⟨⟨(R Z379 u16 16),(R (R Z5048 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1339,Z6676,Z1339,Z1339⟩,(R u43 Z2214 43),(R u43 Z3016 43)⟩,⟨⟨Z593,(R (R Z5591 u27 27) u91 91),Z593,Z593⟩,⟨(R u86 Z1556 86),(R Z7314 u16 16),(R u86 Z1556 86),(R u86 Z1556 86)⟩,(R u109 Z2358 109),Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z986 u81 81) u91 91),(R (R Z5869 u60 60) u124 124),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,Z1887,Z2666⟩,⟨⟨(R u65 Z227 65),(R (R Z4787 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1192 87),Z6312,(R u87 Z1192 87),(R u87 Z1192 87)⟩,Z2062,Z2841⟩,⟨⟨(R u65 Z434 65),(R (R Z5247 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R Z6781 u88 88),Z1355,Z1355⟩,(R u107 Z2238 107),(R u109 Z3150 109)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5647 u60 60) u124 124),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1608,(R Z7374 u16 16),Z1608,Z1608⟩,(R (R Z2458 u16 16) u64 64),Z3432⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,Z6008,Z1006,Z1006⟩,Z1950,(R u113 Z2708 113)⟩,⟨⟨(R Z295 u78 78),Z4876,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1254,Z6424,Z1254,Z1254⟩,Z2085,(R u128 Z2880 128)⟩,⟨⟨Z489,Z5306,Z489,Z489⟩,⟨Z1456,Z6863,Z1456,Z1456⟩,(R u107 Z2277 107),(R Z3234 u64 64)⟩,⟨⟨Z724,(R (R (R (R Z5677 u27 27) u60 60) u91 91) u124 124),Z724,Z724⟩,⟨(R u128 Z1664 128),Z7526,(R u128 Z1664 128),(R u128 Z1664 128)⟩,(R u113 Z2511 113),Z3488⟩⟩,⟨⟨⟨Z164,Z3810,Z164,Z164⟩,⟨(R (R (R Z1064 u17 17) u22 22) u23 23),(R Z6108 u16 16),(R (R (R Z1064 u17 17) u22 22) u23 23),(R (R (R Z1064 u17 17) u22 22) u23 23)⟩,Z1990,(R u86 Z2770 86)⟩,⟨⟨(R u87 Z342 87),(R (R Z4979 u27 27) u91 91),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1309,Z6540,Z1309,Z1309⟩,(R u109 (R u107 Z2129 107) 109),(R Z2968 u60 60)⟩,⟨⟨(R u43 Z530 43),Z5372,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1496,(R (R Z7179 u16 16) u30 30),Z1496,Z1496⟩,(R u109 Z2325 109),(R u128 Z3306 128)⟩,⟨⟨Z813,(R (R Z5735 u60 60) u124 124),Z813,Z813⟩,⟨(R Z1780 u97 97),Z7742,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2550 113),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z922 86),(R (R Z5832 u60 60) u124 124),(R u86 Z922 86),(R u86 Z922 86)⟩,Z1862,(R u113 Z2612 113)⟩,⟨⟨Z192,Z3878,Z192,Z192⟩,⟨(R (R u86 Z1142 86) u88 88),(R (R Z6248 u16 16) u88 88),(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,Z2050,Z2819⟩,⟨⟨Z384,(R (R Z5196 u27 27) u91 91),Z384,Z384⟩,⟨Z1343,Z6717,Z1343,Z1343⟩,(R u43 Z2222 43),Z3105⟩,⟨⟨Z603,(R (R Z5596 u27 27) u91 91),Z603,Z603⟩,⟨Z1572,(R (R Z7338 u16 16) u88 88),Z1572,Z1572⟩,(R Z2381 u78 78),Z3357⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z5960,Z992,Z992⟩,(R u45 Z1892 45),(R Z2675 u124 124)⟩,⟨⟨Z247,Z4795,Z247,Z247⟩,⟨(R (R u87 Z1196 87) u88 88),Z6332,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,Z2066,Z2850⟩,⟨⟨(R u65 Z449 65),(R (R Z5256 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,Z6800,Z1413,Z1413⟩,Z2242,(R Z3179 u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R Z5655 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1618 87),(R Z7399 u88 88),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u128 Z2480 128),Z3451⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1019,Z6024,Z1019,Z1019⟩,Z1962,(R u113 Z2720 113)⟩,⟨⟨Z318,(R (R Z4895 u60 60) u124 124),Z318,Z318⟩,⟨(R (R Z1278 u17 17) u27 27),Z6444,(R (R Z1278 u17 17) u27 27),(R (R Z1278 u17 17) u27 27)⟩,Z2089,(R u49 Z2898 49)⟩,⟨⟨Z501,(R (R Z5349 u60 60) u124 124),Z501,Z501⟩,⟨(R Z1465 u124 124),Z6872,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u45 Z2309 45),(R u128 Z3238 128)⟩,⟨⟨(R Z749 u16 16),(R (R Z5689 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,(R Z7637 u88 88),Z1731,Z1731⟩,Z2522,Z3495⟩⟩,⟨⟨⟨Z174,Z3818,Z174,Z174⟩,⟨(R u87 (R u86 Z1071 86) 87),Z6128,(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,Z1994,(R u86 Z2776 86)⟩,⟨⟨Z348,(R (R Z4993 u27 27) u91 91),Z348,Z348⟩,⟨Z1316,(R Z6576 u30 30),Z1316,Z1316⟩,Z2175,Z2979⟩,⟨⟨(R u107 Z551 107),Z5385,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1513,(R Z7232 u88 88),Z1513,Z1513⟩,(R u45 Z2330 45),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z823,Z5748,Z823,Z823⟩,⟨(R u43 Z1789 43),(R Z7783 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2554 113),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z828,Z5791,Z828,Z828⟩,(R u107 Z1819 107),Z2575⟩,⟨⟨Z179,Z3842,Z179,Z179⟩,⟨(R u87 Z1083 87),Z6152,(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2020,Z2787⟩,⟨⟨Z363,(R (R Z5000 u27 27) u91 91),Z363,Z363⟩,⟨Z1327,(R Z6594 u30 30),Z1327,Z1327⟩,Z2202,Z2992⟩,⟨⟨(R Z586 u16 16),Z5402,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1518,(R Z7263 u30 30),Z1518,Z1518⟩,(R u45 Z2335 45),Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z957 u17 17) u23 23) u27 27),(R (R Z5854 u60 60) u124 124),(R (R (R Z957 u17 17) u23 23) u27 27),(R (R (R Z957 u17 17) u23 23) u27 27)⟩,Z1876,Z2628⟩,⟨⟨(R u1 Z201 1),Z3884,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1185 87),(R Z6272 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2055,(R u87 Z2828 87)⟩,⟨⟨(R Z400 u88 88),(R (R Z5205 u60 60) u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1348,(R Z6748 u16 16),Z1348,Z1348⟩,(R u107 Z2227 107),(R u109 Z3134 109)⟩,⟨⟨Z612,Z5624,Z612,Z612⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z7358 u16 16),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,(R u45 (R u43 Z2395 43) 45),Z3384⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨Z998,Z5980,Z998,Z998⟩,(R u109 Z1918 109),Z2681⟩,⟨⟨(R u86 Z276 86),(R (R Z4847 u27 27) u91 91),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1219,(R Z6368 u30 30),Z1219,Z1219⟩,Z2077,(R Z2866 u64 64)⟩,⟨⟨(R u14 Z471 14),(R (R Z5282 u60 60) u124 124),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1434 u27 27),(R Z6824 u88 88),(R Z1434 u27 27),(R Z1434 u27 27)⟩,(R u43 Z2249 43),(R u128 Z3195 128)⟩,⟨⟨(R u14 Z676 14),(R (R Z5662 u27 27) u91 91),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7435 u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2492 49),Z3458⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R Z1036 u88 88),Z6048,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1969,Z2745⟩,⟨⟨Z331,Z4926,Z331,Z331⟩,⟨Z1299,(R Z6468 u88 88),Z1299,Z1299⟩,Z2094,Z2942⟩,⟨⟨(R Z510 u78 78),(R (R Z5358 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1487 u30 30),(R Z6975 u88 88),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u109 Z2315 109),(R u128 Z3293 128)⟩,⟨⟨Z775,(R (R Z5700 u27 27) u91 91),Z775,Z775⟩,⟨Z1768,(R (R Z7658 u30 30) u88 88),Z1768,Z1768⟩,(R u49 Z2527 49),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z904 u17 17) u22 22),(R (R Z5799 u60 60) u124 124),(R (R Z904 u17 17) u22 22),(R (R Z904 u17 17) u22 22)⟩,Z1837,(R u49 Z2579 49)⟩,⟨⟨Z185,Z3866,Z185,Z185⟩,⟨(R u86 Z1129 86),(R Z6188 u88 88),(R u86 Z1129 86),(R u86 Z1129 86)⟩,Z2041,Z2795⟩,⟨⟨Z372,(R (R Z5033 u60 60) u124 124),Z372,Z372⟩,⟨Z1336,Z6640,Z1336,Z1336⟩,Z2206,(R Z2996 u124 124)⟩,⟨⟨(R Z590 u16 16),(R (R Z5415 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u86 Z1550 86),(R Z7305 u16 16),(R u86 Z1550 86),(R u86 Z1550 86)⟩,(R u45 (R u14 Z2339 14) 45),Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3660,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z968 87),(R (R Z5863 u60 60) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,Z1884,(R Z2652 u60 60)⟩,⟨⟨(R u65 Z221 65),(R (R Z4748 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1189 87),Z6296,(R u87 Z1189 87),(R u87 Z1189 87)⟩,Z2059,(R u87 Z2833 87)⟩,⟨⟨(R Z405 u88 88),Z5239,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1352,(R Z6773 u16 16),Z1352,Z1352⟩,(R u107 Z2235 107),(R u109 Z3143 109)⟩,⟨⟨Z616,Z5637,Z616,Z616⟩,⟨Z1602,(R (R Z7366 u16 16) u30 30),Z1602,Z1602⟩,(R u109 (R u107 Z2421 107) 109),Z3399⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1002,(R Z5996 u30 30),Z1002,Z1002⟩,Z1943,(R u49 Z2693 49)⟩,⟨⟨Z286,Z4869,Z286,Z286⟩,⟨(R (R Z1223 u22 22) u23 23),Z6388,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,Z2082,(R u128 Z2871 128)⟩,⟨⟨(R u14 Z478 14),Z5296,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1450,(R Z6850 u30 30),Z1450,Z1450⟩,(R u107 Z2272 107),Z3209⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R (R Z5669 u27 27) u60 60) u91 91) u124 124),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1657,(R Z7459 u30 30),Z1657,Z1657⟩,(R u113 Z2506 113),Z3464⟩⟩,⟨⟨⟨Z160,Z3793,Z160,Z160⟩,⟨(R Z1041 u88 88),Z6084,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z1985,(R Z2757 u22 22)⟩,⟨⟨Z335,Z4936,Z335,Z335⟩,⟨(R Z1305 u81 81),(R Z6484 u88 88),(R Z1305 u81 81),(R Z1305 u81 81)⟩,Z2099,Z2963⟩,⟨⟨(R u43 Z519 43),Z5363,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1491 u30 30),(R (R Z7059 u16 16) u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u109 Z2320 109),(R u128 Z3300 128)⟩,⟨⟨Z810,(R (R (R (R Z5706 u27 27) u60 60) u91 91) u124 124),Z810,Z810⟩,⟨Z1774,(R Z7735 u30 30),Z1774,Z1774⟩,(R u49 Z2531 49),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z908 u17 17) u22 22),Z5818,(R (R Z908 u17 17) u22 22),(R (R Z908 u17 17) u22 22)⟩,Z1856,(R u113 Z2603 113)⟩,⟨⟨Z189,Z3875,Z189,Z189⟩,⟨(R u86 Z1139 86),(R Z6236 u16 16),(R u86 Z1139 86),(R u86 Z1139 86)⟩,Z2047,(R Z2811 u23 23)⟩,⟨⟨Z380,(R (R Z5051 u60 60) u124 124),Z380,Z380⟩,⟨Z1340,Z6684,Z1340,Z1340⟩,(R u43 Z2217 43),(R u107 Z3037 107)⟩,⟨⟨Z594,(R (R Z5592 u27 27) u91 91),Z594,Z594⟩,⟨(R u86 Z1560 86),(R (R Z7320 u16 16) u88 88),(R u86 Z1560 86),(R u86 Z1560 86)⟩,(R u109 Z2360 109),Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R (R Z5870 u60 60) u124 124),Z989,Z989⟩,Z1888,Z2667⟩,⟨⟨(R u65 Z231 65),Z4791,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1193 87),(R Z6316 u30 30),(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2063,Z2844⟩,⟨⟨(R u65 Z437 65),(R (R Z5248 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,Z6787,Z1356,Z1356⟩,(R u107 Z2239 107),(R u109 Z3151 109)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z5650 u60 60) u124 124),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u87 Z1612 87),(R Z7383 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R (R Z2459 u16 16) u64 64),Z3433⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1007,Z6012,Z1007,Z1007⟩,Z1953,(R u113 Z2712 113)⟩,⟨⟨Z300,Z4879,Z300,Z300⟩,⟨Z1260,Z6428,Z1260,Z1260⟩,Z2086,(R u128 Z2883 128)⟩,⟨⟨Z495,(R (R Z5307 u60 60) u124 124),Z495,Z495⟩,⟨(R (R Z1461 u91 91) u124 124),Z6869,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u45 Z2299 45),(R Z3235 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5679 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 Z1667 128),(R Z7537 u30 30),(R u128 Z1667 128),(R u128 Z1667 128)⟩,(R u113 Z2512 113),Z3489⟩⟩,⟨⟨⟨Z165,Z3811,Z165,Z165⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),Z6112,(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,Z1991,Z2772⟩,⟨⟨(R u87 Z343 87),(R (R Z4988 u60 60) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1310,Z6552,Z1310,Z1310⟩,(R u109 (R u107 Z2140 107) 109),(R Z2970 u60 60)⟩,⟨⟨(R u107 Z542 107),Z5381,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1497,(R Z7190 u88 88),Z1497,Z1497⟩,(R u109 Z2326 109),(R u128 Z3310 128)⟩,⟨⟨Z820,(R (R Z5740 u60 60) u124 124),Z820,Z820⟩,⟨(R Z1781 u97 97),Z7755,(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2551 113),Z3553⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3632,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z923,Z5843,Z923,Z923⟩,Z1863,(R u113 Z2613 113)⟩,⟨⟨Z193,Z3879,Z193,Z193⟩,⟨(R (R u86 Z1143 86) u88 88),(R (R Z6260 u16 16) u30 30),(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,Z2051,(R u87 Z2820 87)⟩,⟨⟨Z390,Z5197,Z390,Z390⟩,⟨Z1344,(R Z6719 u88 88),Z1344,Z1344⟩,(R u43 Z2223 43),(R u45 Z3108 45)⟩,⟨⟨Z607,(R (R Z5597 u27 27) u91 91),Z607,Z607⟩,⟨Z1575,(R (R Z7339 u16 16) u88 88),Z1575,Z1575⟩,Z2382,Z3359⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z993,Z5964,Z993,Z993⟩,(R u45 Z1898 45),(R Z2676 u124 124)⟩,⟨⟨(R u14 Z249 14),Z4834,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R u87 Z1197 87) u88 88),Z6336,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,Z2067,Z2853⟩,⟨⟨Z455,(R (R Z5257 u27 27) u91 91),Z455,Z455⟩,⟨Z1424,Z6801,Z1424,Z1424⟩,(R u43 Z2243 43),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z5656 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1621 u91 91),Z7401,(R Z1621 u91 91),(R Z1621 u91 91)⟩,(R u128 Z2481 128),Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1024,Z6032,Z1024,Z1024⟩,Z1964,(R u113 Z2726 113)⟩,⟨⟨(R Z321 u23 23),(R (R Z4898 u60 60) u124 124),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1279 u17 17),(R Z6452 u88 88),(R Z1279 u17 17),(R Z1279 u17 17)⟩,Z2090,(R u49 Z2902 49)⟩,⟨⟨Z505,(R (R Z5352 u27 27) u91 91),Z505,Z505⟩,⟨Z1466,(R Z6905 u88 88),Z1466,Z1466⟩,(R u45 Z2310 45),(R u128 Z3241 128)⟩,⟨⟨Z755,(R (R (R (R Z5690 u27 27) u60 60) u91 91) u124 124),Z755,Z755⟩,⟨Z1742,(R (R Z7643 u30 30) u88 88),Z1742,Z1742⟩,(R u49 Z2523 49),Z3496⟩⟩,⟨⟨⟨Z175,Z3823,Z175,Z175⟩,⟨(R u87 (R u86 Z1072 86) 87),Z6132,(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,Z1995,(R u86 Z2778 86)⟩,⟨⟨Z353,(R (R Z4994 u27 27) u91 91),Z353,Z353⟩,⟨Z1317,(R Z6580 u30 30),Z1317,Z1317⟩,Z2177,Z2982⟩,⟨⟨(R u107 Z556 107),Z5392,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1514,(R Z7248 u30 30),Z1514,Z1514⟩,(R u45 Z2331 45),(R u128 Z3314 128)⟩,⟨⟨(R Z824 u78 78),(R (R Z5750 u60 60) u124 124),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u43 Z1801 43),(R Z7789 u30 30),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2555 113),Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z829 u78 78),Z5792,(R Z829 u78 78),(R Z829 u78 78)⟩,(R u107 Z1827 107),(R u49 Z2576 49)⟩,⟨⟨Z181,Z3847,Z181,Z181⟩,⟨(R u86 Z1126 86),Z6156,(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z2021,Z2789⟩,⟨⟨Z365,(R (R Z5001 u27 27) u91 91),Z365,Z365⟩,⟨(R Z1330 u30 30),(R Z6596 u30 30),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2203,(R Z2993 u124 124)⟩,⟨⟨(R Z587 u16 16),(R (R Z5405 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1546,(R (R Z7295 u16 16) u88 88),Z1546,Z1546⟩,(R u45 (R u14 Z2336 14) 45),Z3319⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z958 u17 17) u23 23) u27 27),(R (R Z5857 u60 60) u124 124),(R (R (R Z958 u17 17) u23 23) u27 27),(R (R (R Z958 u17 17) u23 23) u27 27)⟩,Z1877,Z2647⟩,⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1186 87),(R Z6276 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,Z2056,(R u87 Z2829 87)⟩,⟨⟨(R Z402 u88 88),Z5207,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1349,Z6758,Z1349,Z1349⟩,(R u107 Z2228 107),(R u109 Z3137 109)⟩,⟨⟨Z613,(R (R Z5629 u60 60) u124 124),Z613,Z613⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z7362 u16 16) u30 30),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,(R u109 (R u107 Z2409 107) 109),Z3385⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨Z999,(R Z5984 u88 88),Z999,Z999⟩,(R u109 Z1924 109),(R u49 Z2682 49)⟩,⟨⟨Z277,(R (R Z4848 u27 27) u91 91),Z277,Z277⟩,⟨Z1220,Z6372,Z1220,Z1220⟩,Z2078,Z2867⟩,⟨⟨(R u14 Z472 14),(R (R Z5289 u60 60) u124 124),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R (R Z1435 u27 27) u60 60),Z6833,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,(R u43 Z2251 43),(R u128 Z3197 128)⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z5664 u27 27) u91 91),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7444 u30 30),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2495 49),Z3460⟩⟩,⟨⟨⟨Z146,Z3767,Z146,Z146⟩,⟨(R Z1037 u88 88),(R Z6056 u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z1975,Z2748⟩,⟨⟨(R u87 Z332 87),Z4928,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1301 u81 81) u91 91),(R Z6472 u88 88),(R (R Z1301 u81 81) u91 91),(R (R Z1301 u81 81) u91 91)⟩,Z2095,Z2946⟩,⟨⟨(R Z511 u78 78),(R (R (R (R Z5360 u27 27) u60 60) u91 91) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1488 u30 30),(R Z6977 u88 88),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u109 Z2316 109),(R u128 Z3294 128)⟩,⟨⟨Z776,(R (R Z5701 u27 27) u91 91),Z776,Z776⟩,⟨Z1770,(R Z7688 u30 30),Z1770,Z1770⟩,(R u49 Z2528 49),Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3614,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z905 u17 17) u22 22),(R (R Z5811 u60 60) u124 124),(R (R Z905 u17 17) u22 22),(R (R Z905 u17 17) u22 22)⟩,Z1849,(R u49 Z2587 49)⟩,⟨⟨Z186,Z3868,Z186,Z186⟩,⟨(R u86 Z1130 86),(R Z6200 u30 30),(R u86 Z1130 86),(R u86 Z1130 86)⟩,Z2043,Z2801⟩,⟨⟨(R Z375 u16 16),(R (R Z5039 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1337,Z6656,Z1337,Z1337⟩,(R u43 Z2212 43),(R Z2998 u124 124)⟩,⟨⟨(R Z591 u16 16),(R (R Z5587 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1552,(R (R Z7308 u16 16) u88 88),Z1552,Z1552⟩,(R u109 Z2356 109),Z3326⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z969 87),(R (R Z5866 u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,Z1885,Z2661⟩,⟨⟨(R u65 Z225 65),(R (R Z4772 u27 27) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1190 87),Z6300,(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2060,Z2834⟩,⟨⟨Z406,Z5240,Z406,Z406⟩,⟨Z1353,(R Z6774 u16 16),Z1353,Z1353⟩,(R u107 Z2236 107),(R u109 Z3145 109)⟩,⟨⟨Z617,(R (R Z5640 u60 60) u124 124),Z617,Z617⟩,⟨(R u87 Z1606 87),(R (R Z7368 u16 16) u30 30),(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2435,Z3417⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1004,Z6000,Z1004,Z1004⟩,Z1947,(R u49 Z2694 49)⟩,⟨⟨(R u86 Z289 86),Z4872,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z6404 u88 88),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,Z2083,(R u128 Z2877 128)⟩,⟨⟨Z483,(R (R Z5300 u60 60) u124 124),Z483,Z483⟩,⟨Z1451,(R Z6854 u30 30),Z1451,Z1451⟩,(R u107 Z2273 107),Z3211⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z5670 u27 27) u91 91),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R u128 Z1658 128),(R Z7502 u88 88),(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2507 113),Z3465⟩⟩,⟨⟨⟨Z161,Z3794,Z161,Z161⟩,⟨Z1042,Z6092,Z1042,Z1042⟩,Z1986,(R u86 Z2764 86)⟩,⟨⟨(R u87 Z336 87),(R (R Z4940 u27 27) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1306 u81 81) u91 91),Z6520,(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,Z2100,Z2965⟩,⟨⟨(R u43 Z521 43),Z5366,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1493,(R Z7173 u16 16),Z1493,Z1493⟩,(R u109 Z2321 109),(R u128 Z3304 128)⟩,⟨⟨Z811,(R (R Z5707 u27 27) u91 91),Z811,Z811⟩,⟨Z1775,(R Z7736 u30 30),Z1775,Z1775⟩,(R u49 Z2532 49),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z920 86),Z5819,(R u86 Z920 86),(R u86 Z920 86)⟩,Z1858,(R u113 Z2604 113)⟩,⟨⟨Z190,Z3876,Z190,Z190⟩,⟨(R u86 Z1140 86),(R Z6240 u16 16),(R u86 Z1140 86),(R u86 Z1140 86)⟩,Z2048,Z2815⟩,⟨⟨Z381,(R (R Z5054 u60 60) u124 124),Z381,Z381⟩,⟨Z1341,Z6692,Z1341,Z1341⟩,(R u43 Z2218 43),(R u107 Z3042 107)⟩,⟨⟨Z599,(R (R Z5593 u27 27) u91 91),Z599,Z599⟩,⟨(R u86 Z1563 86),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u86 Z1563 86),(R u86 Z1563 86)⟩,(R u109 Z2361 109),Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R (R Z5872 u60 60) u124 124),Z990,Z990⟩,Z1889,Z2670⟩,⟨⟨(R u65 Z239 65),Z4792,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1194 87),Z6320,(R u87 Z1194 87),(R u87 Z1194 87)⟩,Z2064,Z2846⟩,⟨⟨(R u65 Z440 65),(R (R Z5253 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,Z6788,Z1357,Z1357⟩,(R u107 Z2240 107),Z3153⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z5651 u60 60) u124 124),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u87 Z1613 87),(R Z7388 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R (R Z2460 u16 16) u64 64),Z3434⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1008,Z6016,Z1008,Z1008⟩,Z1955,(R u113 Z2713 113)⟩,⟨⟨Z305,Z4885,Z305,Z305⟩,⟨(R (R Z1275 u17 17) u27 27),Z6432,(R (R Z1275 u17 17) u27 27),(R (R Z1275 u17 17) u27 27)⟩,Z2087,(R Z2889 u88 88)⟩,⟨⟨Z499,(R (R Z5310 u60 60) u124 124),Z499,Z499⟩,⟨(R (R Z1462 u91 91) u124 124),Z6870,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u45 Z2300 45),(R Z3236 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z5684 u27 27) u60 60) u91 91) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u128 Z1670 128),(R Z7567 u88 88),(R u128 Z1670 128),(R u128 Z1670 128)⟩,(R u113 Z2515 113),Z3491⟩⟩,⟨⟨⟨Z172,Z3813,Z172,Z172⟩,⟨(R (R Z1067 u17 17) u22 22),Z6116,(R (R Z1067 u17 17) u22 22),(R (R Z1067 u17 17) u22 22)⟩,Z1992,(R u86 Z2773 86)⟩,⟨⟨(R u87 Z345 87),(R (R Z4991 u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1311,Z6556,Z1311,Z1311⟩,(R u109 (R u107 Z2141 107) 109),Z2971⟩,⟨⟨(R u107 Z545 107),Z5382,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1498,(R Z7193 u30 30),Z1498,Z1498⟩,(R u109 Z2327 109),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z821,(R (R Z5744 u60 60) u124 124),Z821,Z821⟩,⟨(R Z1782 u97 97),(R Z7770 u30 30),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u113 Z2552 113),Z3557⟩⟩⟩,⟨⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨(R u86 Z926 86),(R (R Z5844 u60 60) u124 124),(R u86 Z926 86),(R u86 Z926 86)⟩,Z1866,(R u113 Z2614 113)⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨(R (R u86 Z1144 86) u88 88),(R Z6261 u16 16),(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,Z2052,Z2821⟩,⟨⟨Z392,Z5198,Z392,Z392⟩,⟨Z1345,Z6725,Z1345,Z1345⟩,(R u43 Z2224 43),(R u45 Z3113 45)⟩,⟨⟨Z608,(R (R Z5605 u60 60) u124 124),Z608,Z608⟩,⟨Z1576,(R (R Z7344 u16 16) u30 30),Z1576,Z1576⟩,(R u45 (R u43 Z2383 43) 45),Z3372⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z994,(R Z5968 u16 16),Z994,Z994⟩,(R u45 Z1899 45),(R Z2678 u124 124)⟩,⟨⟨(R u14 Z258 14),(R (R Z4838 u27 27) u91 91),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R u87 Z1198 87) u88 88),Z6340,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,Z2068,Z2859⟩,⟨⟨Z459,(R (R Z5265 u60 60) u124 124),Z459,Z459⟩,⟨Z1425,Z6812,Z1425,Z1425⟩,(R u43 Z2244 43),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R Z5658 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1625,Z7406,Z1625,Z1625⟩,Z2483,Z3454⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,Z6036,Z1025,Z1025⟩,Z1965,Z2731⟩,⟨⟨(R Z323 u23 23),(R (R Z4902 u60 60) u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1280 u17 17) u27 27),(R Z6456 u88 88),(R (R Z1280 u17 17) u27 27),(R (R Z1280 u17 17) u27 27)⟩,Z2091,(R u113 Z2928 113)⟩,⟨⟨(R Z506 u78 78),(R (R Z5355 u27 27) u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1477,(R (R Z6923 u16 16) u30 30),Z1477,Z1477⟩,(R u45 Z2311 45),(R u128 Z3242 128)⟩,⟨⟨Z772,(R (R Z5691 u27 27) u91 91),Z772,Z772⟩,⟨(R Z1754 u33 33),(R Z7647 u88 88),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2524 49),Z3498⟩⟩,⟨⟨⟨Z176,Z3827,Z176,Z176⟩,⟨(R u86 Z1076 86),(R Z6136 u30 30),(R u86 Z1076 86),(R u86 Z1076 86)⟩,Z2006,(R u86 Z2779 86)⟩,⟨⟨Z354,(R (R Z4996 u27 27) u91 91),Z354,Z354⟩,⟨Z1321,(R Z6584 u30 30),Z1321,Z1321⟩,Z2178,Z2989⟩,⟨⟨(R Z559 u91 91),(R (R Z5394 u60 60) u124 124),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1515,Z7251,Z1515,Z1515⟩,(R u45 Z2332 45),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R Z825 u78 78),(R (R Z5751 u60 60) u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,(R u43 Z1804 43),(R u113 Z2556 113),Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3606,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,Z5797,Z883,Z883⟩,(R u107 Z1828 107),(R u49 Z2577 49)⟩,⟨⟨Z183,Z3854,Z183,Z183⟩,⟨(R u86 Z1127 86),Z6160,(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z2022,Z2792⟩,⟨⟨Z366,(R (R Z5009 u60 60) u124 124),Z366,Z366⟩,⟨Z1334,Z6612,Z1334,Z1334⟩,Z2204,(R Z2994 u124 124)⟩,⟨⟨(R Z588 u16 16),(R (R Z5409 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u86 Z1547 86),(R (R Z7298 u16 16) u30 30),(R u86 Z1547 86),(R u86 Z1547 86)⟩,(R u45 Z2337 45),Z3320⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z959 u17 17) u23 23),(R (R Z5860 u60 60) u124 124),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,Z1879,(R Z2650 u60 60)⟩,⟨⟨(R u1 Z211 1),Z3886,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1187 87),(R Z6280 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2057,(R u87 Z2831 87)⟩,⟨⟨(R Z403 u88 88),(R (R Z5235 u27 27) u91 91),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1350,(R (R Z6767 u16 16) u88 88),Z1350,Z1350⟩,(R u107 Z2229 107),(R u109 Z3139 109)⟩,⟨⟨Z614,Z5631,Z614,Z614⟩,⟨(R u87 Z1600 87),(R (R Z7364 u16 16) u30 30),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u109 (R u107 Z2419 107) 109),Z3393⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1000,Z5988,Z1000,Z1000⟩,(R u109 Z1925 109),(R u49 Z2687 49)⟩,⟨⟨(R u86 Z283 86),(R (R Z4856 u60 60) u124 124),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1221,Z6380,Z1221,Z1221⟩,Z2079,(R u128 Z2868 128)⟩,⟨⟨Z475,Z5290,Z475,Z475⟩,⟨(R (R Z1437 u27 27) u60 60),(R Z6839 u30 30),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,(R u107 Z2269 107),Z3201⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5665 u27 27) u91 91),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1652,Z7447,Z1652,Z1652⟩,(R u49 Z2499 49),Z3462⟩⟩,⟨⟨⟨Z158,Z3769,Z158,Z158⟩,⟨(R Z1038 u88 88),(R Z6068 u30 30),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z1976,Z2751⟩,⟨⟨Z333,(R (R Z4934 u60 60) u124 124),Z333,Z333⟩,⟨(R (R Z1302 u81 81) u91 91),(R Z6476 u88 88),(R (R Z1302 u81 81) u91 91),(R (R Z1302 u81 81) u91 91)⟩,Z2096,Z2952⟩,⟨⟨Z512,(R (R Z5361 u27 27) u91 91),Z512,Z512⟩,⟨(R Z1489 u30 30),(R Z6980 u88 88),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2317 109),(R u128 Z3298 128)⟩,⟨⟨Z808,(R (R (R (R Z5702 u27 27) u60 60) u91 91) u124 124),Z808,Z808⟩,⟨Z1771,(R Z7733 u30 30),Z1771,Z1771⟩,(R u49 Z2529 49),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z906 u17 17) u22 22),(R (R Z5814 u60 60) u124 124),(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,Z1850,(R u49 Z2588 49)⟩,⟨⟨Z187,Z3873,Z187,Z187⟩,⟨(R u86 Z1131 86),Z6216,(R u86 Z1131 86),(R u86 Z1131 86)⟩,Z2044,Z2804⟩,⟨⟨(R Z378 u16 16),(R (R Z5044 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1338,Z6660,Z1338,Z1338⟩,(R u43 Z2213 43),(R u43 Z3011 43)⟩,⟨⟨Z592,(R (R Z5588 u27 27) u91 91),Z592,Z592⟩,⟨(R u86 Z1554 86),(R (R Z7311 u16 16) u30 30),(R u86 Z1554 86),(R u86 Z1554 86)⟩,(R u109 Z2357 109),Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z981 87),(R (R Z5867 u60 60) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,Z1886,Z2664⟩,⟨⟨(R u65 Z226 65),(R (R Z4781 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1191 87),(R Z6304 u88 88),(R u87 Z1191 87),(R u87 Z1191 87)⟩,Z2061,Z2840⟩,⟨⟨(R u1 Z414 1),(R (R Z5244 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1354,Z6779,Z1354,Z1354⟩,(R u107 Z2237 107),(R u109 Z3147 109)⟩,⟨⟨Z618,(R (R Z5644 u60 60) u124 124),Z618,Z618⟩,⟨(R u87 Z1607 87),(R Z7371 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R Z2457 u16 16),Z3418⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,Z6006,Z1005,Z1005⟩,Z1949,(R u49 Z2700 49)⟩,⟨⟨(R u86 Z292 86),(R (R Z4873 u60 60) u124 124),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z6416 u30 30),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,Z2084,Z2878⟩,⟨⟨Z488,(R (R Z5304 u60 60) u124 124),Z488,Z488⟩,⟨Z1453,Z6857,Z1453,Z1453⟩,(R u107 Z2275 107),(R Z3232 u64 64)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z5671 u27 27) u91 91),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u128 Z1661 128),(R Z7507 u88 88),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u113 Z2508 113),Z3467⟩⟩,⟨⟨⟨Z162,Z3800,Z162,Z162⟩,⟨(R (R (R Z1063 u17 17) u22 22) u23 23),Z6096,(R (R (R Z1063 u17 17) u22 22) u23 23),(R (R (R Z1063 u17 17) u22 22) u23 23)⟩,Z1988,(R u86 Z2769 86)⟩,⟨⟨(R u87 Z340 87),(R (R Z4949 u60 60) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1307,(R Z6536 u30 30),Z1307,Z1307⟩,(R u45 (R u43 Z2103 43) 45),Z2966⟩,⟨⟨(R u43 Z525 43),(R (R Z5370 u60 60) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1495,(R (R Z7176 u16 16) u88 88),Z1495,Z1495⟩,(R u109 Z2323 109),(R u128 Z3305 128)⟩,⟨⟨Z812,(R (R Z5729 u60 60) u124 124),Z812,Z812⟩,⟨(R Z1778 u97 97),(R Z7739 u30 30),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2549 113),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z921 86),(R (R Z5829 u60 60) u124 124),(R u86 Z921 86),(R u86 Z921 86)⟩,Z1859,(R u113 Z2605 113)⟩,⟨⟨Z191,Z3877,Z191,Z191⟩,⟨(R u86 Z1141 86),(R Z6244 u16 16),(R u86 Z1141 86),(R u86 Z1141 86)⟩,Z2049,(R u87 Z2817 87)⟩,⟨⟨Z383,(R (R Z5055 u60 60) u124 124),Z383,Z383⟩,⟨Z1342,Z6696,Z1342,Z1342⟩,(R u43 Z2221 43),(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z602,(R (R (R (R Z5595 u27 27) u60 60) u91 91) u124 124),Z602,Z602⟩,⟨(R Z1568 u78 78),(R (R Z7337 u16 16) u88 88),(R Z1568 u78 78),(R Z1568 u78 78)⟩,(R u109 Z2363 109),Z3353⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z991,Z5956,Z991,Z991⟩,Z1890,Z2673⟩,⟨⟨Z244,Z4794,Z244,Z244⟩,⟨(R (R u87 Z1195 87) u88 88),Z6328,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,Z2065,Z2847⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5255 u27 27) u60 60) u91 91) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,(R Z6794 u88 88),Z1359,Z1359⟩,(R u107 Z2241 107),Z3158⟩,⟨⟨(R u45 Z634 45),(R (R Z5653 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1614,(R Z7393 u16 16),Z1614,Z1614⟩,(R u128 Z2477 128),Z3439⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1017,Z6020,Z1017,Z1017⟩,Z1959,(R u113 Z2714 113)⟩,⟨⟨Z309,(R (R Z4886 u60 60) u124 124),Z309,Z309⟩,⟨(R (R Z1276 u17 17) u27 27),Z6436,(R (R Z1276 u17 17) u27 27),(R (R Z1276 u17 17) u27 27)⟩,Z2088,Z2893⟩,⟨⟨Z500,(R (R Z5311 u60 60) u124 124),Z500,Z500⟩,⟨(R (R Z1463 u91 91) u124 124),Z6871,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u45 Z2301 45),Z3237⟩,⟨⟨(R Z748 u16 16),(R (R Z5686 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1672 u88 88),Z7591,(R Z1672 u88 88),(R Z1672 u88 88)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3493⟩⟩,⟨⟨⟨Z173,Z3817,Z173,Z173⟩,⟨(R u87 (R u86 Z1070 86) 87),(R Z6124 u88 88),(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,Z1993,(R u86 Z2775 86)⟩,⟨⟨(R u87 Z346 87),(R (R Z4992 u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1315,(R Z6572 u30 30),Z1315,Z1315⟩,Z2155,Z2978⟩,⟨⟨(R u107 Z547 107),Z5383,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1499,(R (R Z7229 u30 30) u88 88),Z1499,Z1499⟩,(R u109 Z2328 109),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z822,(R (R Z5747 u60 60) u124 124),Z822,Z822⟩,⟨Z1784,(R Z7774 u30 30),Z1784,Z1784⟩,(R u113 Z2553 113),Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3637,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z927 86),(R (R Z5847 u60 60) u124 124),(R u86 Z927 86),(R u86 Z927 86)⟩,Z1869,(R u113 Z2616 113)⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u86 Z1145 86) u88 88),(R Z6264 u16 16),(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,Z2053,(R u87 Z2822 87)⟩,⟨⟨Z394,Z5199,Z394,Z394⟩,⟨Z1346,Z6726,Z1346,Z1346⟩,(R u43 Z2225 43),(R u45 Z3115 45)⟩,⟨⟨Z609,Z5607,Z609,Z609⟩,⟨Z1582,(R (R Z7353 u16 16) u30 30),Z1582,Z1582⟩,(R u45 (R u43 Z2393 43) 45),Z3375⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z995,Z5972,Z995,Z995⟩,(R u45 Z1905 45),(R Z2679 u124 124)⟩,⟨⟨(R u14 Z262 14),(R (R Z4844 u27 27) u91 91),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z6356 u88 88),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,Z2069,(R Z2861 u64 64)⟩,⟨⟨(R u14 Z460 14),Z5266,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1427,(R (R Z6820 u30 30) u88 88),Z1427,Z1427⟩,(R u43 Z2246 43),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R (R (R Z5660 u27 27) u60 60) u91 91) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1630,(R Z7424 u88 88),Z1630,Z1630⟩,(R u49 Z2490 49),Z3455⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,(R Z6040 u16 16),Z1030,Z1030⟩,Z1967,Z2734⟩,⟨⟨Z328,Z4921,Z328,Z328⟩,⟨Z1286,(R (R Z6460 u30 30) u88 88),Z1286,Z1286⟩,Z2092,(R u113 Z2934 113)⟩,⟨⟨(R Z507 u78 78),(R (R Z5356 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1478,(R Z6947 u88 88),Z1478,Z1478⟩,(R u45 Z2312 45),Z3263⟩,⟨⟨Z773,(R (R (R (R Z5695 u27 27) u60 60) u91 91) u124 124),Z773,Z773⟩,⟨(R Z1755 u33 33),(R (R Z7652 u30 30) u88 88),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u49 Z2525 49),Z3500⟩⟩,⟨⟨⟨Z177,Z3829,Z177,Z177⟩,⟨(R u86 Z1077 86),Z6140,(R u86 Z1077 86),(R u86 Z1077 86)⟩,Z2017,(R u86 Z2780 86)⟩,⟨⟨Z356,(R (R Z4997 u27 27) u91 91),Z356,Z356⟩,⟨Z1322,(R Z6588 u30 30),Z1322,Z1322⟩,Z2199,Z2990⟩,⟨⟨Z565,Z5398,Z565,Z565⟩,⟨Z1516,Z7255,Z1516,Z1516⟩,(R u45 (R u14 Z2333 14) 45),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R Z826 u78 78),Z5752,(R Z826 u78 78),(R Z826 u78 78)⟩,(R u107 Z1815 107),(R u113 Z2557 113),Z3583⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22986 ok22986)
