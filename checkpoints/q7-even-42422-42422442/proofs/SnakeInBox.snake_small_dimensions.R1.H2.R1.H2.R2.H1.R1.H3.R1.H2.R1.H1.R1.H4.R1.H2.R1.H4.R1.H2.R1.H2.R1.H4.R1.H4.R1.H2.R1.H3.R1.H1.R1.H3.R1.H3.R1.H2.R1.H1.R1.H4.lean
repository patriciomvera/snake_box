import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s26801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 1008908577555300380) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 950356288330924052) (lf 141300197695665) (lf 141300197695665)) (node (lf 2089183) (lf 1098971778305130538) (lf 2089183) (lf 2089183))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731369614) (lf 9371900839435329765406) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8560262142083443769540) (lf 1004403883784994864) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 8707718976887310499876) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190542357) (lf 13087522846) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296319140) (lf 139650057355316) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 62128917192777) (lf 6789194527430081380360) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 9003056039848619868208) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080612379) (lf 864774695634042904) (lf 2080612379) (lf 2080612379)) (node (lf 138001528610987) (lf 8855365006862502707272) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826967) (lf 7674701295563557027852) (lf 1826967) (lf 1826967)) (lf 1693418338862825560))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 13690830876) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 114359947386960) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 1062950677867495480) (lf 843877) (lf 843877))) (node (node (lf 43432789794827) (lf 3482023) (lf 43432789794827) (lf 43432789794827)) (node (lf 92487031319406406334308386) (lf 1080963973643681832) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 59928820162573) (lf 1062965522885083192) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461640) (lf 1153018272770555942) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 954846693886673028) (lf 13087703092) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091751) (lf 116560447045686) (lf 105015777091751) (lf 105015777091751)) (node (lf 16174948557) (lf 9003056017858387312648) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363537) (lf 9003074058645175894072) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10551960982613777399830) (lf 98966247473176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362510365) (lf 9371900865823608832078) (lf 4362510365) (lf 4362510365)) (node (lf 15101272277) (lf 738678309751390228) (lf 15101272277) (lf 15101272277)) (lf 69827243663423))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (node (lf 401445) (lf 900806791724859422) (lf 401445) (lf 401445)) (node (lf 8412670170696942895236) (lf 1004403882979688484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 1099008062188847212) (lf 1990819) (lf 1990819))) (node (node (lf 14026924173) (lf 3359103) (lf 14026924173) (lf 14026924173)) (node (lf 1482805) (lf 927851479636181032) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 140753864745076) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 8707691958588081111082) (lf 1941613) (lf 1941613))) (node (node (lf 12282159251) (lf 13087801408) (lf 12282159251) (lf 12282159251)) (node (lf 4362543159) (lf 109963645616186) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632900) (lf 6493992581253686394892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445818464106941382832)) (node (node (lf 15100813471) (lf 9371900836136794882072) (lf 15100813471) (lf 15100813471)) (node (lf 12953575611) (lf 1004399483054063624) (lf 12953575611) (lf 12953575611)) (node (lf 1827037) (lf 6789194534027151147028) (lf 1827037) (lf 1827037)) (lf 141304358772929))) (node (node (node (lf 11208417415) (lf 3391829) (lf 11208417415) (lf 11208417415)) (node (lf 16040468647) (lf 8855274911780210950174) (lf 16040468647) (lf 16040468647)) (node (lf 44535120437257) (lf 1004399485335765034) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 6789194542823244169252) (lf 15638241445) (lf 15638241445))) (node (node (lf 936845489046913160) (lf 10201096216) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 64325255864341) (lf 17046683688) (lf 64325255864341) (lf 64325255864341)) (node (lf 131405532684431) (lf 6272631650169745866760) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735787) (lf 9002839867066505691184) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88520954912905) (lf 1080980471888609364) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288703129) (lf 8265069192104676802624) (lf 106115288703129) (lf 106115288703129)) (node (lf 680007) (lf 9002776796880513089548) (lf 680007) (lf 680007)) (lf 134706416615604)) (node (node (lf 3557105701) (lf 131948911853596) (lf 3557105701) (lf 3557105701)) (node (lf 17114325175) (lf 1004407179904008204) (lf 17114325175) (lf 17114325175)) (node (lf 6510321749) (lf 792723705108496420) (lf 6510321749) (lf 6510321749)) (lf 3178761)))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 918839882200645660) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231119024) (lf 140752454844436) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12986944728738600517712) (lf 882802294725836848) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476770955) (lf 3539297) (lf 11476770955) (lf 11476770955)) (node (lf 4362477609) (lf 139648580960286) (lf 4362477609) (lf 4362477609)) (node (lf 8560262142083443769480) (lf 1004417077924724784) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 8707800041680603316260) (lf 16040911015) (lf 16040911015))) (node (node (lf 83417800140907063963435012) (lf 113260637044776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 1153018270757289992) (lf 14027448525) (lf 14027448525)) (node (lf 62129722695729) (lf 1153051258790969392) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3959676955) (lf 6715326495137909162008) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078634) (lf 131954818023496) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076798002143725928598) (lf 8707908114877520871436) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1693417238545760312))) (node (node (node (lf 2483101701) (lf 3506487) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 1144027563506122780) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 129756533358700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1044939577892864062) (lf 1925349) (lf 1925349))) (node (node (lf 1171595) (lf 3309941) (lf 1171595) (lf 1171595)) (node (lf 100617462112403) (lf 954865381221548072) (lf 100617462112403) (lf 100617462112403)) (node (lf 100344827939109294114947084) (lf 1062965523690389572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957033582792) (lf 8707908129171172032550) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 954862087250813060) (lf 1080971125167358006) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015642841255) (lf 131953610063926) (lf 105015642841255) (lf 105015642841255)) (node (lf 16175079633) (lf 6272559594774731063308) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856721) (lf 1153052359644790852) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88521357615247) (lf 102264782405656) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356244535) (lf 139651802185806) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272217) (lf 801728704534691860) (lf 15101272217) (lf 15101272217)) (lf 14093884494345342271550))) (node (node (node (lf 13221666949) (lf 3408201) (lf 13221666949) (lf 13221666949)) (node (lf 892977) (lf 10603528222) (lf 892977) (lf 892977)) (node (lf 13893181639) (lf 1044957720103157796) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 6789149506826970382372) (lf 7852597349) (lf 7852597349))) (node (node (lf 10805682313) (lf 3473791) (lf 10805682313) (lf 10805682313)) (node (lf 64325255864371) (lf 13422362664) (lf 64325255864371) (lf 64325255864371)) (node (lf 8117504253868195217548) (lf 7674476113383164837896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 8781713122063677227050) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 6715326495144419672198) (lf 1008916280780783688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543157) (lf 9371873833230728282170) (lf 4362543157) (lf 4362543157)) (node (lf 134705007239381) (lf 9002749775282748817420) (lf 134705007239381) (lf 134705007239381)) (lf 16846332147)) (node (node (lf 123708011454617) (lf 86864103194652) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691372703) (lf 950340894631034892) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810587) (lf 1153018271562596372) (lf 1810587) (lf 1810587)) (lf 141304291655872))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819194023) (lf 7527136360068471586846) (lf 12819194023) (lf 12819194023)) (node (lf 99135164195684672269221896) (lf 1004407181917274154) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 8560081973902582349860) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 98966985670684) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 105565196386356) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125265038) (lf 8707601867903835865096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 1153025970023153712) (lf 16175194343) (lf 16175194343))) (node (node (lf 119307280490633) (lf 1144030866671910996) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565532881048) (lf 116561118134336) (lf 105565532881048) (lf 105565532881048)) (node (lf 974871) (lf 7010555458514021908492) (lf 974871) (lf 974871)) (lf 2023543)) (node (node (lf 125356406513826) (lf 864790088797028380) (lf 125356406513826) (lf 125356406513826)) (node (lf 1581121) (lf 1004417075508805644) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 1044925284241702948) (lf 6241820701) (lf 6241820701)) (lf 3211535)))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 1144019866924613660) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027619828400288) (lf 116009886548010) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123709622460577) (lf 1071953479075741744) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624500363) (lf 3211625) (lf 13624500363) (lf 13624500363)) (node (lf 1369155863667154984) (lf 1008905279020367912) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 13893214411) (lf 1071979318672736304) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 8781713118765142343716) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 131954482479144) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680295) (lf 7822284278442500816950) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353743) (lf 1153022668803866632) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488242360368) (lf 9003074055346641010738) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550627475) (lf 86871619387416) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 113263388508236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 729173) (lf 6493992582353198022670) (lf 729173) (lf 729173)) (lf 8523833403))) (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (node (lf 15772115115) (lf 15033171996) (lf 15772115115) (lf 15772115115)) (node (lf 112713432342661) (lf 134155385176180) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1062957274937262148) (lf 1925351) (lf 1925351))) (node (node (lf 13892706439) (lf 3424633) (lf 13892706439) (lf 13892706439)) (node (lf 133602810945683) (lf 900825483422728232) (lf 133602810945683) (lf 133602810945683)) (node (lf 112713566560397) (lf 140751447679056) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 7010555475006696325162) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691192343) (lf 954870335869190202) (lf 3691192343) (lf 3691192343)) (node (lf 9076626847213796245654) (lf 8265006138411358617658) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679955) (lf 8707529812508821061644) (lf 679955) (lf 679955)) (node (lf 132507057660081) (lf 1153049061915164752) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8191210140627843104918) (lf 7822320290746845429784) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956087) (lf 139652204838996) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007709) (lf 1062937482922655764) (lf 1007709) (lf 1007709)) (lf 141304358953199))) (node (node (node (lf 2617319431) (lf 3375437) (lf 2617319431) (lf 2617319431)) (node (lf 7315169293) (lf 7084369466302363254814) (lf 7315169293) (lf 7315169293)) (node (lf 13893165191) (lf 140751649669156) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 6494019616045590200356) (lf 7315693637) (lf 7315693637))) (node (node (lf 14027071629) (lf 107214597963811) (lf 14027071629) (lf 14027071629)) (node (lf 29140480991253) (lf 1008919572671741992) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898083468) (lf 7674512142180183867400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994218402152652) (lf 8707664940288851722288) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10330428896601853558792) (lf 954875284275494988) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 123157785346106) (lf 35737953443865) (lf 35737953443865)) (node (lf 134704470204565) (lf 8707610877302113878028) (lf 134704470204565) (lf 134704470204565)) (lf 2007157)) (node (node (lf 319523) (lf 954849988058529820) (lf 319523) (lf 319523)) (node (lf 140200686117023) (lf 1004392886252634124) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728715) (lf 1153019371074240532) (lf 1728715) (lf 1728715)) (lf 3187075))) (node (node (node (lf 79791760605869319544422404) (lf 3539287) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040583339) (lf 105563719991326) (lf 16040583339) (lf 16040583339)) (node (lf 128106595147973) (lf 1044951123436044330) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 1153018272636338212) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013707411) (lf 131954482479132) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 109963242962996) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412365) (lf 6789149491433807593480) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718443) (lf 1153029268558086192) (lf 17114718443) (lf 17114718443))) (node (node (lf 119309428007049) (lf 1144037463741677664) (lf 119309428007049) (lf 119309428007049)) (node (lf 8254906427) (lf 131954281152576) (lf 8254906427) (lf 8254906427)) (node (lf 1777863) (lf 8707655913298387664908) (lf 1777863) (lf 1777863)) (lf 17114783987)) (node (node (lf 1368103) (lf 837769590141796380) (lf 1368103) (lf 1368103)) (node (lf 1441187619047669808) (lf 140752454778892) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832804045) (lf 792724804620124198) (lf 14832804045) (lf 14832804045)) (lf 3375385)))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 1080973869248479260) (lf 31339370061861) (lf 31339370061861)) (node (lf 1614019) (lf 122607358967856) (lf 1614019) (lf 1614019)) (node (lf 8302034753247350751392) (lf 1098976176351641650) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13758472331) (lf 3285391) (lf 13758472331) (lf 13758472331)) (node (lf 16174817457) (lf 837769590141796392) (lf 16174817457) (lf 16174817457)) (node (lf 1679437) (lf 140752455073840) (lf 1679437) (lf 1679437)) (node (lf 7047028777) (lf 6494019617145101828134) (lf 7047028777) (lf 7047028777))) (node (node (lf 117108257235077) (lf 837768497676632116) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091763) (lf 9371810780636921724982) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178579145) (lf 8707800026287440527368) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 8707800052675719594040) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10478164980977407000588) (lf 954846689523728408) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 483381) (lf 131955086458956) (lf 483381) (lf 483381)) (node (lf 6510288921) (lf 6789194530728616263694) (lf 6510288921) (lf 6510288921)) (lf 16846315707))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 352293) (lf 810734797835272222) (lf 352293) (lf 352293)) (node (lf 117111747289221) (lf 950352990869733412) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1098992669026058320) (lf 1990891) (lf 1990891))) (node (node (lf 13892837519) (lf 3539321) (lf 13892837519) (lf 13892837519)) (node (lf 8929061901273753084066) (lf 1008911876090232872) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130306960662733) (lf 1099008065611399276) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943787) (lf 8707655929791062081578) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671562903) (lf 13087752250) (lf 10671562903) (lf 10671562903)) (node (lf 31339772813337) (lf 7600959380553625829434) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728659) (lf 765699906978791436) (lf 1728659) (lf 1728659)) (node (lf 141303419117745) (lf 1153052360450097232) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805829785) (lf 113259898847256) (lf 10805829785) (lf 10805829785)) (node (lf 69823216705567) (lf 122606285029384) (lf 69823216705567) (lf 69823216705567)) (node (lf 679963) (lf 9002749779680795328532) (lf 679963) (lf 679963)) (lf 9445881518900173848766))) (node (node (node (lf 11208302727) (lf 3408207) (lf 11208302727) (lf 11208302727)) (node (lf 11879669903) (lf 7084387480700872769566) (lf 11879669903) (lf 11879669903)) (node (lf 40136939708425) (lf 1004403883113906214) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 8707628904894762926116) (lf 6778560549) (lf 6778560549))) (node (node (lf 14027202697) (lf 954870333587488792) (lf 14027202697) (lf 14027202697)) (node (lf 3825639445) (lf 15033172008) (lf 3825639445) (lf 3825639445)) (node (lf 61028197523471) (lf 936836692550746120) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 7674674293757002055728) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560988168) (lf 13826023502) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94298575369917379513745432) (lf 7600959383852160712768) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9002984002601856041108) (lf 7010528436916257636364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13724904574675183108148)) (node (node (lf 1368227) (lf 100059182333980) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 950356287794053132) (lf 12819325087) (lf 12819325087)) (node (lf 1663131) (lf 8707908119275567382548) (lf 1663131) (lf 1663131)) (lf 3285391))) (node (node (node (lf 10268778629) (lf 3490139) (lf 10268778629) (lf 10268778629)) (node (lf 16040583311) (lf 109961766567966) (lf 16040583311) (lf 16040583311)) (node (lf 128107668906181) (lf 1071979318270083114) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 8560118002699601379364) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 1597468) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 113261777895476) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192783) (lf 1153012773199069192) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 9002947953457562779696) (lf 1974385) (lf 1974385))) (node (node (lf 7969822186296669536392) (lf 83565568294936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911276715) (lf 7822338331533634011208) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023635) (lf 8707664920497642422284) (lf 2023635) (lf 2023635)) (lf 16577781943)) (node (node (lf 88859811120682653817520134) (lf 12214255644) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691323553) (lf 1004399483456716814) (lf 106115691323553) (lf 106115691323553)) (node (lf 1040479) (lf 828755800662409258) (lf 1040479) (lf 1040479)) (lf 3490073))))) (node (node (node (node (node (lf 155655) (lf 3408159) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 12482723868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197695649) (lf 1004399483859370004) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826975) (lf 801737501433020464) (lf 1826975) (lf 1826975))) (node (node (lf 2885804043) (lf 3473761) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176731336846) (lf 123155906297886) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 7969930299079227113608) (lf 1004407182319927344) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 1153025969217847332) (lf 15638257831) (lf 15638257831))) (node (node (lf 46730922074117) (lf 107214597963816) (lf 46730922074117) (lf 46730922074117)) (node (lf 1098979476296319124) (lf 7084387493895012302902) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 114912858317001) (lf 7674638242969750470664) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913457) (lf 1153049059767681072) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3959660571) (lf 1008889885857382424) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 116561655005256) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023623) (lf 8707718963693170966540) (lf 2023623) (lf 2023623)) (lf 1693418338862825528))) (node (node (node (lf 1089541) (lf 3309875) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 1144026463994478620) (lf 57727112224777) (lf 57727112224777)) (node (lf 55530505183301) (lf 122609506451536) (lf 55530505183301) (lf 55530505183301)) (node (lf 942183) (lf 1098979474886524984) (lf 942183) (lf 942183))) (node (node (lf 43432789794823) (lf 3178869) (lf 43432789794823) (lf 43432789794823)) (node (lf 92487031301390908245950482) (lf 12214255656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59928551661581) (lf 140752455139384) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957033582820) (lf 8560118003799113007142) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 954862087250813074) (lf 878307492667850806) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802505339063) (lf 9371900852629469298742) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353737) (lf 1153049057083326472) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363505) (lf 8560226106682844512324) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10551960982613777399822) (lf 7084369463003828371480) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 532509) (lf 8855446074954330406990) (lf 532509) (lf 532509)) (node (lf 14564368585) (lf 747685509006147604) (lf 14564368585) (lf 14564368585)) (lf 14093884496544902529118))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 3288637453) (lf 954849988058611742) (lf 3288637453) (lf 3288637453)) (node (lf 8412670172895966150788) (lf 1004407181514620964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 140753864228980) (lf 1597603) (lf 1597603))) (node (node (lf 10805698697) (lf 3383707) (lf 10805698697) (lf 10805698697)) (node (lf 3825639475) (lf 954873077803057192) (lf 3825639475) (lf 3825639475)) (node (lf 130305886822541) (lf 6124949611188743929864) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722662989) (lf 8707718980185845383210) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10671546503) (lf 1144021520621748288) (lf 10671546503) (lf 10671546503)) (node (lf 31339772715033) (lf 112162668904506) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762089264516544363790356) (lf 6789140486433576091660) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445818463007429755056)) (node (node (lf 123708011454623) (lf 123155503644696) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405471) (lf 1004403881100640264) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810643) (lf 8560081965106489327636) (lf 1810643) (lf 1810643)) (lf 141303419248833))) (node (node (node (lf 13356032135) (lf 3424597) (lf 13356032135) (lf 13356032135)) (node (lf 12819243151) (lf 102265185058846) (lf 12819243151) (lf 12819243151)) (node (lf 57729259970569) (lf 950357389318963242) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 7010555471708161441828) (lf 16443613413) (lf 16443613413))) (node (node (lf 936845490254889100) (lf 13087473688) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 3557072917) (lf 8264961099116549947444) (lf 3557072917) (lf 3557072917)) (node (lf 8781650092566125297862) (lf 6493992579054663139336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 1153022671488221232) (lf 16175194347) (lf 16175194347))) (node (node (lf 101715631349909) (lf 14228676692) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565532897460) (lf 113262583201856) (lf 105565532897460) (lf 105565532897460)) (node (lf 778263) (lf 1153014972490792972) (lf 778263) (lf 778263)) (lf 134706416484532)) (node (node (lf 88255274414891845003001860) (lf 327708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551833759) (lf 882782498349154316) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321741) (lf 801730904363253796) (lf 6510321741) (lf 6510321741)) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 927847081589604380) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231119008) (lf 116009483894820) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585320401457348696) (lf 936845490254381104) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 819754091852234792) (lf 7583703081) (lf 7583703081)) (node (lf 8560262142083443753096) (lf 1044957720908464176) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 1153035864822644772) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980732527781374738436) (lf 116553870237736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638441930803) (lf 9371783759039157452854) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573321) (lf 7674647250169005228040) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722499121) (lf 1153052358302613552) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671579283) (lf 6862900447727854010392) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998078618) (lf 139651399532616) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777753) (lf 9003074034455920082956) (lf 1777753) (lf 1777753)) (lf 2056315))) (node (node (node (lf 4630585349) (lf 3178809) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 1080980466318344220) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 129757338665068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 1062953976402378814) (lf 1990885) (lf 1990885))) (node (node (lf 13892706443) (lf 3252619) (lf 13892706443) (lf 13892706443)) (node (lf 133602945179827) (lf 1008908577555300392) (lf 133602945179827) (lf 133602945179827)) (node (lf 130306155323595) (lf 140752455237700) (lf 130306155323595) (lf 130306155323595)) (node (lf 131957033566408) (lf 1153049059096592422) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 139650191573046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855446076609906966728) (lf 6493920523659648335884) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057856689) (lf 8707908152260916215888) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 105014166282395) (lf 7527136356769936703512) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356244511) (lf 123159530176596) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564270233) (lf 828750302298963988) (lf 14564270233) (lf 14564270233)) (lf 115457101795695841518534718))) (node (node (node (lf 13221798021) (lf 3424585) (lf 13221798021) (lf 13221798021)) (node (lf 7315267597) (lf 1144001175226744862) (lf 7315267597) (lf 7315267597)) (node (lf 15503794375) (lf 1062965521542905892) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 8560036937906308562980) (lf 7047258181) (lf 7047258181))) (node (node (lf 11879424137) (lf 3506559) (lf 11879424137) (lf 11879424137)) (node (lf 3557187621) (lf 1144024264971190312) (lf 3557187621) (lf 3557187621)) (node (lf 8707800064226900869260) (lf 8559919828922833928200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 9003074050948594499626) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1253401) (lf 1080973874818842696) (lf 1253401) (lf 1253401)) (node (lf 31339638497305) (lf 116560715481146) (lf 31339638497305) (lf 31339638497305)) (node (lf 134704738771093) (lf 1153011673955860492) (lf 134704738771093) (lf 134704738771093)) (lf 16443662515)) (node (node (lf 15101075617) (lf 810734797835190300) (lf 15101075617) (lf 15101075617)) (node (lf 140200686117047) (lf 116009215295500) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827019) (lf 6789203541226405904404) (lf 1827019) (lf 1827019)) (lf 1157564758318907584))) (node (node (node (lf 9740061028098481635332) (lf 3424599) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11476983951) (lf 7600923336363444011038) (lf 11476983951) (lf 11476983951)) (node (lf 99135754527523827993837576) (lf 950367284923760682) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547813) (lf 8707655926492527198244) (lf 16443547813) (lf 16443547813))) (node (node (lf 3422724115) (lf 100066497314844) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 7600959377255090946100) (lf 101716973740197) (lf 101716973740197)) (node (lf 8781650092016033906830) (lf 1153011673687425032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 7674728336952530599984) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 101715631349897) (lf 1080987068958376032) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 9371900858127027437632) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 7231916387398939181068) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1040503)) (node (node (lf 125355399856260) (lf 1008905279020367900) (lf 125355399856260) (lf 125355399856260)) (node (lf 4362592313) (lf 1044951121422778380) (lf 4362592313) (lf 4362592313)) (node (lf 6241755165) (lf 1062939682751217700) (lf 6241755165) (lf 6241755165)) (lf 3391763)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 927851479636181020) (lf 31338833174537) (lf 31338833174537)) (node (lf 1597507) (lf 122606956314666) (lf 1597507) (lf 1597507)) (node (lf 141302345441441) (lf 1098975076840013872) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581233) (lf 1080962874132037672) (lf 1581233) (lf 1581233)) (node (lf 15772262603) (lf 1098994319367241776) (lf 15772262603) (lf 15772262603)) (node (lf 7584161865) (lf 1153051257985663012) (lf 7584161865) (lf 7584161865))) (node (node (lf 117108257235091) (lf 1335336) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 8265006136212335362102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206735) (lf 7674701293364533772296) (lf 15101206735) (lf 15101206735)) (node (lf 13577312604388730732592) (lf 1153055656971763762) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627467) (lf 819738698689347608) (lf 12550627467) (lf 12550627467)) (node (lf 4362559541) (lf 116561923440716) (lf 4362559541) (lf 4362559541)) (node (lf 5973385241) (lf 8707601871202370748430) (lf 5973385241) (lf 5973385241)) (lf 17114816755))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 1144037459110920220) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 125908377215173) (lf 17181179987) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 140750643003460) (lf 1990887) (lf 1990887))) (node (node (lf 1302671) (lf 3449251) (lf 1302671) (lf 1302671)) (node (lf 102816619585683) (lf 918839882200645672) (lf 102816619585683) (lf 102816619585683)) (node (lf 130305886871693) (lf 140752455336016) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 7231916403891613597738) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080563219) (lf 12482723875) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651826838) (lf 8855301948771138011194) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1745107) (lf 9002677717688710758412) (lf 1745107) (lf 1745107)) (node (lf 141303419314385) (lf 8781713142954398154832) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 8191210140627843104910) (lf 109961363914776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956063) (lf 131956428636256) (lf 69823350956063) (lf 69823350956063)) (node (lf 761883) (lf 6493992585651732906004) (lf 761883) (lf 761883)) (lf 9445881521099734106334))) (node (node (node (lf 2617368583) (lf 3391821) (lf 2617368583) (lf 2617368583)) (node (lf 892941) (lf 8264961087021922041886) (lf 892941) (lf 892941)) (node (lf 15503777927) (lf 140752454975524) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 6789167521225479897124) (lf 7315693605) (lf 7315693605))) (node (node (lf 14027202701) (lf 878300893584719896) (lf 14027202701) (lf 14027202701)) (node (lf 64324987412517) (lf 13825065000) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028331806791) (lf 738678308946083848) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957302051020) (lf 9002812845468741419056) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 10330573011789929414664) (lf 1080976073842098252) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543145) (lf 9371954898024021098554) (lf 4362543145) (lf 4362543145)) (node (lf 9003002018649834406084) (lf 6494019602851450667020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7852679253)) (node (node (lf 352291) (lf 10603446300) (lf 352291) (lf 352291)) (node (lf 12819325111) (lf 950350790235832332) (lf 12819325111) (lf 12819325111)) (node (lf 2056403) (lf 8707691946493453205524) (lf 2056403) (lf 2056403)) (lf 3195139))) (node (node (node (lf 10268778631) (lf 3359067) (lf 10268778631) (lf 10268778631)) (node (lf 16040419471) (lf 9371810767442782191646) (lf 16040419471) (lf 16040419471)) (node (lf 110514274869385) (lf 1062965521945559082) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 6789203550022498926628) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013723795) (lf 286748) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 8265060178308352278580) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843434573) (lf 7674593206973476683784) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 8560226095687728234544) (lf 17114718439) (lf 17114718439))) (node (node (lf 6789122479188201341064) (lf 16107724912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840811) (lf 9372026958916594040896) (lf 3959840811) (lf 3959840811)) (node (lf 2023641) (lf 9002803818478277361676) (lf 2023641) (lf 2023641)) (lf 16577880247)) (node (node (lf 10846928731713944436742) (lf 864791188308672540) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115691389105) (lf 1004392886386851854) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160135106764) (lf 140748629737510) (lf 123160135106764) (lf 123160135106764)) (lf 3408153)))) (node (node (node (node (lf 1335435) (lf 3309873) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 13422362652) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 122607895838776) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191840) (lf 140749435043890) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13758472325) (lf 3375473) (lf 13758472325) (lf 13758472325)) (node (lf 1466419) (lf 864791188308672552) (lf 1466419) (lf 1466419)) (node (lf 42336231399437) (lf 140752455090226) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807456308923179341512744) (lf 6789194543922755797030) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117110136316053) (lf 1008913530995081268) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957927) (lf 109963377180726) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432137) (lf 8781587002582412951560) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107185) (lf 8707908139066776682552) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302559) (lf 1008889885857480728) (lf 1302559) (lf 1302559)) (node (lf 3959857181) (lf 139651667968076) (lf 3959857181) (lf 3959857181)) (node (lf 729161) (lf 8707655914397899292686) (lf 729161) (lf 729161)) (lf 16846250171))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 352269) (lf 819741997224230942) (lf 352269) (lf 352269)) (node (lf 8412670172896167502018) (lf 1004396186398179364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 140751448309840) (lf 1925315) (lf 1925315))) (node (node (lf 9597722761) (lf 3187075) (lf 9597722761) (lf 9597722761)) (node (lf 8929043885775664726162) (lf 1080969471201902632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510062301325) (lf 140753327874156) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846250155) (lf 8781442906086034505770) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893319) (lf 12885426211) (lf 10268893319) (lf 10268893319)) (node (lf 3825655861) (lf 7822320309438543102010) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 792721504743063564) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014896) (lf 8781713156148537688168) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 106113677910169) (lf 8265096191712208519192) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823216672799) (lf 1004392885984198664) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007691) (lf 1153011674492731412) (lf 1007691) (lf 1007691)) (lf 9408965512754617893054))) (node (node (node (lf 13355786375) (lf 3440975) (lf 13355786375) (lf 13355786375)) (node (lf 16040468651) (lf 7379535385880762466334) (lf 16040468651) (lf 16040468651)) (node (lf 57729796874311) (lf 1044957720237375526) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 8781415881189735350308) (lf 15906709733) (lf 15906709733))) (node (node (lf 14027202721) (lf 1008913529116033048) (lf 14027202721) (lf 14027202721)) (node (lf 7852204085) (lf 1144037459110920232) (lf 7852204085) (lf 7852204085)) (node (lf 100949364644900102929465414) (lf 1044923083607834632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856929871) (lf 8560118009296671146032) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10330573028832560971784) (lf 1008922877850550356) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719541) (lf 8265042170506912530496) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 7231889365801174908940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 134706483601589)) (node (node (lf 1400995) (lf 109955994943516) (lf 1400995) (lf 1400995)) (node (lf 17114325179) (lf 1004399483322499084) (lf 17114325179) (lf 17114325179)) (node (lf 2056347) (lf 9003074038853966594068) (lf 2056347) (lf 2056347)) (lf 3293443))) (node (node (node (lf 110511187370117) (lf 3318163) (lf 110511187370117) (lf 110511187370117)) (node (lf 855780697633505422) (lf 112160789856286) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 128106595131529) (lf 1098994318964588586) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 8707691955289546227748) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944596496403) (lf 878307491057238046) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025301) (lf 116560312827956) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 6494019600652427411464) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 1153035865627951152) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7969822190145161576584) (lf 810731499300290584) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911276699) (lf 8265060189303468556360) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728663) (lf 9002812825677532119052) (lf 1728663) (lf 1728663)) (lf 1144050111280365750)) (node (node (lf 10847144912192639614982) (lf 1144014369366392860) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197744817) (lf 140752454795278) (lf 141300197744817) (lf 141300197744817)) (node (lf 778271) (lf 882798996190953514) (lf 778271) (lf 778271)) (lf 3522841))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 1144016568389681180) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197630113) (lf 1062965520469164052) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843297) (lf 828759099197292592) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176328683662) (lf 9371954882630858309662) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8560226109437932765320) (lf 950367285326413872) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 8707745998485074772004) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801155093) (lf 105564055535656) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 7822257256844736544822) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085573325) (lf 8560081958509419560968) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 8781713125362212110384) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080595987) (lf 10200776728) (lf 2080595987) (lf 2080595987)) (node (lf 138001260109995) (lf 8855446071655795523656) (lf 138001260109995) (lf 138001260109995)) (node (lf 1630359) (lf 8707745985290935238668) (lf 1630359) (lf 1630359)) (lf 1693418338862694456))) (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 1008919572671741980) (lf 31339370061833) (lf 31339370061833)) (node (lf 42336097181701) (lf 127554087092307) (lf 42336097181701) (lf 42336097181701)) (node (lf 106994141370981130044981282) (lf 140749837697080) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1216014781350232070) (lf 3195253) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 92487031319405306755432466) (lf 864793387331960872) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100344827939109294114947140) (lf 1062972120357503038) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 8707691956389057855526) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7822230218758660702340) (lf 954870335600754742) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 123157516910646) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206729) (lf 1153052355618258952) (lf 15101206729) (lf 15101206729)) (node (lf 132507191877809) (lf 1153035866970128452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551960982613777367054) (lf 100065759117336) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 434205) (lf 123159127523406) (lf 434205) (lf 434205)) (node (lf 14564368537) (lf 765699907515662356) (lf 14564368537) (lf 14564368537)) (lf 14093884496544902398014))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 7315267621) (lf 1008893184392364062) (lf 7315267621) (lf 7315267621)) (node (lf 1630279) (lf 1004410480049553444) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 6272640672762163413028) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14026924169) (lf 3408255) (lf 14026924169) (lf 14026924169)) (node (lf 31339638579237) (lf 1008916274136809512) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306960629901) (lf 6272523563778688778248) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194637) (lf 8707800044979138199594) (lf 7584194637) (lf 7584194637))) (node (node (lf 12282224791) (lf 918844288233209928) (lf 12282224791) (lf 12282224791)) (node (lf 3825655849) (lf 8265069188806141919290) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726248130400632852) (lf 8560027917512914272268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852679219)) (node (node (lf 12953329817) (lf 131951596797976) (lf 12953329817) (lf 12953329817)) (node (lf 140200686117051) (lf 1044957718224109576) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810635) (lf 8707655917696434176020) (lf 1810635) (lf 1810635)) (lf 141304291786976))) (node (node (node (lf 7305658333200028598407) (lf 3473749) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583345) (lf 9371783745845017919518) (lf 16040583345) (lf 16040583345)) (node (lf 57729796874249) (lf 950360687853895722) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 7231916400593078714404) (lf 15906676933) (lf 15906676933))) (node (node (lf 936845490254889096) (lf 1144021517937393688) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 7852171301) (lf 100067638165556) (lf 7852171301) (lf 7852171301)) (node (lf 8191291231262545068174) (lf 7674584199774221926408) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 7674701315354766327856) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 119307817394325) (lf 1144030862041055267) (lf 119307817394325) (lf 119307817394325)) (node (lf 101717040857240) (lf 9371873836529263165504) (lf 101717040857240) (lf 101717040857240)) (node (lf 974919) (lf 6567833600744187363340) (lf 974919) (lf 974919)) (lf 1103514964915290292)) (node (node (lf 125906229436549) (lf 139646432772124) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 950367282910494732) (lf 17114325151) (lf 17114325151)) (node (lf 6510321693) (lf 882795697656070180) (lf 6510321693) (lf 6510321693)) (lf 3293449)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 1080969471201902620) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620231053472) (lf 122606553661476) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1585320401457315920) (lf 1044931881311469616) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476787339) (lf 3260771) (lf 11476787339) (lf 11476787339)) (node (lf 7583834161) (lf 900818886352863272) (lf 7583834161) (lf 7583834161)) (node (lf 1663051) (lf 1062965522348212272) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 8707908128071660404772) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840614172431630340) (lf 116561319460904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 7379562420672666271798) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595529) (lf 7674674271766769500168) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 8707691962986127622194) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671579275) (lf 7084261376612771282968) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372998013082) (lf 8265069198701746569292) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288981) (lf 1153051256375050252) (lf 6510288981) (lf 6510288981)) (lf 8523833459))) (node (node (node (lf 1409392645) (lf 3244351) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 14227767324) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 130856850292846) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 1098982773421408318) (lf 1876163) (lf 1876163))) (node (node (lf 10671480967) (lf 3375481) (lf 10671480967) (lf 10671480967)) (node (lf 102816485367955) (lf 12482723880) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912724082829) (lf 1062972121565462608) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 6567833617236861780010) (lf 1925227) (lf 1925227))) (node (node (lf 2080579607) (lf 13087719478) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651925158) (lf 7600923351756606799930) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 696403) (lf 6567707499954620760076) (lf 696403) (lf 696403)) (node (lf 141303419347153) (lf 8781695128555888640080) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 105014032031887) (lf 7600923333064909127704) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956091) (lf 131955623329876) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008925627771322520) (lf 882793497827508244) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 141304358985975))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 303117) (lf 98966650126366) (lf 303117) (lf 303117)) (node (lf 13490512007) (lf 1062972118612672548) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 8707610890496253411364) (lf 7047258149) (lf 7047258149))) (node (node (lf 14026907785) (lf 3539327) (lf 14026907785) (lf 14026907785)) (node (lf 3557187605) (lf 13690830888) (lf 3557187605) (lf 3557187605)) (node (lf 8707854109071898132620) (lf 8707493781512778776584) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218402152652) (lf 1153051258388316202) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 31337759301641) (lf 13423370312) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639465) (lf 9371900854828492554298) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206597) (lf 6494001588452941152268) (lf 134705007206597) (lf 134705007206597)) (lf 16846315699)) (node (node (lf 1008911880453079192) (lf 819741997224149020) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575583) (lf 122606285062156) (lf 12953575583) (lf 12953575583)) (node (lf 2056415) (lf 8707664924895688933396) (lf 2056415) (lf 2056415)) (lf 141303352131776))) (node (node (node (lf 9740205143286557491204) (lf 3473751) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040419495) (lf 7822284265248361283614) (lf 16040419495) (lf 16040419495)) (node (lf 99135754527527676485877768) (lf 950373881993625642) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 8781442902787499622436) (lf 15369543845) (lf 15369543845))) (node (node (lf 82814444134824463330082835) (lf 107214597963804) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 8265042163909842763828) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712209) (lf 6272640657369000624136) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 8560172052492199690288) (lf 17114734831) (lf 17114734831))) (node (node (lf 119307817394313) (lf 15033172003) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341811) (lf 123158187999296) (lf 4228341811) (lf 4228341811)) (node (lf 1777875) (lf 7674638245168773726220) (lf 1777875) (lf 1777875)) (lf 974903)) (node (node (lf 1026919682161262724) (lf 12080021532) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592305) (lf 1062965519932293132) (lf 4362592305) (lf 4362592305)) (node (lf 15101305045) (lf 1098968479770247204) (lf 15101305045) (lf 15101305045)) (lf 3178773)))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 954873077803057180) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 96767761342512) (lf 565315) (lf 565315)) (node (lf 141302345375905) (lf 140749300826160) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 16174817457) (lf 12080021544) (lf 16174817457) (lf 16174817457)) (node (lf 13758980235) (lf 1099000916437008432) (lf 13758980235) (lf 13758980235)) (node (lf 7584161833) (lf 1153052357497307172) (lf 7584161833) (lf 7584161833))) (node (node (lf 117110136283283) (lf 1597480) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 8855301946572114755638) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16174948559) (lf 7674728314962298044424) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107241) (lf 1153029269094957112) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 837756402512576650) (lf 864774695634141208) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 532539) (lf 8855446073854818779212) (lf 532539) (lf 532539)) (node (lf 6510288969) (lf 1153011674090078222) (lf 6510288969) (lf 6510288969)) (lf 17114816747))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (node (lf 3288686629) (lf 16107044892) (lf 3288686629) (lf 3288686629)) (node (lf 117111478853765) (lf 17181696160) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 1044949473497514064) (lf 1892547) (lf 1892547))) (node (node (lf 13892837519) (lf 3473785) (lf 13892837519) (lf 13892837519)) (node (lf 133603213631667) (lf 927847081589604392) (lf 133603213631667) (lf 133603213631667)) (node (lf 130306155323589) (lf 1062977069569114216) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 7674638261661448142890) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691241495) (lf 12483584058) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728707) (lf 738678309214519308) (lf 1728707) (lf 1728707)) (node (lf 141303419314353) (lf 9003074071839315427408) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8191210140627843072142) (lf 112160387203096) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 34638576148511) (lf 139653010145376) (lf 34638576148511) (lf 34638576148511)) (node (lf 680011) (lf 6567779561946705330196) (lf 680011) (lf 680011)) (lf 9445881521099733975230))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9597689991) (lf 9597689991)) (node (lf 11879669927) (lf 100066161770526) (lf 11879669927) (lf 11879669927)) (node (lf 8486430125394151096454) (lf 950352991003951142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 7674611236765148987428) (lf 7852564549) (lf 7852564549))) (node (node (lf 11879587977) (lf 878301993096364056) (lf 11879587977) (lf 11879587977)) (node (lf 64324987412501) (lf 14227767336) (lf 64324987412501) (lf 64324987412501)) (node (lf 61028331806735) (lf 765699906710355976) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307833233612) (lf 7010591507102250238000) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10330573028832560988180) (lf 13691805772) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543129) (lf 131953878499386) (lf 4362543129) (lf 4362543129)) (node (lf 8117540287063797563540) (lf 6567806579146423091212) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7852564565)) (node (node (lf 417827) (lf 1144001175226662940) (lf 417827) (lf 417827)) (node (lf 105015911309471) (lf 950352989259120652) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 9002839851673342902292) (lf 1728667) (lf 1728667)) (lf 3227907))) (node (node (node (lf 13490004103) (lf 3391835) (lf 13490004103) (lf 13490004103)) (node (lf 12819161231) (lf 7822320294045380313118) (lf 12819161231) (lf 12819161231)) (node (lf 128107132035271) (lf 1062972119015325738) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 9002812838871671652388) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013756563) (lf 1335324) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573461) (lf 112162266251316) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412361) (lf 8560036922513145774088) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 8707800048277673082928) (lf 17114718415) (lf 17114718415))) (node (node (lf 7969714099905612644488) (lf 17047249022) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840795) (lf 139650862661696) (lf 3959840795) (lf 3959840795)) (node (lf 1777815) (lf 1153018271025725452) (lf 1777815) (lf 1777815)) (lf 17114783975)) (node (node (lf 10847144912192706764834) (lf 954863182198259740) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115691389089) (lf 950352989393338382) (lf 106115691389089) (lf 106115691389089)) (node (lf 794719) (lf 792727003643379754) (lf 794719) (lf 794719)) (lf 3424537)))) (node (node (node (node (lf 1597579) (lf 3162419) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 1144024264971190300) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663171) (lf 122608298491966) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005126304) (lf 855785095008075832) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 112159649513604) (lf 3441009) (lf 112159649513604) (lf 112159649513604)) (node (lf 32439284441139) (lf 900819985864507432) (lf 32439284441139) (lf 32439284441139)) (node (lf 59928820162629) (lf 1044936275599712312) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 8560081975002093977638) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117110136283269) (lf 12080021539) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957911) (lf 112162400469046) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353741) (lf 9002947931467330224136) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363561) (lf 9003056044246666379320) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 17044242358287) (lf 10200875032) (lf 17044242358287) (lf 17044242358287)) (node (lf 483357) (lf 8855392031758801862734) (lf 483357) (lf 483357)) (node (lf 5973286937) (lf 1153018271159943182) (lf 5973286937) (lf 5973286937)) (lf 1144052310303654074))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (node (lf 892971) (lf 837756396002148382) (lf 892971) (lf 892971)) (node (lf 7822338331541218279556) (lf 950356289404665892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 1099005863165591656) (lf 1925283) (lf 1925283))) (node (node (lf 10805698701) (lf 3219847) (lf 10805698701) (lf 10805698701)) (node (lf 8929061900174174208146) (lf 12885426216) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130306155323533) (lf 140753461993582) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 9002803834970951778346) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282175639) (lf 12886237248) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558569) (lf 8265042167208377647162) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327403610181) (lf 1062937482385784844) (lf 64327403610181) (lf 64327403610181)) (node (lf 8892402629997261095088) (lf 9003074085033454960744) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 123705863954585) (lf 8855392002071987912728) (lf 123705863954585) (lf 123705863954585)) (node (lf 11732696719620923932726) (lf 1004393985495842824) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1007643) (lf 6494019607249497178132) (lf 1007643) (lf 1007643)) (lf 141304358904033))) (node (node (node (lf 11208351879) (lf 3457359) (lf 11208351879) (lf 11208351879)) (node (lf 12819243175) (lf 7822257243650597011486) (lf 12819243175) (lf 12819243175)) (node (lf 57729259986953) (lf 140752454991910) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 1153014974101405732) (lf 16443580645) (lf 16443580645))) (node (node (lf 792721504878035080) (lf 1080971123154092056) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 31339638464533) (lf 16107044904) (lf 31339638464533) (lf 31339638464533)) (node (lf 100948774286038799349235726) (lf 140748226887688) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856897103) (lf 8707691961886615994416) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 88520954929289) (lf 1080980466318344227) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107974297) (lf 109964048269376) (lf 101717107974297) (lf 101717107974297)) (node (lf 974937) (lf 8560054939110678544396) (lf 974937) (lf 974937)) (lf 134705544077493)) (node (node (lf 1466531) (lf 112155286634524) (lf 1466531) (lf 1466531)) (node (lf 140200551866527) (lf 950357387305697292) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224371956932425629850) (lf 747687708834709540) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3318163))) (node (node (node (lf 13490135177) (lf 3375457) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176731369638) (lf 8855392005370522796062) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 128107668971721) (lf 140751649718314) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 9002839860469435924516) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944596496389) (lf 954870333990141982) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322458773) (lf 123157382692916) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 7674611221371986198536) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 8707908134668730171440) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7969822190145161560200) (lf 819738698689249304) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001528610995) (lf 8855355999663247949896) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827015) (lf 8707691942095406694412) (lf 1827015) (lf 1827015)) (lf 7986913337)) (node (node (lf 12282290311) (lf 864793387331960860) (lf 12282290311) (lf 12282290311)) (node (lf 141300197744801) (lf 116009215361044) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843423) (lf 1044928582776586282) (lf 1843423) (lf 1843423)) (lf 3391773))))) (node (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 900825483422728220) (lf 31338833174565) (lf 31338833174565)) (node (lf 869299194036617376) (lf 1098994317488193556) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12986944728738600517712) (lf 855780696961564720) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 131951999451166) (lf 1450033) (lf 1450033)) (node (lf 8560262138234951729288) (lf 1004410480854859824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 1153029267752779812) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801187861) (lf 109964249595944) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296204436) (lf 8264979114614571089974) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 132505178595533) (lf 8707655911099364409352) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695761) (lf 9003074054247129382960) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080595979) (lf 711652306692849688) (lf 2080595979) (lf 2080595979)) (node (lf 855786745484361882) (lf 123158724870216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023575) (lf 8707800028486463782924) (lf 2023575) (lf 2023575)) (lf 1693418338057388088))) (node (node (node (lf 1409359877) (lf 3424567) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 13825064988) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681079912863791333380) (lf 127558315409512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 936853186835775550) (lf 1892581) (lf 1892581))) (node (node (lf 10671480971) (lf 3277173) (lf 10671480971) (lf 10671480971)) (node (lf 102816619602099) (lf 900822184887795752) (lf 102816619602099) (lf 102816619602099)) (node (lf 100344237589254090412032012) (lf 140752455188542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541542600) (lf 1153022670817132582) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 954862087049461892) (lf 1008913531129298998) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 9371954895824997842998) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948553) (lf 6051198665889813790732) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347177) (lf 8707908145663846449220) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86441664369572064459407374) (lf 7084387477402337886232) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 131955220676686) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 792721505279934484) (lf 15101272265) (lf 15101272265)) (lf 14093884496544365527102))) (node (node (node (lf 11074183301) (lf 3375433) (lf 11074183301) (lf 11074183301)) (node (lf 401421) (lf 1080950779504033822) (lf 401421) (lf 401421)) (node (lf 5302198343) (lf 1004417077119418404) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 6494001601647080685604) (lf 1876069) (lf 1876069))) (node (node (lf 14027071631) (lf 3441023) (lf 14027071631) (lf 14027071631)) (node (lf 31339638579221) (lf 1080973869248479272) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854109071898132676) (lf 6493884492663606050824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429734148749317144652) (lf 8707908131370195288106) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12282159239) (lf 927851487487967304) (lf 12282159239) (lf 12282159239)) (node (lf 3825655833) (lf 8855364999165921312826) (lf 3825655833) (lf 3825655833)) (node (lf 102762974708232082422267924) (lf 8707601870102859120652) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16577896691)) (node (node (lf 15100813465) (lf 139648178307096) (lf 15100813465) (lf 15100813465)) (node (lf 12953575607) (lf 140752454746120) (lf 12953575607) (lf 12953575607)) (node (lf 2056413) (lf 9002803822876323872788) (lf 2056413) (lf 2056413)) (lf 141304291786944))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 16040468623) (lf 7379562407478526738462) (lf 16040468623) (lf 16040468623)) (node (lf 99135754527527676485877828) (lf 950363986388828202) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 7674638258362913259556) (lf 15906676901) (lf 15906676901))) (node (node (lf 936845490254872712) (lf 10939072540) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 7852171285) (lf 102266661453876) (lf 7852171285) (lf 7852171285)) (node (lf 8781650092566125297806) (lf 8560027915313891016712) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 8707718983484380266544) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 101715094446217) (lf 1144030862041055299) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532897432) (lf 8265096213702441074752) (lf 105565532897432) (lf 105565532897432)) (node (lf 581655) (lf 6789194529629104635916) (lf 581655) (lf 581655)) (lf 134705476960436)) (node (node (lf 98967120789636) (lf 819754091852234780) (lf 98967120789636) (lf 98967120789636)) (node (lf 9371810785588751548574) (lf 950373879980359692) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6241820749) (lf 936838893184614436) (lf 6241820749) (lf 6241820749)) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 12885426204) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933327044768) (lf 122606687879206) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345474209) (lf 1062946279820984368) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 11476885643) (lf 3309923) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446953) (lf 918833285130780712) (lf 62126769446953) (lf 62126769446953)) (node (lf 5302231115) (lf 1062972119417978928) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 1153049058962374692) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840616371454885892) (lf 123158389325864) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638441930791) (lf 7600923349557583544374) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027448521) (lf 8560117987306438590472) (lf 14027448521) (lf 14027448521)) (node (lf 13577312605488510795824) (lf 9002839868166017318962) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550660251) (lf 8855148807692109463576) (lf 12550660251) (lf 12550660251)) (node (lf 1126002723126591642) (lf 8855365009061525962828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973385289) (lf 6272631653468280750094) (lf 5973385289) (lf 5973385289)) (lf 8523833451))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 12550758539) (lf 1144030862041055260) (lf 12550758539) (lf 12550758539)) (node (lf 125907840344261) (lf 134154579869812) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 140750240350270) (lf 1876131) (lf 1876131))) (node (node (lf 1171591) (lf 3408249) (lf 1171591) (lf 1171591)) (node (lf 133603213615283) (lf 1144016568389681192) (lf 133603213615283) (lf 133603213615283)) (node (lf 130305886871749) (lf 1071979320820219984) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 6789194546121779052586) (lf 7449976939) (lf 7449976939))) (node (node (lf 1677910023) (lf 954865386523361338) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925142) (lf 7822284280641524072506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942163) (lf 6789068428839538032652) (lf 942163) (lf 942163)) (node (lf 141303419347121) (lf 9003056057440805912656) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8191075032088930599054) (lf 105563317338136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356211743) (lf 9372026969911710318676) (lf 35738356211743) (lf 35738356211743)) (node (lf 761939) (lf 1044923084413141012) (lf 761939) (lf 761939)) (lf 141304358985919))) (node (node (node (lf 1006706695) (lf 3539273) (lf 1006706695) (lf 1006706695)) (node (lf 892965) (lf 6863008537417445982238) (lf 892965) (lf 892965)) (node (lf 15503843527) (lf 1071979317867429924) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 1153012775078117412) (lf 7852630117) (lf 7852630117))) (node (node (lf 11879587981) (lf 107212584542232) (lf 11879587981) (lf 11879587981)) (node (lf 7852171315) (lf 954876376337989672) (lf 7852171315) (lf 7852171315)) (node (lf 8707854107422429315212) (lf 7674485120582419595272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957302051044) (lf 6789203556619568693296) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 31337759285257) (lf 927853686511222860) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 8855446063959214129210) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206549) (lf 8560036924712169029644) (lf 134705007206549) (lf 134705007206549)) (lf 9224480056519836713138)) (node (node (lf 303139) (lf 864777994168942620) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 950349690724188172) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 9002812830075578630164) (lf 1826971) (lf 1826971)) (lf 3162371))) (node (node (node (lf 9740205152082650513412) (lf 3490135) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819193999) (lf 8855301933377975222302) (lf 12819193999) (lf 12819193999)) (node (lf 99135754527527676485861384) (lf 1004417077522071594) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9003074085041038983332) (lf 9002803831672416895012) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403094675) (lf 116561319460892) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025331) (lf 8855337974269622157364) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523156041) (lf 6494001586253917896712) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194319) (lf 8707746005082144538672) (lf 16175194319) (lf 16175194319))) (node (node (lf 119309428072601) (lf 15033983072) (lf 119309428072601) (lf 119309428072601)) (node (lf 4228341803) (lf 9371954901322555981888) (lf 4228341803) (lf 4228341803)) (node (lf 1827033) (lf 8560081960708442816524) (lf 1827033) (lf 1827033)) (lf 8523800631)) (node (node (lf 1026919682161262724) (lf 1144013269854748700) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362543153) (lf 1098994316951322636) (lf 4362543153) (lf 4362543153)) (node (lf 15101305037) (lf 140748495519780) (lf 15101305037) (lf 15101305037)) (lf 3293461)))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 1008916274136809500) (lf 57727112241161) (lf 57727112241161)) (node (lf 581699) (lf 116010289201200) (lf 581699) (lf 581699)) (node (lf 9445746397716005191888) (lf 936846589766008882) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5167620109) (lf 3178861) (lf 5167620109) (lf 5167620109)) (node (lf 1974449) (lf 1144013269854748712) (lf 1974449) (lf 1974449)) (node (lf 13893197963) (lf 140751649767472) (lf 13893197963) (lf 13893197963)) (node (lf 62129453998121) (lf 1153055656032239652) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 99516071190661) (lf 878301994975412276) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 105565330604086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556937) (lf 8560226073697495678984) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363565) (lf 8560226100085774745656) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1946329101) (lf 900803493189976088) (lf 1946329101) (lf 1946329101)) (node (lf 4362559517) (lf 123158993305676) (lf 4362559517) (lf 4362559517)) (node (lf 794713) (lf 8707628892800135020558) (lf 794713) (lf 794713)) (lf 17114816699))) (node (node (node (lf 4630814725) (lf 3506497) (lf 4630814725) (lf 4630814725)) (node (lf 401451) (lf 17046683676) (lf 401451) (lf 401451)) (node (lf 125908377247941) (lf 1004393987374891044) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 1062963872007028816) (lf 1892515) (lf 1892515))) (node (node (lf 1695887) (lf 3506553) (lf 1695887) (lf 1695887)) (node (lf 133603213598867) (lf 954868679756480552) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912724033677) (lf 140753059438696) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 8560081977201117233194) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893331) (lf 12482797626) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 9371810782835944980538) (lf 1515577) (lf 1515577)) (node (lf 1990867) (lf 747685508469276684) (lf 1990867) (lf 1990867)) (node (lf 132506789224625) (lf 1153051260938453072) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8191210140077751713934) (lf 7822347312344609701912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705591) (lf 139654083887216) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007699) (lf 6789140490831622602772) (lf 1007699) (lf 1007699)) (lf 9445881521099197104318))) (node (node (node (lf 10134560903) (lf 3359055) (lf 10134560903) (lf 10134560903)) (node (lf 12819243179) (lf 9371765731446508404766) (lf 12819243179) (lf 12819243179)) (node (lf 1646665) (lf 1004399485067329574) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 8560054952304818077732) (lf 7852564517) (lf 7852564517))) (node (node (lf 14027071625) (lf 900827138058944536) (lf 14027071625) (lf 14027071625)) (node (lf 3825639461) (lf 1144030862041055272) (lf 3825639461) (lf 3825639461)) (node (lf 61028197556239) (lf 792721504474628104) (lf 61028197556239) (lf 61028197556239)) (node (lf 131957302001868) (lf 7231952435987167510576) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 84628054252196339615170568) (lf 1008919579315667022) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825541145) (lf 139650460008506) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834406036) (lf 6789167508031340363788) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852433461)) (node (node (lf 1351843) (lf 98959536488476) (lf 1351843) (lf 1351843)) (node (lf 140200551866551) (lf 1004396184787566604) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056395) (lf 8560172037099036901396) (lf 2056395) (lf 2056395)) (lf 3260675))) (node (node (node (lf 110511187370119) (lf 3440987) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583335) (lf 8855337962174994251806) (lf 16040583335) (lf 16040583335)) (node (lf 128107132035269) (lf 1071972721200316458) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927751) (lf 1153019372147982372) (lf 7449927751) (lf 7449927751))) (node (node (lf 7748434236364146507923) (lf 548892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 8265069185507607035956) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843434569) (lf 8707610875103090622472) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017742) (lf 8781587024572645507120) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7969822190145161576596) (lf 711652306021744664) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8254873651) (lf 7600977402648716738632) (lf 8254873651) (lf 8254873651)) (node (lf 1728711) (lf 6789203536828359393292) (lf 1728711) (lf 1728711)) (lf 17114783927)) (node (node (lf 10847144904496058220550) (lf 1008906378532012060) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 141300197744825) (lf 1004396184921784334) (lf 141300197744825) (lf 141300197744825)) (node (lf 778319) (lf 801734202898137130) (lf 778319) (lf 778319)) (lf 3473689)))) (node (node (node (node (lf 1597587) (lf 3195187) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 954875276826345500) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 116011631378500) (lf 1613893) (lf 1613893)) (node (lf 9445746397715736690848) (lf 936849888300892216) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 92484965266054652776169490) (lf 1008906378532012072) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535388872717) (lf 1044957721445335096) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 8707655927592038826022) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 810731505810817156) (lf 12080930868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669491) (lf 113261912113206) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206733) (lf 1153035862943596552) (lf 15101206733) (lf 15101206733)) (node (lf 132507192074417) (lf 1153049060304551992) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960965571011592206) (lf 8264952076524132401176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 532533) (lf 116562057658446) (lf 532533) (lf 532533)) (node (lf 729113) (lf 7674701296663068655630) (lf 729113) (lf 729113)) (lf 2089087))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 7315218445) (lf 864777994169024542) (lf 7315218445) (lf 7315218445)) (node (lf 8412634141899923931268) (lf 1004399484933111844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 140753058922600) (lf 1990851) (lf 1990851))) (node (node (lf 11879440525) (lf 3416479) (lf 11879440525) (lf 11879440525)) (node (lf 8929061901273685835922) (lf 1144019866924613672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130306960629957) (lf 140753462091886) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1153018273038991402) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546515) (lf 12885450816) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558553) (lf 8855337977568157040698) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327135043605) (lf 6272631652368769122316) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107209818288) (lf 1153052362060709992) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12953329823) (lf 116558433779736) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405495) (lf 950352988990685192) (lf 106115691405495) (lf 106115691405495)) (node (lf 104576584825608356753915930) (lf 6567833605142233874452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358904001))) (node (node (node (lf 13355835527) (lf 3375445) (lf 13355835527) (lf 13355835527)) (node (lf 11879637135) (lf 8264979101420431556638) (lf 11879637135) (lf 11879637135)) (node (lf 57729796874309) (lf 950356289807319082) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 6567833613938326896676) (lf 15638241477) (lf 15638241477))) (node (node (lf 936836692953890952) (lf 10200834072) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 64325255864357) (lf 1144046255204073512) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465358) (lf 6125057697579801018376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 8781478938181588418608) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 101715094462601) (lf 1080980466318344259) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 112163071557696) (lf 106115288719513) (lf 106115288719513)) (node (lf 729111) (lf 8707628891700623392780) (lf 729111) (lf 729111)) (lf 134706416615636)) (node (node (lf 1351717) (lf 123151745089564) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 950360685840629772) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 765702107344224292) (lf 1810525) (lf 1810525)) (lf 3547567))) (node (node (node (lf 900803497552822404) (lf 3408225) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071953479747289230) (lf 116558836432926) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 128107132035209) (lf 140752455024682) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 1153022670682914852) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004497941) (lf 10940039198) (lf 29139004497941) (lf 29139004497941)) (node (lf 828761849185206420) (lf 131953475846196) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 62128917192781) (lf 8707628889501600137224) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 8781695110963702595632) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269787) (lf 837753097467166744) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 8265069196502723313736) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023647) (lf 9002839847275296391180) (lf 2023647) (lf 2023647)) (lf 7852597305)) (node (node (lf 15503646887) (lf 954865381221548060) (lf 15503646887) (lf 15503646887)) (node (lf 106115288670369) (lf 950352989795991572) (lf 106115288670369) (lf 106115288670369)) (node (lf 1827023) (lf 1062942981286101034) (lf 1827023) (lf 1827023)) (lf 3440925))))))
set_option maxRecDepth 524288 in
private def p26801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf0c7a65035816e3d82819c5e51fc1400e41888371186221c4008885200606827d6c5331f5940c67f0812d11120684404c83b101140be2f7851f0c3140b61728e76904f22cc413502b8bca16647f0815520532204813c8b30fe9409641888371186221c4008885034216cc3054fc79f8e2302811c60307b23d32810c6031f870f647e1501f8c020f440d885db0f693fde7fb8800a03b16642fa8189200a068280dc7950f26191280cc041023e405e00c809ca02b14dc3c9874ea027196c35250118a66155a807c42d0aa5403632d86cea01714cc2a95009910e2212803c7fd0fe540167aa81549f2f19f432d8f96a007157c30550018de21bcc3224fff84da0e1a7fec2a7070d3fee153838a9ff31b8437286449fab17e47ea4ff7918621f27fac14503613f56305887d118620044608fd49fe7063405381ae9fb3164c2968fd89fe321f47f7c8c311813fb6153832e9fd717e43b783b10f493fa62fc876f07761e927f3c2310c893f961ea81451e993f8e0ff83349fc316643054fdf88921222430c46f1093218445f88489fbb14b42c685451fb73da47a24fd98a8a05547ebc861117e1fca7eac1a10ad21e927e9c3db0f693f4609e8176900f221c4034fcf874e06823fec8bf0ff93f363c28fcb910a221c45b4fc990023f1e46188309f8b04f43bb832e9f8704e47a646d78bfa1b5a7e0c5f1085a15527dfc3550b3e05627adc4971eb51a2e346868b0b113ef63cb8fbb8eee1ed27cac1d90d1a3e527dcc6390c7a03d415e4fb7808202727dac8b71f67221c3fc4d038cba1a8a664c65f08e21a9a11fc23f1a051abe04785dc847f08fc3578cc89a371cac68d4fb18e5e1f32251c1dd09453ebe33487608c2315c42b98610894703c417a84a29f5b17b42ab4ce58bba022c258809c908721ec421423f847e09346724d0b8cb6342a7d5c09d1f5312cc26285dc9f4f198c3b04fa5889612227d1c0f11f43010408f4f9f81121adc1194f9d889a00827cdc4150a7e10a268dc65b1a35340e11f8ce50482340a7ccc65b0d453e5e38a86a49f2b018c1014f938d621b3a68fc1930322008268ec3c1070d22a646188ac8f9f1f3c00248a583220e2a3e9c7d30009206633386ce8d0f229445e889089c3206414844438832130c22144bf897e12bc2ee423f847e340c0eb868709c207aa343c23f0d0e340a40ec8bb10391fee0ac87df8fbe1fea3eec5d70999043e3ac810f0fba22a2577caef0d322a4a68dc6830d45346620c8442914f018c2c448999132229a409c8bb1025345e0eb804b0cda07b268ac67d0d451a1e33382491a31138602182471991017e20d805f09c21a1c22a4cfd8d661ad42ee4819902622ec40c4cd18e961d82410c0eb053d08fe6688cfd047e34743358d151992094c68c8d1f0d6e1cbc36747d98fb2208268ac23f1a3a344e3358ccf83ae333a668c23f1a3a19ac0eb8cd09a1b075c0f54cd184763324667c04303d520ae40e88bb1055228e20c804b0cda10fa3f7c419009619b4220423f847e343466788a283eb07440fa410d821a1f763ee87ee999f075c33081eb008633446678cc899a319840eb81eb008633246688cd9047633f2685c6d119e718c43514cd98d6e1b3a668ccc90e56333e1298d18903f205445e881e91471dfc68b47d1808e079e0eb81e68d5f033c66c44d18aea0cca265c4d10b8a132a323c5ab0911128e3a582bc847f075c7c88d151146008c02180471992334411f81e905820bac17c8d0b1a3a075407587450a7e065c0878d130fd908fe0238cd100863324011800b082a075c31586470cc2199c33581e51a2e346468e84a30a7e10ac41e87d11026222c357823f19f91abe12d825904aa346c6678cf30d5e19c402981d10c4a07ec3a283090576342a451cf911a2a075c0f381eb05820bdc17582f90c8e33446858d1d01d614fc0ea87450eb2228c689c7d1103a0a941b9836d19fa095c6894f9183ae012c33681ea81231af404882328daf17b42d086188da71b4c31486d69f1f230c4004f8d8cbe1a827c5c56b100a22cc4354f898e960bcc3b2499386a60d041aa899293470d141ab89a29f0f13f43498f2a9f0b014433a81f69f0702442ee4f818e9619743af4f7f8ed61e1c53bc3f1116222cc41a46118bfa184c30887b30bae138a355c6ab14821a5453b4f7d916a3dee450884c9ef317f42d385250c311aae34c8693148d1aa635586270d51339e108820519cd3dde2fe8505092213927aec5ff1eb911e6735849d1ccd074e0e881cf03a63912238c47908e216227bacc87190a16227b9cf730e1a1c2c78d4f739db61c1c76e4f71871e3dbe3cd87990c893d4e7a981b71edb0634010448b87de0b0c1ac4485891615c42424f6b8b5605ea7b4c87f1ecf22fc43048638bd2150c0cc87ff90c622cc3ff4f658ffa22fc43f4f63891e129a2b1c5690ac61e927b0c5ff0892124428184e49ebf17f42858f5d889213a27adc4490bfa142c2724f598f2e1eda7abccef1a0208546824f559002230c3f843898f4a05f64038887119505ce0be857502e50e1e1c485db070d3d4e09f818b036d3d4632e86a09e9f17ec0c08f469e9b063c0d8429d853a0c4a7a5c4150a0213fc2134f498b3e0d1c3c24f47875e3d0a7a2c5f50b1a17843054f43826a0682303c5990c0d022e043808b0bb907be31e8629008e07ba7a0c0f10575) (q (ReplayFast.packedGroup 6 0x137e2fc87aa89b717dc26d41e38bee137a0e7c1cf03c521c644388708fd7221c3f547d591561f523e9c8bd0fa520fe45e883e901b22f4406485591422152434c8b310d121de45988b090db22fc43640ed917e03b2429c8bf10a521be461886e905f20bc44a4845905e21123f2c87b0fc921d645d88748f9f22ec3e74625911a189243ac88b0c4921ce44786248b7f21dc2df487190f216fa437c8730b7d21b643a85be8ad721b42b5486b90e215aa434c86b0ad51fae437856a8faf21a42b540ed8fd603b2002c7d700091f563ea8004a2071dac847c7910312423a880c67503f307440fc5085826a06862fd81a08c1317d430440f385de1d2c079831d0575403e2d185f1201d1ea62fc87a89e931db47a44f478bf63d1a817c5fd205d41a60e590689f1319ac7c44f598c023d620f6c1d703d910ee20c843a88831064220474f8a6e1d3a07bc53901ed07a60eb81e884070764101461d8bfa187230dc5fd0c3518662fe86188c2f17f430b455b8a66156a2aac5330aa915662998558887b106421e443f883210fa272c5ff09c9187e2fe861e88ab106c22a423383b608ca273c5ff09cd138e2ff84e289d317fc27444eb8bfe13aa3ddc6010f751ece30087b28f6f18043db42bd83ba0af215fc1dd057d0aee0ee82ba8573077415c4f4183ba3d020dac603036906be30181ae9e9b180c7a641b18c0606c20d9c60303651ed630087b48f7318043dc4fe18b4e3f821eac3d5210940563b890149f3f076c7cf409183b6024287fc13702e93dde05b8f76836f180c0db50fd88961622303c5990bea05648148606a1f716647a288898ff6222280ec12d203943e628d8482a1ef18cc35150f582620c5a7ecc1051fb1054634c8150a17317fc2248588a13f05dc0bd811320c93fce3018ff2a077019c819c41f0905324e29f8c929fc317f42f785170c313f4e2fa8343213d212e38890b9109522162fe903a909b18043cb8fd28ff3212423347f58bea3f844428881110e22cc45b87f521b51fde2fa90328aa7419c3c441518a6601a42cf835702a215a42b281590fee1fe44508887109a22dc2358789083e1d442a940a7814e02b401050f3854e41c286dc59f06ae01a434c90da8c1717d430550f18a4e01f40ba858509110546299859f06ae1a6487787870ace22d445b88a1110e21343fc846b02a2107c07c8554a1df167c1ab80690d3243b60ac8fb59f6a1e1a875cf9105fd41ce1ae811b20e543a62fd812d0341439e2808710a073075c81c4fc79f8e0fc2872c0f92021438e2af8800a1c3142426350df9166212a86ed02902a1436e85f8158a1b31e1c45688c1918617e446087a4a1af3f2c3c350d58f2217e41db876f0f493f562f2879103060ee47ea855f0aba0e22869c1b90272180c14b80b301ca06bc039807903163db2868c1390c06172405981aea09b17f40e0904ca19f034426350cd8b2e1e441dc8fd4a1970d14864c76d0f0d3eee30183e31f75431e04d80208a8714b42a150c581fe17a47ecc7571fb1430e2f490c182023f627e4c5fb1f9120062fd83f1106220d446188b3100222c40d090bf8ad21e1a85ec35307e142ee223846ca17322cc44e433d867a0a3c1f850b783ae0c0284ac2a703d70c040f58302a0f30ecc3b583530bf604b42cf909520f11f6e002887b0fb53f161eb8fc4a16b17940c090318bf640c2859c65b0c8942c609681549f9f17ec7e750af9f221212855c297215542b603e90ab8a4e03927e7c7690ad23f3c1974f438bf60eec7a1506f8c0241ba854c52d01f215120f5c04703d5429e2d5807d01ce0394042809d008a0104241858502e942963c386df2143428445a48579186215a0adc67d0ded05460ad855f02a13f0e2fe81bd1f85428e2968591020e1d5c2f48544a01f14cc8074fc18a663f02217c42f09954286388889f9142227a84fc13120553f161538fc4a13b0f540a2818f2137180c05981b6a13320c41f850538b26414a84bc03d060d3d5e74e822b1ead42564618831115a1fc41f8878704520562849c131062a085c0ac4fc586ba3f122abc5330aad42463c8908f87720e262fc8388a0ef167c83b508da0ce1e12845c2a7070e09b41955089a10e0c0c3ad875d0c89421e08e8115004142163018145031e06da841c69308d942062c28583065d3ef63bb86011f7941fe24885dc9f7b0f5c7de879720961eea83ec78505ce05527e6c5971e8a1d5c7e6507b827a0d74195832f0ae641940fe8179022e008283cc801118206842de87a4a0ef05547da8784865b0e1c12a832b8656161c19650758bd204040968fd887130e240d05073827a16940bb50718b8e17241c54fe58c063f92837c3d71f793f260d08fc907e13fd62e485c11fe941b61eb8feca0d701f47b550698bfa1f0c82650679ece22ba832c07900e60082831c299082141863ab8784915322a418948259186209282fc6f120b122a64548824a0bb3fbc456505b888e219e46188670ad541663b887750c893fa62de8fe8a0af1d443c2483b8bfa148c2d38616907320ec41c505591922176450885ca0a704040aa429d8eda0cec14e5051878a1032827c5970bca182a826c5290c39412e37687cca093180c1ee8f4c8aaf046c2ab50478b3641163498786a08714dc2ee50418116008281fc51509d140f62b2846ca07717bc28e8616a07319840f450378c06) (ReplayFast.packedGroup 6 0x13f424784472005215627e848f2216215291bc0b3036548a62f79228a46b04042c98181200926c62c8859b136148ce1e0840ca03f1f0480f52318eda1dac4fd522f879a457e05981b4a03f457c30d85730aea407a3f5c7eb0f0d48b62d385250911457e2e485c707a2457c1e887b4a0b717dc82d522b8b4e149430f50c18bd204c486052298a3e1872913c5a70a46187a912c067090542368468540853b04d414e5223900e20a2910c2cb1b410a761da829ca43f0f3c2065005826a4014842521d8f2a1eea90dc76d0ed62caa90cd219048208e41268d52a43348646a0823b1ca1486611b82471a7d485e6b9823b1d79485602381ed8cd607b223ec59708f9484e096900521d1137e22384de937716c4305447d8b22167c4dd447588fa11d42c4467f8d0219fc2c4502d8cd61d92789c23904823afa74bce97059e40b274bcf131d2d3da67b48608a423199c0f6520f964229fc1dd8bb0a2d71d5c2f3916aa41b10842a14b238ed61db4591520b9f961822904c59f10ee409c3c3856902a9481e288861ca40b16cc2d883889e270b2c7895203826241da900c757137d47fe7a4905da0ba43528fec5e50302091c0cc51fb81fe22ca8fcc3bb2169477e07f91dea1e70efc87950918ed604b40c090909ed3230443e41299ed2428a091c1290016048a8fbc101116547d6098834711650cb61df835b065947ce07f834f116547c605c84eaa3df0f54153832b04d60e1a8f6c6b7103147ae28886ef0e8147a63bb91d4a3cf1bb43db51e58b8a185a8f1c34f1f9947863a58764a3bf0ce40aa51dda29621f28edc313104a1fc2283c50709cd476620e85dca3af19ac3af51d58dda1ee28e9c7bf078a47463768f58a39f025420f84c8a39b0a548e5c3c10811472637584e2a38f3fdc7a251c582fa1ea28e1c3cf0f6d47062c381b69fdb15d42b983bf1fd946fe4148827100e46f64638fe8a377010c0f651b98ed61e128dbcfcb1e910cb6153832d081146d615391b38f2e0e2a8d8c3570d2a1e228d7c231071945a60c49168a333086c771443f8cca10fa464c6930b361dac2fc848f088e1b7c26d885b10ba466446485b70f453d0e0c08f42a35b06040d051ab88aa1622889c1352225419e2a090670f01466643b90df10d21e1c236812b066e46623f5c7eb116d46a63b78869118d469e32e8f51234b18cc3b051a3901222e27b2cf650c1546863a48760a33f0cec3c2519d90ee1e128cdc7970f754666033817aa32f112427151958d2a0d343c451938ae6161c0ba5191808a10f28c7c58702ed4636022918b8cd211028c4c447209d44862f0858d09f610848905123a24615128c3c4410cca13328c2c0a7036d460e34c90caa303141c248912691171bbc445502b813e40aa8bfcff70c1145f63368d18a2f70bfc7c08306a2f313c482745538aa615128bbc3b5031242128bac41f0ea2402a8b9c58309d545c6098834720a545be1f181b0894f107c253516d90ba23243d448618842179c4308542a2d742342a25169877243a28b3c045087d45962fc81310ede1fac46587a2a2c71bbc271516189b641543d1515f8b0e06c28aec77707c61eea82bd0572021444e0c49112a2ab1dac8aa515b8026047a8acc3e522af1e5c3da50a98ea242a28aac6df0f45425e01d9096a2a7428c3ab908ca2a31dcc155874ea29f16f43d2514d845e0e328a5cf8f1fde3fa67f48f42a2931ddc1f087b4934716844d151478ed61e8a8a2c3850bb9450e2968489090a111420f87d71ece15028a0c18f036d44fe32e8f51223318cc3af414182824462819d0330a8144f63b587a4a1cb1d4487250c9868e432289dc44909c944e624a84c8a26f04c41a38158a26b00fc21e51338cc61b3a898c4930bb944be042809c917f051c45f4f5b81563d6a896c0b709cd44ae05b80e4a25304b40c0819ea24f1bbc27351258bca182c0c0887d1f1e067a891cf6710fe182a42ac4210a86129442a8864a243150c7b3887f0c111fe62f384210ff2150a438c8711195447e09f8020a23b176427544df90d2231c26f511b8f8e187a88cc2a901ed445e334843ea22b419c2a047678922138a3b1c7670c561d8a889c791076a0e22888c13f01ed2126424846886ef0ddc43750258bd604048298421204921ce3ed8872a21f1ddc3da445d88ba219a886c65f087d442e37d84daa17f409c43b859f217e414a884c0890139441e8408482a13f427c3c051058f9e1fb2878c6b9046543367e5860ca13f159423350938aca1e1a827c48f09b540fe153832aa057124427250259fae150a255c4ab0bb9400e36f84da8fc71f4c3f14fdd889212027c2c03b007e15527a9c2971c15339e3a880f90ab1268e2f686169187011c2ac48bf82820082428c4a509b6215c42848bd8686424a45dc5a5213d22ce2fa902a916317d481248ab8bea400a450c6031ea5218e2968862912b16ac878488f83124332446c5e11fb9222e2ff903e910f17d4827487b86a6268a43cc20f19cd20860ea88208f57085c7c241a38bf6068a0f9c1d103e518362fa860c8547075415142a183aa0a82152c1d505490a7e0ea829e83ef07440fb41fb83a207ea213c415084d10a620a84288857105421545478a5a151a26ec5f709b9151629685448a8314b42a047a58bf21e920d3c5fb034d067e2fd819e834b17ec0d247a78bf21e9a3d1c5f90f45))) (q (q (ReplayFast.packedGroup 6 0x17f406792da99674bcc0e74c9b8cc2333a604cd1b256602fc1424bfb9812326c6608c5d17f632fc075874500a619e4151881f03f532ae3a282a4943f0fa430085fd0f92287a651cca317b609045e84ca3849a091c61f4bf1a3ba239250fcca325d64ba464c8bf10b9617042b780db1966093462982f705f23e446048cc1202232ac26481970a7e127c50f52e9848e2fc2651d2e925824bac97483e919464ae45f8824d18a54ae62e785cd01aa4aa417892b8a603197435352e3a5c6326297fc18921d14bf633092faa55317f42c086030ade4aa297dc03d1a194ae695c92f984ae0e3a95cc57f0c02160430192b8a5ef4bdc4074ca3a5d2328a97bc7e500d5328e6518ca6a5eb01bc979c7e5101d4bc631886d0a5df4a4c976cf9109914bae61a92e987d24b12651c3eb19454b9e51b91dd13f14b469688bc504363122968c21d25a14b963418c4099033034102821d181e4b5c6134c418e4e3e625e1cbc3188230fc10f8bc09883089410c8bba97873204620821b17854b8e6518227196d058e0b181cc840318d41008020a5c330fc5e0822319154b7e3418202a5bb15f42b786830e52120c35352db8f92326296cca6d0842299a961c6010c064b0c96c92bf25774aec53952d9a58618043018a5116322c0e1dc8b0298b331646408c3f040e315a62cd2d9186e086462c52d9841a081462052d78d064b5602c8202a5a71f2461a50ed825a43b2968c22917754b3e6078c0d04122ee2966d2cd18ae2f041048c3ea59b4b34102820f17754b365de821b186d4b2e653840518393fee2e785cd1ff54b2696492cb186e087462d52cb8422081462452c9987e322c1058c56a58f32243968c98a22747744e44caf8ede444a616c6df09f230b406d8caea58b18042fe87c886ef09b419a437586ea0dda961c6032586293e1d983b1075a293a961c6010c064b0c58583ab14ad4b0e300860307520ebc53252c199460fbc64c4aa58b2a4392525c6010c062a943008603149628fc1dc8abe9497180430183ab075a292a95fc3bb076e29620b5c16b03994af602892aca5770ed459b52b987ce097419852b78c0217f43e54aaf8e0619c434d4aa5954a28f41d98aaea56b014c0fb52b38cfa17fc30086b10e2a1bda958c7cb18a54abe1ae817aa55b19e40fb52ab830217940cc52a982f20732953c5970c194a8e55c8ab509e22aca64fd2a3193e320410e8c40a54b16a430d52a3a546322c1108c3ea54708641138c48a5430c042a882fea53f199c36a4dcba53e372c1718e72a53f0b341658db6a46f0f3491b529d81fe0d2c459529b8b52071c81752998b5207240bb5237837e48da5c7c293038a101a5c0c74b05752df65c08b7d09ea2e3a5bbc4ff16ed2dee27984f716f52dde27c850116ed2e0627884fb17011b9e35886cc889f1b9c22784e2807f11ec32f803f088118262ca84f50c114a5e2ca860ca52b1b7c801876f22d93c662d28079023205d278bcf191db21c2478b52938d6e199c368496180860272494c2bf060923c649488dd068e258449488dd218223c2387c5970c1a1c3c44150d78b0615cc677c48701ae120250cca190d2a276a549c9e10d26276a546ca930d262a3266fccef043a08441148cde99df435c111820b19dd352e6a59292a1af435c67152939ce209346ba52919cde09346b94d4b8482091c6a5528fa51e08dc1208e56a51f39a411c8eb6a51b4a346b782411a894a3612682471cd14a2e01d807ea5134a2472e824d1ac54a2611d82391a954a1e18380f1057d4a16942823b049a3962942cd5f0472351a941c00900320482940c0070026048200ac77504061bc400a4e81832a177200ac015002e4162731ce63048209247404e639cc6093c773527f8cce34324abc95724fe252c27f8944a4ff140427d895292af25ac4a484f712ad49f61a282e8a4f719ac0f452799a7208e469a52778086079a8bfd17f033d482e9058786a1af085c72342e98b2e1a5486b860a85bf0ba416f8e7505c236d216fc2df05ba373a174cf0f1b960ba473952758cce07a2939c5ed0b42186a938c049004149be2cb860aa4db178c304526b87a24952934c5e309fe1822933c0470ab54816023804b0aa9480e2198486a3bb04d43b6859707764814872d1dd0c15433643b902721c941162cb8501219a41127e0c5a3201e3f043a880f9240549960e881d506291c3e44f870ea4c71b1457a52618b3e0552872c59f21ca3d2292fc5bb09b543968728154a4071db4901525d8e963e9a82bc5c70b920e32802c76d0b3e45dc0c48805200a21dc07c9056a38b0eec8e28f42a4b71bb43dc87b70ae61dd42e38555202219a480d52598b463f0292bc041008a155292ad241014e3db692081b50366050c7b65253a0b21ee2928c0a9015e0082927c0432421417e3da905f0f6d49362cc860aa4971e5c1e287bf0f6948be0df922e9ed31e447b452498bae131a923c3c3031e0e2a922c18f0365490e2ba8585090d48868e390849f973d247e587f69bc704b48fb40b188a202c42724da99b520b349104da99b520b8c6f1507d8c16220443b902720f949060c5813f0361448e2f09122a223062c88851fb825a47ea91fc69b00de48f63f2889283c7123c0f152238ea241da8a9c59122a546768ce8804853b0a749119176a477175c3db52398dbe1ea288fc1910575442e0a1911ea007) (ReplayFast.packedGroup 6 0x5ac11684030f5517060b5822d0b823164966835b11f6100c64048fb845a32dc2e0c16b045a328c2e585c106b62f0c64f83c701764acc7fd8f9f0501170611685cb194605ac2be856f0b8223ec01c80cd00b24b5c1018c9f0c4e18c41b0807f25c2120247dc22d25a21a0c101805d01ca1ca47cc45cb8b9609041278c8e8b9730fc1248c4c8b8308b4651816b0b96170406480d125a22f0c34184030406001c008809d11f6131c32f86a30e7e09b460e8c5291f71a0c32d8f9909864b720b5c22d02d6328c5338943184e23ec49187ab01924b3496893090d0608dc1208249055e080c61d8c4d002e08c48594923943e299c54d85fd1572180c51f860123ba2afa47dc22d143e05ac16085ff0c0230fc11c824f18c2323c47d826904de09c462b8bf9192219e4029892317824b340148abf156a07dc36f84d5102a2aec142880d0e52073c3268c8a924708b40b58ca301921eaa47dc22d143e05ac6518c3f04723184044824f191e299c4a18c270b9e17341c586e3055a23ec586892320ca2f0c1768a4a961b18043018abf147e0eec54d4a4b9806287c2be857f0b0217042b782ef20223254525853f1eea110e02286650885299e116816b19462c3461f8239049e31845338c8e961b08b40b58ca3048208dc1248c3b189a299e7cf83d31ff5250e300860307ce4b0c37149238bfa180c0e687aa91f71804301894311f60eec49146e39886090464142859912311a132c6e90dc619120b5c1d7045a3e44132828505d60bdc5868d0d0c5218b43338a6702d6032460c89a7849230aa0b5c5fd0c0605ac4d34a678b02173c07b822d161e02244d385c1143e15bc2aa8a6716d12c3e2e785cd0afa1604010823307164c241378064961b15bc7c885c1050a0bdc2aa8a1f045a17f43018043007a269c0e6835d1496299e2fe8603039a0d7419b8a1f0c022c345338b74961b17f450f8b6c94cf16443b5857d0c0615bc7a2888110ee1e1c348848714ce477454d86991619299e51f869914cd292e30085fd0c062dac5b38a6d23ba2c42142ca1f045a0a146868043008e00f495489a79832091c5e642858cc24b149718abc84cb099468692c5162909961328047007a4aa414242658c0217f43e48b150b9a173c175838f04ca292c96185fd06ba180c6868043039a269a132c5cd05d6173c1c786010bfa180c1f383210f9208b450f8cb7157908b616086010bfa180c116825d04c60994587829705262cbc5e282eb05ee0be41f383090f962fea597c293161e08b412b92b905092c563338cba850b304c11d8284961f08b412b8b0f07f24bca587cb0f045a095c95b92e8961f08b412b8b0f183a1cbc9744b0f845a095c1328a1f161e098c12e85ff18762fcc11e823b189a2c54398872b188e135455a8bbb01aa0a1258ac6010bfa4ac2587cc790472313a116c297161e08b430085fd0f96329a587c22d2595292e2e785cd18d20e34652823b17c10a16609823d04720a124d3cc5b182508b65878a1f045a0a4c4d38a4b0c0217fc5b285fd16de0a5c55f8b7309f22c546078c2301b24b3c5dc82131422306c1ce8bc5166d2c562e585c1019e036c5f48253049a32b49778c46961f287c14989a70c020e9c2e785cd071a2cdc1ce8a10949718042ff8b6504c2097c12a8bf718f2135460980db18dd269e149822d074e287c2ff85cf0b9a180c4d3826104be09541c68bf718f2317463a83b918fe29ac39c84d518dd269e14989a70c06287c53849a785260e9c50f857f0bfa16042e0856f07722c3c7fd8333066a2cc419b8a4b06ba0bac17682ef134e40443b5812d165e178487d82e900ce2ef45994b0f87760e9c2e785cd25860e3412d8b0f052e2c52587c5fd07762c4c2ff8c2d161d08b6149822c850b30345e692db185508b62e785cd074e08b41c6857f0b024b0c5258cbf06660cd41758fe9050a08b411c823d047631345e88c0901762eea7f4c6010bfa08e411e8c4d0e364ac265fca1f0b9e17341d3822d071a09841b78c5c98eb17fc30183b914d61b7c5374c5d8bfe18042fe8b3716622cb414b8c2d1665316e11d8bcc986f0bc41c54a1fa5d6287c9604c278b9e17340ee81db071d307611c824f18e92f1e35f86448f5730641208c0c83a307443d54a1fa5a6287c06792d3143e032c9838a1f183a2f1a5e2c5cf0b9a0bac5e24c1d981e2ee496782171936309a5e3ccbf25a60a1c19b83a30c02180c4f289c907660fc460e883107a63e3c7f78fe913b12f1697c838a977b2eec39a8c5d18a608245e34bbb977a30dc624821717752ef662d8bbd04162f1262dc2090446316a983d2d3197e173c2e6825d04aa0e32970c4c30da94b4e969930b260d32066408c18a5a34b4497053098b9e1734984530b997e173c2e682eb26130e2c134838ea60f0fa430085fd260d32261208c88a60f1f2464ccc990482314a969d2d3260b0e8c4f152d387d218042fe87c9196f317464c8205041e08446298bc725fa32da65fc3e90c0217f43018cbf07ce4b4c1ae81cd25d54c0e0ed82330c760082006c00d01394bce609823918194ba663f823918a532ee63f823d19754b4e97592c187d24b4c96292c0a5a7033c50f4cbf943e32fc652d2d3194a3e7c634823918864b6e021927ea5a708f41278c691886346e04482331983010c3148d0c997f0fa430085fd25a60fa41f68a1f0c02)) (q (ReplayFast.packedGroup 6 0xe2a922c65b25e2310290ec5730aea0cba90ac7490f3941de0969076a3d304b48f4520d8c5218e43b051e98ed641da887c3cb221d478e31486390ebd477e0fe8332a3930a2c77e4d198cd2011468c51bd8ade17728dac601012202242ee87950465423e3a5908ea363198c332855a962b2c548324b678f7e2d9a8cfc4f124d940a609a8ca5068e40a4930519585321efc207518f8a2a139a653c6630ebd19ee1898317054a19ec653516f900a46f289dc3470eda21dc4138f4906261d4414d8302a26f3afc1208e5ca25b1dac58551158a2a1bbc8964c7f878a3d62286c50d18fd43fe3df906e97ef0f2c5fb44d18ae61342876c3c50815438e1e587bf23d143261e29156a1671efc1e28408a14b15cc8ab50a18eda467a847c66b0ec11b9e373921d0d993e0e30087971f060e3263ac34f18e93f6634c846e994b178c9264c9180ce03e46524b0b825a423a532c7571921295e1d783ab1615293e5278a5714c931d663a85691fb13f7e2d3850b1fbd3dfe1d988c10abe3dfa846c1890756438c8365061825a1dac830905d9f1e3fbc82e506d83120eac7e44fd98bce3f62830c3550b3e22b43f8878505ce2afa460c76b07660fc47e488310b7a230282ec3b320ab44f42de90e89f8f0eb47e38c02a0670eac09692ff1eaa3efa0d1cf8f1fde068c2de913ca0630f4c81f501f8b3e0d543c350058b3e43b27fdc48f088e31e27f6ce6b04723ae27f4cae90eae2da26cbcd930472365a7b9c41b0a6a1622549cf7309e2284a50cca190d322a4a7bac5a5022643fa7b9c4ef09f62892647c591191d3bb67768f030e523c22776c7330e5a3bf2775c26104ba1eea057c0af03fa113276fc2ad01ed3b667788eeb1ad63bb425087271ddd35ce6b9853f1a55366676c8d9909aa3b7a7b4c6290c621a9a07bc13701ed3d76732824f1ddd3d2e2b9918e9e5b04ec0324f17852e14548954b1583ba0764198444d889a019256fc07d15be2c5252bc3ab14ad32fe24484830cbe346265dc3db109a412c8cd4cb78b224182476c52d0bce21b2475c8ed11d60082656c76b2149329e3ec86248d8716443ab916b0f0a03e445781751ece161481944a5827a4aba211c4fd0d86108c25247838f0615743c44ca589fa1a4c43041e38dbe1ea482a81e29923179c2c88c90992b1d5c2c8828f0d2a42848ca4c918d261084647d1150f11322e18382ff0e960afa47fc8ff12020082644c13b00ee05d2643c59b0bce10843ab908c99070f649224c81816e143c89d4c7f8dde3d7263cc76b0f221b7c8b04c758b3e04148b54c6f836a06cc2ba85c90c3131a61d683a913f531760a283df0369316e2898c590ae2186262cc0b70dea13a262bc5f91fde219c2db913c98a7144c30c85710aea13942ec81ae989f179c9064c4d8d2a1a4c4cb4a5787520eb452b4c498bca4392623c76d24f931167b98f16988704c48ef4c3f8b3e46c2430c58f10c130ee35b86d0840307641004c2d87624afa5becb7716f900563bb801496f713e45bd4c2b8d6e4a7a613c3d72369308e2cf90c8983b167c89b40ed8a6203b2525c669149525860448960983700f40f349b18b3e26c2609c35b1fd9303e0a2916e837704e40dd4a678b42299a606c1c3203d302617e921498071e441d6913c97f70abc80a4bf986be04f494c4bf78f7e10220ddc1bb206d2fce3ba877120363fe43db447389ea111c26d44558eee41b202dc05b08e61152428c48f10a12fa60c781ae96d7106420d86350c5a168c5b54be18526101a5e8c29308212f364aa86c512e52f165e2892095bf18d431686a715be1a8a5e2c75712c52f0e1b0840697830f1c1414bbd8b4217b48054bbb883a106c28980b709c92ee620c841d0bde147c2634b738832106c31a862d0b4e14945b5c6a309012d9e1e7840e966f106431f862d0b4a1554805811b0ec118262f086088dff3cac77986ff1e592cce3b58f68965f0b7c6ea82c51b712c461e0819495bf149c588487999be2b7c43c8e4b043633d258ac419083616ac2434ad18f4a06862b481a0929f077c127928486ff0dfc2ee49478eee2b424a2c94509e213ec4a34945929e13d44a24b118832106c587c07d0b56120a586c41d0836472256fccdf1a0a39a41048e9c95a304f42c44acb811208ca55fc35524c12a863b591e290ab02ac24b84e48ff3111c2f5859d084204042a187f910be215c42a4a9d8a1a3f72533c5ed0aa9292e2a88440948f0ed41a39004943f1fdc7f890d491f716c42de90309087167c82e90c88dc7110426345c1860e198c17f874b0ebd08b6116816b1946172c4a189230dc623ec20484071f3e3fec2e082c1148e292c50f86d3187e172c65185ff0bfa126425e84c3050a321c32c8037039e203c4218f4b084e13dc5684a4b845a05ac2e085cb1946250c7cf89231ff623ec2038409148e1adc044857d0c0217f4301856f0e4e1cb49638c8b14ce130c2408a4b190d299e36a86631f6e0c1a523c2411946172c4a189230dc61adc2ff860114ce287c5238c4f25661bdc62486270e1a1b4425e828494cf172c4a186b719461c9c396828514ce19949704a67989215f430085fd0c0615bc2408c451497117c5658a41158a477454e4a479946287c38280d10509287e30086031542291c1dd8ade9287250c11b82411875250e61f823918c1248e1e08f9e91f723ec1168c9891f7) (ReplayFast.packedGroup 6 0x1d443ab8e2d1f5e166c8b58fbd07420b3c4fc8e398eda04d471c4fbd8f2e0fa41d78b1d125624b45908cbb0be215cc3b487710eea402c822843716523fe435fc6450d92124c11886be9f5f1d5c3a883491f5e165c7de876d075e04d41678e39862620a480488071c713ef658e8b21201e2c6a7d7c751172e2e1c8079324913b151c1a4889d0ed21ddc1d08a310b2e1e1445688b71f1e402430585b31e8e27e244ec54711393d3e97c88ad116e3e3c8048e399e8e36ae2d9860a8d1f1bb498945479862151c94d868e8a8f151c3478fe11c861d8c28f8e390d2617bc37c834907d238d427b8dab0eae316c5cf4e438a3e1b5a71cc3a114351a3e1b183a11441151e1b1854725364c7c5cc454786920d8c3478fe10bde147c36b861d0ec626c43de8bad138a2e2408290b10fe61f7c7b388b925c638e42a3845f0f051a3e1a48b99136a45d43478b1c95df1ddc94c436395de0d8c8494cdd8aaa3ebc8084aef86c630c2546ca8d15dd31d670a8cdd043637ba44ec3e919750d8e1f483630c0a165c2f1860b10fa3e3c44e8fbd1e9e27b244ec3a11139017e02f8588913b0d8c2f185970c1621f4412888110ee22741a4860507d231d43e48e2513f228dc3b583b30f0a38bc16783191c3531d61b185e30b2e182c43e8825110221dc44e8e4313f122761a485970eda4cca1b1c36307d20e7c57e930706c60e7c57e86d709da27b42f685a124e61ef457f8f7915e231d444e8ae498eb0d047a787891009227693987bd15fe2bc41eb877723361b6463a86930dae13b42f685a109321e248ce889d1f5a402c978804907da469c71447898d26166c43b87890aca411a8cec6930ea246943c18f51116a38a444f83ed25e145ae1d08a30a17313cc513436386c6427e618909393da0e5c5734c3187260e84501436386c630c2711c58719750d8e1b185e30b2e182c43e8f8f0c0a0fa471183a11e9e3ef65728e431f793f361f48fbd8f922c041d983d31c5d390e3028e2c9c47388c4f64e2d87d23ef2711c3630ec60d243ab8fcd0eda4cd44fc436386c630c2643c5290f7a187a532c4fd213d0d8e1b187630746299263ac3531529299650d89ed14620d243ab8c8714ca390c3b58a350f7a28da1b1cc3106c6048c63a4dab86d2388a63ac3e918ea27b44d0810106aa0da46d54c7598ea32561d0898486c70d8c618cafb074228b21b1c5910ec60d8c992875713da06046188ae50eda0d041d781351e9e3f244028877104e1e1c18b8211152930c654a835318622bfc14786951efe200458083a70eee466c36c86f515f213cc388889b113a215c43b9093209d30c654a92270f7a2c041d98475034620c414490bc88eb027c14b90ac86c7164423a836313da2b947a7876d068246721b1c3e906920d8c7114475985e30c472185ab027a325457e8a951c5a2c043de877715fe42e434a8af91c7a13cc23a8e389c5b0ecc1e98e2c992b30bc72183a11462278c8b58a370f7a0f5c3bb8a35233642e436c8a2709e632528b5c3491c4616443b583b322d638b416683191c314cd61f48605266a390a999c3af026a4ccc18953359f7a1f22991c34d26454cce167878495871a4c56153318bf606243c887a5118a23b4997c48f16c52c0e1dd8b0294ef0ecc53b509f8bce1084349909ea65b2ba419d8b16954f2a9c34a8b3e94ef1dac460855f14ed4c969928afca1fb1de487e532b8eee0f5c8cd5329851e1a541a9908c8877199421d509f8b36427a993cf7b08cd143e224850f197d4c963ab8baaa0cf164483352078ed63fbc0d192070f51427e2a088651ece3dec457909ea6471a543c14a7794ee1e12990c69318454c7e3de91d187b6474298ec5a11f594b8e9718afea637169c224850b09053e7620d8f9ca63341dc8b75317997e0114241531581f2299a8bac7bd20dd1e2643b90df0f1245d423353138eee0f843dd53118eee0f848ea52bf86aa167c3b583b3257d4c3e3de91d4a61b1bbc39e44a98d8a12a2903c09f0db23d7a308c7bd0dd6144490386110c2d15862b0886ca617144c058483b8f7a20ea984c77707c21ee2983d2730dae14a43e352f98eda0d043c251db891e23b283bc35510ee409c4138c231e922afc7df8313062e1d1407582a5103e0742825c52701c122a63da904b0f751a3e1d7876d025a1a3c17382cf23b64982347c76d025a3d24454907688a7114c34750559f1e3fbc82a52f38eda167c4188835104a21dc81383131e920b540aa52f18d2613f4388518f8dd6463a320c62f0c821d82977c06902b1469631391a4a5d70b8c73e52e98c5a18fc3b052e38eae2eb2970c68b04054b7631686350d454b4e31392f0a59f18d431f877b1ee51a8631686350d4138d63548e34a59b13ac39084e491530b3445452cb878226a2963cfef0f5145f6025917ca58b1a541458f028b7f21a42df52c38ed61e441dc90d8a5830a2c7074cf38c5233ca389c6c50e254afe3c288ad1f1e3fbc8a790e888ff11fc35452b9808e4842943d28706014ade1e787c4a56703c415e51a788ee469c5de51178b423eb488b8a66a563090474952af8d6e08ca593d2af07720ed459352af96a60eec58350a58f820f14852861aa1db1f048764ac38d2a2b0a954c2930822101c1e287c4a21b104420383cb0f892a3637c8695151911de23b910ca53307f419a527d81e20bb415d526d81e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc3dc86f516c613e471d851b103e2d72347c133094e2d7c53b8181025a1fdc43e8f8f033e027c44090270a421a3c58b8c1d00ce2a6a347c133094e2d7c53b8181025a1fdc43e8f8f033e027c85a83a711c22cd47ea868f16e9129e099893d128229dc3fb8881204e21dc43e8f8f216a0e9c302859f025a17ec4368b35094e2dc43e68c33162a2c5c7a19171068e1db46118c1d16ea2da482288670d22019c3cb915716ba111482f857324052c5630287cd026641bc5ba876b11522dc42f282e91579129e099886d166a29dc0c0812d0fee21f47c7819f013e2204813887f10a6179430288e1162e3d0c8b88fcb205230745ba8b690ea203e403382971976037478b80e50ae602545b184ed094e1562470ca77025a18140998fd10f922dd43b582971c2a22a43fb8881204e21dc2cf81590f0e08a455e468f8d1e171c2e985db11c12a6e14b80e494ef04cc50748a986ae2af2436cca51102409c43b887d1f1e21fc2f18605025a04cc2fd917725fe06244478b17074e067c5ba8777013e22a43c585d710da1f3461987b910de1bd4997486d8bc6463c5b18abd09e2123c86d886d16ba149c61048e18dda148414b8281236a038a46fc347153523062938488894f123c25348338f9a207e3548e3f0d261a6455d48018c621b3a39cc7390a0213d45a34739967213e459f4625879646522afc35d027a05cc7a58b148a4718f436744a1887213221f7c51b085a13221cbc75b22a10d8e1ad910c8643166c8c141a38a42039a099c13320da4c14190813310020ecc3b5828907e223047bf8831026a1a6434a8fef03462ca458d87a90a46481c58f84d51ea50c86099880106420d4c400813306420ecc14483f1118220c441b855f026a3fbc8048b25137644f2190caa323ba2b620cec1911dbd04ce40083b30f3e0d8c1f4832102660cdc1a98355122624544ce819d0b52208c2528117022238a455682a707a638bc1958e070f8e016439c8d1f0042186411785c707210676099835306c60d544ce907315aa20041d9879f07d21f2456c8e2f0bc2223c40f4133864220041d9876b0f3e0d8c1f483f11f8e230453b8f7f106220cc41b855f025a04cc3248fef03461ff4804913d0f52027c0ce85b10f1e1e3436c860b072e0d747128e050f921f1c39c872f0b52186470f8e21104636ac2e284d501f2139c51384a117210e5e33886d9013e0c2416089c3133a26a446f88e10d2a1a641538625138a26cc3ec85231ebe0a7c70b84d513710c861f7832110020d8c64a85a9094a387488183970abe278c961869900fa286a70ec80106c632541ae83b31c56387264ac32110023254096859f257e41e482e87510fe242c407c89e320a64c7456a4c9585122672190c3ef10020ecc3cf83e90f9238bc1b18e2506ba0c846f98c9520f2084471689c30b2e4b0a64acad9192a2672716d079253138ae144881f87a62ab2400c801233a207c836901d103e20040c48e2d211a38ac55186950d322ca458d87bd244d41b61a9834115454076716901d0b5220041cb89e3051e321c51a5033a30e132280ec801103e264c1d591a71f1e20c41cb83f11c5a0fa41b3901d0f7a389240fc81f06a62004714c39713c5207e400919d10020eac1b1881f100238b4819908d20da04b43bb83e1261e38a2819c777100238b41f0930f072e40764f1828f14692006400835306822a8c400835506a62b841b19189133938ae1d781351f91128625081989c53271434a899c90030e8c7168801146e280c4fc83af263e0f6c51a8e2f13c61a5471486a91fc2288492286c51c5520067168a3706c640748198a0322ea28d44c2859f13c60a3c34a880102fe309a819c3a70eee0d8c50182a722ea466c51a828d13c61a541c3907104b638347bc86a89c5b38b41d18a30903f0d7440f4e2d9c5a0e8c819514da29a0082819d033068227e2819d0330b2e27e409a88b107e2471e14489e28d0f1d64343869aa34f0eac0c48f4725fe2692819c3af13f138b61b183e91c5a0d7481987c91c4a0d4c570519d872e28da819c3a320660d4c4f151899f8a2ab2819c36306ba462480ecfc5140538b61d1901d1c5a28da80ed01d14060eac4c28a2d238e4bfa80ed03301f226145018355075640728c4c3ab103d40ce50183ab130a278c97f90331f1e01a443e8a1b194a4964510516b8bb63fe240fc3e11c39043641080eb021907de152881f03ed3fe63bb83e1115110de3ae84370ab53f463cb868e9f9b124428484cc9b5717bc28e861890470d747e8410d821a208a19ac3d7054e466c7ff8334809b10d47c29257240a0132308c6110dd614442e285c709c6160c3d9454789de46221c9c81d10410d8e1c9854716020d8c57e91dd15ca27b457e8b011faa3f345734c958b2e0ecc3b5812d20ba23ec1d0c87d1b560e221b1c36307262bd42a383e90bde0e847fc89a087430e4c1b18af507d2151c8d38afb16020d54096905d0fe2414c4f643938a8e0fa464a87c9233a0ecc717839322d647741d08a0307a627e28cec54723394a661e989a89ff316a49528ff90c31469e36b92731ff314743e34c958a8e3fe494d8c9520c246761d08a369ff30fa42a3930706920d8c5c98b9b0ed632dc4578f67214628827dec42d0b463e7403a84828a8f151c7d7c3a313d930c629286d6913b10dc5de45479862151c1a48363113a) (ReplayFast.packedGroup 6 0x165c3b5905507413c567b4873c9c433c542318f1e8d0b1a143bd469da5be0a0a22dc69f0d39108e2cb8e2083ef108c22d81f68d3b1a743224f2d86820ebc1f84e398a6a4762343d1d705fd19ce963887c8c1b07f481845af816e142424884e688b70d042cb8135075e22c418bc28d07e107de2cb8f4f06820ebc71c8745026a22c41f8876d0bf607dc3058f450c1a16cc2d78f47100a21dc41388690f0e0c5c22d86490ce6084434341f786820ebc1f8876d026a21f44408f8f104a21dc8bb8f47034a0c5c3c3818500a60a2433a81f69e2f17842a045078922141a76fc5ff20fd38fe21c855489474964251900e9c5b496480780f9244538ae0ff82829c530d5c1744e258922140c8cb4e21869e42c270fc6451ede410a224c44908491c4e34a87129c3b2a8c34a8b289c2f08943c34e058bca3d949554cbf83fa3cb2652c57b02764102094c1291e89325634c8c91869a1e1a62dc6df22da413a62cc67f0d4530d62c28cbf0092120a610c34d1c492fce68f914c968f1a548654aef87a63f8a54dd28125152996080854494af04b452b44dd812a137252bc34f2189292e1dd923492fb167c1ab86951f6a414a49fc08b013911be280846e91db019c855449b893623b245ac4fd20061b7c247844710b645842db8868912b40442ad85a311451ed65f987b48e270a2c389488b9bde08146f948558092292a128c2511c1d20ce2b884e48dbb47744be455f8db2157a36dc69321cd1b0e39680e48abf111c94b887d10ae45e22a9c76b21b10676088819c8a5f16ac08c804c89bb0374073809f09da1372287cff7110d129e1d98a56894b060407f921288eb083c95e446b828e2bba211c3490b2e0ebc7a782cf1c7102be03a8147015d0c6671783ed1c29099e0ee81db070d02ae0998abd094e04cc4d7846b0b52108c5b8826716ba1a4c0558b170eda04d418c8b690b2214b42fd83450fd611142238b630a26316488d426782662af4211846b24561f1c7bc85c70a4a129c09989af253616ac03e8b7101562c5c3b6813506322da42c8852d0bf60d1434a87eb088a120c65f8049008a464c06f80e704ce098c3dd446b82660c645b48b6d0bc2108c5b880ab1841108e09980ab162e0c645b485910a5a11ac09980ab162e129c4d7842316da16a46438b75077614a430c85c90b8e0c645b4929b16be179c30f876d127a01f454d8fe9112a045c088850f197e4cc42c28f9d166a41ac176822f071d108e09980ab162e0c645b485910a5a108c235cb5d157a1db409a85fb068a1a643f58445088e2d8c212c0b71115108e09980ab162e0c645b484a7135e283c09a81811e8a21f47c78475033d02ae099831916d2129c4d78425253616a45af85e701562dc42118b5d14ca3fa42528c91104502ae2d48abd16d24a6c5af85e7127a25042948c870c322dd42e2876b08d62d74210869920ce3fa4252882300ce01e403980f90222008443080ab09de2d8a235c5e7027a01f483584a5066e1b0c5744425894e04cc4d7813d06322da45b68a0f1e8a21fc7b390a315d20d748358b5d106604cc25389af06322da45b68a0f1e8a220486f887f1ece428c574835d027a41ac5ae842516be21dc3fe887d1f1e06042f0859112821484235854501f2208c0b98abd0ae2019c34c87810aca3f3c23682a909ea157c42a8b6288d7148409e90a315d20d748358b5d030216443a8852f08d61a6455e452f8a420d742f0893d0a864aac20f809509961b2c1ce9095166911ae1ae80f90a7e208c0b9857100ce11bc23584f50ace2d8c815819e884b164489084fb084203e40b98abd00ce3f62211c13d16d2164403e85ab20d612940ba8abd066e3fa407c86950aa50c662538133135e24ec49f85fb06324a6c36b8b5f09da1494294851316ba2dc45b18a0f0b361a4c223848f0bd62d1c58b81350eda30d43a88781115a22bc45a885710ce214c7bd854709ba14bc298842308ce1b7436d80a10146109261acb170eda1a4c2cd85a51f5a2ef408d841f265a2e462338f7d208d0c662538133135e2db450785e517222dc43e6831918432c5c6238abc863330d450785e50b2e182c44088770b4a14cc839813d15d22af434a834d26460ba471f8e250ea20b3c3b4876b0cfe332470d8b7520160c642e387b4972304cc5b684a7135e283c2f285970c16220443b887d1f1e06045a38b17026a067c04f8297215a2d741908abc968f04cc25389af141e41cc59fc3a515d12c561cd8b34953701f429285910a5a16a42fd81350eda450c58a869115352ce605480e4962b01f43c28781066e1a448358585245911a622384ef08d102ae05591269537419c456841f10ce11142414a7780ba080a470cf750041225629388950e6a429a437c6650cc6402a253c133094e2db443788e124521ef47f0851f0bde2d745b8869318b638d427b8b6291c304cc5ba876b0266129c5b6886f1fc22d7409690ef157921be09988a910dd21ce020812090df04cc5af8a0f10de2da43f9c1010bd6060409687f320a521be09984a716da1b5c2d085ed0a4a2d740a88abc8fe71fcc3fe8097033121b633286ce884b1094439481f8b3e0d1c3b687ea8d1f123443744a7826629dc3fb8881204e129c5af868f16e2207c58b9171068e1db45b490451f822d7240fc6050d1e1f340998b71094e2d7c53b90b5074e2c5459a8fd516ea)) (q (ReplayFast.packedGroup 6 0x10040bd8c3502e5158663c85611189320e05c8c82a02f010480b8120a2a30d6c8a844dd8b9248da234c46900ce1372424c5e90b3a212491645b98b7221a288dc43d226a05ca7d6c12d1f593f762898caa914f229c7ee4fe79fce0a02803c07d20d63dac0b9813724e13e6e80390529ee70d1c5b247438d3e1d0a700c017003e05247b94dfd9d46087474d443d809210f25b2c1810b262d926fdc599188537e6293911a9bef0a54919486180d204044304da58c661a9a672cfd702ad335693d926703cd32ae0e38da09133060490946518a52268a23bc4b708ed109e0228ce480db013c015865108c201b421348418b4a402a3acc23d1956377c36087591bfa326c95e47599956377c3ac80471812079c70082f70efe37e23acd2c319aa32ac6ef8f911bf6118c01586c11b4a4af47c88dfb0ca2010c68981e71c020b0429f8f9b108222643ac877f0e8a37e41758df6a5874b0c1248df4a5871b0406592bc99571b0444840eb81d632aa95ed2bd1a7208f469e4e319bbe08f46f548938a7e38c2448c24f047237fa214c891112610a43f28070a57f08ec1268ddea57b094c11d8dfea53318e436a410f8a7e00d4075874505aa043a83bc76d253241da955c1c701554a960e0923aa53304c497948a1814e2282942cf910ab1465e0e08fe49f8f04c47e3450b8b4e142c8f29196a1db07241b090ec83430ecc0d090988abb15740ac52678096499a922cc0f0bb6457291dc0b318b93d8e1af877706651376223848f09ba3d8a91ac5e115f546de8db926ea45b04042a15227839a02aa911c1bf23cd04be027812f02a5482e0df8406a28b0e0c8a24a658bd22992903c11d240d3df691d8f7c809b047402641998bd204040cc5207822a029a207c293081d480e1d38b8ea3cf02cc64151d9852610327dec4310bb2172428d925907de14bc077902901323ef484351d78b06120a218c5d90b92146c218809b099147063308c589e5307740ec832a9a4b349479f84631e510d4e1a986990ed643128d3c5f1085a131a8cec3e501721eec2eb85db09d616140db5195814e09bc92050dda1ba182a8a8c2a7077e40fc8a88386a31f024435b86af04651f9e3f38a4ca31307740ed8390908b14dc15e47e78eae29fa036c8450fce01b24a3c601128d20063138800a30f478c89951838f620a0a652c137194932de3b58cb6a2ff11c4354517980160afa7ecc3c307920afa739cfd905ce4baa172c2e51ce545b61678f0ea2a30954203514f8f86489a898c347208d22ae89886448ac720c42b188ab1fde45362ae914e9ed704ec03b8f6a82ab04c41a38154a22f47043dd50118d9619127c2c5ed1f0a445a73ac1452135373e1e082329b4746c42ad90110986168c8b34bc78a6a14dc2e885d3178d110632f8440884f127423084269b4316a430f40619f2a080c030858888f711ec8864d379a6e369c6d082051b4534de69b81971a6934de0cb8d3b040a34da171ce7505c60b941658dce9ceb453416682e71ce945366da82cf1b7134fe9428253047a34fa8a1c327199144e632681cea24f081c0e751218bb606da88dc299038a429a886c65f0d4d441629285a70c2d440e2d58f9d004201dc24150e787764a5286cc18b035d02d628980b49cef07c414140ad827606e405681ae8a5f01f42d585f1085a496428d852f0906044c7ce80992271078e27981e2821303ac0844dd18412086c7504dbb9ba236ec1668e769ba30b8c1658dd09913001c00981271911316e2798c5aa19b03bc0ca50c58b2e482a855c1810b2e17948bf50958b2e4492846c1c11ef141fe29c8533024d41f683e8f030e023bea83ec7050e063cc2833c139245d417604d80e6834f062409a83b5034d0096027802500dd20fe213883f102910a632c880d107e10a40e74d47a10e4c726a0cd471a8141563de81c1244d05362ce8567029a11b22abc5a50aad01362d1804ca09f1aec1194f0fa09e39d416b8f0ea09f0b0c1658e7ca0874a9c7f88c0286ab167c1aa8784a0831adc359838ca0630be40f6502b80b201fa6f6ce611cf208447244db79b6e0b5473e4d478482093c1268d709a83351c12482531a81351e73582471a8d37966f68da10a7e37927eec68b2355042e882810a8a07140c7ee502981de047a629c7770f7502d605a8c53038217142e484e50b0a06ba812c65b0d4d407637785aea0071f0c9144ff786be41aa7bfc7bf1efd3fa643e8fef180622043b58131076241da7f1c00b000e0aec3198202885304142144fd99baa0b946db4b658202484a5a4c12d23e51a1e3438302965b17943054a4f8f82102a1d5ca4f07720eac5b24a4f965a0ecc5a444a7894e293a629c1c118a53d3e1e78f4e9e2f163478b4c4f8b1e313a644c5ab19113f3e2cc907c9f8f0d1c86648c989e623227e0c3471f813eb62c990248ff313cc3fc486d90da13227bfc3cf1e9e1bb414a91d50f2a1cfc36590589efb45cc3dc4f7b8e8212d439d4f4b826a3d2a7bac6f511613d96399872709951d0e365874291630f6c8cd41a19f1e3fbc3d387a90b7a06822b1c3b3106220dc4588fef201226ec2b14f5f8a7214dc15d4f538dea16ba217c51b085d024e11780929e8f0a5c7a34f4f8f7e479a47dc599025a0eec3b790e511f616cc1c44f4b8ede0e227a3d25101c1069609681a49e3f197c39e4e8b84823a2a1d0c8fb025a) (ReplayFast.packedGroup 6 0xef6007801f024218fc5e2897311c625bc99288871102409c996892523ba474c4b44015824e030c47c80d5001e18fc00f80150242031499288e312de17944438881204e4cb44928c471219028e05184f50f0641d2062c47d178a03144b184f514ae246a062c8db11b204a446940a38be6256a00ac1270df2035400786350c5a005c31d83c50146432463f8769002a1a8c149840d08120cdc062922f00fe3c0c7558d23041e243c8228906818b106486b40a38df24b7406a86cd0c760f1430086f9024e030c0cd8419083618d400b80a30b462dac062848701ae03641b1820323063802051c9590186035447c81270d9a48bc31d879f07d2484c2fb86e71ffe028c46d89491202249c2cf812d088e1db43f58c2508063272051c4f9110e220486f887d0bca165c2fb8413077a43144968135068e0d1484a88d7119e028c050844708ce11b4433802b00d614c43f143bd910e2204813887d1f1e17942cb84130ad21db43be9095235a0ef446a88d10c0e42c405180a1105a009c07d87d48dcf0a4c31d86cd0dce256406a88f9024e48bc37c84191c7a3c042018f1d1202165c27c88871e5e220429580d710ee17c46908781201608943b68c1312051b9e06a88f9024e48bc3a8895112021b9a4a8c7510b2e221c44088770f021db47ff892c9203240446d4783868e249a373c783116e4024443896e8d9b035431d83c50df2049c20c800f003e18b4974811f11d6156c2b985a30be2432437386a10a56255c1498bcd1c6e3cd479584030efe311231dc1270c761be420c800f003e18d431687c50dee2544974811f11d6156c2d185f10d4214ac4ab86cd1e623cdc37d8f3892a3049c5b9863b0df218d437b87c512a20a4c4aa4b73878203524aac00f0c7618d4316801708120d6c10182830d9e343405e8d4092a31be409387c501aa1d861e091d8824f035420c863f0c5a049c0e583c105261d82093c127263a2dca093c419177a258c20c8bbd11f203544ac80c312a2049c2fb852d0b222534223892d0eda04d4433886910be20148518f43124243b44ba4951929a10645de8dad12a24c8c4aa4951801e007c09089730d421a4c7a489510c7618b45dc4f4991c604040e58dae9b5b10645de8dac9c4722b48984dad801e007c090841912c6108447181cb1b591d863af876114ce0bec2034d2787822e3a480c357121d23be69582411a4d030e06a80c320ee2402061c96f120223bc0614c578eda04c44334bf9a0160bf42aa494785e20bcc2ad4915823e156a477d22301a9031620c841b0902031424348eb8832003c00f811f25d215622f9c9251f9623ba27ac1012245030e061890087ab04e48d440c381860356909893881872504711897501aa388c30184f50b46030c09c85f28187106420d88eb1fca030c1ea48eb8c064b3c09588f911c624b444391f31fd117ce0dc8fe5259d13d64a6895909ea4a5c43e84470b2e1dac0c7800f003e007400b83d9213a426c0958c5707620e8c47540d58be603545fc878b128223e4443887d1fde3fac7a445f39c4625d206ac0d50ad715d41a9c18f07b2426a06ac0d50c0a17ca06ac5df1c46256406a89751282253427a8353122903562b58e2312b2035428c89750dbe25ca06ad1e70836106424184810ad61b641ec80b3213a03544a3456b9c46177c4ba856b0ed61ea44a083b11e9342744964e238c0a388a673cf4919ce0552997c58721354cb68b8892c8187031c0618482a64b0a9c1ad86869223244471e53238bde41a298ec1cb229d2ee63678bb8a6330aec838530f8eb2383a983c07d090d34fe113822119c5151e2ca854710ae34fa85dc69721754bfe1b08b8e9b431f0c2948da090bb0d5c42e51558f22455297cc8b306ae2452979c35f25e30f1c5c74625838a0d7c3125213873a23e26d6c1011b59244690986931221484e909894a97ef0d6c5fb4ebb9d76090472d52eb9d6a090472a52c78bda20ea8afc1b90272457a488c699122148be34992138d2a241a8afc3e522bd46a60dc915e903f04c440f513d838248a2831c3e501660a02787c5f1166d251e96b82828a6b14d420d85a5128d36de0e08e4285bf14a40e086d685a7299c6048bbc85a30b4416f82c905a636da69fc87d233d253e4a78d3e85cb3c3c17282db1e1d39f60e290629c7304c48d490d48f4f1e4436f87a69c6316942aa4bf98c06063c71c41278392003c00f8bf922a2049a597c5a524250b4616f8b2f058e0b4473e4891912238c27f8c1bf247533962f78616989f33f4806485d8bca0ba42b488b2908f163c6728c4e8faf17943c8913d0ad73fc493744698bee13bc223852d0bce10843eb88670ad6214c423885d08d107ae85b81ea831b06fc30180b323ce48dc9178293258e17540c685750b0e0184318868904660a02963c1bf0166479c91b829304f60a0c0c690f0a4bf1a5492f52c384323a8292fc4f9218941de0e091e6995f1db41d78135195d418641a834120ed32be8308caf2631451e22384f70dbe497c8a352bd840e3b6a938c5d9098d45ae1f1814522d6426a711c3dd031e388c84d445d82621db4611845d183918463de8610a46714a436b521382361562875c35f0b4a0a9c879811b21d6155284cc3bf171d3ffe1e2932b054e0d6c7ff903ea04704e40dc902298f30ec48a5833f213130d66188fe10b52149491590a700fa))) (q (q (ReplayFast.packedGroup 6 0x4044d440018052317c035800118724b6c01f406b8052317c1238bd4807f0924639402980522efc0008c390baa174c2bd856d007e30243358bff1a1a344c93d800717aa0bcc17c819718c60e3c6328179029e25e44bf821304560e541b68c5518e2260463383c725bd00fe63d803f000230e40238c7b0d423434632866102c100fe0008c3917fe00fc6328f9118d601ac6388c9b20722f541758c63032e043a035cbff000230e47c88c6b0a7e15dc2b680290d22121c5df8c6b08c6174429985c31822033c06d8bd518da132424f8b78807f00a45ff857b0ada0cdc0bc8029177e053c0008c3903ae174c2e885330aee15e47c88c6b0a7e2664109822b18aa31c4330825f0d060984775803f18ee13ac4e089bd0dbe26da014c001187201ac0148c6482c31dfc6384029a5f64bf4335802880d7000461c803d0baa174c299903118f601ac5ff8c1b1f220bac6358c63071e14fc0878125873a2d2a035c03d0a6614e417b8167024900fe395871f178d00060b0800103e2170c2b680d3019e1862000c90f02c200047d88c7c800305840008c6507fe3042000c1610002244460840018002315412e8c6707d617542e9838d0af6097c0db8bf50aee174413084eb18ee15e4775803f147e29ac53982210dbe31c463e873514dd00fe1d58c1109aa036c636402f809e01ba014c30f18e1000616b82070a6607e440787e50002196432986570c9a31ac6398c7b18e2110c01f8bd5177e00bc028806f00d6115c0a7885517fd0006000802904c605861208c5e805330441268bd5005200e410381f917ea07cc1868c630a6e0c2429c82bb1016204c19b81df0a66058495a867522f631c2014c1f9005231ac01b8bf500a609345ea880f0fca2efc10382dd0c4201aa0f9c1f91016204c000820703ea07cc33c805318ee09e45fa402983e22044417880f0fca081c299804508ee31b41628c71007e11045df84570052014403886cd0c43052c4868bfe88ef01142998477096e31c468c830f8efe31ea162c533088631cc02286750e0e1a6c22b877f231631ea0fcc1f90a660b12000c53300020b1632c865318d631cc22181f1849a2f52000c001102a20342bc83370af607c419982c503f3449c011802900662efc5ff8161182100062bc83370af607c419982c518ce0c3c1038533122e20744058001220207e46388621224e00dc0148c6b007e2efa000c2070a660004028912722722efc32c8c71007e31aa162c2c1058a3d7c631491798ce0c3c2bc83370af607c419982070baa174c29b853905ae0e3415f8c6303ea0db431182a09223101463e41618a6614e40b08120921f093c11c8c72921b14cc29c8872920f15b48de42dd841200a416e814f25ee449a481c903120e092411b8d5e920f091c481c90304a608f46a949039ae208ec75c49019146302480548f190ee409c86d48eb96ba10845b442e5a2da0b921c0ce7305b20b5c16d8db886ff0e041bf48e581e2048246ecd731ad5236e0c791b28ac70ecc2b1467b837e49aa32ac67b1efd13d62c684f482ab167c0aa410f8caa043a46cc13d1ec5235e2c9922c91ab16847c240eb85aa03aa469c59314c911ae1f0846a91a32eec00a467b961a00522b3c5670cf5233e098913a916b0d3c7e7482d8bf222d23f5c4f31ff51f8e2cd8c94866b1ddc19a47d583263e0a3c1c60515251de62cc90b08dcf1de457743ef8be20fba371c3b316051b360a780708d43011c17b81e6848b09141258d348c7717c471f46358c6a18ec7ab8227044a33d231dc63519e23a6c1148ea28c6b18d431d820f0422343a31dc6351a02085c76d4635841a08541098d048c0f18d43038ded041a085473446358c6a37f410c82211d3918d67248e47044e392a303c20504164af22f9c6030bba15ec0d8456983b6002400e808d1ed9157e0f481e70c52002411945359a5e34cc1648d2c8a633da439d446d8b5601ec0ba44139c8617bc7f086e2881f18ac87b440b8dea46721dec3e50dea02e47be919d0f5a445a093c583223903560e385a9190d005647c801501470e8c4a0401591f200541d28920802b035400a83610146049c0e283c1018b101c20582990f89030e1b0800f0c7e18b487982a7166e1d7c68683008147005406a83c525fe00540e280c50f7e23e40518887110221dc43e8f8f0b2e03541e280c3030218fc00f92e9077a0aec4969085081e2f148388b36881f1db470c830b0f090ef6974853515be2f143508910818b0354864876920de23e40518887110221dc2cb83c5002a18fc00f8635002e0714717840f066e0d843c282bb0406386c6f982cf0622245a051c12712dd005606180d511f2049c00a80c501460ef44b7859f12ea312449643bd91b62fc446a40a391c6028c09683bd12de47cc49043bd8832304c879855501f2402c3a8812d25f225c448091e8818b005406a80c521fe25ca062c0d5078a1e5c4ac80c311f2049c00a80a3083203142cf812d08261efc4b58b29110e0ef41a388810ea222cc43b902701f2339c2ad85730b4617c43dd894b128a157c4a944138f2e03142cf83c501461064864857311d6104c44383bd11021d4443b90270ab2402c673907116520bb48e644139e9e25aa1decfcb1e9e2ca2062cf4f11b9028e1de80c511e2028c46d88d523ba474c47240c5801e007c090863f264a0312051c47d0145) (ReplayFast.packedGroup 6 0x12640028baa948744b453f4005800a28b24ffc25d1ff1259e13980e092cb09747a7495f80fa1a924aecb2122ee29fa498c76b1c511d0e3028742800b0e7451680051695151629090d2840f081c30341bb87a60674153907a8127026424a81930152024a002c0050141030e3649010800b00140dd835f077e3ca409e892f054e06747fe854501860cbc11787730042045c992492f874a2bea485c35f213111062758014837706ec2208b208e3f124437a91731161110622085e50e3d11068e98bb0837706ec53f85e508822c823a1c7c5081111062cb90e4800b28b45a58441000a427430281cd015629fa28cc5190e8511065a58005088222f60df8fe4888300144df8b93088222f47ff8bb0917b29fc3cf83bf06b60a9c19583870fee2204813887710fa3e3c2cc8605025a44a404f832d04aa09b43e291810a42056656a8b9f0ed60d5c0ac878704523662220c9bf15f6108e3fb8a7f01fe22048138422800b2e4c5818005014228b21a1c099218d02861d18b68800b26fc0508b0513fe1fdc4409027000a297455483cd026224c449785990686056403481bf246e02cc59d84311ed9001647d8b4d000a24bc290865481432c840508a2c81fb16148a040a1a44626fc2f288bd08822a4c45e84410bca2594002c1310b32449404f87f71102409c43b887d104a17944ae876d068e311c9308c231586499448580fd000a3d840508ace92bb04c42cc91250fee2204813887710fa20944ae895f068e498407e800501423d4c5ce496595ae2eba220c3c10fee2204813887710fa2094098859923a611044b38965224a027c1a39261230203f400280a1174122f657787f71f961d44440902711f63074033887718461a441a3813124c203e43b7887d104a166452190ef117a29d414d8521215e0c1247ec5e514fe42d490791d30e3f2eb46238ad48883099c813887711fa2a043df91570e3e3d6452190db183a15cc2c18a7500ce146c2208742960728b44df8b210fee22048138dfb15f52b5e6238ad695df179447d8a9394fa311c5214657a092161c8ac41ed839630c42d085ed0cae2a4c54281ec95270a4c5494adf95be093c1298d4495bf36241268e8c952717b483486570b422a4c92b8a998da63502549c6570bda41a4369865712a644246a04a8591462fe2480d1610b6a45923d3c3b90f4d22562ce8069217507b6902890103da2252539c6c5239115868aa848f0ac129be2d481bd027205d2532c5ef1dbd297e0ed81dd1a39294e8498ae8949f0aec17149c181ca00e407149bd816212444b849b79b823b8416a8ece9333166486e4995932a090494849959cde091c6a442e79b660b9c73749818a66495c49f495ba5d608e44ad477b8e8e1dea4bfc62b1b4925ce1018971800e004404e467580a219d491f496b847237d24b4c23919f521b66b5823b1d65086610c886d1d7d086611b82471ac5081e4b4821925ae081c77182051d4d081e10392c292d339fc7388225041a33ac96b8e4e92c7086473f8e71044a33aa10cc9631a2208646844963843e46624add2eb046e399a4abc95712b308e41208df492af378411b8dde92ab44dc78982371ce1254e4a98955046e092472c49559cd608f472849538482093c7f648a5914a359c1248d7c914b094c1238edc855b0ab445249518836107400a851522c5252e5938a5314be0edc5424251811209424a4c08d01c525161268db2924f02246e744a58b3e1292492c9251d5e09047294925847208dc730491b9c8a08dc7234917848208e474c49118dde0054132490f830204b47cd8198801b006c006490d8bee476a46fd217048e08dc6b048db91b608441078cca91b7330c1148d4e91b3331c6a682171add222e341828290db08ec6ba4845908a2f6c11d8c60908b08dc1238bd6905f0064005809c902b1a9c3a0481191163852407c527214d08d611a80890485203604493028eb307841458e60846b1d6412282351c1d094601c809c848b1d646ff4235846a37aa121c251048a37ac1218d3c84a337841288d3a87430e844bd480b81ea06523f4c00b01ea3eaa345c68b0cfe181a3edc62722311f6617c927a8eeb0f143518d150eea466a379c6f30eea22c23e9c3cb11b11ed61ab8b648a0b141430e417782ee04dc6454757823605ca3a7cadd0d262b22395c3cb149d1c960e2807902e5151615381fd06550abe157874e820f041c10f82251cd1041e76d821b1cf103ae0838544800b1db47e58347184603ec60e804f000a1f6c3ec881701d6074418a471f8f2e1ed20d1c29903451b3624890e08cf31f4c3f446578396390a329d20503cd193637e87051c1d188e2c18573260d188609188e5060117460458fb68b87421c92c43dd87ba236a23bc4771326265223bc99311bd110638f872509110fae33086a287571e4c3ca900124a50c3e1c092b305c90c260ec81db04f90b76003915a820b0d3c08287571ba90b1643782db0e750976162879714060e6412e42db8cbe197480542c5874a097214fcc47155909e68d39133201d098e1a7926084c30e74573425f838a04f47fb425d8f2e2b9c1ce89ec83f7169466e41f990da1b4a0fac539108907ce16d82d9111907c61ae817883bf14dc299875e821f043c65a4161980a32e429f8ca8821f32e43bf8ca080d71ac48994003853e0a84001862303f500fe1868a988053)) (q (ReplayFast.packedGroup 6 0x2d6609685992249293e0058041149d0c9e3138b58864b0c9419342c58ae60b125acc6310da9138627084fb09e22d625adcb7d170a2e542778ba2957746c43674aaf96ee2dea09fc13f21b1278693e907089c32d6c2778b6082bf01640af835f02e24b8223ac4e108e923f61a3899e81ef03dc83247dd8b9249c231fc5c70fb9107655d83a313c10fae34183ea84af096c12b8c7f155d106e31f841d11fa106a5edd28705710fe61fc889097af49f40ba4b8d8ae6475a557d04f0f6d05b629f800482bb05b40ae85888883198468a41b7a21606da20dc41b088100be231802e907f076c7b7904e8213053c084464b8cb200dc104805108c220fc956402f8056192c017923d155d0c9e193858896ff199c97d4a118cca459a234c58f08d128165088c69140a0ec44f84a1193fa28441db89f296f72dec5bf84fd17192f567dc85dc97a307145e84bcd946a1b145104bc794c6435452a4bc58c5618e43674bbf8d761e722f5c3a30bd62d7a5dec0ab14e12eee96c8a68823f047c814926c9773124c0488dcf15852ec61078e4e975f306c0f3804702e5230e93d88c303cd2eb61e4920a975718ac94c4ba1938a1b144da4b9f96e21b145af490187763d2a2b0c4f30ac1167627b859d0ede1b7c2238900959f2b3c86a48c18676454a3d3c13f0316426a284c4910a1202c43d342a980fa2302088c111055244424c4c6991709238678c88e0930f26246238986973b0ec491c4a6f9ece107c372471189ee1a4c388443da26a10f4537489b838220b2388c6df0e22226c42b8fef228d2cf6098906095ab1a7486948d783722b520c6c3cd03191a7620d869c82b30d840ac42af8f320aba0efc66303bd01ae38b806a8dd70bcc84746e58bd2235a370c5a51679159e37286e10dd6005432245658aca159a22ec59f08b92e4e2cf8ce68853099c5f944138a3e104a019c0330851106620c90068b0316046524b838b3e315a0c6cff103192de60ed919496e7072c61a49118d2a1d3a244cf9d09111afe4888e2b168909967b782650d7d2dae3cc8396969f1a9c3034b4d8326125470f41f1827a07c25a5c751201e29e25a3c75d08662ef2521c3e50dda496c9038a42961b442c586489d8eba2272532c1c7246518ee08e863a8f4f0d0c070417d82fa1e9a250c51f0bda14cc2488a65261606441a184a11a3d1a76316863f0d3904363769062805b00b408643ab8756417a5a2c9111fcd2cf608c863a96770e1c88f838c966f2fec593c8fd116103f61ec80b901fa1392586c18f07b22c32591c39b16012c8680a88fc961b46248c248ab9ede22aa21ac4350ab10cce39a83329187345c4614b058866156213dc1d903b609ea581ccfd0d9d2bbe2948caa912b225430c4ad58b522bba056c0ad15a92bbe29490d10c312b5e00a925095ab071c09c8ff3016a00548328021022e29ba38ecad506011a76488841d23e20052199c71d0d390cbe3b791c482f704e41ef832f06660aa40fe88a0827704ec039817a95ab42a417f4acf921a2312554c3df1ce92a4e3b785f91e8604d47c54a7fa0ee2a1a442c7bd110929f62f490531fae235a53ac7cd0f71290e3dc87b70b0e44824dfcdf11c1a085c66b495d895a12ec2ee492f802604dc8d548fd8dea005480048958b9206ba427cf53114d20b67dd85db181d1ce639c8b4f0e722cf439c84f716891fee27b88948ac31e442fc85608fd721342b98ce48ee70e8c26e47618862347a26ec00516d1115e44a80690ff6213a002c005145904963b9832e800b00140928423125d07260e48da088470d846934263868a154a0acc1170e490016002826302b21f0c0e58df6800b098c9118005137d0cb63e09050800b0564002832d03960a4c5d68423173e144c05b912b1382038c04e89711eb601fa211c1cb172613cc5c185250da638dc3628bac865b056421187c108ae072c131800517260a4c5d8832d173e144c895806709ba29f427e86931c6913765d683c1172613f4713920f0ed61a4c8a89005069e2bea196ca7f0b3a04b41968bac8847056413181cb0ec10cb63b5882c84c7056419682630f8613748264263937e05641968c0d08462d2c5908bb10b3e4354463887704c5108e0ac832d03860f247fa8c0d000a2e4c5a58bad176202d48468b9f0fd62e0a196c9bf0846056419687c3000a2e4c0e58529245638ec5d88611173e13bc5c1432d865a05645d887c102b2072c9158b4b175a2c845c1895d0eda468c898432d88460cb2395c1cb14b9108e5218b4a865b05645d881cb0f822a041ad872a82b328b453a9223137e05645d588fd14e905662118bab0fee220481388770b3200145c985eb152629fc5d8812d224a027c554829514fe04b453a83bf0b320a9c1ad8ffd207e0cb48408ac304da2b5496687f502b2149c5c14ac38bae17641c54a9394ea108c5d58a7f025a2a4c554cafb253a2b52549c7c50659108e53a8bab084623f647e8b208847108c7ff8afa9503097488744a9812e12a24d8c0b918b9098e5d68b21168e2b52002c263000a2a0453a8a7f206e15d48174263800a4a6c51689bf04c600145408a750bde42945918fe11706400c5d88bad1642452c7114263937e001454090031fc229d42f790a5205e26c45c18c13025a2eb45d88afb0d261dac07f834f1f6a098a540c1cb000929d65a5839d145929761e38be0800b) (ReplayFast.packedGroup 6 0x7143b1858d01f205cc033812525c614fc578891108dd04963548a8d1c7903ae00280ed1e8a21fc7b3802501d607cc6f14025800a03b47a2888110fe3d9c040802906d616342f28125111a150c97184151342247401241258102001408089a081db001404080ed014e0552076c0291216020400280a70fce13d44c84081810200a48e9842301da049400289c715c20d5c6f14125800a03b42c68c4905421dac1e0800501da3d14440902710fe1ff40c082990b1a0d6c81f8ffd04d60494080812d09ea378c0cc91fd02a61dfc04a825300ce3bb4070412587820d6c1539081084a3ff44a8903f04da09ac002858d01da3d1443f8f670bca1c7443e82990a5a26e4092932504f603e433086671c0a1cf404b852113690496315812525f6333c09580e120b6149c4d940ed800a108c0768423078200142c680a70bca0a9c609835b2102182c43f8f670e3a3e444c885b314921fd41ab8a7913320f7e2939224822318b420d40818052108c0148081000a3d14440902702222ca48b889c4822300147a28881204e1794088917112c504460408111000a0a864d2812d16b647da0a6cfff0f890446211808102220012040c60506b63ffc04041118b1a17943058881204e04448b880050202029c594885d147504462f280a7130e263a040c7c500630a4c8e54029810200a44b2802901020e743df829917ee0a840a64029873a0014088839d010200144508f450b1a0a645ab868906b64bc43b58881204e21fc7b387fd10fa3e3c0c0858d014e17d42df8029025a44a40cc81530062027c04a806720962d02150c3611cf90556526885114a903b605380ec810300141ce8081022304a45734081873a0204450800503020d841ef8111161102065218005073a0b045aa8f45110224cc49b89a9004b0204012414d800a00a44d48b091fa62ab2097c39b15c903b62d9899123ea2952012cf451102409c43f8f670ffa21f47c781810b1a040427a812d22520664372815510ba0092040c69309ea05343be90be806304b422c40258ea6054c0978081004a00c43f0881d0f9e0a840764a43873a22860538a6287bf07141b08a5c82f7029c0a1c39b149904469019220814f050c811839d14860e8c59a407b83ca0c1a03bc07b022204e41ef817b014e22842c18077197d2e4e0ee90b6970b0f3492a4b7790fa22047f7887721aa2b841908b8a8df71bec77b4a43a0ce050a50fc129000903ae2f28605000a11f452180ea82872ddc2cc8a1f07461fdc4409027170a050c6218b168287050c1d18ae8970b287c84e814307462c545294b779772287e7f881bf02860f341498365080d1e9e2808693218915961d18b5c86a70d9c181414398721fdc440902710ee2ddc0c68353028615d41ec87a7031e2aa450f8565170a315c3b981551f8e2e4c07c85c70852012c2a68367060d315e8b88b84987306345dcc3a3135d2e161d18b1696ef0634155c3a30555287e1d1818d16ee0f641ef83e5135e2cd458b8a1f16e92dde0c683a3157a2dc45bb8367031a0e8c4d785e50c0a45ac4988b7496ef06341d18abd16e217945bb8c47162d2dde0c683a323de0aae1ce8b34824b0aac0924b5b86ae0d1c5514b4d9f22251a5a2c1bf01892abe24a8bb8948714ec9004309852a0c2208bc4ef022d28461a38b7693a32abc5ad402f845200ba154c5ab0551043614b810c925f072495546bf800a274234ec4c314211596321869c882f105c2b2427b84f61afa411c27b1689006e00d8b4c82f70d740bd47e980321fa20bbc82302ed246e34e8a4291b714e44974675842e19d213cc51b04f1236646d88d8922f245c48d45458d3a15120a6c7f71102409c86f887710fe3d9c43e85990bea14043499047029a1162053c0b9002a029a3cdc79b235d2b5690c92af1a812b46439830692c7311c4ce407b8b5601ea22cc52d02021b94433845902a517fe14b85ff203a109428a9115016e15dc2e285d701c6270449f47d789da2b522b1c3b30ac51a267ea8c388b7f26a45c287d7130916ce4e98101132100a60148a028b63167c1ab92ee89bf445421280b70dde02447ca827e8313163c09a876f0a5a17e40c484de89af13042134207840e4b544b141a78d121d020c4c1350a5a06242c7844710d216fc40284d7034d158e41885631f1e3fbc2d985b115a131565ba83a3146d30e66248b08986b261489689d2985b07148394c258d2a210a608cdc51dde303e29f8f06981b14844b84b05823610da22bc19b244d0b1614a82c4886b168c21a43ab89ee167c22b43098dda0f3c18482c58f7e1bb47a783cf23aa0eac2e382c48cab0f3c32a86ed061123062d18b04886f17c421b42578112095a428c76d1181179e2108b8888af0d5c22b41798dea4c2208bc4210bce214203dc35d027a045c03d81788213009c0844c058f22280a428c44710a12ffe2d08b6897eb17ec09a876d1f1645da5f9ca2707462d8a5f8cb71074628d25f0ca7114db0e8c4e946e38ee628b2253c4a70dc5016e02d815c93a329b41d189d09747166c8414a3f8bf238e2425c0ab147d1fee34b884b0ff52e561358878908f01a44234b1999ae38341118de08dc71b8c95d8b1896f729c41dd8b168dc71b8c5bd4b8593520ee44c8410593da04144c24b7d8a3e41720bec17d22d12dee6168a5096ef1db487a4b6189d2139c2b885c50c31))))) (q (q (q (ReplayFast.packedGroup 6 0x38b43c280e10ea210d404e4743921618143a1835b10c21f14444903911424b1451a48898c0a1f141ad833712160efc44489551a96034406480bd040a0c6c1368ac309ce228451b8985146a289c2cc8695051613e465648a18bca0e9457f89a112622c02444ce151bde0a2c0f08afe8e870efc3a1475993da26144f1875914690416012800502461d8c082486190c2278a0f9c1f311490ba63b582e890cf08ec7584861814e2a545248b491339213e69d82411a69211e38b88438f020a023fec7e3169a48723f0c38720ae0acc3f047e792a635040448233209e1bc498947e39f222fe23f0c6eb0fc11ac63588aba8fc3499c48a47d384b61f3e95f927881db43ac2d2853301d91d661a5875887370e6c4f5471d93362aac8968a4485b31c7416c47b58b2e381236ec6dd12ed117622e89fb076a27523c9c8fd15c5126e7b387fd0332126c372478989fa1a5c4304781816e2b5a3a7cf790b8a32022f3c9a90f6a298a251c5e71731116654489c70f6a2b821d0c6a9253616a43a78ac9159a2b7446484fd08422b4c2898f22872f270c4d289c71322165c624434d8f260e5a195c6a925ca342c251832a82f703e40bd42d9939627ac1d089ee85af0b5c04089ec85af0e6c51842c39b960b5c16c82c31b690ba61a682e8869f2c0457288fb149903fe07f859f069e11620e1c1c30ef30f0c203475793da009457e475392f60d1c4f3471d93ce0eec4e54713860e03c418046899c5a0012320c0bb050518b6592808113f118ae56c808113c5189695b84108c1b0b142e1c02515b116fe541802513a516ce5ca80dc8b1b0f34524456184d634da2abc1830bd2072c2d385251ef23f842e2921b1902155c5948b2b163a158458f45578aae060c2c68695176e2e9c3c88ace8b1b04c408085910a5a210c3c38ba9115a22bc45b85f710ce3d9c7d984450dca40ec0ab4557973630945cc45438262211a27ac9a916121db4098897d16a911fe50c855288df286c45a8e2d0bc6288222ec3b9076e27321cdcb5107362bf210dcb190436334c1148de8883717944cc4205840a106c6e88bb0858b0b144ef4459a1623d548944205883633ac1028cf8883734246e88e70857718ac15d43ef946e274c4c288fb13f10b164f2911313b10a8601d811e853f2864862421b9632087410d8cda82870c1c0a1830282f71aa43ba862702f5097e330877482f71dd468188c0802b099c3cb8015055a10a20aac599025a222492641538eb62fea00ac015016e04420a1c2f1250904f61ad83bf054e0cac7fe8267025f0a9c306822f046207fc4a8908882531d7468640ed879609740768c5281030e7401280a714c624e449a8129027a04a40978ae7014e298c0408887169222044d488771bf2054c5a0412f814e298c49a8939004a050c097813c828717945aa812f053e2c22097c12f185a0092097c0a714c624d449c8025025204bc09ecb0923ba0b145ab412f8252029c53189a9004a1794443888110ee409c1ad829917ee2d5c3b58597155a0d5c3fa87790f0a2d0407c8751086a23046868306825302045a18b55155a221c441889f09fe1c4a076c7d30eee180409e825f0dea229a062c699154d020601285f10b2e02042d28f0f01da04a4596888110ee24d42978b41018a2b9c097814316aa05ec0a9c62516ae2ab43b587e2828714043c4412f869a2ab2062c0c5004904a645080ed804a02042cb81431faa2cb443e8f8f22ee03b4062812f0c4a2c8a076c597165a21f47c79177004a16947ea85330c0a054c094812f038a0d7c0768ae10f8a30845804153838a165c596888121be21dc01285f106c2155c08d90730eae1d4492c8e1d1652019c3c08b1b0a0240f20a1c0250102029c06281428253403c320852e8103165c01280a70bca04a404088871102409c0aa8a63127242d409683a723e62b9c0a9817b8d120c245ab4153825a165c0a94177a4b202bc08a85c3068612541f74081825200942f281550fee0e6c43e88811f1e409c0bb8fd5216a45dc1d380eb01022cac496892b0589020604087f505322fdc57040eb92420c245804081825a165c1ad8f2901d62534162808082ef05543fb8881204e21dc43e8fef0252009405385f502f6148414c817714aa2f1c7e08c1d18462a2453c84650f7e32c422e4177814e1fdc44088770b2e00945fb8a8914920d5c4788b4b237105560948025014e16fc4718309138d04a6012839d110e220443b812916aa26a40aa8b091f824c845a04155825a47cc5738887216a0e9c44090270b2e00942f2815386b603ac5a087f5155904a6053839d1316029c53080250252496407c885d147904a605385e514b61fd451e40eb8b464964216900f0a3603e4075412594f21fd452440ed8c0204f43e98777109d03ae0a982f500ce441a062c1c50dc216945828361023634340bb4081911e2e2a014c2471289009650f8025000a03b40408029018a03ac8e98b0081d716346248ae4818b009400280ed010200a430290ff077e03ac0e2835f018903ae4d08de306ae2a52012c005025200940e280eb000a03b404080290b1a0494702809515ca04d4892809f0526349c07180dd02ce11fc03e8a8d1b5d049601280eb000a3d1444090df10ee02042c68125066e2b943b6878715fe1a5454a412581f207140b9807d024903ae075835f0052071430292a8824b) (q (ReplayFast.packedGroup 6 0x3f8c17142b78ec646943bd93010a66169496a92d100c105c614c81c500ba0fe41e0840d0f7e09840b88727086905c6007808910f24b240b8807300fa01e405d90651a3e03dc15b82830d0a1bbc37488da81ef003c0b380f68573189c31482330022080a02ec29900ba157c088405d80ba0a640e2840d12aa0ae413790ac857325546a58089124608cc138853080bb0fe40e482990f7e0fdc0c6805d1cc6252c040845d1405017614c81c50e5a01747cf8949255d0176007871707f20fdc3df82610532250c90c827d050229dc02e86310c66469419382b90f3a0d0c26284b30a72177407782e3003d0fe614c81c5175e39f400b8406844314543b34017838a29740e28169044201f400b862f0c6e07645a74221838a08841fc845f0e6609a4303445f838a0b4613780e484431c9c396860704ea03920b4d2191a821adc39681379292373a00bc00f00fa01cc0e280cd1182006429c81371176005c1fc8dcf0d723c5200bc0bb0d3a1c5c3938923251e181c64f892512b608841138f9504064b847328e6d1b2213a431386330fb60f040b4845f09aa005c15c82d115d52306007807320ca0d0c04489530e4e0c9c10186068b0b16142ba90f8917b0e7c50748b5849e094c6a143f987f2254a459c9d903ee2722453c66323c122863e68f588aff15e42bf8fa8911b1c346f44889990a324c60048618be23e9c2ad41f583ea2f523fec7fd10c23c3416a8f2090c31ff417082c71e21217660d826b01b91ff66ed8dcd0592374a3facb290d8a2c7238ec71d15b51f9e75b82471ab909861308325864a24f2321c1db03ae4862130c261074a23d231ec63d03b6075c31789530d9e4c8c36a426194be24641ce88e8831320d481388311fde3e3c874914d216105d62e39248822349d40f38043120503ae03e8c1b151a1aa494740d382ea05cc09b83f72631007e00f80a39f5e2ba200fc0a30eae034c0518afd003e0d7c57289ed014e29348ee80ea81a7007c0518afd0b2e0d7c572876d152a0cdc48f8aff0d2a432c45b900924d22bd4069852f13da2bc42f287a681a7007c0518afd0b2e2bfc1af8ae5152a1a5486588b7201249a457a876d066e48d43d3925f15e240d457c40a3952a4a6c0f681c916e62bd43698afb15fe2a343548af10d8a10845398f871e4e034c68b8ade803f27b46938260803b1e440c44017a50e07ac8bc8d0c801f1f9c00780a303da25ba007c00f003e190c00e801701da23e449680a711fe477409a897502224252051c8d101451f9e4a083a311f1028e47c80a311f200944b7440592a610144484111813e04423f0c24f1ce11a9e3538ebf047a3c223acc49319fa131a3a1c78101b91c0e1e98ffc8dff07f45e046fd8b2e2cca19cc33923f50cb60e5832c8df71f0491445058bde1412358c22f16190cae143832b06951a9e11b82491d991a263448e93047a3972344c239049e3b32192c3a311e9018e03183248b5f24141d188e6880341f47858f3f0e1a3ce21e5cca30b96250c1bc8f9e86df0dbc7798efd0dfa3bfa1b7c36f0e0e1c04782436f8df63bd21a5c6ff0e0a1c2c79d432b8e061c34799431f847a363a122c2371a5214fc6ad412f848e08ec6de853f1d6504162d78a2681db03b4082835b025d07868668fa882ef4c3c11b8244820b3fc40f080ed0102280c4f18177000a4bc408289850bc2274c096924d110221dc81390e3146a0a2c1ab8c3f24c21d4407c853f05260c1c7c88ed683c34bc40f0412f810204ba0bbc0ed010204bc61681e1130a0a4c1e589e306ae280c47c88f517ee102451a828b0d2a3b5476d836f0d520cac7578177114a25843f341e181da02045018605146e30d41e48b44825f280c082c39913d903b630283bf025e1ddc86490ff1ffe4cac3cb80ed06be100c200886102f610d40828bc51f4e00143ab812303c105ee60d81e724ea40e4021834a820b100420184350da6200462085f104360a8435840ed825e3ffc0768d27020903b6149812f1ffe43fc076886126560efc0bd8f91183640e43f0831d84da18d20bdc8610eb20e944d08aff06ae0a2c42e869502f63b6a0f0c7ab1b520c7418f831b03c211bc605917f1bc911be0f08de11bd208446ee44358802100c0aac1550482093c70741559bc209246f5412f8526242c3a1812f06b621840aa8c1b03ce49d481c804312060d2c201873b04da236412383df84a63c221a5c90301ba09ac4df824711b10556097835b1216218419b8743117a0efc1a5815504ce255464c8d4b12a203440648205063607f413681ff04622b0c838873f0e82196c36a86a70ec2387a0aacc751bde019c0f089ed149a26842f2815486970cdc201834b13da28dc4e989850ed604b487788b51436178c5108aa10d110d2e2f283a5149a26845ac87f502aa027c4768af0825f1d0c45e890b077e18141a582a7182643cc840812f1f221ff401280050b7e26144f185e1025a1fd41ab8a1b07be43ea097c3bf054e40fc7fe8f2905fe0c0407c8751111a04bc002434b92162184082846f24f6079c93a87d11186335402184350b16177c3058881114a22241d2834b130922264d088f115e111be3a1890b020a218445e888913da28dc4e989850ed60d2c09690ef08dd22262f283a5149a26845808597110e2d641ab812d0fea05543b58881013e24944598af100ce21dc11780f90a4e) (ReplayFast.packedGroup 6 0x1b146e290171ae1031619b87c3020203141d2801115fe2e641ad80970aae243c53f84f481a70a2c5cc818d012e243c54340c58da61aa406980eb018a3e44350828b0946375a069c6950d322e22062cdc30d4203aa02ac08300f207b400280c502020152062c1cb205e15c49918fe1002227144d9828b0e223ddc4dc4055801e072c91483f703da4c8c7f086a90a3e18f419b80050022031407980f700fe495402a80d301c503de28f81cb0136270401e8561243103ce0078fe10d52147c5be80e724aa034e04a890f150e1aac1458dc2818b072c0f693231fc21aa400886a125024a2c10d408383da00140e58011138e04040418fe126462e2c3548bb70d2e01a41458dc315363412041c1ed000a00444e38079066e2e6c04b890f031a2a2203cc1ed000a01e439581cb080e0e9c20887c30022020c570845903860e7427a40838e56072c2038011010626745518b5b14961632041c1cb080e0e9c00883cd07820e742f340798396101c1d384110f8607b40028011130a278c51b8a350b261a541ab855307823012029c469144d0046008805306c2278c1d2801e80e70e944ef4053971e0f04039805317a20fec041405380a60a64290865500a607240088ad912262b844f180250bca029c2978a4901da2b245528aa280a7014c0e480110b86278a029c0790532014c06285a5038a2ebc0ac811b0252050a062c1c5046a090c0628fb70e49014e03c81c50532203c2d281c90022014c392843f0c5615642118bab1f4d014e5d5811b01a63d0402940d3839200440768ad880a7003c03c85a50236098408c8327038a04ec0e480110c56347c029800f071e3dc42e3886e80a70a64884805280f3071414c880f0b4a0724008836106be098446180f300f210fc0698bab1f4e18ac2ac884102ce044c93e85c70b920e44884874281a70a641fb8d4b1246255203cc0f306c20d7c0e482990022071403c81190c560f042d28bab081a034c0fd40f3801e16941b088c304c2072414c81c512a63504044825112e202747db88e1008a495c0398559241a03cc4939070818b08d404e824281070714208801116e64a6c0f687c1223600141d08ae080e700443154053838a101c2088baf02d100461498010803b18bc2914017802e3a3411c8ec6802f093c11e8e5680271a544c44011802e071402986a900fa004400e8d0b0a36039a008c01300220d8402990391a82022400b8cf30466071400b80110026014c1b090390d522dcc03e80730b56103c1af83c5081a020c4f080d28107003c0298017038a0044009836120721aa45b9807d00e61dd432e865f0f2e0f146a085ab081e09841af82db000a32240418d1f0b022f5c1c540839a82293c04d804115fe0a2c9318f5d181e3712039c7c5081a09a41024053802600441b08017038a014c3e88c1b0abe079c93a9193008621741e080dd11b21034139919b0f8a2dcc039824700b9014e0088361002e020c02980c500fa01cc075c0eb0482093c77e40eb9d1a092473440c5838a086a041c01300220d8400b81c5251a16cc03e8073951a0e9450c4053801e004c008836104c20d7c00b81c51f3e0224029807300f2419468f853901ee0e1404192c90fd1020e1af801710024b52029c87904d6039425e92d312e5004e0088361002e04444a986d300220d8408880172432254c4a1801300a60d7c0e284bd01ca200453b4053801e0d84130835f002e01cc0af92d50a720d0c9694035846e3382009c01106c2044400b921912a6007494789170422004a00ecf991a161aa422584c3097a2c3a009c01106c2044448b81d312a648641af801702964a3c43c820b00fa059c07580bb1ca20e9434e8db305ce364473282cd006a198c0298083082a397c5c0874b01d21d9429d810a80230714203801d175e056468686290cce198400880c5026e249c0b8801302e605ee11e8eb682e708f475782151d31004e76e80131df905c60b8820d0422092478d417184923aa41138ea4826f04dc48140c58c6a033445280c5044e08346a7824b1d51031602e82151d3e094c6a6405d9dfa094c6b74013842a3a7a008c01d038a2ebc0ac8d0d0cce101c13489030c4e09d47c8866b165e0e9c00b83c1078e06341e7820325aa00440098f6b0276039404e81950ada15bc2c585a909da12ec25685dd0f1601740b88173073a2d4c062826282e728cc1a2847e82e3001401285e124620d1414f405d800a017401285e113f61bf44f8405d93ee0e74583401d838a101c00b801d12a635040448dcf0c5218c404481db04d2181c352895f20d610640b985851f6d007600b86d3253607143128406802f4bcc14c81c500ba2f0c0ac83611cfa005c68686610c4e199c0b8801d057209dc1018903181a1cf200ec29900ba07145e183611cfa1efc00b81591a1a19840b8863500fa137c0c6866b1f220e9c0e48b2f000a05ec01285e9000a2d442df8bb5164a2e1c00e8ba482f7280c51889f91436289c5bb860882e3108c02ec05d053207140b883f92432254c4aa83f70e4e1c5c14080bb043505c602e82990221017614c81c502f6017414c81c5078210340b88d410e4e1cb4071826b08de007a0b8c299038a01741fc83c1081a1efc0b8826b215a0adc00f800f038a0a64044826b04da098422e852101ca059c96b906505c61cf429c83850f561fa222ec09d1f6e))) (q (q (ReplayFast.packedGroup 6 0x17f448789810ee5117e22f8ef486d30da4153836688d311a4124824f19c511a6683824119d1117e1278e6688bb1174123884e88bb213c1268de088b74c1455e43539b0e09246b641d189d2139c2b891e480df074440b87e500a2118c03740838cfa020a14dc29b06a511662778f2488970e8c45989de887f2c4c05389f2885f29448378a5888531d343ce441984ba3eea083c1070832088c7304423897212aa20cc229020d103e08888b0878b0e8c4c2436f96620e8c500421f843e3b9c11b8ec2843f092410f41b78466063c0db434b9e0e3be43838f00820b041451841af8a3e17bc1a5410587462db206cc6671f25015e02b8359035e44f40c683fb146228dc50780d90b9217c45168105155227e47a2876f076219ca06cc1af227a015c0c683fb146e0d6406c81058db21b7c08240d9878a06bc89e8057031a0fec5078359051a0dbc7e680d91a1a015c1ac81af227a06341fd8a0f051a28dc02584cb099e17641c98aa923ce0f644fc80db07623ba206cc6270c5210bc330866d0dee286c2658f0b01b234921e2c1af227a015c0c683fb141e0d640eb809901360a340e2836f078a333c31386290cda1b3437b43c59e1602fc0678be907250dbe30186671f261b3c65e8cfd031e0e4a1a5c4cb0992199c24986ce835f06340d7432b8656289427b8a168657140427c8a12835f015c3e3413f86de0cac384834a80af0a5c059852103ae0f140df813f01c6039402b81ae878b103c20c83fb078910660e08dab0aea10620d7c521016600f40d78f9124fe1f7220cc0b30a42070491482df1fc217bc0d787170fde49c21e2c3c50a4202cc01e81d7031e0f6404981b680af015c0e9440f8a4202cc01e840e882f0aac1e2403d808600f4070440fa4fe3434330873c87f70e8c0538b6c87f3148468b84c6878b0e4c50743a1873a2d421c9c39514050e4643786d4869f0d3c4d0438f9fb63c5a1acca3517e20d640538a8717e20d640768b2923ba2eda1afc78104fd0d660298bb2868b0efc7fe41598ea205621a1c3d302e20c261e991de85cf156410742dd8ee628ac3498a1485b7000411b823918790b360aa884f1bc23e7c4b542b993360d1c54f427b95fe0a2c51c8a9113ae2a5c076859718922a2a084c24704a6383c7688d071b8a0ff40cb8ee704f6042215bc30b104220ac1ac429f9a76092469e42918522359411b8d548523091c11d8eac848b09141238237198909ee185836d07261fb2122ccc7047633ea110caab073a277a10fc23d1d6105ee10f817b1df9087e11b82491d8d083e0978004839f39044498db0825f04bc12382491b0a362c29f8d3080e301c446f412f9822094c46e4071825e091446e406d92a63504044801104a23edc04e8023008a055405e80d100e2073c1248f5d1b2236cc6718e6708f201b4579814f01da0d9473041cf82aa35044a98089013a011401182511cd63a146748d931d12013c23081cf00de1f9440d83e9151e2a4427f8290839f39ac10782250516393473d8aff04da100c39f407182aa093c1208f5d1b8a366c77a8d070cb2013c23080711dba100c784413da5ea073a038c14f043e32cc03840d385ba4a2a041c6b901e501e602a8083031a004402989c312da28c406982c100f22a0c8968b5101f62c941ad83bf1ffa40fc12a80d300a628c403c801113862a0c8968b51058225b407d8b25077e0d6c7fe903f04da10243e28a310022270c541912d16a20b044b680fb164a0a9c1df835b210240fc7fe8521027a00141108ba504d62b641ab890f048e366207dd12d030204b42cf876b0bf20d1c1dd8901229645bc8df88990b6e1e3c3c688ad01f621a43c287870c92105a007c00f0d6109de0078b8480ef003c03b4275801e0c22132c00f107d06de00781b684c7003c2844243801e22aa11ac00f04f5085600788228037003c00d420d801e12820fdc00f04c907b6007876083a7003c1a140c3801e030a0ddc00f037507260078fbc838b003c88541c3801e2de20b9c00f0b0105c6007842882d3003c33d415f801e440a0acc00f1a8d050e007845a8277003c7a34137801e387a094c00f117d04960078d1e8233003c8324113801e421a088c00f20b1042e007901a81ef003c7b740f3801e1912010c00f0041034e02980c594620e9457e4083831a014c008808301da0e5c008805500f2020c07686dc8107015400880ed00f20fbc5ad8887110221dc2f280250b2e1dac3c28751201e04940128887110221dc2cb876b0f0a1d44807902711f604b458d85b1154501e60298bb5146e00440768b2b138e00943fb8fc111022e2c4788ae080ab2e6c0298079172e2884053805480f300444da4055972e288453d80ed23f22c72029c29300aa28dc02a89e300aa072c029914f0a4a3f843a78bcd0da628d41458ef521722882029c05503da00140e5801100f21f0c801840d130a286c1e6876b1442274c2ff812d00a501e602a8a1903961aa47068055051628d202ac1ed00f2001402a8011133a2b8419b83a5152a0d6c5518a4b031a292202ac1cb0022015404180c50f861b4c4e28ba12581031600881cb081a0e74965408380aa01e419b81ed000a072c0808083081a48ac1d38b65079a29ec1e38a790a862952041c1ed000a040402a808300f20cdc00887c3074a1b4c06980c501e62bd41ad8b1d1496063453d40f3812e) (ReplayFast.packedGroup 6 0xc1c1ad840307ee0c142b49219064e2eac4b8882f057e080c82b89171b46110c306800504163792009c5b30ad2004414982db2432250c202801307ee0c0410887bf0e4e07845d583c1250e0ca407686070e39078604c86c904360782108c5b300260fdc180829324320b6c4a184050da6084410dc37d06f63ea2108c29300260fdc20283fd0b6615a45e28363250d004e1499219008216cc2b4809505b6250c2028013080e0d6c176838704c616f43698099219a20043158c4f251e0b3410d821d04224b546ee4263852610143df871704c60cae24c807884c74864006882f1085004e1499219008216cc2028403075a1c4c423801283c310a40f0401380220a4c90c8041080618842d98713075a2494068895b017a032407c8569080a162c369801301da2ecc807826306560e7439c458b852648640088041080618842d9892501f20d14009c405052648642de85690022025436988010986403c80590130b164a3c35585b900260ae22dcce05143116ce2d9856900220a4c20280a30b72101414992190b66028c2de85691b461d5a2dec4c50da516e616d9219128640647d080ef1f5209743e245b380220a4c90c82c10b62100c15d45b185820b947d183808b5730a41278c0a8b2733dc11e8cec8b2314e407784be8ad31f0402941c59e9a15a40e2458d983e2ff429f8c2e8b03160427b850115ed160657684f915d50b164ef80ed0589159682785dc894715ec2bb8539094515862b8857500c90c7e6cb824f063d157e2af823d049e39522afcec504723a222aecce1047a33a218fc31f1b2d156633380471a19155e3dc87b70ae6171c30d45539ca609346ab45438396487c02944118396014c3e084108a633b2411c8e908a5f33341098d508a472eac653451d9aae08dc6b34515846e35ba286c8b51afa093473d45099aae08e46a143df9f5e27a21dfc6fb00a50e6e35b8dce857705dc15d8247048208dc6ef924f1a710aee6fa823b047234ec9278de083d3079c0f4800b05750d3e11e8e4485b30f7c6ba42d7a07249d439d40a381460b5c4b28509037e00441a78afc85af142414c801107361efc16b82d915fa0044053834f81da0d3a16cc9eb13de03b41b2877905b10e6e284829900221034208836501da0efc1cd45098532004402981cb0f862a041b28b668a0f0ec41f88831106e3fbc80489bb1fd513fe3b78b9c89eb04b41d983f11f9220c441a85bd1fde409c2ae87a4894b0f4c845400f83b6003a187c2c1061d0c262df8be0802b0f6c00a4147828e0c22250c3a5117911fe3f1865288b32d3466a443b852a19521e2c0112555020e0ed8082865b0cb402943ad9726098215ac3d304ce03dc1c5879b056a03ca1cfc1dd0e9603ca1c9c4f70ff508d61e9823486ab14e43f44349887645f48c88d4082af108422c41038cfe3e92056c157020616a41d183e911ea0a6c0ce85292556071c30c8be10b9202b214dc3a30725055e1d189ed07d20d2408183a302ae28b465b88ad1fde300c5018fc325562f820abca6502070e8c081839f13d9040e08183a3130a0e8c4f1907905be29b2081c3a3020626144f19079254a29b2081c6e302ae1e7c1d183e9130a486c4fc89930262040c5018c0323fe231c3a89027104e2afc18980f90535040e3cf83a3130a27e46578a6d24361be41d18103016a289a081c5f9020645bc83b8a6c820704c42c8852d10ee409c413886906aa407c55f8fbf1422111c3aa81030ce9055e1d183b113f20eb41d983a307d22f848cb8a028127128427a83c50bde147483481571276283c252809309ba424452b8b3515d22c5c153812d11520f4c4878a7d1586473a049c5ef20d213d41e284a102ae24ec50784a5162e24f42d0912d166a024c1d28ae9113a0a9c5b5863b08fd12961dd8347094a03ea0abc5ef20d213d40ab84dd05be2f820abc4a1078a167c2f790690bf213d42968a0f14e2040484680b509562fcc22392a5162e0d1c0988b83103e1fc442f815708c61b9223fc47f03f5128625085ef20d2315227ac4a107d231541d183c509fe13d453644ff878a167c1d183e90bde42346db80b509561b8c5f984470a5a41dc9528a03147e27e227ad07913c50f1694d9323078a4a6c4d744e992d2338a26fc001046e08f464644cb80921702169cf9105a512ee90c872f129d12ae2b28a1a8947019401044a1910a162c28e87bd134617bc41d861120d2413425084dd0a5a128c5058a07139e111c98f89fd17ea4c444f944a38a3a1ef44d188850b52128426e85ef209a41a42b989af14e2105c8ab906f074e3dcc58b44a187d24c7c20b449787462cfa0d3c683034d11fe09486e688f311e461e8249189511e6120824f191911de43d847688df17144194451825a167c2dc90e8828302d405b86ef0c2214445b08141038e11e498241418a221bbc05b81d10f86283c05a86ef0a2202dc0e887c317c2184437780b70a0e14442738b6103a21f0c24b846f019217642748451088a14340ed8b5d0b362d7c5ba83a5012e2ba40a0811311a905065af818111d644d45b48be310c62a4c07c8101162e050408c89ae88df184437780b70a222d840e887c30382071c22d8479135e184437780b70a0e1444274857109ce17142eb8b6103a21f0c0e081c7052e038422d8479141e0d5c2378be088f30e8c5368985074641e451b446f812a)) (q (ReplayFast.packedGroup 6 0x95c0cb8ccf0c52072c196825484af150c0cb824d07e60ffc2ab825704b6253a12bc24d032e0ffc12b8890852b072c1df4255959605da0cbc1cb001a024c2f7861b0c3a15cc25e81970cce0f3c3dc87d3081909361498410832f1b3c7c987950f65043e1ad8247049a30f2050cb17068e26ba000cf9106c6028417882fd05ee15dc2b68197090e2dfc000825306c6028417b82fd05e2043c0cbc66103d5043e1b180a105ee0bf4087400186c6028417e82bf032e0bc417b82950af215ec5f78bdd17be2f945f6837b000209541988bd3061a1fd458e849d17ce1dfc39b8bea857f065c0508559050f0a1c5f6824917b10a1e12382531919065e2bb856d1936121c0668480814302843358ccf0ada15dc1b68483090e065c14a828717b20afc129800106e63232143c0a106da15b42bb8483090e19ac14a873701b62f2c129828718510dee11e823b17d9065e0cb836d814219ac97d4197848e0a542bb856d090e120c1b6819706e609245f643738e524a4a050c373014215dc2b68c9b0196121a1b9c0a1032e4b6c26f436d846e00020cbc29512c1028605085330dc502862b6857706e6121c3308483052a065c444873706f60db414a856d0aee0dcc24386610906065c444873701410dee5f780a181420a1e61d823b0001065e1438197048e2fba1b9cb7f0141065e444824706d90286050819702c20dcc1298bee832f14cc51640a18a66065c1b9800501410dce0b0825306db2f2429f8be4814314cc050436398360d8a0cbcc07032e2fba1b1c56d0aee40e424342958a360a521a2c001057f08ec11b8bd8852b15dc2b6848325fa120213ec5090476154a13ac533231e09d45df403f84761f9a006c37b001a0a5401f86d3043209f439682be863728c407683ee857f4864123823b1d6a127c7c8886c852327e41a3898484fb08643df80548443091c436421386da0a4200ec01d10cd00fe14a800d0da600fc38d87170431080e43682371ab501ce28a8d5c807f0dec14a8073001a00fc2018218807f0df418d8d0d000e49d419392fb06f60a54039800d0a3a00fc6a98cc5044a084c101827d0782072c3154213852a03b41e3834504420d8c204403f801a0a541bd831b06fa343497d832724ea1474005800717561b4c01f820301da0f1c1a2840906c61c9c1228237044208ac6b7403f84fa0f1c1e082bf075a0914148821306e600fa1d6c2371a990e5e00e8d6886fb199c18dc295001a0a4c90c429598560c6c14a831b0d6e01cc006837d0e4e1b5433182e286fb00346a5435b97b209045e7431b80e61adc00692930da2196c331829305c72654946877f1a96100c15ec2bd049a091c73042bd9ace09046a1423985261172039c0730d6e1b54333800d06f61172039c6d3001a01cc398872d043101ce039866725f61b4c00681e18532039a025c09700a9011e90c92670096011c038800480e71f3c006d2db00e60324006803904a2078413b801283c301cc12880cb031b4b6c4aa4073a5b61b4c0068073064e2eac0f08299031a2eb4009895483c31adc88480f30082198c0f0418d853201cc417894305b62554009872d037e2ce420380e51f6e0f0c0d681e1191608e2039c6d300e64b6c33186d50d6e0a6417140738da60a6496d8073008244bc88489550532100c36140738da62eac19392db105e0af4039818d0da60a6496d82e392aa100c4ab418d8da60c9c4b8835b04060a641968bab25b6004400686b723a60634079865b10f22b644ce8aa315c223ec524407385320cb496d801106ca028c07682e306360df41c182b50cb621e4039437d8b6625521bdc2950da50af615e835b12510af605182bd05c50d8e3e186d2806b13a41208034865331441208c96859b0c1417180a2806b00d467141499dca091c6c0401d848e08dc6ac4013880a00743df801302920cac1934263823638c210ec22b1a7d004e202801d0f7e004c1958522829300743df832b052610144a1921905b6004c00e87c3043a08e400887bf02922ed4160896d1462270c541876b161603ec5a88345164905262028013003a1f0c3df82931286486416d821d0472198c36a8055105e25c467e854d0a92153c008875101da1dec0a48589088a098c3b5859701da17d42ef83ef0c1602041cb887d1102415c8db8f8f074e114452a42638b2e03b41498405003a1cb44ad84f109f6177c39387bf0c162204131808120ae271c59583a707ee233a131ca1d153a28a211cc6631f4e46847d48baa843b0a4c202801d0e5a256c39387bf0026198c03592191286087436a920d00aa08e427d84f1010e176c2ec85c9013a25c44c080ed007201342b884e3040621e45604239880a004c00e86630daa48341499219010e1c9c3e1809d12e220bc01c8195068a080c43c8ad8843b007410dc7bf0655007620280130cc60a4c16d9219128600743698801043a086c7a881c9230d086e1499219080a004c36984bd12b6250c16d8663043a021c26191330d6616f4035928f04360d649069187079e1eec2b98555219a0bd41c3421b8e1a1c0410d421d8b7a2c0a10dcebb047239b2108d219000a21cc10841e1860e0e0405140138526486420285b300260c1c20181e10b7a368c0028443042107862d98013060e100c1499219080a078426284c31b460014108c9591bc9078614984050e4e4a3c3df85b30026) (ReplayFast.packedGroup 6 0x1fe149802907fa01ac006897100fe1efc05e81bf0ad2398c32e8cd106660a9c0768a83176a0ee45a8407f80d60a4c00689530112027402280bd01a20ff4014874b023a1974041888b0d4501ae1fe80290e960a4c03589530b9611e407883850706135c4ae807f0436047432e808301e9047614980eb046a100c04a8569002206fc0648469090a11940838ac713b62b144cb8a41188a16640a78e0481eb0e7c34180bd050501fe249807e81e30a4c0358953011211e42e580290e960244565904f00fe03d40df819480ff18a42ee85f10ebd01ae01482930cc6131426184bd00fe3e7c4a182db00d63ea458187590f7e4852035cf9f00260a4c03583fd03520a0203fc07f05ba063c009407f8052198c1fe9041073e46940ef822d065a01b67cf83851f5100a60d981bf005201b4009807f05ba1adc00685f10a660a4c26184af096a328c2ee83850e9a09d40fc407f80da004c35b81b3001a00a42f88293201615bc03f83850e9a09d47cf900d05c501fe014806d001a17c4805856f0ab6004c16e80110366100c1fe900f0a660a4c2118fa9231e070c07880e10542425c03f805905063e5c17140f181e20774135878109a204747a041c3836601b40068029201e0a4c4bf82e2836701b400680290be214cc00882930366004c108900b038615bc203830d06f21d348c74211898611720e1c5f10ab603c41768fa108b906ce00685f104220b741e681b30362070c2ba84392015084600685f103ba48646d1804104ed00a6008856900da0a4c01482390422101c2d88923002624941e4830f05660ac4568421180da003411c84c309661314014800500220a4c10880131f3e0e1416e87ab06aa1774439858c84230fdc036800d0472130c25984c500520044149924104220b747cf83850be508e611c8029802215a4036800d0526100c19686b7050a00a4183862100920b841714331857200944ec834712f100a614982bd000a048c1c082b301da27ac4cf8101005223ba159c793004a1d4a142c2dd001a131425984c3097a16c47cf8089070a15fc483809b0192188418382b31ebe3ea476f857d050a120c2c082be85670774159812906850cb60df8012861f0f0c1e48bda861b101c1bc83c717b50b867b2900c85bb176c2e785d50b920e0c8c7406d886a01b20fac797209d01b6149895303ea0de42038383070a350404484790b96077403680f100823edc0108011019202f424c84d70c4217c480585730ac209b48cd807880db0a4c23c85cb1a8201b42e284270ab60cb41c083070ead01b61838381052611e42e585dd0526101c3078afd13da00942f8806c83eb0a4c4a98d410112172c0488acb209e18e45ed830f078e101c07682dd060e07d43078afc85bb022487881dd01e2010440687810dfd0b5631491ba85a71c844b342c98f222cd202fc7b100bd01be6a88d85199a00ae015806e832f1f040cb42c78a3e268a125c6930b362e42104cb21042d07963fe81e5049608244db41e583ca14d215fc0a315fd09f612382491b19055e1d189a3015a05041a48a2f143a288c0ab8a28801f063c1ec82ad001e0e3212dc4a115d1087624b84a107bd041e10e810684af1c2c38282411d21093609180891f6e17c4020902920fe09748da83db023d082610482e1058e3b4a104cdc7059236fa0f2c1e51af60b1c6bf41e585c20b546bb41d38cc63e7c035840e839704a41bb419984e603920a9cab90746277a09ec6b30f3904ae0c0807b91a61ffc0cc405183ae076c4a9403b897a1b4a011c3db109a22c437986f104ce00ec59b839f19760e1c011827304b6185401e8d0c804721341ed826700762c9c65d86150c2622c437986f1166e0e7c1c3825b1eea1bb413690710a6e1f541ee8ac30ea22f140a98797055a398c6a081c7019221cc23482ff066e008c20f8d19008a46340e980af0912072c34882570bd2323a011cd41046a1e5c30084c7127e008c09e805100f60fb45068a0909e6282a03dc3a30ee6079403d90c302560cd20f2c9c5135a13cc4d5405185823d747358e9f08c20824028413d973e0e8c5e640519cd63a7c32c8051027901ee1d190c120ea294201dc84d1976185445886ed07b61e5c15681c700f619ac331875d0cba19a401d825b019e1c0c126403b846a35044a9803b01d603241368cdf08d2121420e846505ba3134383870d13b604046e241cb89ba1afc3b983af13e906be5f984f7095501ee65d81c7109a185430783db11621bc4376879700f6096c0678703071a072c2ec81f880f732ec0e3884d0c2a184c30783db11621bb43cb82ad00f6227401d81e5088219b406c81af098e03242ec8ac3071a309c175826d08ee18d4622841c83cb0c1c1b4830480770484020803b03ca259c90c407b87b6099c3cb82ad0c021b4c03d8c27054e064c235802103ca0c140208d4080f70ab41b38477114a25c44c0887300f605c211ac45f049209047444221852e08d2101c2210405095e50789f9075e274a0e5c47706ce072a127c531047a093c72d425585860bfc0514065889a0194340910c849b0d9c23b827c84772dec5ba421783b608c4207420f8462105a105c3010145005e00b820f0446082c2c9420f841e0d3c10b855c841f3934746821719d1072e0e58253047a355a0e5cec1047635f20cbc293049a095c16986a1052a45f43ec8197041e)))) (q (q (q (ReplayFast.packedGroup 6 0x41bc7ac87eb002a0ab41368163250204640d9404986b2100437b827309ca03f42b880490c2e058a024c1691c29006e00d840905ee0d8400684992502352c02081768037003c0b385590601003e3318c09001e190c90c8ca3021e1adc89986d5010a034c0868115155e01ac1bf876305f6102420387db0ebe1cb43938717011603dc00d874710aa01242c88e251f3a048402d8646822b0bd4453406b9812003c042810d1a9601ac00183fd20e1043606980851812003c56a80112505034e604800f24321adc89986630daa02142a8854f1a96022e396806b155e1322042cc09001e486435b91331a961c5c33186d50126105c10b87c8801f02146048663001e1b4c8998f930076250c16d84c3098a1acc3ac808b01a6255400981ac81a703bc604829525363e8443982fb134636dc49287c7219a4cac23b4085801e30244aa8c09001e250c16d810d010a034a086c6630c721acc36485d10a9e1d7a069c00f0e4e3024086826105f6004c069410d9812003c0868013802606fc001410d801e302433186d509660b6c262894301e61d242ee808b0e8e024c3e48cbb021a4332069c1d90c0e16ba042c327098a130c31986310e2e302400782db1286198c65391a504c6045417d8925023e0214069822105020f0423b411f8c6e0104100835e81a7021404582810f5e1e72007c66303b61adc08386d5097a12cc262800f03a6003c049832b0f91003e0ed8acb012602240208c09038607ec1328747023e01046048763045a003c17d8137239a04940a380d3040e2af208fc53718121d6c0518c9900820dfc08f80110941070e0ed86330dd2069c3af91a50a6608b408a837f0f020a0a0d9c65b10f2112c42541ad8f9a25520d4c0810741053e529909f029d068e74982411e110656172820a82db0e9451841678806000a037c06f1b1100ae6638d6b1ade00ac6a6414f962a283a08ec233242a024435741078cc63362074c4e107461e0a073c30303ca028a06ec27d05b1034e225906d05123b8a061cb75077629c203fca050746029c21f8b6f076e0dba039cb6316be2db42a38b5c80af0dfc2b2403f8492094c6634037807e00da023c23719fd00de01b8f06807f092411b8eca806f08f475e400b807e01ca001c2930016011c0ed808900fe030c0208057080e027424c801101ba01c42618f9f097a4b6c7018e091bc200dc32c82cb01a60dac24c8e070082047c17d82ad10e61e0429d900f01ca10ac815883d1be2204c40e8311000503761498057080e030c023800b029e055202bc29300fe011c00580890736055406180dd05e2380c0ea82fd1c261d14707864f1b9e1ae470882c10d7a1aec3568041182e305460c81db12c212642b4801100ae059c0028873061203a407784d712ba382470584150a7a19343638897103a21d415282a30cee2fd2061c00b008e022414980c301ce0e6c6e782d502a9039e0618293008e002c93b81550d6e030c149800b00fe49dc0148da90146011c0aa8acb20e244cc00684c31c12369c7098da302d9030e061800b008e0a4c03f8da7020e039c7c88e08820f030c005804712c210dc66740e7800a14fc70982f923c6249c20340c38526002c02381db0052055408e830480ff002c02381db0186003403884c3098a1adc96d807f01ce36a40ca81070609065605186ce80ff0a4c023800b01864b6c00684bd0f56076c020808900fe03943c080ef0a723ea424c80d383ea01e2061c07f0016011c04481db05260554069804312c2004402b89a70186053c2038dcf01ba1aec35e816710e603bc4ae82d082cf17c408a837f1d01053e008856912c20bdc0918fa3049a17c455783f90f89030e0058047052605544b080430186333c7c881e70fb210dc0028249039d030e005829302aa030c02340dd8736373c0f7815481a70924614407f8526011c00580dd02aa248c203814f02ce3e7c03f866305f64684150407f801600e4023829301ba05544918407029e059c7cf800d0932034c03f928102ef005403c407f852603740aa800d029e011c0058923080e059c0698039011215a405d80f9066e12f47cf84c50986019c0ed900f0226402c815857305060abc03f8f9702d227145d9841b146905a6120888d1bcd034e091900f01a5053e1498047001603740aa892303b600e47cf81c5001a131426180291b5215a4073814f059a0c14104827a829f011c00581db023b1adc083c00d03a60caa073c663236200141208de481bb011c005829325b6030c1fb8ccf18360bac314866d15962b0c8388961019a131a061c089080e33046e74047852605dc00592db12ad002e14980c308ba041c149845d0186199c0068845068a0aec68692fb0012002c0d180e701ba206425c8cfd008e0be420381ad1621041e8f686670e5a4bec0f040c38186383c1238d3c8187094c14f407f8e4e1c5c22980c280af05a402b407180d64b6c014406b80523e44035401d803a0e5a035c07f00520a4c178800d00d603d40028071043647b207ac5f1128d03c6004927e80ff49d4014406b98121d2c179902d1a2e2182014c293005201ac90c8d410d6e003410d913280d700a43a5829300d601fc07884070796248c00983d107863f6409e835481e30bbc92e407f85260554035c293080601ac00680d112a6032411a808908d20274022807f01d6121423281071591) (ReplayFast.packedGroup 6 0xee149801b003a0f041c780110a7611f4007803b0a823d9c45780531766474c195800d12c20e1c375803680a7006c0088053130630fc4ef40538a760a4c00d801d011a025400889c302560c22020cc9b001d00ee2f48a30805309b409f400f80360a4c007401b832e014a007c071001d004e03d899a801f007400789531a82022400991d30036059c014825506563eda00dc00f0199004e086800f1a8203444a98085019a022400e801102ce00a48388ac305fe01047db84c725424a0400a87c4801f004c00e822f003601e40b3802904aa003c0ca401b80260214083801b02ce00a4180401b8026041c35b800d003a099c042822d0652352c262806d00760c1400d811301fa26f42b9915701e902361e181bf0219021600e83c1010a007400880c5134203b41b28409005241c44f682bf004a1fdc4408ae510ee4c847e385a315e1021600e8085021a00440b3802920e22b0c04682e5058635040918551219e4062042c955019a0ca464c8d4b010a01b4006410d80061032085c02f0199004e009895481fb21bc66c40f586b2200480686f70801024604892b080b30244784404780b205ec115804681e33e441fa86a120e204bc2ad800481b330443868f3d1e4e14fc6ec40d382c20924444408186963cbc3848f34805b059c14983e9114a020406980d904a63b440168dc481b3359415b8d2a805b0c2c01640d38492091c6988d790616122c415882081030a4c0404039807203dc1758031003901c61e0801c80df091c777849f0116035c776822b00dd00e606980f705e600e47c88b2e80730a4c07b82eb003a00e48598071114a0a9c14880f101b22d6c4d240d98b2e029c1a389911892271a069c29300e203dc1788f9101a500e63e280390f620a4c03880f705e60bc40eb801d166e1bd433682e701a603d42d1852b01b100e63e2801d052601c44818385007203dc17982f103ae1eec2b98231081e19b417340f7852603f40b680fd01ee001493a80dd02ce07ca07ec75701ef03dc06e80c501da07a401c801d20e2335207bcd17003a003495c921110c217c42ad86e10f321d1c5e286eb0146492c92383a5063503664e8808a81a700147c4812e808f034c0238d0681a708f41248cfa80df00fc683402b850618d436c802b048e0924037402b8056094c387408b8116094c1a9408b9dea091c6c340818116020202cc059047a08dc76e408b84a6091c77340819ad209246c1401d803a03b407b401d8c5a06a40458003052600740408039043e034c501408181b2346c0458167052600744528011010203de0d48a3081e32c941a389c28103020414840e985060fac09f40d981160a4c00e80391cc6000c0d48a03146203b44fc80d3837e0ed44e940cd8346024612487e0811706a4045801d05261a9c06e8acb0d761ae48e18a03146228dc07689f9076e435473188cb079a201c8bb89d28117007414986a71a36037200ec08b00390236161800f05c9022e1cc83a514050076149801d01163e7c95780f11a95022e0d4801d12aa086400684bd011a022c06c84011469023600e808d031a0862046c65b003a3e7c9578cd91a96023439492fd01c1022e333801d0e823434667800921e2086200ec00d0116086c3338cd900e200e41498091003a06a41098a028123199c66c80d9000602f401c82930501022e009807102ce0a4c00686b7011617c4048800f04aa44ca048c3010ead022e957808f05263e7c651810f01221adc03881670bba022c0838bc50602097409e408b82ce1efc08e819480b33abc1248ec080730ff40014033852e254a017c039001a1b046a5895501123e7c8e8803300ae02747db8251008a0814017852914ce05043a084850db2055c5588ab3156e045c55a402f8066352c01c895504a2081402b800d00b20344060802e80b3054c6a589550112027402282510e82034c24286ef00b100be6a5803912aa0944044809d008a015c0728719005e385202cd2a301d20e8c4ee405792aa00e435b80568067255435b80390066015e32d86d4806725541368d4b0e8200cc293869c8067352c4aa826d0e820334135802f12aa09ac1368d4b011200e437c86c11de23bb47388d9d1e16196406686711a12088c231804f0d3600cc7db8dc8805f09047438ceb1d1e3a540178d94807300e46a5895519320ca40368057011500e66a5895519320ca40368f9f098a12f425984c30d961b2404580791a9600e44aa81db1932024c194837f021604dc092805901fa03dc408410b8dd2069c320406d85ba01b207ecc9912aa024c194837f1a9600e407b810c80af352c4aa8f9f0966131403c84bd09861b2c364810b013608b44aa809306520dfc0ed805703221e0407e405792aa076c6a5808909321be409b86e9034e015c08a8ef11a1239c477d8ea10c963c2a08ac24119d63a0c74a8e4f07da11d202bc1db00ae09bc251410d86322af2085cd4b12aa3e7c03c84bd09861b2c3648093040a09ac134809b01fb039407bc95503b6352c04480bd019206dc0e6819d0376057c07b820508962af207bc26d034e205203cc00d0932474403c40d39d163bea045c0a324ea021674b800f1b7501ae08587c880b7103c11940498c2e034430d401b870e47b46a5801b001e0e1c8f683010d6e403440086d319b22b0c25e8049070e022402084bd001e0c0413381f507ba)) (q (ReplayFast.packedGroup 6 0xa0c318914304a9005e0018953010e17642e785d50b9209c41bf83e70e7a006c866880b0c6209541918cc88023075c0ed8021005e075c0ed802103b200042ec894f096e1a2439a8723017e032c2738011002e2422017c4c30e5e4a22004c297000200847c8802f1a82254c25b80090006083a004c0090dda3c7a017c0211f22000426186650d92002490c402180a2130c3214019839a0552004c08f0dda016a000c52100023e4400482971946350408784be80130a5c0008f91001218fc393805680133e4400086430c7e00840048019015204ec071806b0e2e00ba035c0031f22190c31f86650b9a174c0498f7b0f9201ac3d787ad050607fc346815d06ce11dc15e40219f220004049802115a900067c8800109860a5c0498953011200848274001815602c429980010fdd02c62618479019e16aa055c4c3096213042ee800302d6345c14b85ca8143000c4d78b690ff22d8a00ec01d090a004a046c5130bde12442828ce50ae2139404f80bd22521324537880281171e5c106408580760f940e080b30a4a31ba040c00313fd01ee145803080f30e4c018407580060a5c05781ed056a1f2428c40479072011a038c00300262dc45f981af088e092a037c7bd0ca2000c30880930f7a014c01d801315de1dcc296807114d229ac5dd898d0bee111c03786e50306217c5c1842e80e3000c049818116be01be00187bd15de01bc08089ae80df10842c7809710c500ee001805d141e000c02e803b22be26ba01dc00300ba01c45af807500762c5a034c151006100ee001806900ba2dc40378013038202d444d8bf300761fe45ff40758006004c034805d16e201c45af84fd0bd601bc99088af10a602d45f9848f095101c6001806f00ba004c0348b710d2602d46db8bf30ee617dc223852d103e4a9458b403b87c6051401d4069800601d40378611012601740098b5f17e601c422384ef16d223ac03c89af109201a40184079800601bc049805d16be01c447587bd037a10f471940718006096c192807080eb000c02e8a0e807700ec92240718f7a246a037c02d00bb0e5402e406d9ed225fc341866101e500ee30081b5007606c202fc28f00610176036805f00ba0e8c83b8a3080db000c02f805d0746004c302806d17e21f34837915913f21da41a0904480db017c015c18f0f2e00aa02fc05d0746280a02ec003166a41dc0164055800626ba029c003141d012e0018b3480571bb4015404981a2055201fc0b9007d011e19e803080832cf4796403f88160ef437a8126806b16842f68651058e2a1401a403d80061ddc01180aa8077175402f40398006028201bc33f0a0d00d62d085ed134649cc02480db153100c6001845a805b000c1fd8a0e80570f9499787ba804b000c1b3402180061e5c3e4810a803b256c94784650069006e6a08acb12a50056001814e8027000c2554011863e157c26a824e801f000c10e400d85124c12003c0030f99001620b80038006006c0384003802a006c0078039003a0e1c00291ed20e22b0c0018f91099d001600d801d0006003c00a8039158641c429092ec8007006c007801501ee00e400e800d1f22000c14c808d021a00840b387bf00aa229400280e703d603e43308007058a025c56c87b51491001e14c800704a601ba003c031049200ac6b580d7093a022a002c00305320054006802102ce22943df801b003a023400780f700720e1c16087510cd6302468692fb000e1a1c3cc838b02fe0014012826b007a1ccc01b4005800a006c008860d058a03b40258012800f003c3358d0d1812006c00e80150072000c14c800d0042059c45280f7058241c41b5853b240a304c0038b5b0059001e007866b1a1a001c97d8c0900060a6400a800d0042059c452801b01ee0b0401c802525be00de084802b006335c41138d88805700fc124822b00b9009600d800f002a00e400e838700060a64010866b25f60b4c60487bf00aa04347c8800d0506031c00d80150532022c0b386350d22229400780f7058200e4084852f093a092476c400380060a4c010c00d0036003c00a8039003a043420487d901e1000e007801b003a005407b814d052600540068167114a0a1c00d801d001e00e4561838720e203dc3e280250f2e1f541568003004209cc12f813e8043006c00680150116003c0eb80e1007a0084058807513a1000e00d801d001e005401c800d05260a1c3e28167114a00940018f9115860e1c00884ed01ae031c018844104da18d401582b88063031c00d801d0f2e18047c887bb0ae6161c2c191c109d633bc295402580222ca41a389c4802b003c93b8015000a003c96d8293003600741e0810d01a23e44667802512c21f740ba8c37086d009600d801d070e415c22c4015801e4b6c149801b003a0f0408680d10076005466782eb0cda41c41c38ac3098e258200ac03b006e1d4429d800f00824b6c149801b003a0f0408680bd01a20324021801100623e4466784850c4e16b402380250f8a03a462286011ffe00543d8928101a6018431a8330804b0094023c00f00820a4c00d801d07820434064803b0a764b6c068808d23a61cf4252860d063a011a01dd277001d00de00792db1a260a4c00d801d0782043406880410076107c29d800f0086004401b896106561f740ba843b07162394012808106961c2c06c40258a76006c5d980251469) (ReplayFast.packedGroup 6 0x48ec058401780a60024099400d802e02ec06c80530762003405c84ff008e233200bc00d017202ec00b8a3109f2014c2fb8009000e04cc9538c331c7602c443e805d105a195c28d89f9140628841a083a922be178c247837501dd005e029800902660214058400d802e0024029803f0019005e0048053002e02d40064017802e00240298a3125ce02c4641829a802f002402989b1001b04cc0584009802e03640298009038e06e451880b10ac600341d990bd0061005e0048053003202c402e801713f2036c00d86ed00120064058801713f2014c02e80db22ba01dc12e401b837a001c03b84188033014c004801713f2006405d80310eee4ca450181c700d500667e8829a802f002400b81b90161005e00b8a3103ee014a00bc1c70013014c14d80190162063c1ec800913f226140e08a312136161c00d801701b1006e2cc8053001a00da00cc36b001227e44c2805303360ebc0308019263e02ec14680408033036405680bb051a31e2004c9850032006c01480b1001203643bb80178046003a004c053002e02ec00488f711e60ecc02281a521d206140c3805f034213d41f886df009e062405280270cf1011602983b300123e3c41883168053070400dc019213a018200cc29b00a5005e056917501b100261a88030800b0d5c01840019a8200040648468800311e44a98d410112019403380050032011404e8001098212c425b80bb228a005c083929b00360c140048059003a0242004c9531a820224022809d000211e40fa802909ae403c004401b92a635040448019008a027403384b7000202ec00b865f0962041c20984c1000a11e40288065003600740fa84d7005207243af8747004500a63798f8c803744144d1913e802f254c01480168033006405d801b00ce00144a980310d2a0a2c07580590d5214945c688b10046066200cc01b0032041400289531a82022404985291f6e08d4182830708c2004c06781c7214d006e083801b0042042a00dc019020a00145fd801b0c5219bc07a91d0803700640028bfb12a6014400d4019800a254c6a0808900a201243ae875b00323edc53380cd0042001c00dc567042d0066024875b0eba019c082800508f2014403285f104c600642a5801b002607242c2851b0206090a00dc47912a63504231846101d608d404184ad0a3e14841bf801a803317c453385550ad60062024c067020a012407e80650182041c98d89531a82022429280d1171a027411a80bb0cba00144a991e30212056c12b80588213085c01182731381041e00380cc81a3161432e84790b4e3162060c0052486121428d89531a8202247db809d01a20304292846d17d2006207ec067020a012407e8527090903f63a8800512a63504044865d0ebe3e043a38107263e024c7db907705fe03f419b80b1125e015426e907500a501260098461046a01246a040f580a21ccc0a180f50469016600e8058819303240aa41059eba0924082410780d60084066401b8196006c06641059eba090474240fd874602b451b40f99c42344207bcfe10dae4c5a07ac461002503c6623803081db02ec7e88053018b0e74025402b807602ec82a80c5014e014c05d802b072a03b2077c597144e27e44c2876d02620c4c41490091e8a467c3718fc1144103b60538a0281d30c8401840358bda441401a40e7802643bc01840e580d2004a019c77726560f5c61382a71ffa064c21881ca8023423401d400b8282004400580328007000c11d40c38006030a071c00305910386001825a80e7000c03940dd800606ba011c0030045036e001832481b3000c62a40d38006125a067c00306d1032e00188a0818b000c08240bf80060aaa05dc00317e102e60018bf2816f000c22b40b180062f82055c00311d5023e00188a8810f000c5de407f800617aa036c00314e901ae0018cba80cb000c0b54063800624ea030c0030399016e0018b1680af000c5b6404380062d7a017c00315d1008600187c8803b000c3e3401b80061f2a008c29700221444005930c802311240a086ef052e075c05b806d04fd002e28880110b8a113c00587270e2a142c81240118a22002c39386170ae21092005c00b052e47aa005c0930a2200447ef872f0036002c36a86670cca050400e400b80261adc90c800b11460914231820280371c5c39780111fbe1444049869d02820074021929f0d6a44bc273401790f200c2008c01700221c5c28880bb01922d82008c011002f005c5bf81410975005e5bf86ef0a2207443a082592511004628880bb0192187c237861c801303bc43940018006024c00482970002130c7c887c91a95000600182970012024c00087c901b9000614b80090002024c02284b71f22254c00880170e7a00640c7818b00362034318847b0166000c0c780e50356398c14181fd00fd00660018018802f000c4a9808721e2063c00c4011800200c414b8f9112a6004400b82730041005e14b8f910022151400b80bd02a900862e485db008a05cc4a9808721e209b40c881250232019443c401780060a5c7c88001001212dc00885c90bb601140b980170062254c04385cf0baa024c39e865f004203bc8668119070603940b281630d16065498084710e8e07ea010c73d12a6173c2ea8021032204941c1811904aa0b34072806502de1a0c031877b00c100860018e630b9e175400d880b094e))) (q (q (ReplayFast.packedGroup 6 0x2e40098055016204b40c080870b3e0a5c29485f921d20e2440485b7119a21ac3d484d909a6367c05e81488027071c46b8086802343540c18870801b001437c801d00120e8c003805701b21dac00680b9016a144c7ee80b11346015426e812d12fa00c2003c00501b200241d180db0c0a029c2f285970162223c624804b00b6001c00980bb016e00c4174801f00223ff2009c0090746001406c86050042029c05885e524de21f43b585971892016c0038297110221dc7f78857111e012c06d8087016e00c400a86d90dd21bbc3d180b90b7611cc009852700fa01d402184f1047e3bec1148e16802b0a5c00a80c701521d040dd8691192200ba00ac2970502042c11781bb05ad004611781ba800f00241d1800501b2029c05885e5111e0f4c0254005800a001c1ed8014800b005c00483a3000a015c003802f005a02c4008805b0672015412e80db0b2e0a7442888870eda0cec02584dd110201ac43b87710f0e2cec3488231022210cc3114017800a00241d1802d0162004402d8135000e00bc0c080570bca004c2ca860b224a21f4440809f1f1e209443b9085074e1db419d90a10f4e0b3c05d83150dda0a5c73b4011800e0014040400780120e8c003805b002200241d180050031001e0028009074600b40038061010d001e00483a3000a015c2878007000a00241d1802d016204d40c080570bca45dc842819f00960e9c04f86f300d6160c3b8801701e202ea00bc29705521a7c10a4007801200141d180570bca004c2ca860b110221dc00380e900b5001e003800907463f44062400780120e8c00980170036016c1f080090746004c00b801b00b61ddc002806d0026005c002800907463d4c05c84470036016c02b80bb0a0217942ca860b1106227c44090df005a02c436c8007016e1a4c36d8ba306ba119c03380310d52107c11280f8803700241d1800500ae02ec28085e50b2a182c43e88571f1e00b40588181026a45dc84290ab00960e9c04f871f019602e436c84730b6a416c3b4806a802f00241d1800500ae004c2f285950c1621f47c7802d01620604021801700b645dc842804b074e032c36c86f500e5005e002801700120e8c02b8013017614040188697003641cc2d2811b000e1aa40f880d71e61006e00483a3003300b405b80b0802f00241d1800500ae004c2f285950c1621fc7b384dd01561b9402a80119f8a0312002c00907460014009803b00de02c405d801100860f1402a801709ba1e24018401780120e8c002803b0162005c1e28055010e183c30980e4802f00241d180e1006a00241d1800500de02ec0098011008600ec0588017078a015200bc3a309ba052c7d680a102f200e2008c005002600241d1806f01761a4c01d80b10b36038494d80550022107c00b803509ba023437280b901ba21942239326802f0064008841f000a00ec058800907464a6c02a812d0a3e17bc0c080130b36038400d84dd0fde040453e801710c60cdc04a90330996133200dc005007600241d180870c264a6c02a85ef01c90066008841f000a00ec058800907464a6c02a812d0bde01bc06d805b00721db453e877300e21684523808b00950046002803b016200241d1929b00aa04b403780bb0026004402d8039264222dc7d9917124c24c543b94011800a00ec058800907464a6c02a812d00de02ec00980e1002200d426e808d01720eac018401180120e8c94d8055000a00ec058851f0bde004c07080db010e184c00884dd002e132404a80990136243c094833708aa02fa00bc00907464a6c02a81010a5a001401d80b1025a004c03780bb0d2617ec2cd848d0bae124405c80dd088e4c4c36c84db10b2216c7b3920910d21df446940118bde01a2002c0090746038430080db0b4e149400c86f9003617bc94d8017000a1dcc299842d113a072431d834d0eb203cc13c90fd092a04a2002c0090746036c292801b01c24a6c00b8033009617bc00880b100aa009c04a80050bd214b40c085fb025a29f45b2905306e2107c3f8868f0991005e00483a300aa016c01c80168037021400483a301c202c400d803d0189006e014800900321be405883a3078a015400d80870046009c3b9860f0b4e180402d8025148e012c3cb86d308fe26042864029801202c41d183c5000a0152013c005121d008e00483a301620f1402a80e1220a00d42e384dd121e452401c401b80120e8c04b8042803300241d180bb01da024c06a9055258e010c02a803901621fcc26e40178262169c00483a30a2e3f0426e852d22e229f43f887df083e22e461186910a06120405c84450bee2e0a006c0d90dbe00241d1800d038e070402a80b102fa0cbc025805b002e004c03d8078802f002400b86f9003a441200bc3d320e20a9c069400d80120e8c006805b2476021a006c0d900120e8c00680550b524a6c0218017027202cc1ea8895074e149494a8012802f00241d1929b008616a406c876f0162030c87381e318b6004c04f84450a4a01f407b80de801b036436f8009001a479c19780b0801b0e8c02580e3030643542ce88c500263f846188043121a1372004c00d0df2005c058800900560362004c00d00a6006c029801913f200244c2833f0b32471c283400980a6003400b80b10012036c8108a030fae410a00dc0ad1461006600c801701610066004923a801b002400689f9002e) (ReplayFast.packedGroup 3 0x39c00483a3000e015c2d3800f000a03643b5800d06b2004c02a80b11616012c0498043002a000c0578001002e1e2c04782a7055a025c8388171121e013426e4017815e00241d1800501b21dac0038057001a0d6400980551616012c0c08093008617e406d87a3002e231424d84dd01a62d1c5b58220800300241d1800501b21dac0038057001a0d6400980551616012c14b8093008617e406d86d90f42005c1408031012e034c1188357054e243c83884dd08fe0e4400040178302167c1d180930086027c054912901fe200c40280a3093621dc04784dd02b21e1200ac0090746001406c876b000e015c00683590016)) (q (ReplayFast.packedGroup 1 0x416f9077254a137402580e300b614b4008400180120e8c00280d90ed6001c02b800d06b2004c02a8063016204b4585804b001e0b0407d805b07a6) (ReplayFast.packedGroup 0 0x483a3000e015c002800d06b2024c021800b0172123c03f80d90bf2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26801 : (runProg 6 (evenMask 217) (s26801,get4 s26801 0) p26801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h62 h64 h72 h78 h84 h87 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z981 87),(R Z5143 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1669,Z6186,Z1669,Z1669⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7330 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1198 87),Z5302,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1884,Z6456,Z1884,Z1884⟩,⟨(R u113 Z2604 113),Z7464,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z472,(R (R Z4248 u62 62) u126 126),Z472,Z472⟩,⟨(R Z1355 u94 94),(R (R Z5652 u62 62) u126 126),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2066,Z6819,Z2066,Z2066⟩,⟨Z2846,Z7680,Z2846,Z2846⟩⟩,⟨⟨(R u45 Z622 45),(R Z4911 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1507,Z5798,Z1507,Z1507⟩,⟨(R u107 Z2237 107),Z7010,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1004,Z1004⟩,⟨Z1742,(R Z6269 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2490 49),(R Z7358 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z315,Z3830,Z315,Z315⟩,⟨Z1276,(R Z5359 u84 84),Z1276,Z1276⟩,⟨Z1959,Z6554,Z1959,Z1959⟩,⟨(R Z2675 u124 124),(R Z7511 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4464 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1391,(R (R Z5696 u62 62) u126 126),Z1391,Z1391⟩,⟨(R u72 Z2091 72),Z6876,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2874,Z7764,Z2874,Z2874⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4989 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1531 30),Z5842,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2269 107),(R Z7173 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3226⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 (R u22 Z1106 22) 30),(R Z5199 u84 84),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1781,Z6312,Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R Z7393 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3880,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1307,(R Z5383 u84 84),Z1307,Z1307⟩,⟨Z1987,(R Z6712 u64 64),Z1987,Z1987⟩,⟨Z2734,Z7593,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4584 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u60 Z1420 60),(R (R Z5723 u62 62) u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2176,Z6934,Z2176,Z2176⟩,Z2891⟩,⟨⟨(R u72 Z812 72),Z5046,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u87 Z1600 87),Z5984,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2313 109),Z7228,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1181 87),Z5264,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1850,Z6404,Z1850,Z1850⟩,⟨(R u113 Z2552 113),Z7424,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z402 72),(R (R Z4115 u62 62) u126 126),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1323,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1323,Z1323⟩,⟨Z2041,Z6780,Z2041,Z2041⟩,⟨Z2815,Z7650,Z2815,Z2815⟩⟩,⟨⟨Z602,Z4680,Z602,Z602⟩,⟨Z1451,Z5769,Z1451,Z1451⟩,⟨(R u43 Z2216 43),Z6969,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u22 Z894 22),(R (R Z5084 u78 78) u84 84),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u87 Z1616 87),Z6072,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2330 45),(R Z7295 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R Z5149 u78 78),Z992,Z992⟩,⟨(R Z1673 u94 94),(R Z6232 u64 64),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2457 u16 16),(R Z7336 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1212 22),(R (R Z5312 u62 62) u126 126),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1888,Z6472,Z1888,Z1888⟩,⟨(R u113 Z2614 113),Z7475,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z480,(R Z4286 u84 84),Z480,Z480⟩,⟨Z1360,(R (R Z5661 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u72 Z2079 72),(R Z6828 u64 64),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2853,(R Z7684 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u45 Z634 45),Z4925,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1514 u94 94),(R (R Z5812 u62 62) u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2241 107),Z7027,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R Z5177 u78 78),Z1008,Z1008⟩,⟨Z1755,(R Z6278 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z7372 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3848,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1283,(R Z5367 u84 84),Z1283,Z1283⟩,⟨Z1967,Z6638,Z1967,Z1967⟩,⟨(R (R Z2679 u84 84) u124 124),Z7557,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z511 u78 78),Z4500,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1397,(R (R Z5703 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u72 Z2095 72),Z6904,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2878,(R Z7831 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z752,(R (R Z5010 u62 62) u126 126),Z752,Z752⟩,⟨Z1573,(R (R Z5852 u62 62) u126 126),Z1573,Z1573⟩,⟨(R u107 Z2275 107),(R Z7177 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 (R u22 Z1110 22) 30),(R (R (R Z5206 u62 62) u84 84) u126 126),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨(R u107 Z1815 107),Z6332,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),Z7401,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z390 72),Z3884,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1311,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1311,Z1311⟩,⟨Z1991,Z6725,Z1991,Z1991⟩,⟨Z2763,Z7627,Z2763,Z2763⟩⟩,⟨⟨Z559,Z4604,Z559,Z559⟩,⟨(R u60 Z1426 60),Z5737,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2193,Z6944,Z2193,Z2193⟩,(R u113 Z2924 113)⟩,⟨⟨Z822,(R (R Z5057 u78 78) u84 84),Z822,Z822⟩,⟨Z1604,Z6034,Z1604,Z1604⟩,⟨(R u109 Z2317 109),(R Z7237 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z161,Z3718,Z161,Z161⟩,⟨(R u87 Z1185 87),Z5269,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1859,Z6420,Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z7429,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z406,(R Z4138 u78 78),Z406,Z406⟩,⟨Z1327,(R (R Z5615 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2047,Z6789,Z2047,Z2047⟩,⟨(R u87 Z2820 87),(R Z7666 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z606,Z4692,Z606,Z606⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5777 u62 62) u126 126),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2224 43),Z6974,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2999⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z5117 u78 78),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1625,Z6080,Z1625,Z1625⟩,⟨(R u45 Z2336 45),(R Z7302 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z996,(R Z5156 u78 78),Z996,Z996⟩,⟨(R Z1677 u94 94),(R Z6242 u16 16),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2479,(R Z7340 u16 16),Z2479,Z2479⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5347 u84 84),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u109 Z1918 109),Z6484,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,Z7483,Z2628,Z2628⟩⟩,⟨⟨Z488,(R Z4300 u84 84),Z488,Z488⟩,⟨Z1371,Z5666,Z1371,Z1371⟩,⟨Z2083,(R Z6847 u64 64),Z2083,Z2083⟩,⟨(R Z2865 u64 64),Z7728,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4935 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1518,(R (R Z5821 u62 62) u126 126),Z1518,Z1518⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7070,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1083 87),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1770,(R Z6288 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R Z7379 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z333 72),Z3860,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1290,(R Z5373 u84 84),Z1290,Z1290⟩,⟨Z1976,(R Z6669 u64 64),Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z7570,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4532,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1410,Z5712,Z1410,Z1410⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6913,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2882,(R Z7836 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z773,Z5023,Z773,Z773⟩,⟨Z1579,(R (R Z5862 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u45 Z2300 45),(R Z7184 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1114 22),Z5248,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u107 Z1828 107),(R Z6346 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),Z7411,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z394 72),Z3926,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1315,(R Z5398 u84 84),Z1315,Z1315⟩,⟨Z1995,Z6758,Z1995,Z1995⟩,⟨(R Z2783 u86 86),Z7639,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z586 u16 16),Z4628,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1430,(R (R Z5745 u62 62) u126 126),Z1430,Z1430⟩,⟨Z2201,Z6955,Z2201,Z2201⟩,Z2946⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5067 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1608,Z6044,Z1608,Z1608⟩,⟨(R u109 Z2322 109),(R Z7247 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3318⟩⟩,⟨⟨⟨Z165,Z3724,Z165,Z165⟩,⟨(R u87 Z1189 87),(R (R Z5275 u62 62) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1866,Z6430,Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R Z7433 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4176 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5623 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2051,Z6796,Z2051,Z2051⟩,⟨(R u87 Z2828 87),(R Z7672 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z611,Z4708,Z611,Z611⟩,⟨(R u30 Z1470 30),(R (R Z5784 u62 62) u126 126),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2228 107),Z6978,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z936,(R Z5127 u78 78),Z936,Z936⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6100 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),(R Z7308 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1000,(R Z5161 u78 78),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6248 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2483,(R Z7351 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R u72 Z277 72),Z3823,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u72 Z1247 72),(R Z5352 u84 84),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z1943,(R Z6492 u64 64),Z1943,Z1943⟩,⟨(R u60 Z2648 60),Z7489,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z500,Z4426,Z500,Z500⟩,⟨Z1387,Z5671,Z1387,Z1387⟩,⟨Z2087,Z6870,Z2087,Z2087⟩,⟨Z2869,Z7755,Z2869,Z2869⟩⟩,⟨⟨(R Z693 u16 16),(R Z4946 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 (R u22 Z1524 22) 30),(R (R Z5833 u62 62) u126 126),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u43 Z2249 43),Z7108,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z5195 u84 84),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1775,Z6298,Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R Z7386 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3864,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1302,(R Z5377 u84 84),Z1302,Z1302⟩,⟨Z1983,Z6694,Z1983,Z1983⟩,⟨(R u113 Z2720 113),Z7574,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4548 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1416,Z5718,Z1416,Z1416⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2886,(R Z7841 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u72 Z808 72),(R (R Z5040 u62 62) u126 126),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1588,(R Z5968 u16 16),Z1588,Z1588⟩,⟨(R u45 Z2308 45),Z7200,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1177 87),Z5258,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1841,Z6364,Z1841,Z1841⟩,⟨(R u49 Z2532 49),Z7419,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z398 72),Z4100,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u30 Z1319 30),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2015,(R Z6773 u16 16),Z2015,Z2015⟩,⟨Z2787,Z7646,Z2787,Z2787⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4668 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1434,Z5754,Z1434,Z1434⟩,⟨Z2205,Z6963,Z2205,Z2205⟩,(R Z2971 u62 62)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5076 u78 78) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1612 87),Z6054,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2326 109),Z7283,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3739,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u87 Z1194 87),(R (R Z5283 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1877,Z6440,Z1877,Z1877⟩,⟨(R u49 Z2588 49),Z7448,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,(R (R (R Z4184 u62 62) u78 78) u126 126),Z459,Z459⟩,⟨Z1348,(R (R Z5636 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2057,(R Z6805 u64 64),Z2057,Z2057⟩,⟨Z2840,Z7676,Z2840,Z2840⟩⟩,⟨⟨Z615,(R (R Z4905 u78 78) u84 84),Z615,Z615⟩,⟨Z1503,Z5790,Z1503,Z1503⟩,⟨(R u107 Z2233 107),Z6988,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z960,(R (R (R Z5136 u62 62) u78 78) u126 126),Z960,Z960⟩,⟨Z1659,Z6124,Z1659,Z1659⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7322 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z986 u84 84),(R (R (R Z5146 u62 62) u78 78) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1670,Z6188,Z1670,Z1670⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7332 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1199 87),(R (R Z5305 u62 62) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1885,Z6464,Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R Z7467 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z474,(R Z4268 u84 84),Z474,Z474⟩,⟨(R Z1356 u94 94),Z5653,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2076,Z6823,Z2076,Z2076⟩,⟨Z2847,(R Z7681 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u45 Z628 45),(R Z4916 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1509,(R (R Z5805 u62 62) u126 126),Z1509,Z1509⟩,⟨(R u107 Z2238 107),Z7012,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨Z35,Z3560,Z35,Z35⟩,⟨Z1005,(R Z5171 u78 78),Z1005,Z1005⟩,⟨Z1743,(R Z6272 u16 16),Z1743,Z1743⟩,⟨(R u49 Z2496 49),(R Z7360 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z318,Z3842,Z318,Z318⟩,⟨Z1278,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1278,Z1278⟩,⟨Z1962,(R Z6568 u64 64),Z1962,Z1962⟩,⟨(R (R Z2676 u84 84) u124 124),Z7526,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z508 u78 78),Z4476,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1393,Z5697,Z1393,Z1393⟩,⟨Z2092,(R Z6877 u64 64),Z2092,Z2092⟩,⟨Z2875,Z7818,Z2875,Z2875⟩⟩,⟨⟨(R Z748 u16 16),Z4992,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 (R u22 Z1533 22) 30),Z5843,(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u107 Z2270 107),(R Z7174 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1107 22),(R Z5202 u84 84),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1782,Z6320,Z1782,Z1782⟩,⟨(R u113 Z2520 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u72 Z384 72),Z3881,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u30 Z1308 30),(R Z5384 u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z1988,Z6717,Z1988,Z1988⟩,⟨Z2746,Z7608,Z2746,Z2746⟩⟩,⟨⟨(R u107 Z556 107),Z4588,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1421,(R (R Z5730 u62 62) u126 126),Z1421,Z1421⟩,⟨Z2177,Z6936,Z2177,Z2177⟩,Z2892⟩,⟨⟨Z813,(R (R Z5049 u62 62) u126 126),Z813,Z813⟩,⟨Z1601,Z5992,Z1601,Z1601⟩,⟨(R u109 Z2314 109),Z7233,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1182 87),(R (R Z5266 u62 62) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1853,Z6406,Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z7426,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z403 72),(R (R Z4116 u62 62) u126 126),(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u30 Z1324 30),Z5593,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2043,Z6781,Z2043,Z2043⟩,⟨(R u87 Z2817 87),(R Z7651 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z603,(R (R Z4688 u62 62) u126 126),Z603,Z603⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5772 u62 62) u126 126),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u43 Z2221 43),(R Z6970 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z907,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z907,Z907⟩,⟨Z1617,Z6073,Z1617,Z1617⟩,⟨(R u45 Z2331 45),(R Z7296 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R Z5150 u78 78),Z993,Z993⟩,⟨(R Z1674 u94 94),(R Z6234 u16 16),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7337 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1214 22),(R Z5340 u84 84),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1889,Z6476,Z1889,Z1889⟩,⟨(R u113 Z2616 113),(R Z7478 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z481,(R Z4291 u84 84),Z481,Z481⟩,⟨Z1361,Z5662,Z1361,Z1361⟩,⟨Z2080,Z6833,Z2080,Z2080⟩,⟨Z2856,(R Z7686 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u109 Z657 109),Z4926,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1515 u94 94),(R (R Z5816 u62 62) u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2242,Z7032,Z2242,Z2242⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,(R Z5179 u78 78),Z1009,Z1009⟩,⟨Z1756,(R Z6280 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R Z7373 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z330 72),Z3854,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1284,(R Z5368 u84 84),Z1284,Z1284⟩,⟨Z1972,(R Z6652 u64 64),Z1972,Z1972⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7560 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z512,(R (R Z4506 u62 62) u126 126),Z512,Z512⟩,⟨Z1407,(R (R Z5707 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2096,Z6905,Z2096,Z2096⟩,⟨Z2879,Z7833,Z2879,Z2879⟩⟩,⟨⟨Z753,Z5013,Z753,Z753⟩,⟨Z1575,(R (R Z5855 u62 62) u126 126),Z1575,Z1575⟩,⟨(R u107 Z2277 107),(R Z7178 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1111 22),(R Z5207 u84 84),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u107 Z1818 107),Z6334,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),Z7406,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z391 72),Z3885,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u30 Z1312 30),(R Z5389 u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z1992,Z6726,Z1992,Z1992⟩,⟨Z2772,Z7628,Z2772,Z2772⟩⟩,⟨⟨Z565,Z4608,Z565,Z565⟩,⟨Z1427,(R (R Z5741 u62 62) u126 126),Z1427,Z1427⟩,⟨Z2197,(R Z6945 u64 64),Z2197,Z2197⟩,(R u113 Z2928 113)⟩,⟨⟨(R u72 Z823 72),(R Z5060 u78 78),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1605,(R Z6038 u16 16),Z1605,Z1605⟩,⟨(R u109 Z2319 109),Z7238,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3719,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1186 87),Z5270,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1861,Z6422,Z1861,Z1861⟩,⟨(R u113 Z2557 113),Z7430,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4142 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1335,Z5618,Z1335,Z1335⟩,⟨Z2048,(R Z6792 u64 64),Z2048,Z2048⟩,⟨Z2821,Z7667,Z2821,Z2821⟩⟩,⟨⟨Z608,Z4696,Z608,Z608⟩,⟨Z1466,Z5778,Z1466,Z1466⟩,⟨(R u43 Z2225 43),Z6975,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5122 u78 78),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u30 Z1626 30),Z6082,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2338 45),(R Z7303 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z997,(R Z5158 u78 78),Z997,Z997⟩,⟨Z1678,(R Z6244 u16 16),Z1678,Z1678⟩,⟨Z2480,(R Z7341 u16 16),Z2480,Z2480⟩⟩,⟨⟨Z244,Z3799,Z244,Z244⟩,⟨(R u87 (R u72 Z1235 72) 87),(R Z5348 u84 84),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u109 Z1924 109),Z6486,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 Z2645 60),(R Z7485 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z489,(R (R (R Z4306 u62 62) u84 84) u126 126),Z489,Z489⟩,⟨Z1383,Z5667,Z1383,Z1383⟩,⟨(R u72 Z2084 72),Z6857,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z2866 u64 64),(R Z7732 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4940 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1520 30),(R (R Z5826 u62 62) u126 126),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2246 43),Z7078,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1093 u86 86),(R Z5186 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1771,(R (R Z6289 u16 16) u64 64),Z1771,Z1771⟩,⟨(R u113 Z2512 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z3861,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1292,(R Z5374 u84 84),Z1292,Z1292⟩,⟨Z1979,(R Z6672 u64 64),Z1979,Z1979⟩,⟨(R u113 Z2712 113),Z7571,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4545 u62 62) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1411,Z5713,Z1411,Z1411⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6915,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2883,Z7837,Z2883,Z2883⟩⟩,⟨⟨Z774,(R (R Z5027 u62 62) u126 126),Z774,Z774⟩,⟨Z1582,(R (R Z5864 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u45 Z2301 45),Z7190,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u30 (R u22 Z1115 22) 30),Z5253,(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨(R u107 Z1830 107),(R Z6348 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),Z7413,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z395 72),Z4072,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1316,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1316,Z1316⟩,⟨Z2002,(R Z6764 u16 16),Z2002,Z2002⟩,⟨(R (R Z2784 u86 86) u126 126),Z7641,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4636,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1431 60),Z5746,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2202,Z6959,Z2202,Z2202⟩,(R u60 Z2949 60)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1609 87),Z6046,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2323 109),Z7253,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3733,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u87 Z1190 87),Z5276,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1867,Z6434,Z1867,Z1867⟩,⟨(R u49 Z2578 49),Z7434,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4181 u62 62) u78 78) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,Z5627,Z1342,Z1342⟩,⟨Z2052,Z6800,Z2052,Z2052⟩,⟨(R u87 Z2831 87),Z7673,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z612,(R (R Z4716 u62 62) u126 126),Z612,Z612⟩,⟨(R u30 Z1471 30),Z5785,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2229 107),Z6980,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z957 u23 23),(R Z5128 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1656,Z6112,Z1656,Z1656⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7319 u16 16) u64 64),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3550,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1001,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6256 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2484,(R (R Z7352 u16 16) u64 64),Z2484,Z2484⟩⟩,⟨⟨(R u72 Z286 72),Z3826,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1254,(R Z5353 u84 84),Z1254,Z1254⟩,⟨Z1950,(R Z6532 u64 64),Z1950,Z1950⟩,⟨Z2651,Z7502,Z2651,Z2651⟩⟩,⟨⟨Z501,Z4452,Z501,Z501⟩,⟨Z1388,(R (R Z5678 u62 62) u126 126),Z1388,Z1388⟩,⟨(R u72 Z2088 72),Z6871,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2870,Z7759,Z2870,Z2870⟩⟩,⟨⟨Z724,(R Z4947 u84 84),Z724,Z724⟩,⟨(R u30 Z1525 30),(R (R Z5837 u62 62) u126 126),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7114,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z5196 u84 84),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1778,Z6300,Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3866,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1304,(R Z5378 u84 84),Z1304,Z1304⟩,⟨Z1984,(R Z6700 u64 64),Z1984,Z1984⟩,⟨(R u113 Z2725 113),Z7575,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4581 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 Z1417 60),Z5719,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2155,(R Z6920 u16 16),Z2155,Z2155⟩,⟨Z2888,Z7843,Z2888,Z2888⟩⟩,⟨⟨Z809,Z5042,Z809,Z809⟩,⟨Z1591,Z5972,Z1591,Z1591⟩,⟨(R u45 Z2309 45),(R Z7201 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1178 87),Z5259,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1843,Z6384,Z1843,Z1843⟩,⟨(R u113 Z2549 113),Z7420,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z399 72),Z4104,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u30 Z1320 30),(R Z5411 u84 84),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2017,(R Z6774 u16 16),Z2017,Z2017⟩,⟨Z2790,Z7647,Z2790,Z2790⟩⟩,⟨⟨(R Z591 u16 16),Z4676,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1440,Z5756,Z1440,Z1440⟩,⟨Z2206,Z6964,Z2206,Z2206⟩,Z2982⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5079 u78 78) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1613 87),Z6056,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2327 109),Z7288,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3325⟩⟩,⟨⟨⟨Z182,Z3756,Z182,Z182⟩,⟨(R u87 Z1195 87),(R (R Z5290 u62 62) u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1879,Z6442,Z1879,Z1879⟩,⟨(R u49 Z2591 49),Z7449,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z460,Z4216,Z460,Z460⟩,⟨Z1349,(R (R Z5641 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2060,Z6806,Z2060,Z2060⟩,⟨Z2841,(R Z7677 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z616,(R Z4908 u78 78),Z616,Z616⟩,⟨Z1504,Z5791,Z1504,Z1504⟩,⟨(R u107 Z2234 107),Z6990,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z962 u23 23),(R Z5137 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1660,(R Z6168 u64 64),Z1660,Z1660⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7325 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,(R Z5147 u78 78),Z990,Z990⟩,⟨Z1671,Z6218,Z1671,Z1671⟩,⟨Z2435,(R Z7333 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1200 87),Z5306,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1886,Z6466,Z1886,Z1886⟩,⟨(R u113 Z2612 113),Z7470,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z475,(R Z4274 u84 84),Z475,Z475⟩,⟨(R Z1358 u94 94),Z5657,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2077,Z6824,Z2077,Z2077⟩,⟨Z2850,Z7682,Z2850,Z2850⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1510,Z5807,Z1510,Z1510⟩,⟨(R u107 Z2239 107),Z7018,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,(R Z5173 u78 78),Z1006,Z1006⟩,⟨Z1744,(R Z6273 u16 16),Z1744,Z1744⟩,⟨(R u49 Z2505 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3843,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1279,(R Z5363 u84 84),Z1279,Z1279⟩,⟨Z1964,Z6616,Z1964,Z1964⟩,⟨(R Z2677 u84 84),Z7527,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z509,Z4492,Z509,Z509⟩,⟨Z1394,(R (R Z5700 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u72 Z2093 72),(R Z6882 u64 64),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2876,(R Z7822 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5000 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 (R u22 Z1536 22) 30),(R (R Z5845 u62 62) u126 126),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u107 Z2272 107),(R Z7175 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1108 22),(R Z5203 u84 84),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1784,Z6324,Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z7398,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3882,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1309,(R Z5385 u84 84),Z1309,Z1309⟩,⟨Z1989,Z6718,Z1989,Z1989⟩,⟨(R u22 Z2750 22),Z7619,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u107 Z557 107),Z4592,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u60 Z1422 60),Z5733,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2178,Z6941,Z2178,Z2178⟩,(R u49 Z2902 49)⟩,⟨⟨(R u72 Z820 72),(R (R Z5052 u62 62) u126 126),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1602,Z6012,Z1602,Z1602⟩,⟨(R u109 Z2315 109),Z7234,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨Z139,Z3712,Z139,Z139⟩,⟨(R u87 Z1183 87),Z5267,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1856,Z6410,Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z7427,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z404 72),Z4120,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u30 Z1325 30),(R (R Z5596 u62 62) u126 126),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2044,Z6787,Z2044,Z2044⟩,⟨Z2818,Z7661,Z2818,Z2818⟩⟩,⟨⟨Z604,Z4689,Z604,Z604⟩,⟨(R (R Z1463 u84 84) u124 124),Z5773,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u43 Z2222 43),Z6971,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2996 u124 124)⟩,⟨⟨Z929,(R (R Z5087 u78 78) u84 84),Z929,Z929⟩,⟨(R u87 Z1618 87),Z6074,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2333 45),(R Z7300 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z994,(R Z5153 u78 78),Z994,Z994⟩,⟨(R Z1675 u94 94),(R Z6236 u16 16),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7338 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1216 22),(R Z5343 u84 84),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1890,Z6478,Z1890,Z1890⟩,⟨(R u113 Z2617 113),Z7479,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z483,(R Z4292 u84 84),Z483,Z483⟩,⟨Z1362,Z5663,Z1362,Z1362⟩,⟨Z2081,Z6842,Z2081,Z2081⟩,⟨Z2859,Z7693,Z2859,Z2859⟩⟩,⟨⟨(R u109 Z659 109),Z4927,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1516 u94 94),Z5818,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2243 43),(R Z7033 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3609,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1042,Z1042⟩,⟨Z1768,(R Z6284 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2509 113),(R Z7375 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3858,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1286,(R (R (R Z5371 u62 62) u84 84) u126 126),Z1286,Z1286⟩,⟨Z1973,Z6660,Z1973,Z1973⟩,⟨Z2681,Z7567,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4508 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1408,Z5710,Z1408,Z1408⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6906,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2880,Z7834,Z2880,Z2880⟩⟩,⟨⟨Z764,Z5014,Z764,Z764⟩,⟨Z1576,(R (R Z5858 u62 62) u126 126),Z1576,Z1576⟩,⟨(R Z2294 u124 124),(R Z7181 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3238⟩⟩,⟨⟨⟨Z87,Z3656,Z87,Z87⟩,⟨(R u30 (R u22 Z1112 22) 30),(R (R Z5245 u62 62) u126 126),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨(R u107 Z1819 107),Z6336,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),Z7407,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z392 72),Z3886,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u30 Z1313 30),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z1993,Z6727,Z1993,Z1993⟩,⟨(R Z2781 u126 126),(R Z7629 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z573,(R (R Z4616 u62 62) u126 126),Z573,Z573⟩,⟨(R u60 Z1428 60),Z5742,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2198,Z6947,Z2198,Z2198⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z826 u78 78),(R Z5061 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u87 Z1606 87),(R Z6040 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2320 109),Z7244,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3721,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u87 Z1187 87),Z5271,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1862,Z6426,Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z7431,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z429,(R Z4144 u78 78),Z429,Z429⟩,⟨Z1336,Z5620,Z1336,Z1336⟩,⟨Z2049,Z6793,Z2049,Z2049⟩,⟨(R u87 Z2822 87),Z7668,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z609,(R (R Z4701 u62 62) u126 126),Z609,Z609⟩,⟨(R u30 Z1467 30),(R (R Z5781 u62 62) u126 126),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2226 107),Z6976,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5125 u62 62) u78 78) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u30 Z1627 30),Z6086,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2356 109),(R Z7305 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,(R Z5159 u78 78),Z998,Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6245 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2481,(R (R Z7342 u16 16) u64 64),Z2481,Z2481⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨(R u87 Z1236 87),(R (R (R Z5350 u62 62) u84 84) u126 126),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 Z1925 109),Z6488,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2646 60),(R Z7487 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z495,(R (R (R Z4308 u62 62) u84 84) u126 126),Z495,Z495⟩,⟨Z1384,Z5668,Z1384,Z1384⟩,⟨(R u72 Z2085 72),Z6863,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2867,(R Z7753 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z665 u78 78),(R Z4942 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 (R u22 Z1521 22) 30),Z5828,(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u43 Z2247 43),(R Z7081 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1096 22),(R (R (R Z5188 u62 62) u78 78) u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1772,(R (R Z6292 u16 16) u64 64),Z1772,Z1772⟩,⟨(R u113 Z2513 113),(R Z7383 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z335 72),Z3862,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1293,(R Z5375 u84 84),Z1293,Z1293⟩,⟨Z1981,Z6674,Z1981,Z1981⟩,⟨(R u113 Z2713 113),Z7572,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4546 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1412,(R (R Z5715 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2884,Z7838,Z2884,Z2884⟩⟩,⟨⟨Z775,(R (R Z5034 u62 62) u126 126),Z775,Z775⟩,⟨Z1584,(R (R Z5868 u62 62) u126 126),Z1584,Z1584⟩,⟨(R u45 Z2306 45),Z7191,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1175 87),(R (R Z5256 u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1833,Z6350,Z1833,Z1833⟩,⟨(R u49 Z2530 49),Z7417,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z396 72),Z4076,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1317,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1317,Z1317⟩,⟨Z2006,(R Z6766 u16 16),Z2006,Z2006⟩,⟨(R (R Z2785 u86 86) u126 126),Z7644,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4644 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1432 60),(R (R Z5748 u62 62) u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2203,Z6960,Z2203,Z2203⟩,(R u60 Z2960 60)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5072 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1610,Z6050,Z1610,Z1610⟩,⟨(R u109 Z2324 109),Z7255,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3735,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u87 Z1191 87),Z5279,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1869,Z6436,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z7442,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R (R Z5630 u62 62) u126 126),Z1343,Z1343⟩,⟨Z2054,Z6801,Z2054,Z2054⟩,⟨(R u87 Z2833 87),Z7674,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z613,(R (R Z4732 u62 62) u126 126),Z613,Z613⟩,⟨(R u30 Z1472 30),(R (R Z5788 u62 62) u126 126),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2230 107),(R Z6981 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z958 u23 23),(R Z5132 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1657,Z6118,Z1657,Z1657⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7320 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3553,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1002,(R Z5164 u78 78),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6264 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2485,(R Z7354 u16 16),Z2485,Z2485⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3828,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1255,(R Z5354 u84 84),Z1255,Z1255⟩,⟨Z1955,Z6549,Z1955,Z1955⟩,⟨Z2660,Z7507,Z2660,Z2660⟩⟩,⟨⟨Z505,(R (R Z4461 u62 62) u126 126),Z505,Z505⟩,⟨Z1389,(R (R Z5685 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2089,Z6872,Z2089,Z2089⟩,⟨Z2871,Z7761,Z2871,Z2871⟩⟩,⟨⟨Z735,(R (R (R Z4950 u62 62) u84 84) u126 126),Z735,Z735⟩,⟨(R u30 (R u22 Z1527 22) 30),Z5839,(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u43 Z2251 43),(R Z7117 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3153 u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z5197 u84 84),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1779,Z6302,Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R Z7390 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z381 72),Z3868,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1305,(R (R (R Z5380 u62 62) u84 84) u126 126),Z1305,Z1305⟩,⟨Z1985,(R Z6706 u64 64),Z1985,Z1985⟩,⟨(R u113 Z2726 113),Z7576,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4582 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1418,Z5720,Z1418,Z1418⟩,⟨Z2169,(R Z6928 u16 16),Z2169,Z2169⟩,⟨Z2889,Z7844,Z2889,Z2889⟩⟩,⟨⟨Z810,Z5043,Z810,Z810⟩,⟨(R Z1594 u23 23),Z5976,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2311 45),Z7215,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1179 87),Z5262,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1847,(R Z6400 u64 64),Z1847,Z1847⟩,⟨(R u113 Z2550 113),(R Z7422 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z400 72),Z4108,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1321,(R (R (R Z5413 u62 62) u84 84) u126 126),Z1321,Z1321⟩,⟨Z2018,(R (R Z6778 u16 16) u64 64),Z2018,Z2018⟩,⟨Z2793,Z7648,Z2793,Z2793⟩⟩,⟨⟨Z596,Z4677,Z596,Z596⟩,⟨Z1442,(R (R Z5759 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u43 Z2213 43),Z6966,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2992⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5080 u78 78) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,Z6058,Z1614,Z1614⟩,⟨(R u109 Z2328 109),(R Z7293 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3758,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u87 Z1196 87),Z5299,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1880,(R Z6446 u64 64),Z1880,Z1880⟩,⟨(R u113 Z2602 113),Z7451,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z470,Z4232,Z470,Z470⟩,⟨Z1353,(R (R Z5645 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2061,Z6812,Z2061,Z2061⟩,⟨Z2843,Z7678,Z2843,Z2843⟩⟩,⟨⟨Z617,(R Z4909 u78 78),Z617,Z617⟩,⟨Z1505,Z5792,Z1505,Z1505⟩,⟨(R u107 Z2235 107),Z6997,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u87 Z979 87),(R Z5138 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1661,(R Z6170 u16 16),Z1661,Z1661⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7327 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R Z5148 u78 78),Z991,Z991⟩,⟨(R Z1672 u94 94),Z6226,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R Z2456 u64 64),(R Z7335 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1201,(R (R Z5308 u62 62) u126 126),Z1201,Z1201⟩,⟨Z1887,Z6468,Z1887,Z1887⟩,⟨(R u113 Z2613 113),(R Z7473 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z478,(R Z4280 u84 84),Z478,Z478⟩,⟨(R Z1359 u94 94),Z5658,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2078,Z6825,Z2078,Z2078⟩,⟨Z2852,Z7683,Z2852,Z2852⟩⟩,⟨⟨(R u45 Z633 45),(R Z4921 u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1513 u94 94),(R (R Z5809 u62 62) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2240 107),Z7023,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1007,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1007,Z1007⟩,⟨Z1754,(R Z6276 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z7371 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3847,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1281,(R Z5364 u84 84),Z1281,Z1281⟩,⟨Z1965,(R Z6628 u64 64),Z1965,Z1965⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7530 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4496,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1395,Z5701,Z1395,Z1395⟩,⟨(R u72 Z2094 72),Z6902,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2877,Z7823,Z2877,Z2877⟩⟩,⟨⟨Z750,Z5002,Z750,Z750⟩,⟨Z1572,(R (R Z5848 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u107 Z2273 107),(R Z7176 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 (R u22 Z1109 22) 30),(R Z5204 u84 84),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨(R u43 Z1789 43),Z6328,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,Z7399,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z388 72),Z3883,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1310,(R Z5386 u84 84),Z1310,Z1310⟩,⟨Z1990,Z6719,Z1990,Z1990⟩,⟨(R Z2755 u62 62),Z7623,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u107 Z558 107),Z4596,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u60 Z1423 60),Z5734,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2179,Z6942,Z2179,Z2179⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z821 72),(R (R Z5056 u62 62) u126 126),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u87 Z1603 87),(R Z6028 u64 64),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2316 109),Z7236,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R u87 Z1184 87),Z5268,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1858,Z6418,Z1858,Z1858⟩,⟨(R u113 Z2555 113),Z7428,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z405 72),(R (R Z4126 u78 78) u84 84),(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u30 Z1326 30),(R (R Z5606 u62 62) u126 126),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2046,Z6788,Z2046,Z2046⟩,⟨Z2819,Z7663,Z2819,Z2819⟩⟩,⟨⟨Z605,Z4691,Z605,Z605⟩,⟨(R (R Z1464 u84 84) u124 124),Z5774,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2223 43),Z6972,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z5115 u78 78),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1621,Z6078,Z1621,Z1621⟩,⟨(R u45 Z2334 45),(R Z7301 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,(R (R (R Z5155 u62 62) u78 78) u126 126),Z995,Z995⟩,⟨Z1676,(R Z6240 u16 16),Z1676,Z1676⟩,⟨Z2477,(R Z7339 u16 16),Z2477,Z2477⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1219,(R Z5344 u84 84),Z1219,Z1219⟩,⟨(R u45 Z1892 45),Z6480,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R Z7482 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z484,(R Z4296 u84 84),Z484,Z484⟩,⟨Z1365,Z5665,Z1365,Z1365⟩,⟨(R u72 Z2082 72),Z6843,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R Z2864 u64 64),Z7695,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4933,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1517 u94 94),Z5819,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2244 43),Z7069,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1082 87),(R Z5182 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1769,(R Z6286 u16 16),Z1769,Z1769⟩,⟨(R u113 Z2510 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z3859,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1287,(R Z5372 u84 84),Z1287,Z1287⟩,⟨Z1975,Z6664,Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z7568,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z521 43),Z4530,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1409,Z5711,Z1409,Z1409⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6907,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2881,Z7835,Z2881,Z2881⟩⟩,⟨⟨Z772,(R (R Z5019 u62 62) u126 126),Z772,Z772⟩,⟨Z1578,Z5859,Z1578,Z1578⟩,⟨(R u45 Z2298 45),(R Z7183 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3660,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z5247,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨(R u107 Z1827 107),Z6340,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R Z7410 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z393 72),Z3898,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u30 Z1314 30),(R Z5397 u84 84),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z1994,Z6742,Z1994,Z1994⟩,⟨(R (R Z2782 u86 86) u126 126),Z7633,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z579,Z4624,Z579,Z579⟩,⟨(R u60 Z1429 60),Z5743,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2200,Z6954,Z2200,Z2200⟩,Z2942⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5063 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1607 87),Z6042,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2321 109),Z7246,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3317⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3722,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1188 87),Z5273,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1863,Z6428,Z1863,Z1863⟩,⟨Z2574,Z7432,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z437 65),(R Z4168 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1337,Z5621,Z1337,Z1337⟩,⟨Z2050,Z6794,Z2050,Z2050⟩,⟨(R u87 Z2823 87),Z7669,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z610,(R (R Z4704 u62 62) u126 126),Z610,Z610⟩,⟨(R u30 Z1468 30),Z5782,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2227 107),Z6977,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z934 u86 86),(R Z5126 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u30 Z1636 30),Z6094,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2357 109),(R (R Z7306 u16 16) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,(R Z5160 u78 78),Z999,Z999⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6246 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2482,(R Z7347 u16 16),Z2482,Z2482⟩⟩,⟨⟨(R u22 Z267 22),Z3810,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u87 (R u72 Z1237 72) 87),(R Z5351 u84 84),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u109 Z1931 109),(R Z6490 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2647,(R Z7488 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z499,Z4424,Z499,Z499⟩,⟨Z1385,(R (R Z5670 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2086,Z6869,Z2086,Z2086⟩,⟨Z2868,Z7754,Z2868,Z2868⟩⟩,⟨⟨(R u30 Z688 30),(R Z4943 u84 84),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1522 30),(R (R Z5830 u62 62) u126 126),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7103,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 (R u22 Z1097 22) 30),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z1774,Z6296,Z1774,Z1774⟩,⟨(R u113 Z2514 113),(R Z7384 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z3863,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1299,(R Z5376 u84 84),Z1299,Z1299⟩,⟨Z1982,(R Z6688 u64 64),Z1982,Z1982⟩,⟨(R u113 Z2714 113),Z7573,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4547 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1413,Z5716,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6918 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2885,(R Z7839 u64 64),Z2885,Z2885⟩⟩,⟨⟨Z776,Z5036,Z776,Z776⟩,⟨Z1585,(R (R Z5871 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u45 Z2307 45),Z7192,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1176 87),Z5257,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1837,Z6356,Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z7418,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z397 72),Z4088,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u30 Z1318 30),(R Z5407 u84 84),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2012,(R Z6767 u16 16),Z2012,Z2012⟩,⟨(R (R Z2786 u86 86) u126 126),Z7645,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z589,Z4656,Z589,Z589⟩,⟨(R u60 Z1433 60),(R (R Z5752 u62 62) u126 126),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2204,Z6961,Z2204,Z2204⟩,(R u60 Z2962 60)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5075 u78 78) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1611,Z6052,Z1611,Z1611⟩,⟨(R u109 Z2325 109),Z7273,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3323⟩⟩,⟨⟨⟨Z176,Z3737,Z176,Z176⟩,⟨(R u87 Z1192 87),Z5281,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1875,Z6438,Z1875,Z1875⟩,⟨(R u49 Z2587 49),(R Z7443 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z455,(R (R (R Z4183 u62 62) u78 78) u126 126),Z455,Z455⟩,⟨Z1347,Z5633,Z1347,Z1347⟩,⟨Z2055,Z6802,Z2055,Z2055⟩,⟨Z2834,Z7675,Z2834,Z2834⟩⟩,⟨⟨Z614,(R Z4904 u78 78),Z614,Z614⟩,⟨(R u30 Z1473 30),Z5789,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2232 107),Z6982,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z959 u23 23),(R Z5133 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1658,Z6120,Z1658,Z1658⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7321 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3555,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,(R Z5166 u78 78),Z1003,Z1003⟩,⟨Z1731,(R Z6266 u16 16),Z1731,Z1731⟩,⟨Z2486,(R Z7356 u16 16),Z2486,Z2486⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨Z1275,(R Z5358 u84 84),Z1275,Z1275⟩,⟨Z1956,Z6552,Z1956,Z1956⟩,⟨Z2666,Z7508,Z2666,Z2666⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4462 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1390,(R (R Z5691 u62 62) u126 126),Z1390,Z1390⟩,⟨(R u72 Z2090 72),(R Z6873 u64 64),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2873,(R Z7762 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R Z746 u16 16),Z4986,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 (R u22 Z1530 22) 30),(R (R Z5841 u62 62) u126 126),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7146,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1105 22),(R Z5198 u84 84),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1780,Z6304,Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3875,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1306,(R Z5381 u84 84),Z1306,Z1306⟩,⟨Z1986,(R Z6708 u64 64),Z1986,Z1986⟩,⟨Z2731,(R Z7577 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4583 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1419,Z5721,Z1419,Z1419⟩,⟨Z2175,Z6933,Z2175,Z2175⟩,⟨Z2890,(R Z7847 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u72 Z811 72),(R (R Z5045 u62 62) u126 126),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1599,Z5978,Z1599,Z1599⟩,⟨(R u45 Z2312 45),Z7227,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1180 87),Z5263,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1849,Z6402,Z1849,Z1849⟩,⟨(R u113 Z2551 113),Z7423,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z4113 u62 62) u126 126),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1322,(R Z5414 u84 84),Z1322,Z1322⟩,⟨Z2020,Z6779,Z2020,Z2020⟩,⟨Z2795,Z7649,Z2795,Z2795⟩⟩,⟨⟨Z599,Z4679,Z599,Z599⟩,⟨Z1445,(R (R Z5766 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u43 Z2214 43),Z6967,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z883,(R (R Z5083 u78 78) u84 84),Z883,Z883⟩,⟨(R u87 Z1615 87),Z6062,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2329,(R Z7294 u16 16),Z2329,Z2329⟩,Z3339⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3759,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1197 87),(R (R Z5301 u62 62) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1882,(R Z6448 u64 64),Z1882,Z1882⟩,⟨(R u113 Z2603 113),(R Z7452 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z471,(R (R Z4246 u62 62) u126 126),Z471,Z471⟩,⟨(R Z1354 u94 94),(R (R Z5648 u62 62) u126 126),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2063,Z6814,Z2063,Z2063⟩,⟨Z2844,Z7679,Z2844,Z2844⟩⟩,⟨⟨Z618,(R Z4910 u78 78),Z618,Z618⟩,⟨Z1506,Z5797,Z1506,Z1506⟩,⟨(R u107 Z2236 107),Z6999,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u87 Z980 87),(R Z5142 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1668,Z6182,Z1668,Z1668⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7328 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26801 ok26801)
