import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s15598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900819988549009462) (lf 57349) (lf 57349)) (lf 11289650596080848748562) (lf 6778560549) (lf 1144024269602144328)) (node (node (lf 13624270987) (lf 1826976) (lf 13624270987) (lf 13624270987)) (lf 17114325175) (lf 14093884496544902529118) (lf 10201464856)) (node (node (lf 46731190509587) (lf 9395699724) (lf 46731190509587) (lf 46731190509587)) (lf 100949364644900102929432590) (lf 3424599) (lf 954873077803057180)) (node (node (lf 8191210140077751713934) (lf 127554758180906) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 5973385241) (lf 116559171977244) (lf 109963242962996))) (node (node (node (lf 872488965) (lf 9371954901322555981888) (lf 872488965) (lf 872488965)) (lf 3557072917) (lf 15638257865) (lf 711647913478176784)) (node (node (lf 113809185431691) (lf 950373882396278832) (lf 113809185431691) (lf 113809185431691)) (lf 581699) (lf 3440913) (lf 7822284261949826400280)) (node (node (lf 1237015) (lf 765699907515662356) (lf 1237015) (lf 1237015)) (lf 62127843385361) (lf 3482023) (lf 1144001175226777630)) (node (lf 1008911880453030032) (lf 16711884953) (lf 900827138461597726) (lf 113262583201856))) (node (node (node (lf 1006706695) (lf 950340894631034892) (lf 1006706695) (lf 1006706695)) (lf 66524279136309) (lf 2023667) (lf 7379562399781945344016)) (node (node (lf 10035389090457605750796) (lf 8781289765007005958152) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8486430125394151096454) (lf 3195173) (lf 864777994168942620)) (node (node (lf 10330573028832560988180) (lf 93469226237994) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1728659) (lf 3506559) (lf 954849989938020382)) (node (lf 12282290311) (lf 6510321749) (lf 13826023502) (lf 139653010145376))) (node (node (node (lf 13490004103) (lf 116009215311886) (lf 13490004103) (lf 13490004103)) (lf 4362510381) (lf 16712130791) (lf 711652311524687896)) (node (node (lf 114909770817673) (lf 765699906978791436) (lf 114909770817673) (lf 114909770817673)) (lf 1663051) (lf 3195205) (lf 16643981340)) (node (node (lf 1302683) (lf 7674611236765148987428) (lf 1302683) (lf 1302683)) (lf 1827033) (lf 878307490654584856) (lf 98963563118636)) (node (lf 3288703019) (lf 1585320401457315920) (lf 107214598438966) (lf 8265042163909842763828)))) (node (node (node (node (lf 1138821) (lf 9371900852629469298742) (lf 1138821) (lf 1138821)) (lf 16308936883) (lf 16577798375) (lf 1144030866671910996)) (node (node (lf 15944059559941) (lf 1004407181514620964) (lf 15944059559941) (lf 15944059559941)) (lf 1581121) (lf 115457101795695841518534718) (lf 7084360455804573614104)) (node (node (lf 46731190509573) (lf 8560226075896518934540) (lf 46731190509573) (lf 46731190509573)) (lf 8781650092566125297806) (lf 3408225) (lf 1008919572671741980)) (node (node (lf 106113677910161) (lf 8560172052492199690288) (lf 106113677910161) (lf 106113677910161)) (lf 8120901705) (lf 10939662364) (lf 12080513076))) (node (node (node (lf 2483134469) (lf 9371954905720602493000) (lf 2483134469) (lf 2483134469)) (lf 12148056213) (lf 69826572574799) (lf 1116971880478507024)) (node (node (lf 113810124955787) (lf 14966718512) (lf 113810124955787) (lf 113810124955787)) (lf 11953940559313576148996) (lf 3408153) (lf 8265042148516679974936)) (node (node (lf 10268893331) (lf 90169885884436) (lf 10268893331) (lf 10268893331)) (lf 14027448465) (lf 3424633) (lf 113260301500446)) (node (lf 1351843) (lf 761883) (lf 1597484) (lf 136352327729216))) (node (node (node (lf 7305658333200028598407) (lf 950349690724188172) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737953542169) (lf 1990837) (lf 8265042144118633463824)) (node (node (lf 97316511015053) (lf 10738532360) (lf 97316511015053) (lf 97316511015053)) (lf 57729796874309) (lf 3211559) (lf 1116979577059786780)) (node (node (lf 720660063086346376) (lf 855780696961564720) (lf 720660063086346376) (lf 720660063086346376)) (lf 12544200349672429731860) (lf 89619861700624) (lf 12080021548)) (node (lf 11879637157) (lf 778319) (lf 16644595832) (lf 7084369478396991160372))) (node (node (node (lf 10268844169) (lf 122606285127700) (lf 10268844169) (lf 10268844169)) (lf 173727132581932) (lf 17114783975) (lf 900803493190008856)) (node (node (lf 7674566190327676371080) (lf 10738565132) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1712331) (lf 3424585) (lf 900818886352863260)) (node (node (lf 10478164980977407000588) (lf 11006312484) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1728711) (lf 83570400452632) (lf 1008906378532012076)) (node (lf 3020251149) (lf 123709958062240) (lf 927847087293972544) (lf 9371900851529957670964)))) (node (node (node (node (lf 1138823) (lf 900825486107148352) (lf 1138823) (lf 1138823)) (lf 1482805) (lf 9076870068535266164902) (lf 83572547584016)) (node (node (lf 79174300680324) (lf 14161313828) (lf 79174300680324) (lf 79174300680324)) (lf 4362543153) (lf 1148553160883421374) (lf 810731503327019032)) (node (node (lf 117108257235091) (lf 8781316789903305113614) (lf 117108257235091) (lf 117108257235091)) (lf 53331750412361) (lf 3514795) (lf 1144030862041055260)) (node (node (lf 123705863905425) (lf 127555160834096) (lf 123705863905425) (lf 123705863905425)) (lf 14564368585) (lf 139651063988252) (lf 109963377180726))) (node (node (node (lf 11074084997) (lf 9371954912317672259668) (lf 11074084997) (lf 11074084997)) (lf 93696104730989123407855638) (lf 16040902862) (lf 105562780467216)) (node (node (lf 927828394321764490) (lf 14966833214) (lf 927828394321764490) (lf 927828394321764490)) (lf 5302198343) (lf 3440925) (lf 8265096191712208519192)) (node (node (lf 10671546515) (lf 9932570644) (lf 10671546515) (lf 10671546515)) (lf 14027399313) (lf 3539321) (lf 136350046027806)) (node (lf 10773132750418740527108) (lf 1007691) (lf 136352529055788) (lf 116562057658446))) (node (node (node (lf 40133852274697) (lf 1004407179904008204) (lf 40133852274697) (lf 40133852274697)) (lf 12819259563) (lf 1745077) (lf 864774695634042904)) (node (node (lf 114909770817679) (lf 93467615510536) (lf 114909770817679) (lf 114909770817679)) (lf 99135754527527676485877768) (lf 3359031) (lf 12080021532)) (node (node (lf 972865490711134344) (lf 127554087092280) (lf 972865490711134344) (lf 972865490711134344)) (lf 974937) (lf 878307490117713936) (lf 13825065004)) (node (lf 15637815461) (lf 1827023) (lf 878301994975412276) (lf 7379562419573154644020))) (node (node (node (lf 7379382255801213173892) (lf 116009618112550) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 69823216672799) (lf 1693419988264484952) (lf 1116976278525018136)) (node (node (lf 1204243) (lf 7674584201973245181964) (lf 1204243) (lf 1204243)) (lf 14027366541) (lf 3457359) (lf 954863182198259740)) (node (node (lf 10551960982613777399822) (lf 93469628776486) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 2023647) (lf 13086588956) (lf 1144024264971190316)) (node (lf 1450033) (lf 106994141370981130044981282) (lf 1008913531800387648) (lf 9372062981116543303732)))) (node (node (node (node (lf 1597579) (lf 954868681635692608) (lf 1597579) (lf 1597579)) (lf 3557187605) (lf 13282160193960349040712) (lf 9663905808)) (node (node (lf 17043571204103) (lf 14966669354) (lf 17043571204103) (lf 17043571204103)) (lf 12953567408) (lf 3211529) (lf 8264961083723387158552)) (node (node (lf 954846693886673028) (lf 96766553096206) (lf 954846693886673028) (lf 954846693886673028)) (lf 53331750412305) (lf 3211625) (lf 819741997224263710)) (node (node (lf 1008894837821472912) (lf 130855843250256) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 16711950553) (lf 10603749406) (lf 12214730806))) (node (node (node (lf 13221601413) (lf 950336496316022792) (lf 13221601413) (lf 13221601413)) (lf 1107986125593821334) (lf 13577312605488242360368) (lf 139647641436176)) (node (node (lf 9346855575561) (lf 15973736558) (lf 9346855575561) (lf 9346855575561)) (lf 13490512007) (lf 3440927) (lf 9150593950447406153752)) (node (node (lf 1253401) (lf 90170691354660) (lf 1253401) (lf 1253401)) (lf 696403) (lf 3359103) (lf 7822239229252087496734)) (node (lf 12148056197) (lf 1728715) (lf 13087719478) (lf 136353669906516))) (node (node (node (lf 84122371432583) (lf 1044957718492545036) (lf 84122371432583) (lf 84122371432583)) (lf 12752142490) (lf 8121147447) (lf 1143997876691763224)) (node (node (lf 97317584773261) (lf 96766150443016) (lf 97317584773261) (lf 97317584773261)) (lf 8560226109437932765320) (lf 3440961) (lf 13825064988)) (node (node (lf 1946378259) (lf 15570567272) (lf 1946378259) (lf 1946378259)) (lf 581655) (lf 1144021517400522768) (lf 16643981356)) (node (lf 127555161342088) (lf 12986944728738600517712) (lf 1144021519816441908) (lf 864790092018352180))) (node (node (node (lf 11476770955) (lf 10738098232) (lf 11476770955) (lf 11476770955)) (lf 106115691372703) (lf 136905708339416) (lf 105563317338136)) (node (node (lf 10403094675) (lf 6567806579146423091212) (lf 10403094675) (lf 10403094675)) (lf 61028331806735) (lf 3424597) (lf 954868679756480540)) (node (node (lf 8191075032088930599054) (lf 8560172049193664806954) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9076798002143725928598) (lf 105564055535644) (lf 1144030862041055276)) (node (lf 1369129474381414416) (lf 1990851) (lf 1144021520621748288) (lf 864791191529979958))))) (node (node (node (node (node (lf 155653) (lf 9371846809433940754486) (lf 155653) (lf 155653)) (lf 11289920813158069854242) (lf 7047274567) (lf 1008922877850550356)) (node (node (lf 11476885643) (lf 1004396186398179364) (lf 11476885643) (lf 11476885643)) (lf 17114325151) (lf 14093884496544902398014) (lf 136349643374616)) (node (node (lf 29139004497941) (lf 7674728317161321299980) (lf 29139004497941) (lf 29139004497941)) (lf 100949364644899552838074382) (lf 3490135) (lf 1008916274136809500)) (node (node (lf 88521357598865) (lf 130853293113386) (lf 88521357598865) (lf 88521357598865)) (lf 6510288969) (lf 116561319460892) (lf 113261777895476))) (node (node (node (lf 1409359877) (lf 1116998268758130752) (lf 1409359877) (lf 1409359877)) (lf 99517816152213) (lf 16712016073) (lf 9664036880)) (node (node (lf 87420906365063) (lf 1044951123838697520) (lf 87420906365063) (lf 87420906365063)) (lf 1614019) (lf 3522833) (lf 9150449835259330035736)) (node (node (lf 2080579607) (lf 87970862792724) (lf 2080579607) (lf 2080579607)) (lf 62128917192721) (lf 3252619) (lf 98966650126366)) (node (lf 303139) (lf 761939) (lf 954870333990141982) (lf 116561118134336))) (node (node (node (lf 2617319431) (lf 1004384090159480844) (lf 2617319431) (lf 2617319431)) (lf 35737953558553) (lf 1990835) (lf 7600923328666862616592)) (node (node (lf 10035389090457605750792) (lf 720657313366704136) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1646665) (lf 3227941) (lf 900806791724777500)) (node (node (lf 10330573028832560988168) (lf 936842191719497770) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1744981) (lf 3539327) (lf 9150539910550412492830)) (node (lf 15503646887) (lf 6510321693) (lf 14228676692) (lf 16643981424))) (node (node (node (lf 84122371432581) (lf 1004399483456716814) (lf 84122371432581) (lf 84122371432581)) (lf 4362510365) (lf 16712130743) (lf 9371657641756916432920)) (node (node (lf 114910844559497) (lf 87970325921804) (lf 114910844559497) (lf 114910844559497)) (lf 1695947) (lf 3342661) (lf 17046683676)) (node (node (lf 1269907) (lf 93469494558756) (lf 1269907) (lf 1269907)) (lf 1777863) (lf 900827138058944536) (lf 1116991671687872556)) (node (lf 26941055131661) (lf 123709622460577) (lf 1144021519950659638) (lf 900818889037381684)))) (node (node (node (node (lf 1204357) (lf 7600959383852160712768) (lf 1204357) (lf 1204357)) (lf 12282388627) (lf 15638257863) (lf 123158389456992)) (node (node (lf 24740957921293) (lf 950373881590972452) (lf 24740957921293) (lf 24740957921293)) (lf 4362592313) (lf 140204243271902) (lf 7379508360984463310872)) (node (node (lf 46732801187861) (lf 114358605185036) (lf 46732801187861) (lf 46732801187861)) (lf 8781650092566125265038) (lf 3440993) (lf 1008922871206674460)) (node (node (lf 123705863954577) (lf 107763951239216) (lf 123705863954577) (lf 123705863954577)) (lf 5973286937) (lf 13087146012) (lf 136351522422836))) (node (node (node (lf 2483200005) (lf 954876378217087054) (lf 2483200005) (lf 2483200005)) (lf 99517749035156) (lf 140203773452495) (lf 1143993478645383184)) (node (node (lf 113810124955783) (lf 122608297689144) (lf 113810124955783) (lf 113810124955783)) (lf 14295834821) (lf 3424537) (lf 900803495874592792)) (node (node (lf 10671562903) (lf 93468420816916) (lf 10671562903) (lf 10671562903)) (lf 114912858284177) (lf 3449251) (lf 116558836432926)) (node (lf 1368227) (lf 680011) (lf 116561319460908) (lf 139650862661696))) (node (node (node (lf 1122313) (lf 1004392886252634124) (lf 1122313) (lf 1122313)) (lf 66524816023605) (lf 2040021) (lf 1116971880479064080)) (node (node (lf 88520417992841) (lf 7231889363602151653384) (lf 88520417992841) (lf 88520417992841)) (lf 44535120437257) (lf 3244337) (lf 360476)) (node (node (lf 7969714099905612644488) (lf 11812470832) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 14295802005) (lf 107212047745040) (lf 12214255660)) (node (lf 11208532105) (lf 1040479) (lf 17046683683) (lf 7379517383576880857140))) (node (node (node (lf 110511187435657) (lf 950349691261059092) (lf 110511187435657) (lf 110511187435657)) (lf 1564735) (lf 17114783927) (lf 954846689523761176)) (node (node (lf 7674638247921714299016) (lf 6272631652368769122316) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1663173) (lf 3457353) (lf 954862082686615580)) (node (node (lf 1302559) (lf 114360215797796) (lf 1302559) (lf 1302559)) (lf 2023635) (lf 107212585173016) (lf 100063074762796)) (node (lf 3288703013) (lf 123709957996704) (lf 954868685058244672) (lf 9371954894725486215220)))) (node (node (node (node (lf 1204359) (lf 8265069192104676802624) (lf 1204359) (lf 1204359)) (lf 3825639475) (lf 1908841) (lf 7379382255796850196496)) (node (node (lf 1171471) (lf 14966620196) (lf 1171471) (lf 1171471)) (lf 1441187619047669808) (lf 3195139) (lf 9150395792063801491480)) (node (node (lf 99516071190661) (lf 1044923084010487822) (lf 99516071190661) (lf 99516071190661)) (lf 62127843434569) (lf 3539297) (lf 136347495825436)) (node (node (lf 123708011454617) (lf 130853695766576) (lf 123708011454617) (lf 123708011454617)) (lf 16711885013) (lf 89620801224734) (lf 113261912113206))) (node (node (node (lf 13221568645) (lf 1117009263874408532) (lf 13221568645) (lf 13221568645)) (lf 855784546461073558) (lf 17047609550) (lf 116557896908816)) (node (node (lf 927828394321764486) (lf 14966882372) (lf 927828394321764486) (lf 927828394321764486)) (lf 98531217785703672605851654) (lf 3522845) (lf 954846691403137048)) (node (node (lf 10671546503) (lf 8560226080294565445652) (lf 10671546503) (lf 10671546503)) (lf 15101206673) (lf 3187075) (lf 139648580960286)) (node (lf 10773348927599370608674) (lf 614427) (lf 139651063988268) (lf 123159127523406))) (node (node (node (lf 9740205143286557491204) (lf 1004410478438940684) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12819259547) (lf 136355683926196) (lf 900803493189877784)) (node (node (lf 88520417976457) (lf 7231916385199915925512) (lf 88520417976457) (lf 88520417976457)) (lf 128106595131529) (lf 3277117) (lf 12214255644)) (node (node (lf 972865490711117960) (lf 1310776) (lf 972865490711117960) (lf 972865490711117960)) (lf 729111) (lf 900827137522073616) (lf 14227767340)) (node (lf 15637717129) (lf 2089183) (lf 864790095440904244) (lf 7600923348458071916596))) (node (node (node (lf 1006739467) (lf 122606956314666) (lf 1006739467) (lf 1006739467)) (lf 12953575607) (lf 1693419988264353848) (lf 1143997876691894296)) (node (node (lf 3422724115) (lf 90169349013516) (lf 3422724115) (lf 3422724115)) (lf 1712269) (lf 3539279) (lf 1144014369366392860)) (node (node (lf 10551960982613777367054) (lf 96768432144426) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1826967) (lf 1597468) (lf 1144027563506122796)) (node (lf 62126769446957) (lf 1990887) (lf 105564055928896) (lf 7379562420672666271798)))) (node (node (node (node (lf 1335443) (lf 9150539929242110165056) (lf 1335443) (lf 1335443)) (lf 3825639461) (lf 13282196222757368004680) (lf 900799095143366672)) (node (node (lf 43432789811215) (lf 122607358115888) (lf 43432789811215) (lf 43432789811215)) (lf 12953567392) (lf 3326217) (lf 819738702581776408)) (node (node (lf 954862087250813074) (lf 8560226076996030562318) (lf 954862087250813074) (lf 954862087250813074)) (lf 62127843434513) (lf 3285391) (lf 927828389891768350)) (node (node (lf 1008911880453079192) (lf 130857453863016) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 15101272217) (lf 13087522846) (lf 136351656640566))) (node (node (node (lf 11074183301) (lf 1004379691844468744) (lf 11074183301) (lf 11074183301)) (lf 1107989974220062870) (lf 1657386792661942320) (lf 6715425569931664982032)) (node (node (lf 26939175854089) (lf 7674476113383164837896) (lf 26939175854089) (lf 26939175854089)) (lf 15503843527) (lf 3473695) (lf 1116976278525575192)) (node (node (lf 31337759285257) (lf 936838893184614436) (lf 31337759285257) (lf 31337759285257)) (lf 1745107) (lf 3383707) (lf 9371765731446508404766)) (node (lf 98967120789636) (lf 1728667) (lf 12886237248) (lf 139652204838996))) (node (node (node (lf 9731907719) (lf 1071979316256817164) (lf 9731907719) (lf 9731907719)) (lf 12752076954) (lf 8523800631) (lf 711652306961285144)) (node (node (lf 114909770817677) (lf 720657313635139596) (lf 114909770817677) (lf 114909770817677)) (lf 8560262138234951729288) (lf 3506497) (lf 14227767324)) (node (node (lf 1946378251) (lf 15973220462) (lf 1946378251) (lf 1946378251)) (lf 974871) (lf 107212584484888) (lf 17046683692)) (node (lf 1400875) (lf 12986944728738600517712) (lf 864791194952532022) (lf 9150449850652492824628))) (node (node (node (lf 13624254603) (lf 116011631378500) (lf 13624254603) (lf 13624254603)) (lf 140200686117047) (lf 8523833459) (lf 109961363914776)) (node (node (lf 12013707411) (lf 7674611223571009454092) (lf 12013707411) (lf 12013707411)) (lf 100949364644900102929465414) (lf 3473749) (lf 1008911876090232860)) (node (node (lf 8191210140627843104918) (lf 107763548586026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 6510288981) (lf 107215269134364) (lf 1144050653250650156)) (node (lf 12953460881) (lf 133056343589026) (lf 954873085252239432) (lf 9150449851752004452406))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954863184077553718) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12282405043) (lf 7047274535) (lf 116561319690324)) (node (node (lf 13624500363) (lf 950356289404665892) (lf 13624500363) (lf 13624500363)) (lf 140200551833759) (lf 14093884496544365527102) (lf 139648178307096)) (node (node (lf 46731190542357) (lf 8560172032700990390284) (lf 46731190542357) (lf 46731190542357)) (lf 8781650092566125297862) (lf 3318163) (lf 1144024264971190300)) (node (node (lf 106113677910169) (lf 11811618864) (lf 106113677910169) (lf 106113677910169)) (lf 8120967257) (lf 123156241842204) (lf 116560312827956))) (node (node (node (lf 2483101701) (lf 954873079682203720) (lf 2483101701) (lf 2483101701)) (lf 12148170917) (lf 136355080093896) (lf 810727101253910544)) (node (node (lf 113809185431687) (lf 1044957720908464176) (lf 113809185431687) (lf 113809185431687)) (lf 1630403) (lf 3195157) (lf 7600959361861928157208)) (node (node (lf 3691192343) (lf 1071944682177413140) (lf 3691192343) (lf 3691192343)) (lf 14027448521) (lf 3375481) (lf 100066161770526)) (node (lf 319523) (lf 761931) (lf 107212987826206) (lf 123158187999296))) (node (node (node (lf 9597689991) (lf 116009215295500) (lf 9597689991) (lf 9597689991)) (lf 66524816023607) (lf 2040051) (lf 864770300809052176)) (node (node (lf 10035389090457605734408) (lf 765699906710355976) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 57729259987013) (lf 3260709) (lf 954849988058529820)) (node (node (lf 10330573028832560971784) (lf 11409817642) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12544200349672429731908) (lf 878285499884830736) (lf 1116979577060458526)) (node (lf 15503515783) (lf 6241820701) (lf 15033983072) (lf 17046683760))) (node (node (node (lf 9731907717) (lf 122605076414478) (lf 9731907717) (lf 9731907717)) (lf 4362444829) (lf 17114783987) (lf 10200907800)) (node (node (lf 114910844690577) (lf 936836692819181580) (lf 114910844690577) (lf 114910844690577)) (lf 1663115) (lf 3211591) (lf 819754091852234780)) (node (node (lf 1269899) (lf 96768029491236) (lf 1269899) (lf 1269899)) (lf 2023641) (lf 954870333587488792) (lf 900819985864507436)) (node (lf 3020251173) (lf 123709958062288) (lf 900825489529700416) (lf 9371846808334429126708)))) (node (node (node (node (lf 1335429) (lf 7822320312737077985344) (lf 1335429) (lf 1335429)) (lf 16308953267) (lf 16577847527) (lf 1144037463741677664)) (node (node (lf 9731940491) (lf 1004417077119418404) (lf 9731940491) (lf 9731940491)) (lf 4362592305) (lf 140204243140798) (lf 7822230218754297856024)) (node (node (lf 83417800140907063963435012) (lf 127552744914956) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8781650092016033906830) (lf 3473761) (lf 116555749425180)) (node (node (lf 123708011454623) (lf 8560226095687728234544) (lf 123708011454623) (lf 123708011454623)) (lf 8120901657) (lf 136350381572124) (lf 139650057355316))) (node (node (node (lf 4630814725) (lf 9150539936938691559502) (lf 4630814725) (lf 4630814725)) (lf 1499191) (lf 139654017630414) (lf 98965710602256)) (node (node (lf 711647915559436422) (lf 1826872) (lf 711647915559436422) (lf 711647915559436422)) (lf 13490495621) (lf 3490073) (lf 7822347312344609701912)) (node (node (lf 10268893319) (lf 97866467393556) (lf 10268893319) (lf 10268893319)) (lf 123709085573265) (lf 3473785) (lf 123155906297886)) (node (lf 1400995) (lf 1007699) (lf 123158389325868) (lf 116561655005256))) (node (node (node (lf 13745036271623) (lf 950356287794053132) (lf 13745036271623) (lf 13745036271623)) (lf 66524279119897) (lf 2039989) (lf 1143993478645940240)) (node (node (lf 97316511015049) (lf 7674611221371986198536) (lf 97316511015049) (lf 97316511015049)) (lf 57729259970569) (lf 3162419) (lf 100059182366748)) (node (node (lf 972865490711134356) (lf 11946688562) (lf 972865490711134356) (lf 972865490711134356)) (lf 972894631594852500) (lf 13087408144) (lf 12885426220)) (node (lf 15637815463) (lf 778271) (lf 17046683715) (lf 7822239241346715402292))) (node (node (node (lf 13490069641) (lf 14966489108) (lf 13490069641) (lf 13490069641)) (lf 35738356211743) (lf 16577781943) (lf 1008889885857513496)) (node (node (lf 7674638256168252850312) (lf 6493992581253686394892) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1663117) (lf 3359055) (lf 864791188308672540)) (node (node (lf 10551960965571011592206) (lf 127554355527716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1728663) (lf 1144021517937393688) (lf 1116992771199516716)) (node (lf 3288702989) (lf 1013431976446263456) (lf 954870336271843392) (lf 1116991671688364084)))) (node (node (node (node (lf 1597575) (lf 927847083871420480) (lf 1597575) (lf 1597575)) (lf 31339638579221) (lf 66528037642343) (lf 7600743184681767469072)) (node (node (lf 17043571204107) (lf 1004399485335765034) (lf 17043571204107) (lf 17043571204107)) (lf 106115691323553) (lf 3293443) (lf 7084369463003828371480)) (node (node (lf 117108257235077) (lf 1071944681774759950) (lf 117108257235077) (lf 117108257235077)) (lf 44535523123217) (lf 3162467) (lf 10603560990)) (node (node (lf 123708011454609) (lf 11945836594) (lf 123708011454609) (lf 123708011454609)) (lf 14564368537) (lf 107212987269150) (lf 116560447045686))) (node (node (node (lf 10000375941) (lf 1144030862041284692) (lf 10000375941) (lf 10000375941)) (lf 1107989974220161190) (lf 139654017630414) (lf 123154966773776)) (node (node (lf 927828394254614662) (lf 1071972723750453328) (lf 927828394254614662) (lf 927828394254614662)) (lf 13893181639) (lf 3359007) (lf 9150539907251877609496)) (node (node (lf 12282224791) (lf 130851816718356) (lf 12282224791) (lf 12282224791)) (lf 123709085524113) (lf 3219847) (lf 7084360459103108497438)) (node (lf 10773348923200854310916) (lf 1007643) (lf 12080930868) (lf 123159530176596))) (node (node (node (lf 9740205143287027277830) (lf 950373879980359692) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 12819194011) (lf 2023543) (lf 954846689523630104)) (node (node (lf 97316510998665) (lf 7674638242969750470664) (lf 97316510998665) (lf 97316510998665)) (lf 8560262142083443769540) (lf 3350935) (lf 12885426204)) (node (node (lf 1269787) (lf 12751994942) (lf 1269787) (lf 1269787)) (lf 778263) (lf 107212048302096) (lf 15033172012)) (node (lf 15637815433) (lf 1826975) (lf 864790088998453300) (lf 7822284277342989189172))) (node (node (node (lf 9597722763) (lf 116010289201200) (lf 9597722763) (lf 9597722763)) (lf 12953575583) (lf 13872496543862660726840) (lf 98966247473176)) (node (node (lf 3422740499) (lf 91268860657676) (lf 3422740499) (lf 3422740499)) (lf 1613965) (lf 3375445) (lf 900825483422728220)) (node (node (lf 86441664369572064459407374) (lf 11408965674) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1630359) (lf 100066497314844) (lf 1008922871206674476)) (node (lf 62125695672337) (lf 1892547) (lf 107215269527616) (lf 7600923349557583544374)))) (node (node (node (node (lf 1597587) (lf 9371900858127027437632) (lf 1597587) (lf 1597587)) (lf 3825639445) (lf 136904835915977) (lf 86871082516496)) (node (node (lf 9961593097067773902854) (lf 1004407182319927344) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 12953452704) (lf 3211535) (lf 9150404799263056248856)) (node (node (lf 954862087049461892) (lf 127552879132686) (lf 954862087049461892) (lf 954862087049461892)) (lf 62128917192777) (lf 3375473) (lf 954849988058644510)) (node (lf 1008911880453079184) (lf 16711885001) (lf 878300893987373086) (lf 139650191573046))) (node (node (node (lf 13221798021) (lf 116009215262728) (lf 13221798021) (lf 13221798021)) (lf 35737953558581) (lf 13577312605488242360368) (lf 7084360451406527102992)) (node (node (lf 44531361898505) (lf 8559919828922833928200) (lf 44531361898505) (lf 44531361898505)) (lf 13893165191) (lf 3490079) (lf 1143997876692451352)) (node (node (lf 10330428896601853558792) (lf 1044925284241702948) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1728707) (lf 3441023) (lf 7822284265248361283614)) (node (lf 1324114368157466630) (lf 1663131) (lf 13087801408) (lf 15033303136))) (node (node (node (lf 10268778631) (lf 14161117196) (lf 10268778631) (lf 10268778631)) (lf 11946770586) (lf 16712130803) (lf 86871619387416)) (node (node (lf 114910844559501) (lf 81373255860236) (lf 114910844559501) (lf 114910844559501)) (lf 8560262142083443769480) (lf 3547567) (lf 15033171996)) (node (node (lf 10671579283) (lf 6494019616045590200356) (lf 10671579283) (lf 10671579283)) (lf 103367511432038938879508502) (lf 13087473688) (lf 819754091852234796)) (node (lf 11476942986) (lf 1585320401457348696) (lf 878307492667850806) (lf 7600959377255090946100))) (node (node (node (lf 10403045515) (lf 127557510103144) (lf 10403045515) (lf 10403045515)) (lf 140200686117023) (lf 8523833451) (lf 116558433779736)) (node (node (lf 7748434236364146507923) (lf 93467883945996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100948774286038799349235726) (lf 3539285) (lf 105560632983580)) (node (node (lf 8191210140627843104910) (lf 8560226092389193351210) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5973385289) (lf 109962102112284) (lf 100067638165556)) (node (lf 12886352016) (lf 7047258181) (lf 109964249923656) (lf 7600959378354602573878))))) (node (node (node (node (node (lf 1106053) (lf 9150539923744552026166) (lf 1106053) (lf 1106053)) (lf 12148170899) (lf 16040927463) (lf 1117009268907638868)) (node (node (lf 1155085) (lf 1004399484933111844) (lf 1155085) (lf 1155085)) (lf 1144019871287656606) (lf 14093884494345342271550) (lf 6715425574329711493144)) (node (node (lf 46732801155093) (lf 107761535320076) (lf 46732801155093) (lf 46732801155093)) (lf 8191291231262545068174) (lf 3375457) (lf 954876376337989660)) (node (node (lf 123705863954585) (lf 7674728336952530599984) (lf 123705863954585) (lf 123705863954585)) (lf 6510288921) (lf 123158389325852) (lf 123157382692916))) (node (node (node (lf 4630585349) (lf 9150539933640156676168) (lf 4630585349) (lf 4630585349)) (lf 12148170901) (lf 1957999) (lf 819734300642869264)) (node (node (lf 113810124972175) (lf 14161412144) (lf 113810124972175) (lf 113810124972175)) (lf 1663171) (lf 3375385) (lf 7822320290746845429784)) (node (node (lf 3691241495) (lf 10738630676) (lf 3691241495) (lf 3691241495)) (lf 15101206735) (lf 3408249) (lf 109961766567966)) (node (lf 417827) (lf 1007709) (lf 1144021518340046878) (lf 12885819456))) (node (node (node (lf 11208351879) (lf 122606285062156) (lf 11208351879) (lf 11208351879)) (lf 66524279136281) (lf 1990869) (lf 9150449830861283524624)) (node (node (lf 88520417992845) (lf 87970057486344) (lf 88520417992845) (lf 88520417992845)) (lf 57729259986953) (lf 3162407) (lf 86868935032860)) (node (node (lf 88520954912905) (lf 96767761121328) (lf 88520954912905) (lf 88520954912905)) (lf 102762089264516544363790356) (lf 107212047613968) (lf 9372062969021915398174)) (node (lf 1035927981061849222) (lf 794719) (lf 1597552) (lf 139654620758136))) (node (node (node (lf 10268778629) (lf 14966439950) (lf 10268778629) (lf 10268778629)) (lf 3557138461) (lf 16577880247) (lf 810731499300421656)) (node (node (lf 6493974569610265067656) (lf 1044923083876270092) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 13893197963) (lf 3375433) (lf 864790088797028380)) (node (node (lf 1946329101) (lf 97867541135396) (lf 1946329101) (lf 1946329101)) (lf 1777815) (lf 83570400190488) (lf 927841584031383596)) (node (lf 24741897609229) (lf 1013431976446263456) (lf 900827140743299136) (lf 954862084565925940)))) (node (node (node (node (lf 1597573) (lf 8265042170506912530496) (lf 1597573) (lf 1597573)) (lf 8929043885775664726162) (lf 16040911015) (lf 139651063988336)) (node (node (lf 9731940485) (lf 1071979317867429924) (lf 9731940485) (lf 9731940485)) (lf 35738356228145) (lf 140203706269886) (lf 8264952076524132401176)) (node (node (lf 99516071190675) (lf 130851279847436) (lf 99516071190675) (lf 99516071190675)) (lf 1712209) (lf 3490145) (lf 1117009263874179100)) (node (node (lf 106113677861009) (lf 114361021104176) (lf 106113677861009) (lf 106113677861009)) (lf 15101272277) (lf 136352529055772) (lf 105565330604086))) (node (node (node (lf 9463472261) (lf 9150593983432754987092) (lf 9463472261) (lf 9463472261)) (lf 34638441930803) (lf 17047609574) (lf 100065222246416)) (node (node (lf 7600770206283894702214) (lf 1071979319612260414) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 954873085387358340) (lf 3391773) (lf 927825093638864920)) (node (node (lf 12282175639) (lf 1071938082557067284) (lf 12282175639) (lf 12282175639)) (lf 15101206729) (lf 3506553) (lf 10604118046)) (node (lf 1466531) (lf 679963) (lf 13087146028) (lf 123158724870216))) (node (node (node (lf 13745036271621) (lf 1004399483322499084) (lf 13745036271621) (lf 13745036271621)) (lf 66524816023577) (lf 16711852213) (lf 10200776728)) (node (node (lf 97317584773263) (lf 8560054936911655288840) (lf 97317584773263) (lf 97317584773263)) (lf 57729796874249) (lf 3309875) (lf 113254932512796)) (node (node (lf 972861642219094152) (lf 104464342564920) (lf 972861642219094152) (lf 972861642219094152)) (lf 729159) (lf 864780748316999696) (lf 13422362668)) (node (lf 11879620745) (lf 1843423) (lf 17047249022) (lf 9150404814656219037748))) (node (node (node (lf 13490135177) (lf 116009483894820) (lf 13490135177) (lf 13490135177)) (lf 69823350956063) (lf 2039929) (lf 83570400264216)) (node (node (lf 7674638256168252833928) (lf 6567779557548658819084) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1712325) (lf 3440975) (lf 900819985864507420)) (node (node (lf 10551960982613777399830) (lf 130852890460196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1827015) (lf 107212987154460) (lf 1117002666804314156)) (node (lf 3020201997) (lf 942181) (lf 1008911880586788928) (lf 1144013269855240244)))) (node (node (node (node (lf 1204363) (lf 8265096213702441074752) (lf 1204363) (lf 1204363)) (lf 3557187621) (lf 66528037642313) (lf 684626315713904656)) (node (node (lf 43431850270731) (lf 14161362986) (lf 43431850270731) (lf 43431850270731)) (lf 106115624206496) (lf 3178761) (lf 7822239225953552613400)) (node (node (lf 810731505810817156) (lf 10738581518) (lf 810731505810817156) (lf 810731505810817156)) (lf 62128917192783) (lf 3178857) (lf 810734797835304990)) (node (node (lf 864779649745617040) (lf 127557308317776) (lf 864779649745617040) (lf 864779649745617040)) (lf 15101272265) (lf 10603487262) (lf 123157516910646))) (node (node (node (lf 11074117765) (lf 9372062998708729348180) (lf 11074117765) (lf 11074117765)) (lf 1107989974220161174) (lf 62129856716849) (lf 136349106503696)) (node (node (lf 1187857) (lf 14966980688) (lf 1187857) (lf 1187857)) (lf 15503794375) (lf 3408159) (lf 9371900836136794882072)) (node (node (lf 6715326495144419672198) (lf 765702107344224292) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1008921229322158224) (lf 3416479) (lf 7822230222052832739358)) (node (lf 10773348927598900822020) (lf 1826971) (lf 13087703092) (lf 14227996756))) (node (node (node (lf 9740205143287027277828) (lf 1004417075508805644) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 12752142506) (lf 8523817079) (lf 83570400133144)) (node (node (lf 114908697043081) (lf 8560081958509419560968) (lf 114908697043081) (lf 114908697043081)) (lf 7969930299079227113608) (lf 3375425) (lf 13422362652)) (node (node (lf 2080612379) (lf 1071984265401319528) (lf 2080612379) (lf 2080612379)) (lf 974919) (lf 1116999919636250640) (lf 917548)) (node (lf 96768164659336) (lf 1843297) (lf 1116991671687872547) (lf 8265006135112823734324))) (node (node (node (lf 10403029131) (lf 122607358967856) (lf 10403029131) (lf 10403029131)) (lf 17114341567) (lf 1693419987324829752) (lf 100065759117336)) (node (node (lf 3422773267) (lf 6494019602851450667020) (lf 3422773267) (lf 3422773267)) (lf 114362766885004) (lf 3391829) (lf 927847081589604380)) (node (node (lf 88521357615247) (lf 7674728333653995716650) (lf 88521357615247) (lf 88521357615247)) (lf 2023575) (lf 107214597963804) (lf 1117009263874179116)) (node (lf 62126769446929) (lf 1892515) (lf 1116998271643877440) (lf 7822284278442500816950)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008911877164236864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 31339638464533) (lf 16712016103) (lf 6641539514444890226704)) (node (node (lf 87420906365067) (lf 950367285326413872) (lf 87420906365067) (lf 87420906365067)) (lf 565315) (lf 3375377) (lf 9371765728147973521432)) (node (node (lf 954862087250813060) (lf 130851414065166) (lf 954862087250813060) (lf 954862087250813060)) (lf 53331750363153) (lf 3457393) (lf 1116979577059901470)) (node (lf 8265006124671624741008) (lf 14564270233) (lf 900809546275553310) (lf 109964048269376))) (node (node (node (lf 1105927) (lf 14966390792) (lf 1105927) (lf 1105927)) (lf 31339772813337) (lf 1657386792259289136) (lf 9371756716550672252944)) (node (node (lf 26939175837705) (lf 76974940848136) (lf 26939175837705) (lf 26939175837705)) (lf 15503777927) (lf 3522847) (lf 10603446300)) (node (node (lf 10330573011789929414664) (lf 11007164452) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1990867) (lf 3473791) (lf 7822320294045380313118)) (node (lf 10847144912192639614982) (lf 122059885199514) (lf 13423370312) (lf 136354475212896))) (node (node (node (lf 110511187370119) (lf 14966423564) (lf 110511187370119) (lf 110511187370119)) (lf 104465551409306) (lf 17114800375) (lf 7822131139562495524888)) (node (node (lf 97317584773257) (lf 738678309214519308) (lf 97317584773257) (lf 97317584773257)) (lf 8560262142083443753096) (lf 3178821) (lf 917532)) (node (node (lf 10671579275) (lf 6567806592340562624548) (lf 10671579275) (lf 10671579275)) (lf 1777875) (lf 878301993096364056) (lf 1008905279020367916)) (node (lf 26941055131685) (lf 1585320401457348688) (lf 954870335600754742) (lf 7822320306140008218676))) (node (node (node (lf 11476787339) (lf 1728672) (lf 11476787339) (lf 11476787339)) (lf 12819292319) (lf 2089087) (lf 123155503644696)) (node (node (lf 1220629) (lf 96766418878476) (lf 1220629) (lf 1220629)) (lf 100949364644900102929465358) (lf 3359063) (lf 927851479636181020)) (node (node (lf 8191210140627843072142) (lf 114360618450986) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8120901717) (lf 109964249595932) (lf 105565196386356)) (node (lf 1466419) (lf 7047258149) (lf 1144024267454660680) (lf 8265042165009354391606))))))
set_option maxRecDepth 524288 in
private def p15598 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1202256ca4b095a146a529c1610301294600b811689df12e42778532949f292c25687ce8907115c241451b848e146a526c2b5060d050e092823f0285292e0928247028529261cc83e4948f0f0c1ee81570a0e02cc0b64a1987822862522c16102f1290e043809301d128f61d982fc94330f6c4da8348895312a409f4a11807a06ea504c9dd07c126c6163847493530814119453788460b6229ac493093114ce1e48a3c80b30e5402c452b878e2822294c3c7136114561e085368a230f1c508402d880200b2281c3c71431140613a89a882e30f340b843e1878e0f82101c1a7040508060d3820085530a7c15441b3834606ca17ec3c905f90d2619c8348868b0ce41a243df878e0f7a241c3cb090505d61e6817482db0f340b64173879a05ca242c3cb090912061e5848089130f2c244430387920c0a180c3c906010bee1e482fa85ff0f2417f41b7834606da0d8c1a30361139628884e4892714d424944e18a6a1382252c5350949130629a84c086bb14ac1ae44e38a5614a226ac4d509c50fc6299851507e10d76280835c89cb140c1ae42b389ca0aca0dfc405034a06fa1ecc3c707b128d6093816f879a05ba1edc3c707b5121e1e584868f9f11643e746a3879a1a8a4f2c3d313c9282e1e78a0a944b0e8451a43e987a60fa24e9c1ad13a527560d689d4938f08944e341bb835206ea157c2a3055d03f61a080fc838f06ac0e343eb879e0faa1f2c3cf07c90d3619d834c860f0f4418343ed879e0fb2160c2a505810c261e88308860b0f44182430b87a20c2a186c3d10619122e1e9848a891f0f4c247420f835e083a0bfc3d502fd05e61ea817882f70f540bd417d87aa05f2248c3d309210f9e1cb83e6826b09fc09a427b84f628924d5c397135526861ea89a0948304a40a5418187aa060251fc26b09d128f60b683b305f928ee04f801e94730cc416b49e588d2279202cc14d02a2044402c409f87aa027a1f3c3cf065e0f9a4f6c3c713d914ee09587da87bb0f1c1ee44e9879a048c0b744dd8a5613a209eca07027912ce26e84b28a7314ec1e58539090528de1e783e8946b118c23c451b88b211d2142c3d5050a146a519c08f003d0d1e19c83469397040c1e284f68a0b041427b44d9879a272a25ac3cd0526135c26c853b0a5612d4294816f06b611d2267c2b105a112564ed874a800b133c0028505092906d614081b494630f0c0ab8a0d879a2832517c25713bf05940a24455879a11541ad89df046d28b64cf874a933b0f34138899c93b70f4c4ed44ed867203fc1a444a389ba128a0eec53b09d905160d681dc827b05141a9813c93b30ce41bf810b078a0d22290c33b13b1147e290851e836b08140da44db878e136a246c3d308be123250dc3811435136e26d8a1893470f2c4d14a29871a28a2268c4d108e504d61ea813502c20602515c2e3077d28a60a084ad08e508d613983cf0a3508ce11983770469289e1e28105024613da4d1c9a302dd28962358a2387a61232510c417087927be1ea89ee93b70a0428d49cb82de276c149452780d626da268c9b30a4d01660318059003d08c611889cb09a1287e232846907f5136e26d829293e30ed44f84a1d8a7e13c629084f0943704140a04a19870a0f0c1ee47db87aa0a0c3ed4a178712285620b847487b30e0c18e83d89427014409f4a0f87aa283a508c383063e0f6a507c2750fb527b61e189ec941b27b4091851302de12fe26e84be94170ccc1f34a0987860e1c4f68141140f142c255c52b09551176230845d07f513fe1ae84a70a7613fa4ffc9ff096925264a782911291143e288850e934f269c0a04a05884e10f2501c20504ad2806102825893ff14ec283415f88aa11e204fc15f013e05e227bc381067213da26dc50f0a22136a4fec50713f714ec29c49f9817205a24fbc205046d27d60b083d50fb609640988135041d27a608589e893e7141c34949f18796116c138848293df09fc09a87da93db0e1c1ee49eb856a0b7227cc52b09f127a61e2853786720dec1a489b50d2513de1a48141095313dc29b84a893cf117c1e9827709192796203848a93c7026c06149e1888a0fea25ec5110979277e135816e895f14dc25749dd8a1e144429749db896a14ec26b41b5825e11ac11b402d805a06d24ecc2ab0699275e127838d0285275603c81dc8a3711ac24644ad8a5e144425644d38a36134a4e9c07f03b9274617683be939f00d408b49cd82ca058c00f49cb8a761492249c4930009272617583be899b14cc26644c78a66131a4e3c1a9088606ec005820e8a470a8c01e82ae8987148c26149c5893e02ce29d84b4816302c400880b29387110c1128452837b010c20281bc938310940ec44eb8a4213aa4dfc3cf072e0cd41f349bd879e0e641f449bb879e0c9c171830685bf057c00f42d985be0d8c16c49b9873e053a4dbc39f02a126d628489b38a6e13da258c4f90a5612c24d8c3c302d20f6c4d7c4af0a6e14221aac35b06aa120a4d6c3d1056a0b8c192830693570f3c19783e4935309dc39949a7896a14ec25349a5874205424d1c48302a712f428885408293054c1b38148934304c40ae8180933f0f340ab86a28fb705840bd47cf871a091c23946a384da2672349c3c706f60f041ee423d847a1f3c3fd823f0fb508f6351869d047a1a4a3e7c24904861f3a4cec12702dd01ee03b807b077d) (q (ReplayFast.packedGroup 6 0xaba232c38306220f6a1a8c04713bd0bee18b842908ca12041a8835707b629d417d44658a7e1504278850f05f60d3c1ed44398bc215ac123843883ff23e450f8019028a07fa21cc6050bc215ac282858a83ff09ec0ff82df938e095a0ffc8f9143e003c00c81ff0536024406c829883ff0f4c47c8a1f054e288c1b583bf054600740ff846908ca0ddc1b2848f091a09ec17b830f087223bc38d820f03e20a6c228822701ca0b7c193843085bf109c16f814f009617142b885570c0e163c1e0837b011628fa2b8c3850ae218142c58555152e022c50a4571870a257c1f0443991f2287c511801d091e109c2328365091a09ec14485af0b62095c107829b053211440f884390b5615c446f837f078a16b41ed895f934e143247cc1ad035e095a479c8f312ca07bc47f48f383d607b447948ef91de07940f788f891df257c0f488ee94fb25844b181ef11f925860f481e511e523c60f481e511e123ee47d81ef12c1287e50f8a2294bf032406e830694b3002400b811892db26040f2896c82ef05dc03e80ac947f0f6c50ac0c51413128c28941ff83fe266a470c32707c9237e0c98a368d3b23840f288de80bb019c02e801e806b01ec01a80908c5311fc314869c93ff0bfc4fec3a507b527e601d803d069927de1fa843093bf071c234840f092116560938459070a09c42ca89dd95360f724dac385063a282450a49a78a3e10ea4cdc25713be09621d5c4bb09e212e41e6809b05620d741d582fc8f9b0e3c51b44ad871a12b2290c3b105f50b7e0b0819882a709c40a98a8c82ff0b9c00f40398722148201ac03500720d320bec417133501963e6817f02fa04cc16f405b80ca016c00f495d870e0f7247bc27502c20962476c16102f923ae4ff8a34905f1f3c4ee89ec814b0af405283068f9b0574098817a8a570494295477386fe297a3b8c543090d1dbe21484868e3f04141c081570e3d1d9e1bf83890d4d139627284748ecb04144934505878a0494282472186660faa38fc127134e28d2277c2b109dd1c6e38d81eb03ca07bc47b471b8e3623b40f4895c8e3707840f688ea8e3300ec0dd440b870a102a38bc123134e13a234ec45b0d3913be02884ee8ce7121c4fe83da88170dfc1c686b08813102c20483788ce31ad41c3882e8cdb07940f5897289f713ec1ed4141824a0502334c7e904e21f32333c2710f2918ae23989dd07b518a622b84590d3d18961c684e3095611d41ad81408b2b0ea41d389a28b270f0c0ab81ed02d1152e0378549825e26da29cc1030a55145e0818a9e89fb09c43a544fb8a72141a08fc9b513b1046e08f800b02351346082852a883310e43ab43f1947e0a62162c3f1058a145c20c443988721d4a259c00900e110e63a6866d0d9619942598195031a134421c871508ae048c52c84a90c4a13de1398aa6887310e43388399089a199c23184790826292418784f706fa26ac33444f782160f141a484fb0a3e09cc53e829888730f14082838109ee1c7c1cc8a4908c611e41878413069213ec28f8273053207c421c8429064e1c6a27bc4a90c4512ce268827b031a0654339862b0e4212a60918157070204141e284a9069213d427e80b3096627e40b644d18cca0e0408283c5031a06542a4854b0e32116c27b871f048e134227bc105078a049422684f70e2d152e1c08105078a055c091854b0c520e0408283c515562a322a5c627155626722a4c18d0a92164c2ca87190e421dcc2a5871e8a9304141e281950a921dbc0918381020a0f142a586298ece18a43b24767872e1d9a2a5c381020a0f14123854a8edf11bc1c086271566152e22c84d08a93048c1c08105078a15242a589ab0ede18a602884a88a97048c0ab8381020a0f141cc8771091a09ac555816e8a9306542a4854b0c5218ac3b9c39913ed1d9e4d583e50eca0c3c193805115761d9a3b8c9ab07ca1dc4187832700a21dcc55dc2b109dd19b633687529573040c126852a847f040c11f852a956b00dc048466d8cda1b2c55a8664956f01fc00f4ab58eaa2abe55786929567189c1238628956309cc14c4aaf8a1226cc556c3c515512aae25b89b306912aa60828348954f08145178a00954b09cc0fd82989547299c18044f7847e13da550c44308a52a7e11f8140953b138c3e74a9b94b6141a54cc2a7077d2a5e1e083da93ff27fc349415382a6121a4fbc45f091611e422289f6895b014420b84ac93ef101c1fd4085810a05124f8c36706ca09cc4fb453d8a7a27c254ac03703752a4e22b8472952310841fd4a71813629c417f4775813605b2336c66d0cd60e1c3ba466d87020dec3364a8f88560fea546c15713392a2e0ab816e89cb13942974a8986ba14f2298c4bf0a6126be4d783dc950f04bc0a84a85856a0c12541c09f00b12a0601c82ae94ff029400f4a6b856229aa53ec1f1087d29ee034814894f3117c2454a7780d20542502c36306ea053a05dc093017628141864a7589e21432539c42906020bfc1ac8a71876605b2537c125048e286a268c4d1069113be091809b027e12ac27744dd8562026c26e84ee895312a41a444dd89ba0b42536c12314d7026c2994a698506288a009c013022d299e27884ba94cb09340a08a6386b611ca530c0350121297e26889d894bb0ec42404a5b816627ec4f8c9f11339296612681071451295e1c783e494ab05845004a4b88ae) (ReplayFast.packedGroup 6 0x140c34984510ca9194e24183b502dd14be09185390f1908c611887af0cf61a4c28584ab0246093c50d86d68463269c41d852f0d521f84118880d0ffe276c414452f8ca620ec29782630d1514be28185070166267c091852f0a721f944ed87ca8ca720ec37486530462203437789db0e09269e22887ac9337155c3d2499582ce23a24b1c0e9012605b4090852692bf0e54338494f814a27322a4c06b0a9113ce27984bf02d9252614084d3040a28ba4a3c16b050e253a103c163040d23ee148895291e30abc17b48ef80ce044c0a448df84da049c26c48b7850e2552459c2450da51abe32786a5849e254a30ac9db0ced14be1c2826f08ae048c3ee836f0a0e18544d140ef86d20efa03ac07501dd143e44185250a5e02cc28786a30c2b0ea41ee46138c260c6c19086a48c27184c18986148d571aac35783150c2d22c61a98a62915f1b440828674915b09bc3c648ab848a092c1278686913b07dc3de489b86ba138c4d8489980de26e244ac26f0d09223e163835c8f93093412387c88187127c06148898a4a285a23bc4e308ed221e235848a91071164122847283e71ef40f98754908709bc3e047cf84ba210c12d423184da116409187cf0462218a440c26d0f2d21de03682dc87ef0fdc212487387ea1092204c40908490e4e1fa82a5054e0e4a118c219046121b603681d890cb08644ca4239882e265a0e0c36706ca08e42ba81c090c7048c514485b81360bf242cc24d08ae28a21bfc37f071a1aca1b0c361077d0ae615c82dc90a7028453f48518126039a29ec4b90a79213e4b981eb12c507060e0801e90970d94511402d856a00b2423c273040a0a6411981c9045520fe0d4822a9077092c127868a901b115c40687dd816627ec3ee480d849e0e343f1c52508e51f761378483076a13a23b3c0b313f605c41da84828e370a9419e837882230e540888a40840f081c07e46cf86be0db40a540fd825203f22c0c7e308521f722bac1af035608e21cbc12f072e054202bc5810b06007a02ac5770aea007a000c0550002015a338c12f14ed16c61958a4c8b5b0f0c4ee4517824a145a2c7c38d149d146e1c28a1889fb102c33844d385022802159c38d0a350a8615082b289970e343b3427f84fe29520c2c12b030913161c7834c86170e6c46f42bd84521c620bfc30b06120af40bf44c387b20c74286851f087d011610281b9008906160c28a0e881f05841ea83be851b2524145828d128d100615182a5072210021cbc36504710cd615182a5072e0cd4200c06d05ad068e19881a2872710bc18643738b8e0dc621485ce85cf0a8c152839f05b509a647888fa84ab0d6c0b741f984aa0efa0d1c2a3054a01ac1cf82d681970e4c1a640bf87420cf41528463025e0de2022c2330382273412c402d81420b9c183402b87360fa2014c3710ea1009606583d50e2a00a401280b701960f44367809b005500a6019834b053a009405b802d079e0f540cc88a910be02fc0b3883f028e21b2012c025006622a2012c02d0196011410881f90996130c4498029004900b606580450422224c0d182f5116600b413484c486e3026c311436f874e0ed450640cb8066032a1a5c033008a1d341a584d306de221c0f289d511290dbe01980450e9a0d2c269836f03c22754441436f808a07ac3a6434b869608a441d85ac869701143a6803310ee088c0f089d510e5088e43b81ed108d08260f28898837b012c0624033876e00cc2c780331162103c1a54033806617844cd81450412006403c81bd0446222442881ef0bc222bc1e883d30ea21d6c214875685f3216c0f7888e844700cc11185e1133608240a28019037a01e417c885e837b07440de4251844a0962111c3d307aa1c543ad85b109f906f60d6836f06e2072420883fa83630dcc1b08a768067220414a82510066220414a83d507a60a1c0d681450032070c05ac44907f5011644081b3008a036405a41a5834a06f2065c8a903d6224a05ac2890361011e1bd89dc808b220420080b505121c6c42580cb0b5a011444e8291115501161db83d307aa0114111825d008e20341434045808a0d2a425c8650522218a38dc289036202d438d4401816a220420083cf07aa0a240ce871b819e219a269c4d3109e07ac42544d383de07b444342f983de224a05ac1b311020a2426988530362039438d8289016a0f4442f8893117222dc0f782f890a706c406f85ad04460724019483b879e0f5441d819c8b5b0f3c1b983d506c216b205ac0b50065210e1028286907701a40cd44a5894a1262269c4d311610be617c87508197032c0d8480d86e20dcc11d82390e3709441a544d3851622b2134c4d304d1181e21486d88b630edc500440f852a2202022c07f07a20f5402381d701960112200c28d0516226a1ffc383101906ce4568291115106c61e783d5033900ce1db837107a60dcc1ea825904720a1a015c3d107aa16c2012c1b103660ffc42c840110a60094015883b0066210a1a5c3d307aa103c1434033869600ca2f0c3d107a610ca2d8c0b110cd02d61e883d3016916be0ab83c302d116b60a7819a881f0edc20745ab86f62a5a2c7c26b04b5103e102825c816b103c21a4045808a02ba014c0290361011e1e883d500fe011c05a4571873628da2abc39b0322282a240c2b106220bf2169c443041d087e493893f043e254a019c2d30066))) (q (q (ReplayFast.packedGroup 6 0x266c0158231029203fc228806b071200041e183dd0a1226cc1a487a2821f105c261407d878626bc2d7406b80d60b441988231040e04a2035c06b0002266c118406b80fa055c11882d100d60cc41c283c307ba141c28480b3095e29ec07f85af010e258a03ec23105a201ac1cf810f0662068c000857914f6044c0d8852706da04b400f82e5011a0efc03e80e885670c5c4054129873e01ac0a4852706ea04a416b82ad0239081e1188557000211441ca82b305a201ac0d1833105560b5c10382b50bde174c2f985db0bd215e41c2845904820c5c1e1862a823f047c349432d8482052407f828c8567257c118428d8a361fda126ca7b0461052e00087a4821f04a4087814a84630a34390802b0246000412682b3075a0cb411887d6856700043d2824d0056000415989ed0a1226cc1e1838d105e2aa43fb42b3805628c41358aa6849b0acc015800108a208c43eb8821049a040c22b88628567048c0158001072e0acc08d876507590cb609183ee856700043d2800100560cb41cb89490e9a0f0c4f685090a1612bc27184ab0802105c15987f7020a164c26144018ff229bc40c439788a2000401582310f490cb60158001065a1e7c198839687df09344e5439780da00041f7839713da1e921f7c0010f450eb640b8ab90fa90e5e08283c50246055c2838509016612bc0b68a4302d10cb6000879f066200e42008451040e003400d811685a300043cf428d800219e2118c12315721dfa103c33100da0aac2238a9105b107ce17180a481030c4440a402b8daa00060008207005608c4131826503821d740008207010200ac118826504c619c41cd895305160cb43af41c188b209140f940f784ca098c3b0402b810201a41038001058611bc0b580f7005608c420b82650e96256443981c08463081c132875680570004103808100d203dc0158231082e09940da828d03e21da41e184c2851b00041038081046206d4015806901ee29ec07f828d04d61e5c0ab83890a060c7428385290166021c428817084630204000820700d203dc13281b50ed503de1c483cd024e1164122899f118e21e444d84b88103020412787e0810308c4103800104c603dc33a826301021e3207bc20700020e240ab8231075a0fbc07b8417096a07c41cb868508ae285c292852d016627ec32c84eb02de121c0498359086e0b44025833301d90e5e0ab838901021c5c082839681ef0fbc21280f702ae0e24040871702061fba212c3ef0d02055c1c480810e2e0414228883487df0fbc20b842504c622b2212c26f04da1e741358951051a07344d443ef84de1f121d6c231040e00041d68953049e225433f832d882e055c1c485030a0e142c05984e306590ebe28380b3133e19da1d6c207075a093c132866e875b08c41038001075a210c33f81570712020438b8103020a1fac2288830875b055c28185070a1602cc27183ad116205ba1d6c89504de048c268852f072f11443dd4231800208c420b82c308de25644f28424865b05bc1ad84708463276c1188245049e1a6a118c0010712081c11889db0c2a09ac3e681570d0213a438b810509722a7440242318462081c28185070166267c3cc820704c625243c4422991f6252a103c6af02d6254c122824b040e0cb411488b6865b11bc00082c30dbe105c3578953048a092c103895910e605ac36881c180d208140e081cd072d081e36981b50da102060918389079a115c13787dd0102149425383af076a081c23a42c788ae1f74444422d863a0f820e0c00311de01a43388205038205943e7807f00f2039a103c9d709060b1c54441f3933e14c450b40f584c61e32040c24f02460e241e684570fba09bc4d18525094e13a41d6847513ae223c25c400181ea00041cd802b137e0fb41968671040e02040f9845704de08b44cf8263097e16043b8422d84c61f2a040c0f500020e6c01589bf07da0cb40348671040e055c1e788ef00060544090836d025a020422b826f02de12fc2a18487128e091440084290ff9020630085ff1006273400f824511be0efc03d81f10101081e00089bf0dad07ce13187e4836f084436e4003821e081a000c00301ea00040db854b02ae149c090888103e6136412282650ed1084613187868103020407341b78dba000e00080f50006084428185070166152411685030a0e02cc0db8157070a0e7c03584db02e205bc0f88093024203b4073814b061e021c07f8528845b267c137879c842308442a4822d0b2a1b9413086cc845b143c379422984da09bc3794211873e01ac2288a8712a6091429386f30de2048413786930a0e02cc4fd8652800703d40008003036e254a101c2630ef906de28185070166055c29381210cad000e4ed88b312a500063d780f500d21a44000868b0dde165438240018cf603d41168139016e0844102814911922534000849709321334260820304020fbc00181b7045224fa348c9db0dae1a2e28185070166267c3c8467b8dae098c3c04657851605ba07ac0f5137e1a9433d461590960fa207ac0f504631a9433f40f58d4a03d433a82630c9d03de32b82630d2103d63528231016e05ac108868b0a0e02cc30a86a9112a25541438205129a01b44648001092e133410080f701ea05ba32cc0b30ece05c40ab86588fc3193c374c2650cc918564a982450c291aa64cf85950cb1143e1c2850e8d17) (ReplayFast.packedGroup 6 0x71c4e0429783f60a5a1d8c12b0761133e13a829a847f049411f4219862e10a410c446785620c4c2148521149508de233820d046d133612a89f2899309dc5534173863609bc2148301013605ca261c2b10852026c551877489830e2c50944bf93f206ea25dc38b00a2137225ac3d70051090e1218504894f07ec14e4175804e05d224dc1fb10d9126600a801d026e1c6a0b6c16d0a0e0d4c1ed4497870e145a061c09b0252030a1d5c3890755125609d802300a506fe02181be89230044048448981ba07f2242c4d50936014a241c1e903de24da240c1e91289111e474894b03c625121d8c069134906460c8802a84ab09bc12a4301897e150c25d84f1013610a418043a7834206740958a52874b09b4121871e81cf07ec03480e68163049c22d82710161086610c85aa86230e1418883a50902077427885070a7e0f6c1d38482874b0e1422b83b1074a13ea1a3c105068d0fc61378a3087c706544de42c7878a04140b4417b82c204ac0c1817a855b04ac0c18a4480cf019c0a7423586a20f7a0d5c3bd06620ab404782f68317055c1f84187835e06ac119417587fa111a0afc977059a233209ec283091904e609e83dc81630eac0ba40298eaa04e4332839b07ca12240c9818703221c5419380b100521d34311875703fa07dc48c41398eaa1b2c09c874d03161d64131844d0e9104e609c84890512106452b82c703161d6409c84890512106452b830f0d96063438a8157032a0e64193862300a20e2c09187510eea13741d5841302bd062e09c848903160a2420c8a57046a0b1e197874e846b12240c58289031a1c54163874b090a08d43ad42c78912065431184ad0ead06060c082830383058412d418b8e9a1d5c12789ab0e9e062c1f283330c4607f40fb898483171d343ab824f09120f8c248818b0d961c5416381c1092a1d6a248c7570e9a188c0fe832103ee263a244c5710cca0f9c3a7838b0eae1c8451b83eb0c460e64187832700a21d643a884170562133c27380b303ba29b438a84870e9a07f40fb894a82f30364064817884fb09dc0ff4221830614ea10cc3590a0d017e096805f136d0506121814082bb09f40ff410d82ba05e2051c12d0306028c0bc40f381e6043210bc217125208644b342178442085c49641d7835206ac0eb4377870a291a1a8ca0901810606141816114460ddc4e9818085530d0419d811c834b0ff40d282a909c21322099c9df06a204cc0c04487831a28dc1b38a0e890b12143ac874d03261b2c3328419024611443a4810310b112163a68399146e064c225841888ef09cc02242ab8eaa1d2c3ac82ab0e2910761c283e086b307744fd830086af0a24455823c865b0a24015430186020bfc1ab8a5c86070c640948507083a0cb20b9c17302e20d641ad83b3076a0c0c50e8488888f0b34154424d816e09344078321103d0aae15586cb0b2a1d6c0ab83850e9207fc135844708a219943a98247020a1c5a155c6cb08ee199422383c3070a07fc3ad84570b5a0f7408f874b0a161d4c271839508e20ad41558622856b063c33842ab88260e541c286cb0786111c0ff875b07ba141c0ee80b30eae105c191874f029601bc1558751056a0b6a23bc6cb08c3048c55c4447830a1c5413982770e9616543ad440184e60a6a1d4c3c307b90d3e137834e86ab04bc2318574869f27ec059835482530774059812880d712ec03584f1069e0c02196c3df07c20e9420040fd865a141c1d440bd82c603f205dc0bd017501160d48044806b0cec01a443f871a29921d5c315075510de18a8a6a884b23e44fa43ef84de10a412a4397824e0e5a1d4c09b06320fbc1f083a9074a0d3c0b88a6710b510061a98400883b0ea41ef4401813613cc17f411581360c641f783df04d6141c24880b303ba109c08a43ad94b60eb21aac17102e60ed41aa43ef86320f7c196850687b3107415b82d48287129c0a140a18632026c1c185110562141c05081dd0a65095605989fb090a121c1da8254879b118423c43ad8a0e0f7a1d1ca07027d0ace15d830681030acc040881085670c74159436f870e048c138845b13ba0dbc1d489a2872f116c4d14349815a0c1a196c1dd0166026c0b9817106b228f218fc7c90d12090434a402d865600b217ec33d1531051e0a381d885a3190418c880a849b0934320832310210a3618f83110c85093618f831d0c89082e19f845281fb082c07e4231835e20fa077c2e301de0c320dec1bd029d081e19d81b187a228aa0a5c09b14e5045608a831914e104a604d8a71022b0d64180411183ea10fa074c2e3064a2a12050c4bb016613c428389fd05f901ae25d80b309e2141c4ff402b846201a41188557029600ac0358231000204a4050824d01fe03a418e828d08b226d4196877e81d3081c37e40a1825200ac03582310002044453d811501d215ec2bc81b106520b8c052801f011a0282074c00100d60e24118811114f603fc08a80e9072a055c1e1807d07b6021c28380b30f4e105c0a8812102da024c07381f1098506c61c483cd0dda1bf437386f7024e116420b8241056211dc272850b07460f62074c30f063a020437e85f50be60b8c03e80a5010e007c050c0a101d104a6015806b046200043388a7b072a03fc09481b0840f1f6408f881883631bf437c831d0a35020618e808082531e8c08f877e805708c403482310002)) (q (ReplayFast.packedGroup 6 0x119c145854d0b7e15241c88056815f05bc02385c107ea05f42168173032202bc26a8590815f06cc0b580470b82006400a826f061617e4214802b015e154404d891484df11bc007801d0a660464148826f07f10a462fc85610bda10a4082892484df003c299801d0232211c26a85e30ada18241238a26832311bc2fa8a3706161f341fc89f1087105ce1fa842d036605ac02385c1003200540b9832d015e155404d857082e706cc14483f5085a05ac02385c10032005401580af13560a24015846f10e614bc20b860102e6154a0bec48b02df0c64158816f13b617140be818b0aed05f602381b305620c642e2819105fa055435184b909c605f42fe838911050646136824505fa055435184b90166135c1498a9d0aba155c2a6416f82de0c64305858b0562062e13284b482fb26ac305416f87ea10b41588319031606cc02385c102de10a4306817d135606cc0b5804708de170400c801510e6180420b8333015e156404d891c82fb170402381b303160c6415883f5085a05bc214860d0b2205ac237800f003a0cd443986010626105c0be81910a6615b408c8609020a24ca0bec1b302d6170400c8015015e14fc2ac416f82de18344d5846f10e605f4300416f88ae09bc1f7876f0a4a14742a084bd0b8a05ac17e815502de13a41a9847308e20a4420b843b061e0f9419a839b0ac50ac618c818b0366011c2e083f50bea17c415885f9085a10a41b84335866a14c40cb43718bea11bc4d585e710e605f2158c57b05fa05541e489db0bba116409383710aa2155c19a85330ac2179c2f684cb05620ce427f8a6e86e31dd44d583ab0bcd0c6618c818b0366011c2e789db0b7a143c2dc4319831606cc02383850b820c6418b83e10a0e0fbc2de431988fe17d42c585030a0e0dcc12a418b8366011c2e08371070a0df40c5854b07c2141c05981dd0631062e2b9818f03f60e141d485070166062c2ae437d84fa173a060c08b01810dc61fa827d085a06cc1be83710c1a0c2c0ca85910a6615b42ac84a90c110df6305830b032a14cc2b5858b0aaa12a43024371836605ac2e0800f003a006400a84290b8a0c2c0ca8533015e046448f8935013615142a381050c650c662a585c702961532145c5b90b2a173a058c3a711d9011e26d859b051602c402383190bf1011e05880470b92279c2c889bd061613ac0ca856d09521562058c5c9008e0e641f283330162170414585510136005426d8019015e11fc2e083f50bea10b4214891e8163172402383990b820f8c18583e509ba0c3c05885830c6615940ab81231356181426185fa81631724023830b07c6170405885470136151c2ad801509b60064057847f008e170400783f5135610b42c5857f00e210a402888c08163011c2e480b107c61532058c00f008e1724185801d09ba04641cc83e5061e005426d801907c602bc2e0809b02ae11fc02385c907ea26ac21683710ad6158c261837d01620484267855e86e3026c1c0810509de244421484f086b30e041e284b713662aa217ec3cf05f90c6621185c8856b055c0b8428b8b9215cc065c44d04c616da023c0470b89028604982ac80d7024c1ac405581162372023c5c9008e01542a640578232015a02ac5c10b92011c1eb805509b6028406581b3051616442ba806a8517011c26d81b3002a006405785c101360c6407e886704e202fc2dc41b389b6166a065c9e7033902862e084db014200540238019015e245a050c09b0b3501562ae82a7067a1724207804707ae1704007801d0032005405783c10196066408c80a1073a06cc2b785a3020a0154434845f09b212620d9c09b122d02861c3831907b6141c059800f003a04641eb8199002a01c40d981230eea02840ab857e836716842b785a30347014408288c2825309ac5454047808e04a41d082b5008e108c09483a1017e068c1fa84350b8206cc45c83710be9068e15182a70ce2039406c82f6825317041eb83c10ae604a428489b30196170c2ae837b1559015e21489250a22157202ac5a70b820fd421684e70b49011e211800f003a006400a844f0346164402a83d70782011c02b41a3889e108c2e083f5051610b40d1428b889a176413385b283470f5c1e0828b02ae09c42d68a5b06de23ac1c1850709e6068c27d428b801e00743cc8429089611342ef811d05161742227c42309b6169c2b785c1001e00741fa84e50896113421685a50b3a0474214828b821624d2065c2a3001e007422780ca82db0a2c268412993da13ca035c3c302ae0c6404d806b025205b2298c39f05460a9403782d687230e44151800f003a14c41a6457586e2183a2b8c37312290a4e0fb82928a970c6418b85548a87060c09585268a7f026c48d45338546003c00e84c50a63114408b452f92ae244c214809b0ab1122e2458a368a5b1724015859a89170d944fb848a8a430af42624511820a170a211c9f714f10b9e037842305cd139622585a287830f042c383c509c913ee22585fa8763060c1d844f387be0c5c2b543c187860f0402b44f1935617f2275c44b0c11139e214892489cb112c3014057801e007400c80150896015a26ec2a3001e0074262844f889e045a267c463099d136e1ea816105f90fe6151800f07f2007408b84c508a513664fb8886899f0f3c1cc871a83130624267435186a20f6a25dc12309751356214895a838f) (ReplayFast.packedGroup 6 0xc84062849f094202cc2558a8b0982040c334428b889a0c64413880700a20c8452d849f0189030e0888289068e064c20c89ab032a18cc0c683cf01d20d6c10680c30d661c344198825008f1f9c1378103008e20aa106c28b04ce1cda061c347032a18cc1448193083207d408889ab04fa083432a870f0e221c04137805106421c1c21480c2841b0d1c1e7835b0512064c20c89ab032a18cc10682670d190836106822d84ce1f7a106c123011607d40288321018a128425584c102060a42088c34713560654319818d03260f3c074822d022219543868701041a12b4378422d88de1d04106822c82230a240c98419032a18cc4d583cf02221acc41280510b1e1e641ad82670fcd04461448193083226ac0ca8633079e08341b08697062a1a9c52d8417064214740884361832a18cc4d58795095a1eb2106c46f04e60d6c229833f041a059412b435b84e6280450183bb02c9039e04980e686a7022c474433d8e02105c1a9422d867a1ce4116874286a71954362870109761c1a1a3c0e90f690cf6358818d0cbd0a2e385818d0d8903a607486da8503060c4f7423583ea08d2074c0e904f31e8c11dc2650ea5070e479816993aa0a9a074c1c3030a1cac11d80e902d209ec3dd416987861edc145863306460f7c283850b0166077427180ef0f721ec41c2845708e2104c20b87ad064a05a211dc0e902a704bc1398463047628940e68ab081d309e4074827d0f7503a60c2872b0f2a0f0c22d89dd0b2a054c1c18833084e10a441380e9105909e6226875304ce1e1211fc18f094d070e36d81c3047e0cf413c81c30cfa08fc1eb819b068e27b428380b30f460d4c443828109a623e40aa872b02461ee4007802b016a18cc21587750f610d4e13287790e3a20343bb4347838609e433e83470faa1cf4230881a84f3070c33e8279047d0d1e131878484f309e419ec27f0f0a098c3d14279889a276c13c881d04c61fa213cc7a307e21caa0e1c67d038608fa119c27902c204d44e9825a838709cc47c833d040a1124119800f03860fea19ec11b0f0a040c13382890832249a19ac08d146508fe11f833d0db60cd432a86a104ca19aa19ec6db0cfa1e544f6850b0956125c3c2423f847e19f436d83358f2a113441787b8847f09f411f833504ea058412c825b05a6274c4d0423f862a2024388823f0fd10cd633e8335070e27b428584ab067a199c518433d8e72145c39b43358de20dbc3624319889a09f441b431584fa1ada186c44d10650c160e6823a833f067c4a542f1898a0bc452b41a38886085a0bec1a302fa194209cc38702710c0e0c78a7a85fb084c10e892c85cf0d8c1b2841085630ac41738972854f213c33681e112c90a9615282a7060a0002094c123022a13d414c80b302510b9e0f488fe856307840f688fc85470cec1df4293872a12fa148c8af0f09005e00b800b01210a3e0c7806302910a2e139801c850f098c3c5409d813a124c24e405d80ba0522137c39911c105960a2808502ca0efa127c1cf05de148c0e882dc845b18cc256873e836713f4205837b07021ae2009c007002506960e1823a8347042c08186a08323002452840a3814628ea0bec1070df105ce0d6833f067a0fea0a5c2cd029505be1af8360815b005400c80ac82d30e7c03789ea80ff01fc23c40cb9256234409d8974817f0a540fe407f88c6117c1434071913a18d2007c001001e0c9c1f58001001e0c9c15182a705ee0a944dd83d1067a00540638177077d003e2e2800f000202fc04980a70b3601fc000800f017e029c2cd80930b8a01c42de85c7054e0a942b9815701961724296850306ee0344283850b0a1a0d6c18285310166138c28f84270b7e05c418e8417142e0a3c21e40bf801e000415382a506520c1a03fc55d070e048c523857280e3003c1fa8001054e0a9413e842f06520c1200ec18f052d003e00780710b8e17142a6801d0b7e01fc28984a3064602fc04985730b5203060fa80c0817f057407e4071801e006400a80ad04fa03f200ec00f04fa00041fa842f01d1003e2de80710b92003c00e857302d216fc05f855d0342093c1c885c30232041449141698b8e17142a6832300e2172420e850d0a3e05a400082a7054a105c21e842702de0c1205fc07102de14c2038c0710896170a038c34302e616fc2a6800f003a00542b980bf0aba01c408c81a1034502fe2e385c50b7a05cc2df807f0a0e02cc00083d1054e0cf405f85b9133e103c2cd417385ce171422585c30d2615cc28489b3022a15720b7c5c90b8e0c3c2e2841d0a1a147c0b48001054e0a9400c801509b602b4192830d0b7e109c51041698b7a171c0fb854c8297009c0d2412d86f62aba023c38b008d039e0c780e6823b0e041a3411587022ab207ec393000103be18d814a815f0f4407740898c261aaa03fc383045901960d68009003201fc0324059823a007c096805880af0f14044810902d1011e18a84ee800306cc02385c102de02bc02b827d02e6182c2fa858b00020f0c2aa854b022a03f4235826d0f3105ce02b827d015e05bc0d980470b8200ac0b985f10af615441c283030136291c2138127110e17720b9c05704fa02bc0d9816f008e00ac2e083f50a9a0c6c21888870b8a03f413685b880af171c2e08047036605bc05783f5085a15cc2e785c50852003c00e838507520c0c28381dd13f6)))) (q (q (q (ReplayFast.packedGroup 6 0x9fc4f6850703ba011409a89ef01260344053843304c606d418b82ff116a0b84207427f808a062433c41f1828a096a029c53500a5018e22681f104fe0a3c03189ed0a1612ac022878f14de1ea2147c1f1028d02761e1809c84870d0c121423d86ae08f205ec39d01790a2e0f98240822f1144149405980b2045a0f8c1f1051609fc3cc844d13da142c25587c314de0a3a145c68103e307c4228812d008d07c60c482fb070a09d4308816104b6021414c866503e20a2c0498a5306da103a17dc44d0d050ad604282a3008d0a3e228804685170f0c045832306a10a260ce87ab0f4608643d0419f86f60ffa0c0c1af035a067a079c4590301008e01180f2850f0114318427182ae026c3ba89c5018109be18d89e284db011436842658c82011430d423d863e08f2131c1a50f55095602286e08497011436b424982460e1c523413182621612122c823008a1c4a121c29101ee041c3274131808a17ba086c1310219004600884b28483001c248423b80f22ad2114c631008a18620cec19d0dbd08463d280450db9080e203840d08f103ce09d80f28403181c37141d983b21f020fbc6c70d92105c36141d988521eca0dec32905c6253c0d840e7810e039a0dbc271072d06d602287a0834b1e9c21487a0833b01143d3418b808a1dfa0c0c2410ee505fe02287aa828f19e4022c26304ca051c022874882b711b40d24159834227ba022c04508a204b40a140f5819e0762031c451028501160ad86e9028e06dc28380b301ea06d40ad86e908a2000c0078147036e141c059815902ae14244d9806307860e1407a818b030204bc1028455028605040ce81a9008a06e413582b5012609944fd87570eb61dbc12a8751084e0ca40bf4181828e06dc28380b302b2267c132874a814b0b8c19480a503010676144819d03fa08a2002c0050401056607a8158836b06d4132826c82b3099438a40f581ea051c03181bd048a0564132827f0e9505660de8063049605620dec063036e142c27183851525051e132802881eb09940a389db04fe03d20a3c0290dd21d6c1108623051208840c5822d037a11440a1809302c20a0c099853b00c60f0c1c2812b028e1e640fb832306a2059c28a4147836e142c2718063070a0a2422c824508ea104c0fe8757028e285c44c874e837b06dc28584e300c60e1444182630eb905fe152817e823b0f1408e41b78a06018a0a7ca110a41018e031814f08a20a1a0c0c33501d505b60c1812b1505018e0a780630f71056e131815984ca1d220a7c063089608ea0a6c03d05b102f619883d880c70994031875880ff003c00f40638316018a038c0a70559018e03f815b089a056403880f5036e05b41aa800f0742098c03880f502da04bc349850705121c8c266834f07de109c04987830a2a03fc05e814d029e067403180e102fd05b61bd83c504c61c8c4ee877c82b3056c226821102560e8413183b102b218b20adc44d051e11340ad821102da098c391415b889a0a3c038844d01ea0d0c08d81050486056c1448203026a27bc04981a1014e098c10c878282b70a243cb8787026a27bc12481a1014e10cc3d98429125d0566349851309460c8c0fb851501fe059c0de409d87660ed40ad815905f602720a0c4ed045501c6131814100e21e2a0a0c141036a062c0388181078a1efc1bd83dd0a0e02cc3cd899f0e6108360c18a7a80cf044c033414193b601c4341814100e21e6c03883a50e6105061068140836729a4137825e82830a2c14280710d060414038834303660f143df83dd0a1612ac0a0879a851701c4341873102da1efa137c4690861097e141848e833f0a0c0b0825e81ef0d0c18a407f889a03da038c18b00fe03dc038819f00fe04f4145407f833e0dec137807107420a241e283dd0a1a147c09e844d060207dc191848d14f2109c21e841300fd0c061bd83c507ba141c059830113b6098c31d4301933e098c30f428b836a1e641bd83c507ba141c059899f0e5d09be038819f0442276c226837b078a0f7428380b30a2a042c3be899f0e4509b65168714833f11340db407184de01c41cc8289027a065c1f4407180e204f44ed826c80e309bc4ed8071027a04141c089ed02da0c12038c071027a0a240fe819e84df04f41378399061909be13783010512066c1a18105124e113408d426f93b60a240cd848d04d60d0c0ab826f089a046c145892711d6042c343426d84da1972145c2630d1d09b6136837b075e0ea2136c1570d3209b4145431582160a42186c33307c90c1628584ab02821c920b6c12302da28c2180c2650cb50a3e1318674851719dc475867e84df055c1ac84e882870d1c0c58142845b0a0c058420d8506288c247836508d2238421841ab835627320a1c0470f4503b61828a2480eb01d4076411182260a3a061c3bd04b1011e0618047068e121c39083eb0d8a18cc17983530e39030e1a3804707ce26f40b5830b0e420fac319830f064e0bcc25a88e901161c3419e870e808f0d1c0ca8633031a064c074828913561064088814301861acc3868833104a0c3402341438e86113410640c3818604441a389ab04fa06543198193045a195438787110e021bc4226838b00a2296c0a186ea845b030c0888289068e064c20c89ab032a18cc0ab822d0d6a1a5c18a86a704de267419083010d5908b604581f504fa0a2c116812300a2) (ReplayFast.packedGroup 6 0xf7428584e3011601342388093082e26b43c0401f86f60f0c1ee8509136627640314019808e007400189e90f15000e13e804706f60f0c1ee85091366006400f809d008e0dec1e1827d003e000c01689dd0eb500b6023837b07860f7428489b300321d2c001c001008e0dec1e183dd0a12007c00e827d136600641bd808b00fa04041e1804d012a026404d809307ba055c28484af00ae0ce400181f507ba142c27183c7005a277409384590b9617341ae84710926105420b82a0805b1e4c08789ad0f21007e0238515008e000400e827d020a040408480ff06f600d439780350e621c54191803507860f74283865d0a1a147c28984a3011607d402680c50096281439980930b2e166400f872905c626b405d84170e4d007e02089fb03ba119c04b8052803b011c4f4801f003a09f4023837b089a054c016401f87ae00d400080b7003e1134035401f808e1134121401d806a11343914001808e0074000804f023e18da000c01f003a00040238035078627a44f3837b07ae18fc4ee863b04e6118c5588401033204bc076404f803a0004316401d803e011c1bd83c3009e007402f811f04ce09f43b689dd0ef5017e00e8047003e00041bd827d00590076139801d008e000407b8515008d013e02389e9154a279c023801f00020dec016c78d0b5a1df200fc001006a1c8c133871480071f1c2d6879a80030004001827d0c71000e000804706f60f0c02786930b5a14244d980190c5d0006000844d003e063c02380030d26141c0598157005a028c13e879c805b019c51a401f8002028c00f802d105e09f4342402d808e09f4096869e803f1134000827d0f8d00661028141002b09cc501847700320512001c003031e140414b40038006005401a801f105e09f4331401f806a09f43a34015806a09f439d4003808e00d41e1820506f60f7428489b3028211dc26485a68003011c1bd800102ae1a4c28380b30006063c181829701fe09ac03e80e702e1000e051804706f616b40968676800311340518047006a0f0c03880030e4a1cbc22d800100d207ec0eb4001831e044423f806903f60a5c135800106f60054393805f003e00b403a8729061e10a4339401586f60c7433984290e52214c0524001802a0fd400080a10656071a051c04706f60f0c102827313521a4c28489b30282072414c409d8f3227743e24071808e00d4096865c80d7046c0cc892680cf09ac14d4063806a1c8a027c0350c3901361918234806b013401a8161040e06ca026c063009e01140a1806b1046013408f87d8809b00d4026804507ae013c0c08221045a01ac00185f5025629a412f836508d2019c218406b808a013c01a83d7009a0884116809300d60c8c0a1837b07860f6c28984a301821d32035c04d006a088404e4063827a00d6054804d00d6018c1cf812b009e05841ea82a308fe011401c820705ca0af421981a50e9a05144b7898303ce077c487899302f200d2031c06300d603a403889ad06f6013c02287a70646028a038c04f008a1e840748063016e11fc1e180710f1e116c05887a680e3013c022813501260a22031c04f008a16ec031406b80e201ac19d82e3081d02861fa842f054901ae022804f00d601c4026816101420f0c0cf812b014602bc09a8a53084e09ac339845b0f1d028e1e183dd0a26128c0278093008a1d3406087a681430f5c126407187ae01ac05b8337009e0114068847f086606944cc406b809e013402280ab08fe013402783c3008a020403885e90bca153c23282ad04c601ac283407180e20134027804501020f5c22583950676000409583d502da190432283370c8e102411c4071809e013402280630bd217ac2a785f301420862031c04d0146040c053807100c5029e02780450c6627a431e4063809a150c0278045014e191c319863d01a2018a053c04f009a0114156817b0502024c13580f50f52029c18887d101e61fca081c04f009a01141d886308147013c026804501560004026800302c2013c0228103022618c409581830145040e027804d041a08a2058c37b07ae08642148317012619cc13580b081eb013c13c40ab80e218c2054c04f02fd019e05580a900ce007a068c28d05a1029e02287d301e61fd204ec04f050d018e085851a80ab2654493404f830a0136022804d009e01544f68063070e0342031c3d7014e01340ac4055809a051a027c1b5009b057411980f513da142c2558387009a145c08184e3014e018c027843f04ce1db2027c05504ce189a026c12101ea27b428984a304ea058412d8233014e018c1ea816b0266015415a812513da144c251850b095614244d98387020a0474537813f053e1fb43f885d70ec6013c02683230116030404e852880ab09d40b08259008a112c22280470236109410781050832005c02a413380c608cc13a816104b21e643ae83230182024c4d082d28243029c031862c81eb062413a816104b603d41ea86830a0614244d989d9056903d6225804713d20622053c28f050a018c05383c3008a09fc170823d0526040c4f685390a5604e428581210ff6012c3ed8161050618940998a53082603d2170c13d014d0a4e1428146851f018c0c5828582ba029a13fc285014d034628584ab01a106d6031818a8313018c33a40a7814e09fc4f6850b09560e1c0c48063008a1dfc068c5170f1d029e0c4819d0312)) (q (ReplayFast.packedGroup 6 0xc00581fd0165002e2078196800f29244de800301460142001c003137a0044185800700061f3408d8aa1042d001e014826700061f3404a871903762a54004800b0062011c00e805d0c9e041c00f81e911b5000e0c98003071e0f94177834d0322001c014814f028a29f2003c003032602b400b81348007000c0c9811b003a001c1cc89c3009d001e00189ab0376002c0038193031a02541e788e100a6050422989c307e61104160837904ae09cc09b405380a602c2001c0ab052a022c4d58a8105e6292422984430005022e05c8141079e059404540b98326046c1cc80d1083e02e404a811c81a302540688478829b07b4486414b931607b4483411186460c740884147908a07b443a4143806206ea05fc3fd017d050619d820a827f08fc08d413d847e273a05fc2cd080a02fc20d41398742014a09ac9cf05e1045608a84b1058d04ce018814c825307bc42e40bf8a3213840ba40af84fa122413e80af07d502e610b8010816704a40f681ef110902be06c81fc814703940fe409990fe06a404c803701b202fc03c40998676018429183bb0772026417b80e5003a07f414a825081330cec1dd833f06d60d7c12e82250266114a030c061027200a2030c13d00520da41af82dd016600f40d4833f06820dac0e7813500c2072c03780a3013208ec4d680af08220f940a080b8827b0bbc05940b9834202e209cc36906760d7c059824f027a028e44b82f5014504d61b4835f066221da027c04f002102ce0148135065e0c94198836906d60d7c09c813f05b6073c051806f0396225c0b984110166050613e8432827f07440518897027b10840b9413985e604d2059c1a1005202cc05c413586d20d7c16b81d305a904ce0e88478825f09b434440b986760da41af884503d207b444b8875049e073c4e9883d10c202e40e8883d10f60da41af887d05b60b3413240b3816608ec44b82f510f6078443a81d1039e072443e883d029621c2059c0b313aa225a096c85d02c904ae4488893077d04a642681eb1091049e24088e8824b225c0f288908247094c4e841118c92000430d410d859e0b2c4824027859a05d4013848481fb25040f488e2806700cc0b240c59286079449d40b7927a07bc473404986c60d9c02440b383ca21ba04bc96112e9022e53e802880cf09b43734065808e1f52028c0fd054d00760a2800903750046008862d00ce1e1c13680ad0efd0046014801d00221c8c243809680231e240fa826d0efe0074008808713560c2c3c086750642014409180c5016612843c184ab11c213041c78290803b019c3c34011802202dc032872300ce1e1c3c4801d022207f4368805f032626ac33a878102460c841388269064e1e0a00ec0650e46019c3c3814f0f0a1b4404b830b095219d2008c6d1012e00743c383cf011602dc18589ab0cea05144ea81650f020144008883880cb05843688097006a09d43c3818d00c9019e04b801d803a019c391406583e2019412d401d824a1e2c4f3878d003a0434316401d8f1204943c589e70f1a0c8c00e86d10efa0f0c1d6412584fa1e342ca801d0ef9043611f8675003a0dbc3be409f94f2080c058405b813e043402d4023842a008a090c2310129047e0d7811d888602ba02cc09500b1044e10080ec82230ac4014410f81860972085c8a3114a0efa084c8e503de24ea059c26f093e02cc0ee84368207020402280fe820321740f688a681ff03fc38483130e0503fe18e83170dfd03f654a82b081ef0db40b240f584c200a2076c6df033a03b401482670f12114400040ed8dbe00a43de8267061603b43c4844d08a2121c27b81430f320ce41e280f50ad2159c35e86610d7618a41e58157036e049c29e837f08fa11ec27184f906ba0d14238840307fa0b1207ac4a90a0a091c3a240ed8f1202b4326830b089a121c30b84f70c961884076879880f3090404880c300f2096a079c89703c2079444240ef91a207a445f40ed871a115c1238a5b0fc5003e00781bc81d3003c0d540e7801e0cd2068c00f08b90176007805c80b3003c02c405b801e016a05ac00f0169030e00789cc8183003c54840bb801e2a3a058c00f13c102be00783fa815b07ec0ca829c8157070c01440a986be0db40a840a793aa233a052c37506ce28e2040c081101e204c189881e8147229c0f1885c814324fc0f28944813b222c44683be813701142c640958b6a06b40d481af012a086c10989668133003c0d68ab6812f062c3684095805225a40f28974812709d40e0407585e60f92014c0290d9601143a680750896000203ac6cb00ea1b2c04984b5008a0aac3a640938d9601143a6801d005101d601a802880e317cc022858880d70844033c0350da1018e02286e1065a1afa00fc941124204ec462401d954a09ec00f82330039007e0c28273025e061c11b815b003e0fea00ec3d70039017e241869c80af04a433f4053883e0f32027c2fd10ca24c2001c0c30006095a026c0610571012e37086bf0dba1b4c2ca86e2805b0c1c18482bb085d007e05680fc803b06642004019870e048c1d1895c8007275417b400184fa011c1bd83c307ba14244d98003003a00043e189d90f110006023837b07860f7428489b3000600644ec878d0002011c1bd83c307ba14240018019003e26cc4ec850703ba02cc22b80ef0f060dec1e183dd0a1226cc4ec87490786) (ReplayFast.packedGroup 6 0x344029403b828a020c042809d00be07bc42b8164800302140a2808302de274c01181ad01c6037c0e7806d00d20fb400083d501ee016a01cc5e102ca02644ea80b88037008c194801b13a602141e8830706d2059200dc0230036032406e803f011e001c01c80b50375006e0118329001e005a009c013001a07a40af4013921207a44be400f801e008a008c1d1000d003e01d830f00220eec1db83bd001e1c8452b80d911e20bdc01e8040801f00fc01d8013011e003c00d401380760c3c17b80b90a4611445084011807e0c3c00883d1036207cc17183410132039c00982f6802300ec012800306260042020c165000d00ee1878023000601b401d80410086001c0e882d905d602641df4043804601b41878041000e074416c82f5039200fc074804d0092033c0934041804601b401f830f00820d7c02b40418006059401dc3cf07a2012c01d403f835206b4003403b81a200fc1338041062e00ea01fc043062e00fa006c9031176242416c800c8043008402a810500c9017e42a81ef013901664c382cd1319011607589d30561004636c80450021015e1b4833f01820b72016c04b03750006001802501aa033407180df0052075405b80010212105c042801b00620c1c0168363013d003616680248003000400640558002019a029c00104c50146000817c809700041a540478002066a021c0010ded010600087d2807f000437d403b80021f5a010c0010d11006600086c080272724094812a802300043d0400592a6001449f821b00210016002821d002100160008095124e046c009819100761f3403f80f101f625340d3821300d609b4033812f0fae175439a8387078601f4518824900320084117804100e60012018c255006100ae000802a806300043d44025849600043cf4023800207f200dc0010035007e4798001004a0d2c00ac2b102020592005c1671089000e0ce8001806200fc01189d5007e2a542288031000600fc0fd829d04fa010c0638a95002a0bcc01b8087035208fc0148047016a007c22480ed021e014c0e2803902aa002c07f8001022a19fa021c03f044a2a5201fc00303f602aa01ac84103de21aa018c0ad0007000c01480b90006009e4ea80068007000c01389d504e62ad403b801f938e0972001c0230062000c01382950392074413b81a9146e0fac05a8327003d00c60138023079e00a41588085020207e2013c027004606a401b8078804f000c14c8015003a0b7a011c0310046005401a88f704fa00a4228844d008e03b40258001007e009c158403f805207d431a872d047e015a013c8a711520592011c1cf0062074422881b9006a06a4014801d057a095c08780ef052a00fc0138055055e0b0c4a68927004603f201ac225006300c40e781d114221c64013c1c9005202cc0ed81e901de028c01988f512022374021813b004d00c60148025837600240a280508047008c2528494802f25fc0f4890a8017030424d4007800e02840144007805229f40058007004a00a4018801701e6048c14c40178016001c0148031023e089c0d7844908a2011c13e809305ea0bcc043829501b2096c120807902aa00bc01a830b135601d41b18059002e022406581150866044c0f2896e80b305dc4dd4035833203b400b806f02ee044401c843303b225bc0f28982806308ac12b82950061002e003844d0015007e21982e68037040c0ce400d8336017a005c029054e0164014800b00e2026c0068a7d05e60bd406a80d905b21c84098801700560c742cf80350af90036005801b001a0164003802907ee07540908451023229f417a80d9014a149a005c059000e009401480b514fa049417982ed05ea002c04780d501b2274400b840f0e42030c15f8081039a279400f80ed05ae040a040c01712da0b640408103008a091401581f680b300a40fe82a680730b8c159400b811e297c1b4800e800f00e4008800b000e00a453e82a701ba032406c82ed002e03b4390826104ce1bec18e83170dea16c437b403980b207f4005c0110052099c014809314fa0bb404b82f3002e0a9c00380ed000602a40a083bf00f6058c0058039027a298201cc2f505da0bcc01c834d01fe0d8c1458a5f0691002e229800b034502a6049802914fa0bcc00b82f505da0a9c00380ed0006025422580b1015202f407f82bb14bd02a600181390332046c10f4097876e08240954007800e07fc02c8029052a028202cc2a70051001e01482a7012e07f4003806900b1025e04b80be80b307f4003809707a6023c04681490152016407c89d0800f07f40148007012e276c04a805f01aa037417a80c5015e29e422280bb0a6e020407a8010815f08f44a081e51271025e04b81fc80df0e7c03782b701820b6a04bc02901b229f2003c9db0052001c05781fd0aae08f404b40d184c209b205fc05f0051026e04d85f6817329f40a28083010a04ac0f7885f025902ce0e881c900520074077897b12ea25c40198175008602fc26f8027098e091c0df40a3920e07a44bd4033930207a4486401d813200cc00e405d80a6017416588d103c22362045c05300ba0b244c881e1130101764c581e112f5014e4c781e112fd013e0b282b080630af447982bd02d1007e06480d50091005e4b581e512fd002e09f8a60800f0e64005830d000d002e1798a48800f001c52489bd012a02c41748139003a))) (q (q (ReplayFast.packedGroup 4 0x784053400d81a6078406d82d9004a003416482cf13aa232a006c0d301b627540af400b85b20094005800d00b22352006c2c9059e234a005c2d900220092001c00111e6000c0368003066200040224003801e002c0018333004a00045248a570062148c20b800c801f002c1e78001000a03841f2835f009d002e0058005008e0f54004400b804a000408b80690a46003c0a582cd0015003600681ed0023263400888d6801b003408688bc80230b2c4c4400f829a2642005c8d903da22fa002c005011a051400282f50016035c000800703a601b40458024801700144ea800500160bd4012800105e60172005c00505ea00144ea800b000a02840d48a95084202d2005c00505e60b62002c001000a111c0a381648013000400a400584460006000800703a200140118001000e073c007833105b20bd400b4005804a0014000800f000600242268031082e00cc17989968013000400840058002001c0e7800f03a22a54508800b004a004c0048001000e073c38c81490009002e000800703a206ec09983310045002607280228003275400e8001010a0514041816f0012274c01180390036003c01d80e5007a0594151836d148a00840a8800b089a018a005ca59006a1134018800b00560062010c2a901a21b3c01a8051004100f61e9804b05f2) (ReplayFast.packedGroup 2 0x1411d8001003d001600082b1006e06ec0d4800105e60bd405a805d07e6009406082d88007000400f800305ea009400280d301b600044ea805c801700040e140038006108401f8027016a2a52001c00305ea001400180d30002036c00581e105b20094006800f00220b2c4ea897c802327544bc400f81a6)) (q (ReplayFast.packedGroup 1 0x2754002802f0006000400382f305ea0bb4016800d00f60242006c1d300c2225c01281e10776227c45082c9021500160068005004d003605c80058006) (ReplayFast.packedGroup 0 0x29000a002c0a1804b0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15598 : (runProg 6 (evenMask 217) (s15598,get4 s15598 0) p15598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h84 h87 h92 h93 h102 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u117 := (R u126 (R u118 (R u102 Z2768 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2774 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2780 102) 118) 126)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s15598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5676 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1275 u29 29),(R u49 Z2532 49),Z4620⟩,⟨⟨(R u65 Z233 65),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1611 93),(R Z3232 u64 64),(R (R (R Z4975 u23 23) u87 87) u120 120)⟩,⟨⟨Z466,(R (R (R Z7000 u64 64) u92 92) u128 128),Z466,Z466⟩,Z2021,Z3719,(R Z5159 u78 78)⟩,⟨⟨Z776,(R (R Z7626 u64 64) u128 128),Z776,Z776⟩,(R u43 Z2246 43),(R Z4166 u78 78),(R (R Z5512 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5782,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u30 Z1324 30),(R u84 Z2664 84),(R Z4780 u120 120)⟩,⟨⟨Z330,Z6470,Z330,Z330⟩,(R u49 (R u1 Z1694 1) 49),Z3394,Z5015⟩,⟨⟨Z512,(R Z7175 u16 16),Z512,Z512⟩,Z2068,Z3830,(R Z5221 u86 86)⟩,⟨(R Z829 u78 78),(R u107 Z2278 107),Z4220,(R (R Z5544 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6034,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1417,(R u122 (R u113 Z2921 113) 122),Z4859⟩,⟨⟨(R Z377 u16 16),Z6745,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1833,Z3489,(R Z5063 u78 78)⟩,⟨⟨(R Z588 u16 16),(R (R Z7322 u16 16) u92 92),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u109 (R u107 Z2141 107) 109),Z3885,(R Z5299 u120 120)⟩,⟨(R u84 Z970 84),(R u45 Z2330 45),(R (R Z4396 u23 23) u87 87),(R (R Z5580 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z6106 u16 16),(R u84 Z177 84),(R u84 Z177 84)⟩,(R u30 Z1530 30),(R u107 Z3033 107),(R Z4933 u120 120)⟩,⟨⟨Z397,(R Z6919 u16 16),Z397,Z397⟩,Z1890,Z3633,(R (R (R Z5112 u23 23) u78 78) u87 87)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z7417,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u107 Z2227 107),Z4084,(R (R Z5439 u86 86) u120 120)⟩,⟨(R u30 Z1097 30),(R (R Z2460 u16 16) u64 64),(R Z4500 u120 120),Z5620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5697,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u93 Z1287 93),(R u113 Z2603 113),Z4692⟩,⟨⟨Z258,Z6320,Z258,Z258⟩,Z1625,Z3237,Z4981⟩,⟨⟨Z477,Z7022,Z477,Z477⟩,Z2046,Z3759,(R Z5173 u78 78)⟩,⟨⟨Z811,Z7668,Z811,Z811⟩,(R u43 Z2250 43),(R (R Z4174 u78 78) u120 120),(R (R (R Z5517 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5810,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u122 Z1353 122),Z2795,(R Z4810 u86 86)⟩,⟨⟨Z341,(R (R Z6492 u64 64) u128 128),Z341,Z341⟩,(R Z1754 u38 38),Z3433,Z5024⟩,⟨⟨(R u107 Z542 107),(R (R Z7201 u64 64) u128 128),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u102 Z2079 102),Z3860,(R (R Z5228 u23 23) u87 87)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2301 45),(R (R (R Z4316 u23 23) u86 86) u87 87),(R (R Z5548 u23 23) u87 87)⟩⟩,⟨⟨⟨Z139,Z6042,Z139,Z139⟩,Z1425,(R u126 (R u122 Z2979 122) 126),Z4871⟩,⟨⟨Z382,(R (R (R Z6778 u16 16) u64 64) u128 128),Z382,Z382⟩,Z1849,Z3500,(R Z5070 u78 78)⟩,⟨⟨(R Z612 u92 92),(R Z7335 u16 16),(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z2178 u58 58),(R Z3990 u86 86),(R (R (R Z5418 u23 23) u86 86) u87 87)⟩,⟨(R u84 Z1016 84),(R u45 (R u43 Z2393 43) 45),(R (R Z4412 u23 23) u87 87),Z5588⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z6172 u16 16),(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R u30 (R Z1541 u29 29) 30) u62 62),(R u107 Z3042 107),(R Z4957 u86 86)⟩,⟨⟨Z401,(R (R (R Z6931 u16 16) u64 64) u128 128),Z401,Z401⟩,(R u118 (R u102 Z1972 102) 118),Z3654,(R Z5118 u78 78)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u107 Z2232 107),(R Z4107 u120 120),(R Z5449 u86 86)⟩,⟨(R u30 Z1103 30),(R (R Z2484 u110 110) u128 128),Z4562,Z5642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5757 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1307,Z2626,(R (R Z4737 u23 23) u87 87)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z6346 u64 64) u128 128),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,(R u30 Z1636 30),(R Z3262 u128 128),(R Z4987 u120 120)⟩,⟨⟨Z489,Z7050,Z489,Z489⟩,Z2054,Z3763,(R Z5182 u78 78)⟩,⟨⟨Z821,(R (R Z7681 u64 64) u128 128),Z821,Z821⟩,(R u107 Z2270 107),(R Z4188 u78 78),(R (R Z5523 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5856,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1383,(R (R (R Z2836 u87 87) u117 117) u120 120),(R (R Z4816 u23 23) u87 87)⟩,⟨⟨(R Z350 u87 87),(R (R Z6628 u64 64) u128 128),(R Z350 u87 87),(R Z350 u87 87)⟩,(R u43 Z1789 43),Z3454,Z5042⟩,⟨⟨(R u107 Z551 107),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u102 Z2088 102),Z3864,(R (R Z5232 u23 23) u87 87)⟩,⟨(R Z904 u20 20),(R u45 Z2309 45),(R Z4360 u86 86),(R (R Z5566 u23 23) u87 87)⟩⟩,⟨⟨⟨Z159,Z6072,Z159,Z159⟩,(R u93 Z1503 93),(R u126 (R u122 Z2991 122) 126),(R Z4911 u78 78)⟩,⟨⟨Z388,(R (R Z6817 u64 64) u128 128),Z388,Z388⟩,Z1862,Z3572,(R (R (R Z5102 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z616 u92 92),(R (R Z7357 u16 16) u92 92),(R Z616 u92 92),(R Z616 u92 92)⟩,(R u43 Z2213 43),Z4012,(R (R (R Z5424 u23 23) u86 86) u87 87)⟩,⟨(R u84 Z1028 84),(R u109 (R u107 Z2419 107) 109),Z4424,Z5608⟩⟩,⟨⟨⟨Z189,(R Z6238 u16 16),Z189,Z189⟩,Z1591,(R (R Z3073 u58 58) u64 64),(R Z4963 u86 86)⟩,⟨⟨Z406,Z6940,Z406,Z406⟩,(R u102 Z1982 102),Z3684,(R Z5132 u78 78)⟩,⟨⟨(R Z748 u16 16),(R (R Z7500 u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u107 Z2236 107),(R (R Z4132 u78 78) u86 86),(R Z5480 u86 86)⟩,⟨Z1201,(R u49 Z2505 49),Z4572,Z5651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5775 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u30 Z1313 30),(R Z2651 u20 20),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩,⟨⟨Z305,(R (R Z6448 u64 64) u128 128),Z305,Z305⟩,(R (R (R Z1673 u92 92) u94 94) u128 128),Z3352,Z4997⟩,⟨⟨(R Z507 u78 78),(R (R Z7117 u64 64) u128 128),(R Z507 u78 78),(R Z507 u78 78)⟩,Z2058,Z3794,(R Z5210 u86 86)⟩,⟨⟨(R Z825 u78 78),(R (R Z7841 u64 64) u128 128),(R Z825 u78 78),(R Z825 u78 78)⟩,(R u107 Z2274 107),(R (R Z4199 u23 23) u87 87),(R (R (R Z5528 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5954,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1410 u92 92),(R Z2863 u54 54),(R (R Z4825 u23 23) u87 87)⟩,⟨⟨Z354,(R (R Z6708 u64 64) u128 128),Z354,Z354⟩,(R u107 Z1819 107),Z3463,Z5048⟩,⟨⟨Z565,(R (R Z7297 u16 16) u92 92),Z565,Z565⟩,(R u45 (R u43 Z2103 43) 45),Z3880,Z5252⟩,⟨(R u84 Z923 84),(R u109 Z2322 109),(R (R Z4376 u23 23) u87 87),(R (R Z5574 u23 23) u87 87)⟩⟩,⟨⟨⟨Z172,Z6084,Z172,Z172⟩,(R (R (R u93 Z1515 93) u94 94) u125 125),(R u43 Z3009 43),(R Z4920 u78 78)⟩,⟨⟨Z393,(R (R Z6828 u64 64) u128 128),Z393,Z393⟩,Z1886,Z3616,(R (R (R Z5108 u23 23) u78 78) u87 87)⟩,⟨⟨(R u45 Z625 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z625 45),(R u45 Z625 45)⟩,(R u43 Z2223 43),Z4048,(R (R (R Z5428 u23 23) u86 86) u87 87)⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z2456 u64 64),Z4468,(R Z5613 u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6253 u16 16) u92 92),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1604,(R (R Z3103 u92 92) u128 128),(R (R Z4969 u23 23) u87 87)⟩,⟨⟨(R u65 Z437 65),Z6960,(R u65 Z437 65),(R u65 Z437 65)⟩,Z2006,Z3710,(R Z5151 u78 78)⟩,⟨⟨Z772,Z7613,Z772,Z772⟩,(R u107 Z2241 107),(R Z4150 u78 78),(R Z5498 u86 86)⟩,⟨(R (R Z1222 u20 20) u23 23),(R u113 Z2518 113),Z4588,(R Z5668 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5679,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1276 u29 29),(R u49 Z2578 49),Z4676⟩,⟨⟨(R u65 Z237 65),Z6300,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u93 Z1614 93),(R Z3234 u64 64),(R (R Z4976 u23 23) u87 87)⟩,⟨⟨Z471,Z7016,Z471,Z471⟩,Z2022,Z3722,(R Z5160 u78 78)⟩,⟨⟨Z808,(R (R Z7631 u64 64) u128 128),Z808,Z808⟩,(R u43 Z2247 43),(R Z4168 u78 78),(R (R Z5514 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5783 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1341,(R u84 Z2674 84),(R (R (R Z4799 u23 23) u86 86) u87 87)⟩,⟨⟨Z331,Z6474,Z331,Z331⟩,(R u113 (R u65 Z1714 65) 113),Z3399,Z5018⟩,⟨⟨(R u43 Z519 43),(R (R Z7178 u16 16) u92 92),(R u43 Z519 43),(R u43 Z519 43)⟩,Z2069,Z3854,(R (R Z5222 u23 23) u87 87)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2298 45),Z4232,(R (R Z5545 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6036,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1419,(R u122 (R u113 Z2928 113) 122),Z4861⟩,⟨⟨(R Z378 u16 16),(R Z6748 u16 16),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1837,Z3491,(R Z5064 u78 78)⟩,⟨⟨(R Z590 u16 16),(R Z7326 u16 16),(R Z590 u16 16),(R Z590 u16 16)⟩,Z2155,Z3886,Z5300⟩,⟨(R u84 Z971 84),(R u45 Z2333 45),(R (R Z4400 u23 23) u87 87),(R (R (R Z5581 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨Z178,Z6124,Z178,Z178⟩,(R u30 Z1531 30),(R u107 Z3035 107),Z4936⟩,⟨⟨Z398,(R (R Z6922 u16 16) u92 92),Z398,Z398⟩,(R u109 (R u102 Z1918 102) 109),Z3641,(R (R (R Z5114 u23 23) u78 78) u87 87)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z7422 u64 64) u128 128),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u107 Z2228 107),Z4088,(R Z5440 u86 86)⟩,⟨Z1098,Z2479,Z4512,(R Z5621 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5754,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1292 93),(R u113 Z2604 113),(R Z4696 u120 120)⟩,⟨⟨Z261,Z6326,Z261,Z261⟩,(R u30 Z1626 30),(R (R Z3258 u125 125) u128 128),Z4982⟩,⟨⟨Z478,(R (R Z7026 u64 64) u128 128),Z478,Z478⟩,Z2047,Z3760,(R Z5178 u78 78)⟩,⟨⟨Z812,(R (R Z7672 u64 64) u128 128),Z812,Z812⟩,(R u43 Z2251 43),(R (R Z4176 u78 78) u120 120),(R (R Z5518 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5839 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1354 u92 92) u94 94),Z2830,(R Z4812 u86 86)⟩,⟨⟨Z344,(R Z6540 u92 92),Z344,Z344⟩,(R u102 Z1768 102),Z3434,(R Z5025 u120 120)⟩,⟨⟨(R u107 Z545 107),(R (R Z7226 u64 64) u128 128),(R u107 Z545 107),(R u107 Z545 107)⟩,Z2082,Z3861,(R (R Z5229 u23 23) u87 87)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2306 45),(R Z4348 u86 86),(R (R Z5550 u23 23) u87 87)⟩⟩,⟨⟨⟨Z141,Z6044,Z141,Z141⟩,Z1426,(R u126 (R u122 Z2984 122) 126),(R Z4898 u120 120)⟩,⟨⟨Z384,Z6811,Z384,Z384⟩,Z1850,Z3547,(R (R (R (R Z5088 u23 23) u78 78) u86 86) u87 87)⟩,⟨⟨Z613,(R (R (R Z7342 u16 16) u64 64) u128 128),Z613,Z613⟩,(R u122 Z2201 122),(R Z3992 u86 86),(R (R (R Z5419 u23 23) u86 86) u87 87)⟩,⟨(R u84 Z1018 84),(R u45 (R u43 Z2394 43) 45),(R (R Z4417 u23 23) u87 87),Z5589⟩⟩,⟨⟨⟨Z185,Z6174,Z185,Z185⟩,Z1572,(R u107 Z3044 107),(R Z4960 u86 86)⟩,⟨⟨Z402,Z6933,Z402,Z402⟩,(R u118 (R u102 Z1975 102) 118),Z3656,(R Z5121 u78 78)⟩,⟨⟨Z724,(R (R Z7478 u64 64) u128 128),Z724,Z724⟩,(R u107 Z2233 107),(R Z4108 u120 120),(R (R Z5450 u86 86) u120 120)⟩,⟨(R u30 Z1106 30),(R (R Z2485 u110 110) u128 128),Z4566,Z5646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5769,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u30 Z1308 30),Z2628,Z4742⟩,⟨⟨Z300,(R (R Z6348 u64 64) u128 128),Z300,Z300⟩,(R (R Z1650 u16 16) u64 64),Z3319,Z4988⟩,⟨⟨Z499,(R Z7063 u16 16),Z499,Z499⟩,Z2055,Z3764,(R (R Z5187 u78 78) u120 120)⟩,⟨⟨Z822,(R (R Z7686 u64 64) u128 128),Z822,Z822⟩,(R u107 Z2271 107),(R Z4194 u86 86),(R (R Z5525 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5857 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1407 u92 92),(R (R (R Z2837 u87 87) u117 117) u120 120),(R (R Z4820 u23 23) u87 87)⟩,⟨⟨(R Z351 u87 87),(R (R Z6652 u64 64) u128 128),(R Z351 u87 87),(R Z351 u87 87)⟩,Z1807,Z3458,(R Z5043 u120 120)⟩,⟨⟨(R u107 Z556 107),Z7278,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u102 Z2090 102),Z3866,(R (R Z5234 u23 23) u87 87)⟩,⟨(R Z905 u20 20),(R u45 Z2310 45),(R Z4368 u86 86),(R (R Z5567 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6076,(R Z165 u20 20),(R Z165 u20 20)⟩,(R u93 Z1504 93),(R u122 (R Z2996 u114 114) 122),(R Z4912 u78 78)⟩,⟨⟨Z390,Z6822,Z390,Z390⟩,Z1879,Z3602,(R (R (R Z5103 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z617 u92 92),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z617 u92 92),(R Z617 u92 92)⟩,(R u43 Z2214 43),Z4016,(R (R (R Z5425 u23 23) u86 86) u87 87)⟩,⟨(R u84 Z1031 84),(R u109 (R u107 Z2420 107) 109),Z4430,Z5610⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6244 u16 16),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1599 93),(R (R Z3075 u58 58) u64 64),(R Z4965 u86 86)⟩,⟨⟨(R u1 Z414 1),(R (R Z6945 u64 64) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u118 (R u102 Z1985 102) 118),Z3688,(R Z5137 u78 78)⟩,⟨⟨(R Z749 u16 16),(R (R Z7577 u64 64) u128 128),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u107 Z2237 107),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z5493 u86 86)⟩,⟨Z1216,(R u113 Z2512 113),(R Z4574 u120 120),Z5663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5776,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u30 Z1318 30),(R Z2652 u20 20),(R Z4759 u78 78)⟩,⟨⟨Z309,(R Z6456 u92 92),Z309,Z309⟩,(R (R (R Z1674 u92 92) u94 94) u128 128),Z3359,(R Z4998 u120 120)⟩,⟨⟨(R Z508 u78 78),Z7158,(R Z508 u78 78),(R Z508 u78 78)⟩,Z2059,Z3823,(R Z5215 u86 86)⟩,⟨⟨(R Z826 u78 78),(R (R Z7847 u64 64) u128 128),(R Z826 u78 78),(R Z826 u78 78)⟩,(R u107 Z2275 107),(R (R Z4200 u23 23) u87 87),(R (R Z5529 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5956,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1411 u92 92),(R (R Z2864 u54 54) u64 64),Z4826⟩,⟨⟨Z359,Z6725,Z359,Z359⟩,(R u107 Z1827 107),Z3464,(R Z5051 u120 120)⟩,⟨⟨Z579,(R Z7301 u16 16),Z579,Z579⟩,(R u109 (R u107 Z2129 107) 109),Z3881,Z5257⟩,⟨(R (R Z934 u86 86) u114 114),(R u109 Z2324 109),(R (R Z4382 u23 23) u87 87),(R (R Z5576 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z6092,(R u84 Z173 84),(R u84 Z173 84)⟩,(R (R (R u93 Z1516 93) u94 94) u125 125),(R u43 Z3018 43),(R Z4922 u86 86)⟩,⟨⟨Z394,(R Z6901 u16 16),Z394,Z394⟩,Z1887,Z3618,(R (R (R Z5109 u23 23) u78 78) u87 87)⟩,⟨⟨(R u45 Z627 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 Z627 45),(R u45 Z627 45)⟩,(R u43 Z2224 43),(R Z4052 u78 78),(R (R (R Z5430 u23 23) u86 86) u87 87)⟩,⟨Z1042,(R Z2457 u16 16),Z4474,Z5614⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6266 u16 16),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1605,(R u45 Z3117 45),(R (R Z4970 u23 23) u87 87)⟩,⟨⟨(R u65 Z440 65),Z6965,(R u65 Z440 65),(R u65 Z440 65)⟩,Z2017,Z3712,(R Z5152 u78 78)⟩,⟨⟨Z773,(R (R Z7617 u64 64) u128 128),Z773,Z773⟩,(R u43 Z2243 43),(R Z4152 u78 78),(R Z5507 u86 86)⟩,⟨(R u84 Z1244 84),(R (R (R u113 Z2521 113) u114 114) u117 117),Z4600,Z5669⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5694 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u93 Z1281 93),(R u49 Z2579 49),(R Z4680 u120 120)⟩,⟨⟨(R u65 Z239 65),Z6302,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1617,(R Z3235 u64 64),(R (R Z4978 u23 23) u87 87)⟩,⟨⟨Z472,Z7017,Z472,Z472⟩,Z2043,Z3756,(R Z5164 u78 78)⟩,⟨⟨Z809,(R (R (R Z7651 u64 64) u92 92) u128 128),Z809,Z809⟩,(R u43 Z2248 43),(R Z4170 u78 78),(R (R Z5515 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5803 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u122 Z1342 122),(R (R Z2675 u114 114) u120 120),(R Z4800 u86 86)⟩,⟨⟨Z333,Z6476,Z333,Z333⟩,(R u113 (R u65 Z1720 65) 113),Z3413,Z5022⟩,⟨⟨(R u43 Z522 43),(R Z7185 u16 16),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u102 Z2076 102),Z3858,(R (R Z5223 u23 23) u87 87)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2299 45),(R Z4240 u120 120),(R (R Z5546 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6038 u16 16),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1420,(R u126 (R u122 Z2973 122) 126),(R Z4864 u120 120)⟩,⟨⟨(R Z379 u16 16),(R Z6766 u16 16),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1840,Z3493,(R Z5067 u78 78)⟩,⟨⟨(R Z591 u16 16),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z2176 u58 58),Z3976,(R Z5307 u120 120)⟩,⟨(R u84 Z972 84),(R u45 Z2336 45),(R (R Z4404 u23 23) u87 87),(R (R (R Z5583 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z6132 u92 92),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u30 Z1533 30),(R u107 Z3037 107),(R (R (R Z4952 u23 23) u86 86) u87 87)⟩,⟨⟨Z399,(R Z6926 u16 16),Z399,Z399⟩,(R u109 (R u102 Z1925 102) 109),Z3644,(R Z5115 u78 78)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z7433 u64 64) u128 128),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u107 Z2229 107),Z4100,(R Z5445 u86 86)⟩,⟨(R u30 Z1100 30),(R (R Z2482 u110 110) u128 128),Z4554,Z5624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5755,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1293 93),(R u113 Z2612 113),Z4708⟩,⟨⟨(R u102 Z277 102),Z6328,(R u102 Z277 102),(R u102 Z277 102)⟩,(R u30 Z1627 30),(R (R Z3260 u125 125) u128 128),Z4985⟩,⟨⟨Z480,(R (R Z7030 u64 64) u128 128),Z480,Z480⟩,Z2048,Z3761,(R (R Z5179 u78 78) u120 120)⟩,⟨⟨Z813,Z7673,Z813,Z813⟩,(R u43 Z2252 43),(R Z4178 u78 78),(R (R Z5520 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5840,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1360,(R (R Z2834 u117 117) u120 120),(R (R Z4813 u23 23) u87 87)⟩,⟨⟨(R Z347 u87 87),(R (R (R Z6568 u64 64) u92 92) u128 128),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u102 Z1770 102),Z3437,Z5036⟩,⟨⟨(R u107 Z547 107),(R (R Z7247 u64 64) u128 128),(R u107 Z547 107),(R u107 Z547 107)⟩,Z2084,Z3862,(R (R Z5230 u23 23) u87 87)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2307 45),(R Z4352 u86 86),(R (R Z5553 u23 23) u87 87)⟩⟩,⟨⟨⟨Z146,Z6054,Z146,Z146⟩,Z1429,(R u126 (R u122 Z2985 122) 126),(R Z4900 u120 120)⟩,⟨⟨Z385,Z6812,Z385,Z385⟩,Z1853,Z3553,(R (R Z5090 u78 78) u86 86)⟩,⟨⟨(R Z614 u92 92),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z614 u92 92),(R Z614 u92 92)⟩,(R Z2203 u110 110),(R (R Z3996 u23 23) u87 87),(R (R (R Z5421 u23 23) u86 86) u87 87)⟩,⟨(R u84 Z1022 84),(R u45 (R u43 Z2395 43) 45),(R (R Z4419 u23 23) u87 87),Z5592⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z6232 u64 64) u128 128),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1578,(R u107 Z3045 107),(R Z4961 u86 86)⟩,⟨⟨Z404,Z6934,Z404,Z404⟩,(R u118 (R u102 Z1979 102) 118),Z3680,(R Z5128 u78 78)⟩,⟨⟨(R Z746 u16 16),(R (R Z7482 u64 64) u128 128),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u107 Z2234 107),Z4120,(R Z5451 u86 86)⟩,⟨(R u30 Z1109 30),(R Z2486 u128 128),Z4568,(R Z5647 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5770 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1310,Z2633,Z4744⟩,⟨⟨Z302,Z6404,Z302,Z302⟩,Z1659,Z3325,Z4992⟩,⟨⟨Z500,(R Z7065 u16 16),Z500,Z500⟩,Z2056,Z3765,(R (R (R Z5208 u23 23) u86 86) u87 87)⟩,⟨⟨Z823,(R (R (R Z7696 u64 64) u92 92) u128 128),Z823,Z823⟩,(R u107 Z2272 107),(R Z4196 u86 86),(R (R Z5526 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5859 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1408 u92 92),(R (R Z2839 u87 87) u117 117),(R (R Z4821 u23 23) u87 87)⟩,⟨⟨(R Z352 u87 87),Z6662,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u107 Z1815 107),Z3460,Z5044⟩,⟨⟨(R u107 Z557 107),(R (R Z7291 u64 64) u128 128),(R u107 Z557 107),(R u107 Z557 107)⟩,Z2093,Z3868,Z5237⟩,⟨(R Z906 u20 20),(R u45 Z2311 45),(R (R Z4370 u23 23) u87 87),(R (R Z5572 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z6078,(R Z166 u20 20),(R Z166 u20 20)⟩,(R u93 Z1506 93),Z2999,(R Z4915 u78 78)⟩,⟨⟨Z391,Z6823,Z391,Z391⟩,Z1884,Z3613,(R (R (R Z5105 u23 23) u78 78) u87 87)⟩,⟨⟨Z618,(R (R (R Z7376 u16 16) u64 64) u128 128),Z618,Z618⟩,(R u43 Z2221 43),(R Z4036 u120 120),(R (R (R Z5426 u23 23) u86 86) u87 87)⟩,⟨(R u84 Z1034 84),(R u109 (R u107 Z2421 107) 109),Z4431,Z5611⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6246 u16 16),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1601 93),(R Z3077 u64 64),(R (R Z4966 u23 23) u87 87)⟩,⟨⟨(R u1 Z420 1),(R (R Z6958 u64 64) u128 128),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u118 (R u102 Z1988 102) 118),Z3707,(R Z5148 u78 78)⟩,⟨⟨Z750,(R (R (R Z7596 u64 64) u92 92) u128 128),Z750,Z750⟩,(R u107 Z2239 107),(R Z4142 u78 78),(R Z5494 u86 86)⟩,⟨Z1217,(R u113 Z2513 113),(R Z4576 u120 120),Z5665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5778,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u30 Z1319 30),Z2662,(R (R Z4770 u23 23) u87 87)⟩,⟨⟨(R Z326 u23 23),Z6464,(R Z326 u23 23),(R Z326 u23 23)⟩,(R (R (R Z1677 u92 92) u94 94) u128 128),Z3384,Z4999⟩,⟨⟨(R Z510 u78 78),(R (R Z7166 u64 64) u128 128),(R Z510 u78 78),(R Z510 u78 78)⟩,Z2066,Z3826,(R Z5216 u86 86)⟩,⟨(R Z827 u78 78),(R u107 Z2276 107),Z4204,(R (R Z5531 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5966 u16 16),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1414,(R Z2865 u64 64),Z4828⟩,⟨⟨Z360,Z6726,Z360,Z360⟩,(R u107 Z1828 107),Z3465,(R Z5053 u120 120)⟩,⟨⟨(R Z586 u16 16),(R Z7302 u16 16),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u109 (R u107 Z2139 107) 109),Z3883,Z5271⟩,⟨(R (R Z959 u20 20) u23 23),(R u109 Z2326 109),(R (R Z4384 u23 23) u87 87),(R (R (R Z5577 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z6098 u64 64) u128 128),(R u84 Z175 84),(R u84 Z175 84)⟩,(R (R (R u93 Z1517 93) u94 94) u125 125),(R u107 Z3028 107),(R (R Z4923 u23 23) u87 87)⟩,⟨⟨Z395,(R (R Z6916 u64 64) u128 128),Z395,Z395⟩,Z1888,Z3620,(R (R (R Z5110 u23 23) u78 78) u87 87)⟩,⟨⟨(R u109 Z657 109),Z7411,(R u109 Z657 109),(R u109 Z657 109)⟩,(R u43 Z2225 43),(R (R Z4068 u23 23) u87 87),(R Z5431 u86 86)⟩,⟨(R (R (R Z1091 u86 86) u87 87) u117 117),(R (R Z2458 u16 16) u64 64),Z4476,Z5618⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6274 u16 16),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1608,(R u45 Z3119 45),(R (R Z4973 u23 23) u87 87)⟩,⟨⟨Z455,(R (R Z6970 u64 64) u128 128),Z455,Z455⟩,Z2018,Z3715,(R (R Z5153 u78 78) u120 120)⟩,⟨⟨Z774,Z7618,Z774,Z774⟩,(R u43 Z2244 43),(R Z4154 u78 78),(R (R Z5509 u23 23) u87 87)⟩,⟨(R (R (R Z1251 u86 86) u87 87) u120 120),(R u49 Z2525 49),(R Z4608 u120 120),Z5673⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5695,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1286 93),(R u113 Z2602 113),Z4684⟩,⟨⟨Z247,Z6304,Z247,Z247⟩,(R Z1623 u87 87),(R Z3236 u64 64),Z4979⟩,⟨⟨Z475,(R (R Z7021 u64 64) u128 128),Z475,Z475⟩,Z2044,Z3758,(R Z5172 u78 78)⟩,⟨⟨Z810,Z7667,Z810,Z810⟩,(R u43 Z2249 43),(R Z4172 u78 78),(R (R Z5516 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5804,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u122 Z1343 122),Z2787,(R Z4801 u86 86)⟩,⟨⟨Z335,(R (R Z6490 u64 64) u128 128),Z335,Z335⟩,(R u113 (R u65 Z1723 65) 113),Z3432,Z5023⟩,⟨⟨(R u43 Z531 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u102 Z2077 102),Z3859,(R (R Z5226 u23 23) u87 87)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2300 45),Z4252,(R (R (R Z5547 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6040 u16 16),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1423,(R u126 (R u122 Z2978 122) 126),Z4865⟩,⟨⟨Z381,(R (R Z6769 u16 16) u92 92),Z381,Z381⟩,Z1847,Z3498,(R (R Z5069 u78 78) u120 120)⟩,⟨⟨Z602,(R (R Z7333 u16 16) u92 92),Z602,Z602⟩,Z2177,(R Z3980 u78 78),Z5311⟩,⟨(R Z988 u87 87),(R u45 (R u43 Z2383 43) 45),(R (R (R Z4408 u23 23) u87 87) u120 120),(R (R Z5585 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z6168 u64 64) u128 128),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u30 Z1536 30),(R u107 Z3041 107),(R Z4953 u86 86)⟩,⟨⟨Z400,(R Z6927 u16 16),Z400,Z400⟩,(R u109 Z1931 109),Z3652,(R Z5117 u78 78)⟩,⟨⟨(R u30 Z688 30),(R (R Z7443 u64 64) u128 128),(R u30 Z688 30),(R u30 Z688 30)⟩,(R u107 Z2230 107),(R Z4105 u120 120),(R Z5447 u86 86)⟩,⟨Z1101,(R Z2483 u110 110),Z4556,(R Z5639 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5756,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1304,(R u113 Z2614 113),(R Z4720 u120 120)⟩,⟨⟨(R u102 Z286 102),Z6340,(R u102 Z286 102),(R u102 Z286 102)⟩,Z1630,(R (R Z3261 u125 125) u128 128),Z4986⟩,⟨⟨Z488,(R (R Z7035 u64 64) u128 128),Z488,Z488⟩,Z2049,Z3762,(R Z5180 u78 78)⟩,⟨⟨Z820,(R (R Z7677 u64 64) u128 128),Z820,Z820⟩,(R u107 Z2269 107),(R Z4180 u78 78),(R (R Z5522 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5854,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1361,(R (R (R Z2835 u87 87) u117 117) u120 120),(R (R Z4814 u23 23) u87 87)⟩,⟨⟨Z348,Z6620,Z348,Z348⟩,(R Z1781 u114 114),Z3452,(R Z5038 u120 120)⟩,⟨⟨(R u107 Z548 107),(R Z7254 u92 92),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u102 Z2086 102),Z3863,(R (R (R Z5231 u23 23) u87 87) u120 120)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2308 45),(R (R Z4356 u86 86) u120 120),(R (R Z5554 u23 23) u87 87)⟩⟩,⟨⟨⟨Z152,Z6056,Z152,Z152⟩,Z1432,(R u122 Z2988 122),(R (R (R Z4907 u23 23) u78 78) u87 87)⟩,⟨⟨Z387,Z6813,Z387,Z387⟩,Z1856,Z3560,(R (R Z5095 u78 78) u86 86)⟩,⟨⟨(R Z615 u92 92),(R (R Z7354 u16 16) u92 92),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u43 Z2212 43),Z4010,(R (R (R Z5422 u23 23) u86 86) u87 87)⟩,⟨(R u84 Z1027 84),(R u109 (R u107 Z2409 107) 109),(R (R Z4420 u23 23) u87 87),Z5595⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z6234 u16 16),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1582,Z3052,(R (R Z4962 u86 86) u120 120)⟩,⟨⟨Z405,Z6935,Z405,Z405⟩,(R u118 (R u102 Z1981 102) 118),Z3683,(R Z5129 u78 78)⟩,⟨⟨(R Z747 u16 16),(R (R Z7487 u64 64) u128 128),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u107 Z2235 107),(R Z4124 u78 78),(R Z5478 u86 86)⟩,⟨(R u30 Z1112 30),(R u49 Z2492 49),Z4570,(R Z5649 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5774,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u30 Z1312 30),Z2645,(R Z4747 u120 120)⟩,⟨⟨Z304,(R (R Z6446 u64 64) u128 128),Z304,Z304⟩,(R (R Z1672 u92 92) u94 94),Z3351,Z4996⟩,⟨⟨(R Z506 u78 78),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z506 u78 78),(R Z506 u78 78)⟩,Z2057,Z3793,(R Z5209 u86 86)⟩,⟨⟨(R Z824 u78 78),(R (R Z7836 u64 64) u128 128),(R Z824 u78 78),(R Z824 u78 78)⟩,(R u107 Z2273 107),(R (R Z4197 u23 23) u87 87),(R (R Z5527 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5861,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1409 u92 92),Z2850,(R (R Z4823 u23 23) u87 87)⟩,⟨⟨Z353,(R (R Z6672 u64 64) u128 128),Z353,Z353⟩,(R u107 Z1818 107),Z3462,Z5046⟩,⟨⟨Z559,(R Z7294 u16 16),Z559,Z559⟩,(R Z2100 u120 120),Z3875,Z5241⟩,⟨(R Z907 u20 20),(R u109 Z2321 109),(R (R Z4372 u23 23) u87 87),(R (R (R Z5573 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z6080,(R Z167 u20 20),(R Z167 u20 20)⟩,(R (R (R u93 Z1514 93) u94 94) u125 125),(R u43 Z3005 43),(R (R Z4917 u78 78) u120 120)⟩,⟨⟨Z392,Z6824,Z392,Z392⟩,Z1885,Z3614,(R (R (R Z5106 u23 23) u78 78) u87 87)⟩,⟨⟨(R u45 Z622 45),(R Z7389 u16 16),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u43 Z2222 43),Z4040,(R (R (R (R Z5427 u23 23) u86 86) u87 87) u120 120)⟩,⟨(R (R u84 Z1036 84) u92 92),Z2435,Z4457,Z5612⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6248 u16 16),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u93 Z1602 93),(R (R Z3078 u58 58) u64 64),(R (R Z4967 u23 23) u87 87)⟩,⟨⟨(R u1 Z423 1),Z6959,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R u102 Z1991 102) u110 110),Z3708,(R Z5150 u78 78)⟩,⟨⟨Z752,Z7612,Z752,Z752⟩,(R u107 Z2240 107),(R Z4144 u78 78),(R Z5496 u86 86)⟩,⟨Z1221,(R u113 Z2514 113),Z4578,Z5666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5779 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1321,(R u84 Z2663 84),Z4771⟩,⟨⟨Z328,Z6466,Z328,Z328⟩,(R u49 (R u1 Z1688 1) 49),Z3392,Z5001⟩,⟨⟨(R Z511 u78 78),(R (R Z7171 u64 64) u128 128),(R Z511 u78 78),(R Z511 u78 78)⟩,Z2067,Z3829,(R Z5219 u86 86)⟩,⟨Z828,(R u107 Z2277 107),Z4218,(R (R Z5542 u23 23) u87 87)⟩⟩,⟨⟨⟨Z88,(R (R Z6028 u64 64) u128 128),Z88,Z88⟩,Z1416,(R (R Z2866 u54 54) u64 64),Z4837⟩,⟨⟨Z365,(R (R Z6730 u64 64) u128 128),Z365,Z365⟩,(R u107 Z1830 107),Z3467,(R (R (R Z5059 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u109 (R u107 Z2140 107) 109),Z3884,Z5279⟩,⟨(R Z960 u20 20),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R Z4388 u23 23) u87 87),(R (R Z5578 u23 23) u87 87)⟩⟩,⟨⟨⟨Z176,(R (R Z6100 u64 64) u128 128),Z176,Z176⟩,(R (R u93 Z1518 93) u125 125),(R u107 Z3031 107),Z4931⟩,⟨⟨Z396,(R Z6917 u16 16),Z396,Z396⟩,Z1889,Z3632,(R (R (R (R Z5111 u23 23) u78 78) u87 87) u120 120)⟩,⟨⟨(R u109 Z659 109),Z7412,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u107 Z2226 107),Z4076,(R Z5438 u86 86)⟩,⟨Z1096,(R (R Z2459 u16 16) u64 64),Z4492,Z5619⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1610 93),Z3211,(R (R Z4974 u23 23) u87 87)⟩,⟨⟨Z459,(R (R Z6981 u64 64) u128 128),Z459,Z459⟩,Z2020,Z3716,(R Z5158 u78 78)⟩,⟨⟨Z775,(R (R Z7622 u64 64) u128 128),Z775,Z775⟩,(R u43 Z2245 43),(R Z4156 u78 78),(R (R Z5511 u23 23) u87 87)⟩,⟨Z1254,(R u49 Z2526 49),Z4618,Z5675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15598 ok15598)
