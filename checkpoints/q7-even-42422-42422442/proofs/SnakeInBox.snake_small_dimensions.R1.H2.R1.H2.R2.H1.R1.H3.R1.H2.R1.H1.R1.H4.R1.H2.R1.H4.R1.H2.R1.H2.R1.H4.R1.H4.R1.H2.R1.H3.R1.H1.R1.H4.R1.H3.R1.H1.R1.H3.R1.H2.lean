import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s15839 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150422830154240180278) (lf 90117) (lf 90117)) (lf 1564859) (lf 132506789159081) (lf 107215269789760)) (node (node (lf 118757994446984) (lf 17181179964) (lf 118757994446984) (lf 118757994446984)) (lf 59928551710789) (lf 141303419363537) (lf 900827140072210486)) (node (node (lf 31338833174537) (lf 7674728341350577111096) (lf 31338833174537) (lf 31338833174537)) (lf 1098999269653364932) (lf 14020088513050138345532) (lf 94569275457576)) (node (lf 16443187365) (lf 14832804045) (lf 3506497) (lf 1135030261064368224))) (node (node (node (lf 13221568645) (lf 7822320309438543102010) (lf 13221568645) (lf 13221568645)) (lf 106115288670369) (lf 68727060930667) (lf 107213927727134)) (node (node (lf 14765260954) (lf 1153012775078117412) (lf 14765260954) (lf 14765260954)) (lf 936862535504150670) (lf 68727329300565) (lf 918839888039215168)) (node (node (lf 10994736881380117200906) (lf 1153051260133146692) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1630359) (lf 140753999085758) (lf 131952939237488)) (node (lf 66524816023607) (lf 1013430876934635680) (lf 3359067) (lf 837764099965665320))) (node (node (node (lf 7379454313395251101828) (lf 8855392028460266979400) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 117111478853765) (lf 9298240007368016167084) (lf 819747502097350696)) (node (node (lf 15100813471) (lf 8560081975002093977638) (lf 15100813471) (lf 15100813471)) (lf 114912858316945) (lf 2040055) (lf 927853686511222860)) (node (lf 12819243151) (lf 16711885001) (lf 3178765) (lf 954865385248292922)) (node (lf 2039993) (lf 7047258181) (lf 3457393) (lf 8855301938875533361192))) (node (node (node (lf 3422724115) (lf 8560117987306438590472) (lf 3422724115) (lf 3422724115)) (lf 99135164195684672269221896) (lf 62129856946281) (lf 107215270019136)) (node (node (lf 1315106069256880132) (lf 7674728333653995716650) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 8855446076609906966672) (lf 141303956185273) (lf 1117024662070427760)) (node (lf 11879653521) (lf 1728667) (lf 3178801) (lf 1008916277358231624)) (node (lf 1423205656265465914) (lf 7047274535) (lf 3441021) (lf 927847087897952320)))) (node (node (node (node (lf 1335429) (lf 7600923349557583544374) (lf 1335429) (lf 1335429)) (lf 12819292319) (lf 8855486620552901755048) (lf 113262785069134)) (node (node (lf 1269787) (lf 1071961175657136190) (lf 1269787) (lf 1269787)) (lf 100344827939109294114947084) (lf 141303419314385) (lf 1116999922186387510)) (node (node (lf 57728185999397) (lf 140750239547452) (lf 57728185999397) (lf 57728185999397)) (lf 680007) (lf 1153060609606975724) (lf 900812294115098664)) (node (lf 16376021156) (lf 1810637) (lf 3375433) (lf 774711505487986718))) (node (node (node (lf 13355786375) (lf 8855355991966666555450) (lf 13355786375) (lf 13355786375)) (lf 1153027620231053472) (lf 139104396091627) (lf 878307491057238046)) (node (node (lf 34636696870927) (lf 1153018272636338212) (lf 34636696870927) (lf 34636696870927)) (lf 1712209) (lf 16712114419) (lf 1080969474624847936)) (node (node (lf 130303739125925) (lf 9003074085033454960744) (lf 130303739125925) (lf 130303739125925)) (lf 6510288981) (lf 17249050849) (lf 864791193677463606)) (node (lf 12953526455) (lf 942187) (lf 3408225) (lf 927836092513239080))) (node (node (node (lf 147335430619140) (lf 9298239987019668127816) (lf 147335430619140) (lf 147335430619140)) (lf 8412670170696942895236) (lf 1957999) (lf 878307491728326696)) (node (node (lf 1843361) (lf 8560118003799113007142) (lf 1843361) (lf 1843361)) (lf 132505178595473) (lf 2023655) (lf 1080976073842098252)) (node (lf 12819193999) (lf 761931) (lf 3359007) (lf 1135009370343440442)) (node (lf 34638710399027) (lf 15906709733) (lf 3228021) (lf 900819992575541302))) (node (node (node (lf 2080563219) (lf 855774099891798052) (lf 2080563219) (lf 2080563219)) (lf 8560262142083443769540) (lf 62129856913457) (lf 116561320181844)) (node (node (lf 11611185285) (lf 8560118009296671146032) (lf 11611185285) (lf 11611185285)) (lf 1745107) (lf 9445854497302006923448) (lf 94568604368926)) (node (lf 97318390276241) (lf 1126020867216195738) (lf 3359031) (lf 954875280852942924)) (node (lf 35738356244535) (lf 62129454243913) (lf 107214866432035) (lf 1116998272247857216)))) (node (node (node (node (lf 1335435) (lf 8265042165009354391606) (lf 1335435) (lf 1335435)) (lf 35738356260913) (lf 7449976939) (lf 123158389719136)) (node (node (lf 1302683) (lf 1071964474192019524) (lf 1302683) (lf 1302683)) (lf 1062970472298815690) (lf 16443662515) (lf 918841538850160698)) (node (node (lf 57728185999369) (lf 140753326932028) (lf 57728185999369) (lf 57728185999369)) (lf 974871) (lf 1153060609204256988) (lf 1116985076229275688)) (node (lf 34638307680295) (lf 778271) (lf 3359055) (lf 8855301933377975222302))) (node (node (node (lf 13490004103) (lf 9298059838636526469184) (lf 13490004103) (lf 13490004103)) (lf 1614019) (lf 139104396091597) (lf 954870333990141982)) (node (node (lf 10551960982613777367054) (lf 7010591500505180471332) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 62127843434569) (lf 16980582645) (lf 918844288233209928)) (node (lf 1062946280693907620) (lf 8120967257) (lf 17249018049) (lf 1008906381753581622)) (node (lf 136902151184567) (lf 1876163) (lf 3514795) (lf 1116987276863143976))) (node (node (node (lf 113809185431687) (lf 9150666047623862812768) (lf 113809185431687) (lf 113809185431687)) (lf 6912860231) (lf 16175194343) (lf 1008913530189774888)) (node (node (lf 319523) (lf 8560172046994641551398) (lf 319523) (lf 319523)) (lf 123709085556881) (lf 66528306077753) (lf 1008922877850550356)) (node (lf 1450033) (lf 614427) (lf 3490079) (lf 954868683783176256)) (node (lf 94905178124558541550665754) (lf 16443613413) (lf 3424633) (lf 1135007173199233078))) (node (node (node (lf 1302679) (lf 101165807665208) (lf 1302679) (lf 1302679)) (lf 8560262142083443769480) (lf 62129454063665) (lf 136350985904248)) (node (node (lf 12282306727) (lf 1153049059767681072) (lf 12282306727) (lf 12282306727)) (lf 64327135043605) (lf 16980599027) (lf 900806796556959774)) (node (lf 1466419) (lf 8389402717) (lf 3359035) (lf 1135019265948090444)) (node (lf 12953575611) (lf 62129453998121) (lf 107212988088350) (lf 1008922876307046484)))) (node (node (node (node (lf 1409359877) (lf 7527136375461634375738) (lf 1409359877) (lf 1409359877)) (lf 1441187619047702584) (lf 16040960235) (lf 138551552508028)) (node (node (lf 12550660251) (lf 140753058922600) (lf 12550660251) (lf 12550660251)) (lf 100948774286038799349235726) (lf 66528306159701) (lf 1116999922454822970)) (node (node (lf 8560118005452542083208) (lf 1153049060707205182) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1777815) (lf 16577847487) (lf 109962706681928)) (node (lf 9076626847213796245654) (lf 1585320401457348696) (lf 3473749) (lf 9150485867354883948574))) (node (node (node (lf 11342585993) (lf 8855392024062220468288) (lf 11342585993) (lf 11342585993)) (lf 46734412161093) (lf 139104127590573) (lf 1134996726899245086)) (node (node (lf 855771350710796430) (lf 7010528451209908797478) (lf 855771350710796430) (lf 855771350710796430)) (lf 62128917192781) (lf 16980549845) (lf 1080973872671359048)) (node (lf 11879669903) (lf 1777877) (lf 141304224751841) (lf 864793392700719162)) (node (lf 1581241) (lf 1597603) (lf 3211625) (lf 7822239234749645635624))) (node (node (node (lf 13892837519) (lf 8560036922513145774088) (lf 13892837519) (lf 13892837519)) (lf 1646665) (lf 1958123) (lf 100067102187574)) (node (node (lf 1368227) (lf 1044928579018129450) (lf 1368227) (lf 1368227)) (lf 132505178546321) (lf 113643491687329514818043960) (lf 1080987066810892384)) (node (lf 12953460909) (lf 2056413) (lf 3211559) (lf 1135012668878323776)) (node (lf 1126004372998078634) (lf 16443547813) (lf 3219847) (lf 1080966176693944378))) (node (node (node (lf 12416458903) (lf 1044936279357980728) (lf 12416458903) (lf 12416458903)) (lf 7181279307) (lf 13577312604388730732592) (lf 878304194132918326)) (node (node (lf 57727112241189) (lf 140749434224690) (lf 57727112241189) (lf 57727112241189)) (lf 9003002018649834406084) (lf 2056379) (lf 1008893187614048286)) (node (lf 16308953267) (lf 15101305045) (lf 3309885) (lf 1117009265485086804)) (node (lf 12819325111) (lf 136905372803303) (lf 100066498052150) (lf 7379535399074901999670))))) (node (node (node (node (node (lf 155653) (lf 9297996782744185028662) (lf 155653) (lf 155653)) (lf 12819325087) (lf 136904835670185) (lf 109962102702152)) (node (node (lf 118759605141654) (lf 936853186835775550) (lf 118759605141654) (lf 118759605141654)) (lf 59928551661581) (lf 132507057856721) (lf 918841538581725238)) (node (node (lf 57728185999399) (lf 8560226100085774745656) (lf 57728185999399) (lf 57728185999399)) (lf 729159) (lf 14020088509751603462204) (lf 819747500822282280)) (node (lf 12349489316) (lf 16980353237) (lf 3522881) (lf 1117024658647875696))) (node (node (node (lf 13221798021) (lf 8265042167208377647162) (lf 13221798021) (lf 13221798021)) (lf 869299194036617376) (lf 68727060930637) (lf 819744752982736926)) (node (node (lf 14765260954) (lf 6567806592340562624548) (lf 14765260954) (lf 14765260954)) (lf 1071971074416656526) (lf 13724918087124272316500) (lf 918841539252813888)) (node (node (lf 12550774955) (lf 8781695128555888640080) (lf 12550774955) (lf 12550774955)) (lf 2023575) (lf 137455464202430) (lf 136350985748600)) (node (lf 66524279136297) (lf 1153045214430691488) (lf 3391835) (lf 864785697729937448))) (node (node (node (lf 1006739467) (lf 9150539933640156676168) (lf 1006739467) (lf 1006739467)) (lf 8412670172896167502018) (lf 8855504637150434525356) (lf 878301994170105896)) (node (node (lf 10805829777) (lf 6789203551122010554406) (lf 10805829777) (lf 10805829777)) (lf 132505178595529) (lf 16712130743) (lf 954875282128011340)) (node (lf 16040468623) (lf 1777865) (lf 3195149) (lf 1008908580776837178)) (node (lf 16711688377) (lf 7047258149) (lf 3482023) (lf 9150485872852442087464))) (node (node (node (lf 945853788618670227) (lf 140749299908620) (lf 945853788618670227) (lf 945853788618670227)) (lf 99135754527527676485877768) (lf 62129856946257) (lf 109964250415176)) (node (node (lf 11611218085) (lf 1153049059365027882) (lf 11611218085) (lf 11611218085)) (lf 8855446076609906933904) (lf 9445854497302812360920) (lf 1135039060579942512)) (node (lf 16174686377) (lf 2056395) (lf 3162419) (lf 1080973871396290632)) (node (lf 173731159187514) (lf 6912794663) (lf 3506557) (lf 954868685662224448)))) (node (node (node (node (lf 1597573) (lf 7822284278442500816950) (lf 1597573) (lf 1597573)) (lf 1564831) (lf 9150634525732254580904) (lf 116559172468820)) (node (node (lf 2080595987) (lf 140750240350270) (lf 2080595987) (lf 2080595987)) (lf 100344827939109294114897932) (lf 141303419117745) (lf 864793393975787578)) (node (node (lf 31339370061833) (lf 936856480001851452) (lf 31339370061833) (lf 31339370061833)) (lf 679959) (lf 1153060609606975708) (lf 918826692624613416)) (node (lf 16376070308) (lf 2072797) (lf 3424585) (lf 954857689606422558))) (node (node (node (lf 1122313) (lf 8855446063959214129210) (lf 1122313) (lf 1122313)) (lf 1597507) (lf 139104127639757) (lf 900809546275553310)) (node (node (lf 10551960965571011592206) (lf 801730897652367396) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 44535523156041) (lf 16980549875) (lf 1080971125838446656)) (node (node (lf 130304007577765) (lf 1153055660595642472) (lf 130304007577765) (lf 130304007577765)) (lf 5973385289) (lf 17249050817) (lf 900819990696493110)) (node (lf 12416639145) (lf 106994141370981130044981282) (lf 3440993) (lf 954857690277511208))) (node (node (node (lf 1207006482449645572) (lf 8855446073854818779212) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 8412670172895966150788) (lf 62129856929871) (lf 900827139132686376)) (node (node (lf 12953329809) (lf 855775192826740774) (lf 12953329809) (lf 12953329809)) (lf 123709085556937) (lf 2023607) (lf 1117004870861127756)) (node (lf 16040419471) (lf 761883) (lf 3408159) (lf 900825488254632000)) (node (lf 34638710399019) (lf 16443580645) (lf 3252619) (lf 918834391085056054))) (node (node (node (lf 2080563207) (lf 828759099197292592) (lf 2080563207) (lf 2080563207)) (lf 7969930299079227113608) (lf 62129856716849) (lf 123158389948512)) (node (node (lf 15369347237) (lf 1153025970023153712) (lf 15369347237) (lf 15369347237)) (lf 1728707) (lf 2056315) (lf 819742003264143390)) (node (lf 132504104607917) (lf 1810525) (lf 3424567) (lf 1008918476381487180)) (node (lf 35738356244511) (lf 66527500755017) (lf 136352529055779) (lf 1135012670757371968)))) (node (node (node (node (lf 1597579) (lf 9150485880549023481910) (lf 1597579) (lf 1597579)) (lf 35738356228145) (lf 7315742795) (lf 131954482741360)) (node (node (lf 1269907) (lf 140750643003460) (lf 1269907) (lf 1269907)) (lf 1062970472097464516) (lf 9224480056519836713138) (lf 954870335869190202)) (node (node (lf 128104447385737) (lf 8560172060188781084734) (lf 128104447385737) (lf 128104447385737)) (lf 103367511432038938879508502) (lf 17249034479) (lf 100067102031926)) (node (lf 93696104730989123407855638) (lf 1843297) (lf 3440975) (lf 7822320294045380313118))) (node (node (node (lf 9731907717) (lf 7822338327135587500096) (lf 9731907717) (lf 9731907717)) (lf 1630403) (lf 139104396091565) (lf 1008913529518686238)) (node (node (lf 720663361889681550) (lf 8560145024297365651492) (lf 720663361889681550) (lf 720663361889681550)) (lf 62128917192783) (lf 16712114405) (lf 927851487487967304)) (node (lf 129754184655018) (lf 8120901705) (lf 17248952513) (lf 1080963975791640630)) (node (lf 12416639145) (lf 1892547) (lf 3539297) (lf 1135001675372658728))) (node (node (node (lf 10671497359) (lf 9298240000213807661152) (lf 10671497359) (lf 10671497359)) (lf 98531217785703672605851654) (lf 16175194319) (lf 1080971124227833896)) (node (node (lf 352291) (lf 6567833617236861780010) (lf 352291) (lf 352291)) (lf 132505178579089) (lf 13872496543863466164312) (lf 1080980471888609364)) (node (lf 62126769446953) (lf 1007643) (lf 3178789) (lf 1008911879311720512)) (node (lf 94905178124558541550600218) (lf 15906676933) (lf 3449251) (lf 918836590108311610))) (node (node (node (lf 1237127) (lf 855785095008075832) (lf 1237127) (lf 1237127)) (lf 8560262142083443753096) (lf 13577312605488510992464) (lf 136352529481848)) (node (node (lf 15503646887) (lf 1153051258790969392) (lf 15503646887) (lf 15503646887)) (lf 102762974726248130400632900) (lf 16980598971) (lf 918821195066474526)) (node (lf 11289920813158002606098) (lf 6241820749) (lf 3391803) (lf 954876380364570702)) (node (lf 12953575607) (lf 66527500509225) (lf 107213659177000) (lf 1080980470345105492)))) (node (node (node (node (lf 4630618117) (lf 7822284280641524072506) (lf 4630618117) (lf 4630618117)) (lf 1441187619047702576) (lf 15906726059) (lf 756694358199435294)) (node (node (lf 12550627475) (lf 6272640672762163413028) (lf 12550627475) (lf 12550627475)) (lf 100949364644900102929465358) (lf 68727329415253) (lf 1135014320964337722)) (node (node (lf 8560118009301034107016) (lf 1153051259730493502) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 2023635) (lf 140754267586798) (lf 112161729937484)) (node (lf 9076653869361651826838) (lf 1585320401457348688) (lf 3359063) (lf 9298059819944828796958))) (node (node (node (lf 13490069641) (lf 8855446067257749012544) (lf 13490069641) (lf 13490069641)) (lf 46734412128261) (lf 130307497500845) (lf 1135014319085289502)) (node (node (lf 1319071) (lf 7231889380094826070054) (lf 1319071) (lf 1319071)) (lf 62128917192777) (lf 9298276040563618513108) (lf 1080973874818842696)) (node (lf 16040468651) (lf 15101272265) (lf 9482761497348356702400) (lf 900822189719748666)) (node (lf 16711688377) (lf 8929278100447367282850) (lf 3178861) (lf 7084387486198430908456))) (node (node (node (lf 792721505079378056) (lf 6789194527430081380360) (lf 792721505079378056) (lf 792721505079378056)) (lf 57729259987013) (lf 1958119) (lf 102266125443130)) (node (node (lf 1400995) (lf 140748897353770) (lf 1400995) (lf 1400995)) (lf 132506252353681) (lf 13872496543862660726840) (lf 1080987068958376032)) (node (lf 11879686289) (lf 1810587) (lf 3227943) (lf 918844284810657864)) (node (lf 1126004372998078618) (lf 15369543845) (lf 3375485) (lf 1116994973712973882))) (node (node (node (lf 12416458889) (lf 1062950677867495480) (lf 12416458889) (lf 12416458889)) (lf 5167996939) (lf 132507192107241) (lf 864791194952532022)) (node (node (lf 31339370061863) (lf 8560145031993947045938) (lf 31339370061863) (lf 31339370061863)) (lf 990910679573217476) (lf 2072701) (lf 1080950781652107294)) (node (lf 12550824083) (lf 15101305037) (lf 3375425) (lf 1135023663994601556)) (node (lf 105015911309471) (lf 136905372803301) (lf 107214598701110) (lf 7527109351664846848054))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7379562420672666271798) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12819292319) (lf 9150666052579048063176) (lf 109964250185800)) (node (node (lf 118759605059720) (lf 1044939577892864062) (lf 118759605059720) (lf 118759605059720)) (lf 100344827939109294114947140) (lf 141303419347153) (lf 954870335600754742)) (node (node (lf 57727112241161) (lf 1153035866164822072) (lf 57727112241161) (lf 57727112241161)) (lf 974937) (lf 141304224719085) (lf 837761899331797032)) (node (lf 134152768077988) (lf 1810645) (lf 3547567) (lf 1135039057157390448))) (node (node (node (lf 2617368583) (lf 8855337977568157040698) (lf 2617368583) (lf 2617368583)) (lf 1153027620231119024) (lf 13429788193594314408036) (lf 878301993499017246)) (node (node (lf 1802394) (lf 765702100633337892) (lf 1802394) (lf 1802394)) (lf 1071971074416623758) (lf 13724936101522781798484) (lf 954868685058244672)) (node (node (lf 8633913990596238000266) (lf 1153049061915164752) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1108004269683425430) (lf 17249050873) (lf 138550009004156)) (node (lf 66524816023593) (lf 1153045214162190496) (lf 3318163) (lf 900814494748966952))) (node (node (node (lf 2885787659) (lf 9298113886230101524552) (lf 2885787659) (lf 2885787659)) (lf 7822338331541218279556) (lf 9298240007368015970476) (lf 837761900606865448)) (node (node (lf 1319057) (lf 8560090982201348735014) (lf 1319057) (lf 1319057)) (lf 114912858284177) (lf 2023667) (lf 954875284275494988)) (node (lf 11476983951) (lf 2040025) (lf 3293453) (lf 1080966174814896186)) (node (lf 16711622825) (lf 7852630117) (lf 3506545) (lf 837769597792239670))) (node (node (node (lf 151734014066692) (lf 140753058463756) (lf 151734014066692) (lf 151734014066692)) (lf 99135754527527676485861384) (lf 62129856946225) (lf 112163273670732)) (node (node (lf 11342749829) (lf 801737494722134064) (lf 11342749829) (lf 11342749829)) (lf 8855446076609772716176) (lf 9445854497302812229816) (lf 1135043458626453624)) (node (lf 12953460881) (lf 1663131) (lf 3195187) (lf 1117002668415320136)) (node (lf 173731159212093) (lf 16040927463) (lf 3539325) (lf 1008911881190768704)))) (node (node (node (node (lf 1138823) (lf 8855301946572114755638) (lf 1138823) (lf 1138823)) (lf 1581121) (lf 9150666052579047833768) (lf 116561319952468)) (node (node (lf 2080595979) (lf 1044942876427747396) (lf 2080595979) (lf 2080595979)) (lf 8707854109071898132676) (lf 9445818464107210014928) (lf 878307492936286266)) (node (node (lf 57728186064937) (lf 140751447654460) (lf 57728186064937) (lf 57728186064937)) (lf 974919) (lf 1153060609606910172) (lf 954855489643642920)) (node (lf 1499191) (lf 794719) (lf 3457353) (lf 7379517371482252951582))) (node (node (node (lf 9731907719) (lf 9298239979323086733370) (lf 9731907719) (lf 9731907719)) (lf 581699) (lf 139104127639725) (lf 900827138461597726)) (node (node (lf 10551960982613777399830) (lf 7010564478907416199204) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 53331750412365) (lf 139104933028069) (lf 1116999922857476160)) (node (node (lf 96768634470564) (lf 1153055660864077932) (lf 96768634470564) (lf 96768634470564)) (lf 8120901717) (lf 17249018097) (lf 918834389206007862)) (node (lf 1515703) (lf 1892581) (lf 3473761) (lf 1008900885806055464))) (node (node (node (lf 1171471) (lf 8855446078252865290324) (lf 1171471) (lf 1171471)) (lf 1630279) (lf 62129856897103) (lf 918841537642201128)) (node (node (lf 15100813457) (lf 1044926379994873894) (lf 15100813457) (lf 15100813457)) (lf 132505178579145) (lf 16577781943) (lf 1135019269370642508)) (node (lf 16040583335) (lf 1007699) (lf 3440927) (lf 918839886764146752)) (node (lf 33539064487979) (lf 15638241477) (lf 3375481) (lf 954863188104085558))) (node (node (node (lf 3691241495) (lf 96767761154096) (lf 3691241495) (lf 3691241495)) (lf 8560226109437932765320) (lf 62129722695729) (lf 131952939393136)) (node (node (lf 8412490009117514285188) (lf 1153029268558086192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1990867) (lf 8389615675) (lf 837756401773658142)) (node (lf 132504104607913) (lf 6510321749) (lf 3506487) (lf 1080976070419546188)) (node (lf 35738356211743) (lf 66528037642313) (lf 138551552344099) (lf 954876382243618894)))) (node (node (node (node (lf 1597587) (lf 9298059833138968330294) (lf 1597587) (lf 1597587)) (lf 35738222010417) (lf 7315742763) (lf 136352529252472)) (node (node (lf 1269899) (lf 1044949473497514064) (lf 1269899) (lf 1269899)) (lf 1695823) (lf 2007157) (lf 1008913531397734458)) (node (node (lf 8560118009301034123428) (lf 8560226103384309628990) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1777863) (lf 17248936127) (lf 102266125287482)) (node (lf 93696104730989123407757334) (lf 12986944728738600517712) (lf 3457359) (lf 8265042151815214858270))) (node (node (node (lf 11342520453) (lf 8855355995265201438784) (lf 11342520453) (lf 11342520453)) (lf 1663171) (lf 132507057627309) (lf 1080971123556745246)) (node (node (lf 855771900802187414) (lf 1153025969217847332) (lf 855771900802187414) (lf 855771900802187414)) (lf 53331750395977) (lf 16712114389) (lf 954873085252239432)) (node (lf 129753983303844) (lf 14564368585) (lf 17248821441) (lf 1116992772810670134)) (node (lf 16711622839) (lf 1925315) (lf 3162467) (lf 6863008542915004121128))) (node (node (node (lf 113810124972175) (lf 6494001586253917896712) (lf 113810124972175) (lf 113810124972175)) (lf 13893181639) (lf 1974511) (lf 1116999921246863400)) (node (node (lf 417827) (lf 8560090984400371990570) (lf 417827) (lf 417827)) (lf 132506252353737) (lf 13872496543863466164280) (lf 1117009268907638868)) (node (lf 167133284016168) (lf 104576584825608356753915930) (lf 3227941) (lf 1080969473349779520)) (node (lf 94905178124557991190806554) (lf 15906676901) (lf 3506553) (lf 954865387127341114))) (node (node (node (lf 1499287) (lf 882806692772347960) (lf 1499287) (lf 1499287)) (lf 1663051) (lf 13577312605488510795824) (lf 138551552737404)) (node (node (lf 8486322021408760414342) (lf 1153055656837546032) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 102762089264516544363790356) (lf 2056435) (lf 927828394321231902)) (node (lf 11289920815357025861650) (lf 8389369941) (lf 3178813) (lf 1008922874427998292)) (node (lf 1581247) (lf 108807456308923179341512744) (lf 11544060048) (lf 1117009267364134996)))) (node (node (node (node (lf 4630814725) (lf 8855301948771138011194) (lf 4630814725) (lf 4630814725)) (lf 1441187619047669808) (lf 16040943787) (lf 878294296917508126)) (node (node (lf 1310874) (lf 6567788577942053109796) (lf 1310874) (lf 1310874)) (lf 131405666967755) (lf 68727597867093) (lf 900825489529700416)) (node (node (lf 1400875) (lf 8560226106682844512324) (lf 1400875) (lf 1400875)) (lf 1728663) (lf 140754267586750) (lf 116559776448596)) (node (lf 1515577) (lf 1585320401457315920) (lf 3424599) (lf 8855446048566051340318))) (node (node (node (lf 110512261177481) (lf 9298239982621621616704) (lf 110512261177481) (lf 110512261177481)) (lf 117111747322053) (lf 139104127393965) (lf 94569275613224)) (node (node (lf 10805829777) (lf 8560054953404329705510) (lf 10805829777) (lf 10805829777)) (lf 114912858317001) (lf 2023543) (lf 1117002671837872200)) (node (lf 11879637135) (lf 16711950553) (lf 3252619) (lf 918836588229263418)) (node (lf 1515689) (lf 7315726437) (lf 3244397) (lf 7379535391378320605224))) (node (node (node (lf 936845489248256136) (lf 8560081958509419560968) (lf 936845489248256136) (lf 936845489248256136)) (lf 57729796874311) (lf 1958095) (lf 107214867365946)) (node (node (lf 1466531) (lf 8560145027595900534826) (lf 1466531) (lf 1466531)) (lf 8855446076609906966728) (lf 13872496542763149099064) (lf 1117015865977405536)) (node (lf 16174686381) (lf 1728715) (lf 3162411) (lf 927851484065415240)) (node (lf 1126004372998013082) (lf 7449944167) (lf 3391869) (lf 900825490133680192))) (node (node (node (lf 14564139169) (lf 104464342564924) (lf 14564139169) (lf 14564139169)) (lf 13893214411) (lf 132507192107217) (lf 878307492667850806)) (node (node (lf 26940786663433) (lf 1153025970157371442) (lf 26940786663433) (lf 26940786663433)) (lf 1098999269854716114) (lf 14020088513050675347548) (lf 1116979578671136798)) (node (lf 16308986035) (lf 16980386013) (lf 3408193) (lf 1080987065535823968)) (node (lf 12819325111) (lf 136904835899561) (lf 107214867136570) (lf 7822257256844736544822))))) (node (node (node (node (node (lf 1138821) (lf 7527136373262611120182) (lf 1138821) (lf 1138821)) (lf 1564855) (lf 9150666052579048063144) (lf 112163273441356)) (node (node (lf 118759605141640) (lf 1062953976402378814) (lf 118759605141640) (lf 118759605141640)) (lf 100344827885064449117683724) (lf 132507057660081) (lf 1008913531129298998)) (node (node (lf 57727649128485) (lf 1044939574134423612) (lf 57727649128485) (lf 57727649128485)) (lf 729111) (lf 9445872513900345131228) (lf 864783497096069160)) (node (lf 16376070322) (lf 16980353229) (lf 3211591) (lf 1135043455203901560))) (node (node (node (lf 4765048839) (lf 7822338323837052616762) (lf 4765048839) (lf 4765048839)) (lf 1153027620231119008) (lf 13429734148749317144652) (lf 878304192522305566)) (node (node (lf 1802400) (lf 6567833613938326896676) (lf 1802400) (lf 1802400)) (lf 1071970524325265550) (lf 139104933028083) (lf 954870336271843392)) (node (node (lf 130304007577771) (lf 1153051260938453072) (lf 130304007577771) (lf 130304007577771)) (lf 1777753) (lf 17249050865) (lf 837769595913191478)) (node (lf 1405189058262908968) (lf 876645) (lf 3375457) (lf 918828893258481704))) (node (node (node (lf 2885804043) (lf 9150666034429723279432) (lf 2885804043) (lf 2885804043)) (lf 8412634141899923931268) (lf 9298240007367613317292) (lf 878304193193394216)) (node (node (lf 1581217) (lf 7010591501604692099110) (lf 1581217) (lf 1581217)) (lf 123709085573265) (lf 16577880247) (lf 1008918479804039244)) (node (lf 16040419495) (lf 761939) (lf 3195157) (lf 1116994971833925690)) (node (lf 1531963) (lf 6778560549) (lf 3195253) (lf 864791195556511798))) (node (node (node (lf 1237015) (lf 140753058463764) (lf 1237015) (lf 1237015)) (lf 110514274869385) (lf 62129856913489) (lf 116559776604244)) (node (node (lf 15369314469) (lf 8560090987698906873904) (lf 15369314469) (lf 15369314469)) (lf 696403) (lf 9187586568371679461560) (lf 756691608480841758)) (node (lf 106114751766697) (lf 2056347) (lf 3227955) (lf 1135017066924834888)) (node (lf 1564735) (lf 1908841) (lf 3383707) (lf 1080969475228827712)))) (node (node (node (node (lf 1597575) (lf 7822320307239519846454) (lf 1597575) (lf 1597575)) (lf 35738356260921) (lf 9150666052578913616040) (lf 123156242235488)) (node (node (lf 3959676955) (lf 1062957274937262148) (lf 3959676955) (lf 3959676955)) (lf 990906280989769924) (lf 7852679219) (lf 900827140340645946)) (node (node (lf 57727649128457) (lf 140753058463804) (lf 57727649128457) (lf 57727649128457)) (lf 581655) (lf 1139548161054703836) (lf 1008898685172187176)) (node (lf 65424767508531) (lf 778319) (lf 3391821) (lf 7379535385880762466334))) (node (node (node (lf 11342520455) (lf 8855337980866691924032) (lf 11342520455) (lf 11342520455)) (lf 614467) (lf 139104396091621) (lf 918841536971112478)) (node (node (lf 10551960982613777399822) (lf 8560090981101837107236) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 53331750412361) (lf 139104933028053) (lf 1135014321366990912)) (node (lf 1062946280693907620) (lf 6510288969) (lf 17249018081) (lf 954863186225037366)) (node (lf 16711622839) (lf 1925349) (lf 3490145) (lf 1080958479844114472))) (node (node (node (lf 43432789794827) (lf 9298276022413756923988) (lf 43432789794827) (lf 43432789794827)) (lf 5302198343) (lf 16175194347) (lf 954870334661230632)) (node (node (lf 303139) (lf 140748628918310) (lf 303139) (lf 303139)) (lf 114912724066449) (lf 2039929) (lf 1008919579315667022)) (node (lf 1071961176731369614) (lf 1007691) (lf 3473695) (lf 927847086018904128)) (node (lf 34638576115755) (lf 15638241445) (lf 3408249) (lf 1080963977670688822))) (node (node (node (lf 1237139) (lf 855780696961564720) (lf 1237139) (lf 1237139)) (lf 8560262138234951729288) (lf 62129722499121) (lf 131954482970736)) (node (node (lf 10847144904496058220550) (lf 1153035865627951152) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1728659) (lf 2072827) (lf 864777999537930270)) (node (lf 132503030800529) (lf 6510321741) (lf 3178809) (lf 1117004867438575692)) (node (lf 34638576148511) (lf 66528037642281) (lf 89620802043934) (lf 1135020367338766414)))) (node (node (node (node (lf 7158066364012550996100) (lf 7379562422871689527354) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11806208975238779568176) (lf 7449960491) (lf 138549405024380)) (node (node (lf 1532059) (lf 140751448309840) (lf 1532059) (lf 1532059)) (lf 100949364644900102929465414) (lf 68727597867123) (lf 1080971125435793466)) (node (node (lf 8560081976655523119240) (lf 1153035866567475262) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 2023641) (lf 16846348479) (lf 105564660170816)) (node (lf 9076653869361651925142) (lf 12986944728738600517712) (lf 3391829) (lf 8855337962174994251806))) (node (node (node (lf 13490004101) (lf 9298077853035035983936) (lf 13490004101) (lf 13490004101)) (lf 1613893) (lf 139104127590605) (lf 1116999920575774750)) (node (node (lf 855771900802187406) (lf 765703200144965670) (lf 855771900802187406) (lf 855771900802187406)) (lf 62127843418185) (lf 16980549861) (lf 1008916280780783688)) (node (lf 129754184655012) (lf 16711885013) (lf 141304224751857) (lf 1135007171320184886)) (node (lf 12953526441) (lf 1990851) (lf 3309923) (lf 7084369471799921393704))) (node (node (node (lf 13892722831) (lf 6789149491433807593480) (lf 13892722831) (lf 13892722831)) (lf 15503843527) (lf 16175194319) (lf 1135014319756378152)) (node (node (lf 1351843) (lf 1153019372550635562) (lf 1351843) (lf 1351843)) (lf 123709085524113) (lf 13872496543863466033208) (lf 1135023667417153620)) (node (lf 11879686313) (lf 1810635) (lf 3162407) (lf 1116998270368809024)) (node (lf 855786745484361882) (lf 16443547845) (lf 3187075) (lf 1008908582655885370))) (node (node (node (lf 12282224791) (lf 936849888300892216) (lf 12282224791) (lf 12282224791)) (lf 5302231115) (lf 13577312605488242360368) (lf 837769597188259894)) (node (node (lf 26940786663461) (lf 1044932977064640562) (lf 26940786663461) (lf 26940786663461)) (lf 102762974726248130400632852) (lf 2056427) (lf 954849992085504030)) (node (lf 12550856883) (lf 8389369933) (lf 3244349) (lf 1080980468466057300)) (node (lf 12953575583) (lf 108807751456828358694338600) (lf 13087637648) (lf 7084387493895012302902)))) (node (node (node (node (lf 11074084997) (lf 9298023806540972556346) (lf 11074084997) (lf 11074084997)) (lf 1441187618913452080) (lf 1941613) (lf 94568940027934)) (node (node (lf 14765260954) (lf 8560036937906308562980) (lf 14765260954) (lf 14765260954)) (lf 1071971074416656582) (lf 66528306045013) (lf 900827140743299136)) (node (node (lf 1342130965958639626) (lf 1153049061109858372) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 2023623) (lf 140754267521214) (lf 123156846215264)) (node (lf 35737953558569) (lf 1153045214430691536) (lf 3473751) (lf 819749701456150568))) (node (node (node (lf 13490266249) (lf 8265096218100487585864) (lf 13490266249) (lf 13490266249)) (lf 112713432342661) (lf 9298240007368016167116) (lf 107213927809064)) (node (node (lf 12953329823) (lf 6789194543922755797030) (lf 12953329823) (lf 12953329823)) (lf 132505178595533) (lf 8121147447) (lf 1135017070347386952)) (node (lf 16040468647) (lf 1843417) (lf 3293443) (lf 927843787484020794)) (node (lf 16711622825) (lf 7852597349) (lf 3375473) (lf 7527109343968265453608))) (node (node (node (lf 936845490254913672) (lf 7010591485112017682440) (lf 936845490254913672) (lf 936845490254913672)) (lf 99135754527527676485877828) (lf 1974385) (lf 105564660326464)) (node (node (lf 1315106069458231330) (lf 1153025969620500522) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 8265082710607389065360) (lf 141303956283577) (lf 1135030264486920288)) (node (lf 12953460905) (lf 2056403) (lf 3244331) (lf 954873081829687368)) (node (lf 68723839311931) (lf 7047274567) (lf 3416479) (lf 918839888643194944))) (node (node (node (lf 101165808402568) (lf 114359947362364) (lf 101165808402568) (lf 101165808402568)) (lf 1679437) (lf 132507192107185) (lf 900819991971561526)) (node (node (lf 57727649128487) (lf 1153025970560024632) (lf 57727649128487) (lf 57727649128487)) (lf 1098997070630109380) (lf 14020088513050675216444) (lf 1134993977180651550)) (node (lf 8929061901273685835922) (lf 1843421) (lf 3440961) (lf 1117015862554853472)) (node (lf 12819325087) (lf 136905372803273) (lf 105564056191040) (lf 8855274924974350483510))))))
set_option maxRecDepth 524288 in
private def p15839 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd14272487788a60a7a439c1f71261156e4c7854889ef13dc27a83ba8aa30bb42ad45138aa2261410d44ad80aa0a820a5c96702950f9604b83a5871202921afc2e905f9052e1af85250a5e1eb429687010982052c1d287b3095a077c1f242c187120b0413e828e895b0f940f387af09da081c3cf84630bce1524256846f80da25d2231c371071a15ec2d385db04360e6c2378500874b1ebc3d9852309d613e427b87a103be0e941b8838d1112144c10d857d0b02177c2d885dd0b5e1404231839a8a2711942348887110a0f24220414b86be14943d985130a2a070443b81df0f42025c0ee81db029604ec0bb80b70f3e1e240f6886f90e60854437487786be14bc3d6838d0a4a1ecc1b8852d0f5e1c0428a845d0f520acc1cd85af0b6217142d485df0bba169c2f3859108b611640e084490982026443f88770426220c43c84e7110a0d0423687a50a02093c1a7829690f31ebc1f38473083e108c4bc87a690ef1ebc3d9887b10ee107c211846d0f4e21e44bcc389059e1e94204824f079a0a5c13ac275052521fe1af852f0f5a0e3429287b306e20e6c2d785b10b8a14b43d784c1013211dc1f3834509cd21ee43b87af0f6621ec2808473075e11041e9834f059e21d414b825b0f490e960f581e90f121e7c1bcc07707490be617482f886bf130404c834509ca06741af851d0a3621fc1bc87ad12f215bc3d949798f5e0dc41c681e7040211743d087a903be0acc10c8987073525ce2d885ae86f30d1438080cd06f121fe260835f0405140e1c5850686bf13bc3d98701068a0d6429c87ad09f21e840ef835f01321304272819d0a061e7c0f482190b0216c42d7893305fa1eaa29cc0cd0745140e04c84c1035e139226fc989073112b6105878887cb08043d043a5817a24c21bcc4c10132138c380853907460e9416b82d10f660d641bc82db0f4a1e9c1d7851b0f561ebc211823907ca10241e68920894f115429043fb841614721fcc3fb07f1114618383988133259c04c422788b2116c1dd420388aa146a0d8c4eb09f213fc0ef87a0828714b426084a7095a13bc228413981961c0204cc0990f5a0cf429789788133130424a838d0406079c04c878902721e8c0f581ed0f421e7c27c89590a46149426f852d089211743d987af0f520dc4159839b0b4e16a42f385df0b2217740a18211041e21ac09d817703ad050e27f887f0a060d3c21182970f4e1c0412782cf0f4904e604c87890406079c298896d044e1e840d881ef0f3d026610181e7098202643d185310a3a14841148367028602da04cc1390406079c2608495096212d43d987ab06e224cc44085a909be177c43885dd042613fc43684eb09da148c3d08143013202da09cc20303ce1304108820f09621ecc0ef87a109f2026428e81dd016e137c09c886a840725cc3c489950f46125425884b50f661eac1b889330b52177c2ee899704061e844ccc4ed03be13fa4cbc9950f4621f444581df09be1e8443984f9013208540ee80b7027221ba4cac53103ee06ec113497b871614324b9c97312f613ac1a9838d09da1e8404b84b50f5624cc2d385e70a9224bc3cf899183fa25fe0bb81da92f725fc26084950c7a18fc4bd89950112023c3d0899109f21ecc49985a9095212cc2ef85dd09fa02841c487a708461ebc29684518a36113e2278451077526561c689330b4e179c2a480ad125e019c3cf81af13270d140414991898218f431f84ef0a4a0e2c286851b0832116c4b2498f8bce169a4c6c02d0066254a4c5c933131308644c3c5af130b16c42c0498380e6005a4c0c387086214324bfc4b50f5525f62f3857b043125ee1ba836d0f6614e43d6497986fe0e8a4bbc5df0bb925d61c881eb011e02b24b9c4b10f6525c64a8893292df080428e496d89f2130429881f10a3914e619e853892d701c4041496989fe0e644a6c94d0bb90fe626083f9077613dc227851a92cf03143804965894e12b41dd49638b62154229cc37d0a720e8a4b0c5af0b6217524afc21912bb15242f3857a92b701d42658196927f01c449f4381866a0e1417d423d870208f417d495989f2255e265851c8b930f2420345c7864602122dec4ef0a1516ee1a0840309cd15be1c5850a81c3033c070456582ae110a1eec46107b9158619a83248a8717642a1455f8b92172c2de44258b8e17642dc44118ace172c2af43dd88220f7421283ab0b76175c2da45098a120d64288424b8462092a2adc4f5092514f629e855a8aaf155c2eb85608ac7158c2eb856e8a8315742a043db8462008c1ed82468abb175c2ae45598ab217642b2455592a602922a2c5a50a89111e1c282fc888b172c2aa43af888a0ebc22349178bce1522486c4f910392416482890d041e245a2c6c491079612ea207c21d0ba2174c2bf440d8b8616321d6c33b05ae0e82139c40f075a1032059c091016509b6139831504d925561a1808492a7024c04a801692a316a44a7c5df0b2d25362ef85a88a2f0c9428b83689297095413e82bd0541252609181dc928f13e428f439f85960dec1cf485584fa0a320ecc85510b6040c42e40878716029a03fc087063201fa0ebc1d906ce075a4a2c42b128710dc1dd4941885a10e41dd493f813202d249ec03f04dd24ee05d8930927307b4497493786460c5c01f8935837a0212499c38d06520db41cc4931812202d2497c06d0159) (q (ReplayFast.packedGroup 6 0x21ea228c38d08a10fe629683f8873b0b0c4394175867224d2057c391015d05ce1c6839c824303540b940ef81aa05d2068c0d101dd047e069811e81bf034c09040cf819e037a14cc38f05310bde17382f685e70b9c179439b871a0e6a055c391015502c61c880b0852f0e3c14b429b871e0a6a2a3c5d90a8d161e2e985868b43174c2e8459d8bbe16722c7c5df0b1d0d562f383548ae3179c2b843ab8bae16d41d5459f8b6e0eaa1aac5a106a916762d183548627167c18945878b3a0c4a129c58704a50e561c683948f6301b4056c39101590e5e1c68396816b024405d80710169124e1c8893881870d0c061438189de1eca177c2e90701090e1188242849308c412442ed85da124a031c2ef00c503b606b80ec81eb036407a430185d20c0217dc2e905f50bfe17482fe848b08c412242478462091a092c0db024905fe06e817e85970cec16547a189de1ec20f9c1f30f4115462628550873f0cec1cf497f80420a3a17ec337070a0ba417e497d8712027a4b7c2b90846249a25ac0ab06a20a6217ec4b505f925a613e829092cf0e2c25884ef0a4a142a1bcc20906f11446288850d085310a42c24511885e12dc288495f810601fc191802b09ce0f9c132437b8ae6152a165c37b05960e82272c4e509d212a41fc495d89f225ba1ccc38d0731256e0d184bf09ad1526183854892b30d9c287458b8ba6162a061c071018600ec04045cb8a4e13bc10145678b96159a4abc96109b5252e103852284eb107c13a44ad84aa0b142564931834612fc26d47af86721eba497c20912ad0bd617382f486d70e441b54549872208742bd857f0bce174c2a485d1015a230618884da911710642c248858a92179c2e684da8b4b067c0a9821c8a7f0ae415d82b30fbe1f744a587e0800b00142d2853e8f3f07f43cf470189e61c023d7c4b90f5d1c0610087b283f307e43804883897a12fc19280750f8d21ce12a88768b23179c2c8423d85d208f23d9c5270b87115428f45c18b8617023d8c525098214723d7c2e907060bf20ecc8c1022207623d6c47b09c51eae1c888848bbb06b44ad40a3814617723d3c9770af91e9629a84d68f470fb41314223899607f44ac81a989f205960b285228133259c04c416588aa14ea051c5df0b9d02660518099035207cc0b282228f43132c31f479f812e05dc3c4c4f903b51c06279897e8c7f14ac4c3463d86b20d6c0ed45b183be086209cc1fd12b10266051863d0c7e06b404c807f012a024c09c87008b5f01d40d6808281330264050436b815a257410e40998f46028c04c87b106b20d6c1b5837f070a0e2c3d687ab0f6624cc24e85a90bbe17744cc89910f41165e0bb81ad030d14d64a785ce827300cc0168016816f0e34198837112d1028e05b813901461eb41bf80b7067e14d41d140a38f5e1e241c880a30f6602643d8833106e20e642d385e70a92165c05083910f3e022404b89888b2f1e7c05187b30f5e1e2404c87b106620e441b883990b5e16c42ea85a90bbe165c25f838507121eac3d382e7093a0bcc26b8239033a1e9403f803b0e011ebe05b80bf0f5e1eb41bf88730a6a0c641d147af812202dc05f80a101321ec4198838d01461ecc1b883990b5e16c42ea85a90bbe165c05b80bf0f3e12fc1c283890f561e9c173849d05e6135c11c819d0f4a01c41a180828ae7177c2b947a985ce08e417945698bce15a22dec3850141028e05b8139016e0e2c29584ef03ee1e2405180b70f3e025c3d081ef03ea222a2cdc09705b516562f3859b0625161626284c9077507de05f81f689bf10641e8844283ef21cc0fb83230a390b460f682d108dd111e1c585bc83630ba422340b792ce1e7c3d180b70f1207b41c880990f6206842c287b30362022404b89390f420b462a481df12f906c604c858509be1eb419f837f0f3e1e8c05b878907421ecc16887b1034212fc0d884d706661e9416b8700836307b4036839101321ec40d084bf0b9a173c2f385df0a9215a42ee892f08de064c1a587a102e206c410081da8b0b137c3d6833f12bd137e3cf87a3016e1e240f6806d072202643d881a1097e0cc443d821909be1ecc1b881df07321e842d780970b6202842ea838509ae12743d544df8f3e1e8c05b878903da02643d881a1072201b4198887b043a12fc1c584df0a4e1ebc0508089127215242f385cd0b4e136c238839c8b07025c05044df871606841c88331097e0b6c04483671272142c2a484950bce173426b41ff8b0a160a05bc7a3016e07fc3d6435f8b5e077c44141ff81321ec4198838d00e224c40f380910f3e1e8c0d081ff0f420b6c3d9837103be137a16dc38b01410b4604c87b1092a12741af42c78b86165205bc79f01321ec40d0870106fe024404c87b10f3e12fc1d687a5016e0cfc1d040b781321ec419982a905b60b1c16887af0f521e9c1f6838f049e09dc26d85cd0bce164414c804d041602da4c4c7a103de24ba4c3c4ef0a39261625c83830a1525e60dc807e92bf14a449fc37d074524ee1f684da82cb05943804395865e0aec1ca435f86be1eaa444c2c9054911462bd85810bce16c42a485af08a202b22b5c5d30ad5221e211892c90ff0e2c43f488592be02b2441c985043121fe279850a90f715ec2c085e70b6215242d780ad06960e620ffc07103fe24ea0a5c1ff127d026604c84c102961e8c29881c110f3) (ReplayFast.packedGroup 6 0x1e8421985c90a16060421c843d0972147c20c8009049613ec1068001000622f445c88b71136007445d400382e2075c286800311be06441d481c9114a03e432086431281000e0b881d711ba23642b3400182e2075c0f9863f098a132429584ef0716143436783a70f4210cc2e4850b030210e421e84b90a3e1064004824b09f6083400189b30002037e06f88b2800313ec07081cd000222d41d440e193662422001c0e10005073e0e681cf1195038646788a100030f0c000400391a22334001889e81bf241c4898003878e00060e681e1000615dc2ba84450aba038400080de9367073c2b3c191075319dc33c8940874f036407a800f1281000e1d483a7039a07842bb84450ace038400180ee8d9f06dc0b38224803b07240f083c3003a15dc22280e0830304ac0c0822485630ac436786bb05721ac2367c2bb056a1b22158c6db0d6e0ac436749b1802616120b6c52b02da06dc11248db839e072446d48d99362073c0e488d89363241c0e688dc935f068c4ab49a78636101a29cc53909b522d645a81911141255e19883ef12ae0e624d2c1ef11f90026004800b0b0908a605f8228933b147c29084c909ed25a61b78396928f0dbc15c83969287008c17d4935812e0292445c5850776116c28d45e786620aec2f3893a85130a242d4435b86e20e5a152c123025d0a8e15282a306420d9405c423d866a08f2053c3e709b5027604e835b014d222627684fe90f70c64190826e8fbb1f743d843d787ae09ba43ac41912850a6e13b829a90ab10cc28647eb86c6147a3d2c49d0f491fa621184ed0a011e963d282f2879707d429042f786e60bda144c58f05110c6e1e5831a8fcb0af4147478989ae14e64b0839688630dfc29c438783da01b42d1821885df025c3c4424184820bba146c38708620a323f1c49d09ad111e1a083ff04d10c6e1e4850883e3016415341dd888e0e2c29584ef0a1a0f4404b81f1128e077431f841901b60c6c2c287e1846a0da23efc36d072d1f762ad89328f8f13dc28d47ad926607bc04785a7122e1ec238bc44709de14ac1c5850d07a218fc445851e888f14ac2234007800e24d2330c38906d1197e0af82248b6b13b41aa402d805a269c1bf80a68a7f06f403f402d805a269c29bc385014d141e27c85228a07095414f442f8b42162c2ef4429884626741424265818a00ec03f4263885e10a2122c27706a9050e12785d680a30db419482b5047221ea017c24907a60a42016c0510fba1f943f1836d0652269c01787df056a08e41cb85a90b56253c2d0858b05e600b43f487c700fe00ac13283f309a2026401a824510e900b63f180510fba00bc3ef82390fca0db419482b5072e16a44a782f3092a1fac01683450a6e13bc260851b0f5a140a017c7eb005a01443ee87e508620e1c01782a9055e25a43f0402f8fd60e1c0168431134e01443ee87e50fc60db419483970b5216ac4a785a10b16215417982370e2e1f8412781430fd216d403f802b04c60fcc04c8035005e14fa0a1c65f0cc2050c28348558fd60e1c0168431134e12544ac82da8f8f06f40d680990f8e0fcc4984507870e10c429b84ef0a0d1fae01680510fba1f943f1836d06521fac44487df056a08e41cb85a9129e21541794889934e0e2405348558cbe198424e87e90fcf0d140e084e48e2f0afc42a44818902148a2dac19d09ba135c1f984bf013206cc3e344e589821392019c457111100b638b87e50fc601443ee87e70b6a1fa4019836d072a16ac2c583ed134e0aec194802d00fd00ce1b683950b561684194819d035a2692016c65f0cc200ac019802d04ca254c11c897d0fbd26b60e289ab807201fa0b0c03902c1267e29284ef131b130428d45b58fca01443ee87e70576269c3f1836d072a16a44a783290b56162c2da82390fbe263438b45b585e612540e085b4931b197c330897d131a267a4d4c315064202124d2c93b097e1f1a29fc65f0cc22692028c7e500a214fc01d87168b1b060c2c6818a93470b1c2d64883855a175a29fc53f134e021a29fc7e30fd6269c1a1836d0652220c15489a30fd214fc1cb488386860204190836d065209c41ff87e9093a0d0c03f8081033a0c74190888304d6135c11b8534934f031438b453f8b52253c1ff81c10a7d01463f287e300a21c5a4d2c95305b526860f78989811e1ec24b2c25505c114fe4c4895480a31f9c1a180c5007601444d087e91346021c3f5409f88b611644b24051818a197c33082b30a7e0ae43f087df00a2027a4d1c49d06da0ca41cb85ab0b42020403f831d0642067444184d6934300ec062899f838201fa4cbc31f054d0e862778527132d0b5616a837f06760e824cec34f09f926261a08321064609bc4c484e687f713bc1fd499b8622135a176c4c702f20bb24cbc4cb040e14720fcc09703f126562c2851a93230954150498f8472257a4c4c495046e0bca4c3c4950a1d257e1b6849d126625464a882f2813f0e24160809f047e254a49cc453054524d61c4855490f70bd44a785a9072d05860b0805a848f0f5c12345358a6a0bca002c0050b3d21ce078819a8bbf177c26947b387da09922f3c96102e5177e186825e8bb313bc28d45d784ee0a5a1e6c3cd0485174e07380e50495174612a82688043008417d402980520c922dbc495083e13f22dac34512bd139629684e4896b0e3c25a45a3871a))) (q (ReplayFast.packedGroup 6 0x16ac2d085a7122e12fc13f801d0992135c26987c1107206741f381e102f60f6c01a811902ea04a44d0890c84cb05641a1826504e3125424e81b110710996267815909f614ec41d836f0f2209fc1c682e9070a0d0c25f883b06620e642d385ab122e16844d0895b09ae134c40e87c1033a0f9c04b84f9126e00fc4d4826504e20da428d829d05c10e36036836f10720b9c1a184bf06620e341cc82530b4e16ac11b85950b4209344ad84d30f820f9c49e4447818e25e2140c977129e0ddc196849d05e60a0422344c9856a08e44a88396898b0ddc198839905ce094c24e85a912ee169c1c88377011e13b41aa8281850213f2257c3851269124606b818288ff0ce40d840038716000c287847b86ce029223cc41f130d10e604781eb0a920daa216c37f0a5213bc286856f085a10e4255888a86d7023c0f5836a888b080427c824b812e252208dc87b0ba6046a123c32d088905ee0f08339048e06c2031c17b00de018a0ccc3590495036606e80d903310b6601d82d9044906a610081a912b902061d1834303c2099c040444785ce0dcc2ce430589aa0c1426e44458a6a1372221c08f0b6910ce10384cb00ea06cc439441d837a26aa20dc18b030612440bf441982a602621fec6230c4a005a1fdc1eb03da1c9a1eec6390c76005a1e8c03f0a7d0c5e49f831707f50f2602b82c513210f1e1bb82390f4900760d1801c82ab03fc0aa43c3897e26ba1dec32f131d0eb6197893a84a70ca44af422d845a094a1adc37f06b503b606480ec82fb05f42a843a9812202ec05043a7872a0aec2d685c108f10e8e174856087070abc127829686fb245c1c884ed12ea023c185835486b703341d6433f817625aa19dc18b0306124425d42fb84620e1417d414d84ee053219bc2eb04660d1426083248637077c3f442f990de083c108886a800307d400040cb8196027216ac2d50ce90b661d983b1081608a420342d3846208d41c482d3051d0b5e19b82fe85ab1994211866e859f0e241314269893a24b20f0c38503c100f6118823307660ec419d82d704d209ac01e84068587127449541c383861304298815e851b0b3c0eb4263846208d4149424b86ce0282070c0e10db508a616c81d6844b08c4119834304dd088617582330373132c0dc41f7871608d4175809709e60da20f2c2a9039a07940fb82ad056a1aca0fbc6c1055e1ac20f2c231046a0a320f0c33905f50776277823505d60e2c048836883af08c4119803b068609aa0e7c235046621da0e6c2310466111a0e4c34505d608cc26181b980ea0c920dbc6a304721a9a0b3c52d1319044e16185d081db0dfc0b3401f879e044c00f80ec83231044090418583ca01242a285788303011c08f416d8a7a03420b5c3290fbd059e19f83a282bf0d142744155804a0f840aa855701a10566063809c829b093c157829882771b14361801682530c8c28d814d0a39049e19b8383095e0be2092c0c905a904261e483d109c5041e19782af072d03e6197835a81ef0cbc0b940e7877a0f7206fc303061e0e5c2ad80ac803b12fc1f984d880130ff4273400388360f540948442800314ac093800100061c5c27783b5076214ac28f81b9044a11fc0ac8442800313bc29580030e2e18fc1d8851f087a00040ee8124800310f400187170c7e005426281f3000207740bf400180061c5c000852b03ae197446b88f9039623f2001c52b09de147c00184550011000e06d80d7025a18fc264852b0f42059c0b589a70005002600e866d0f4219c4000863f099214ac4d3809907de002200ec0dd000214ac47e80db01ba075c32d81f30cb214ac0f7861f02be08a2001c0010012036c06e81d709de14ac0f98003003a190432281f7134a186a00ec0d701b2037408380ff1139000e00080db01ba075c06b80df003a229c455800302b2196a06fc0db01ba075c00086450132039c06f815911c9039e06e80010a5623f206fc0db01ba072c0ac88d2803b002406c80dd01f204240dc88c28013036c06e81d701ae036445788c511ee23ec46a81cb0cb6191407b815911cd000e45681cb1145000629584ef0a3e0024001813b003a05c4277852b0a3e00040c08419130a000c09d81d708fe18fc26484c5097a1e840e687db0fa61f543ec844306e612dc1ea850b030a0df40ce81b70fae255c04c401d827e073c45c81c9116d002629584ef000205c431f851f03e6002400e850d0a1218f425b812508b2064446d86770cf2161200ec63f099214ac277851f0f4200740f081b70cbd007629584ef0a3e10640048191000205c431f84c9098a07cc00e81b702da0894073813b03ae110c46d86770cf221d200ec63f000214ac277851f001206440b887a103e6007409d81d701be23643e240df8322236c3da86770cf2200413183ef0ffd002600480df0301078623d85c881bf14ac277851f09f60834001813b03c20c6c1ea83d301be23720f0c63f0a5613bc28f841902e2075c00084c9098a1e8423f8443039a23640af85c8839b196c32e8874824b036c20e89b102490606295812789de25ea004c52b09de25ec277852b0a3e000400e84190c7e057c0048099020603e4458822110d1039e07384b70309038636e83ed0d6d0076295800280130f5400480ec800314ac277838b0a1a0004093800383720892000c1f30c7e1314264852b09de0e2c28686cf074e) (q (ReplayFast.packedGroup 6 0x164444142138b4e16ac48b85a1118202b202fc2ed128a143a02dc05b00be01341548298841f083c109886c88ef245c4ba443987de054c23b442985f221f20a0c1410a4500ce02b8032884b093c155826082d3038c0b48136854b038c15244138baa25cc200441187120d944bf895287eb20144d0881686f70dec0e943eb865a1f8a10bc49d042d028e1bb842881370cb41ba849d07c6028c4cc40638136018a017c02f051d0f56252842507e90ade10381650bba13ac0b881d0852b0dd4077c49d1331034614a82188117011c19883a30b6607fc2d585a10b4e15a448b84bf034207b403683cd07a6124c0ca84db043a02c424b808b004a0f8407f80ef0ab20342023c3d5008d00161f5800482cb132c1038164808f0cc41d185a912ee169c2b8891706e2023c0f581df09da26641be897503a602bc0e88501092e104c0348047056e0482207c5130159050e1558142881b089c21740f181e2132c103819a88030cc41d143d786ea26621eac1a105a10f3625f806d032615b44b9896307990f4e1f185cd0baa245c4b983cd89260d2c1cc43c7886a0a421d1c37107310e1e1b883310f110dae22a842e86770c1c4cd4295852a1eaa182c45d085d0ade208811e82ab12fc0d081ed00da065426d821d02aa02c214ac57f060e11ea10bc2b7042d09ae19881a1070d099e0d281a10f710966222871c804f009c120c0c90139085e1b9823907da0f1a0fec32d06e60bca0d9c4ef05d105ee217817585da062c28783d5044d046e1a1803f037a038c4d4833b031616341eb40a783660782010c385067205ec010808480cb132c0fe8506804f056413f85090ea6183c3088065004e13bc0ba8775065a085c39881a103da0ba43be80a70e1e054c1f7840f1261029e3ba832d007e06f44aa80a7081a1d0a053c06d034212fc4d0836b0a9a05442d080a70235085e01384ef00ca1424308860f02b21d4c174879f09e61df43a1870f0363054c1f781a5087105d63d7802782b214243a9878106ee05d43ba849d004e1c3c0d8873103da01b410b8743088a1c7a0d8c1590a121d4c013870f034a1e040ba8775093a0ddc3cf84c50e85009e284878102ea1dd424e832d05ce0ddc032834304b205643a9839104fe00fc2198731097e06840f6806d09ae1e942e685cf046e15a42ca894f032a064c126826b04de10041708295004d05d6284878106ee01941a181590ea607841c281b1092a05d438781b30e6207b403684e3042f12fc0d281df1332176c2f085e50ad216840ff8195060a03fc10b41b380ea132c0d683a304ce25520bac06504820e1428486110c1e00fc0ba80730aa9019628486110c1e05643a9827f099e1d840d9838b09de0f3438781a507e61ebc3ba823900ca1254174850f0efa0b9413982b7123a090e1e98242881b0e2c49a43cd836613bc28487610c22183c0ac875304fe1ebc3ba823908661cc40d081bd05d21df417283ed056e240c1e68900878f0ccc20641b38a121d840ac87530f0206cc38781a507e60f1c3ba849d00c90f1e3b08333070a0ce40d884950a5613720d9c5090f021d8419981590ea606cc3ba8433078e1cc20d9c5090ec20ccc0ac875304fe0e1419c81b102f6125401081b30e6212fc0d084d70a57173c4bb84e909c506ce03a81b30109144606285368a13031404e44f380ea00fc0d9895489d30ddc4cc44e3926a1d0a26cc33306e608e417984d104bd10361798599129e10342e785de89ab0fbc18244c583be07ac4cc87a70431129e2e6891709250f1e25f81a1078d11ee2d0899a839712540e5444389de17fc30082e90ea910be265894a880f132c10384a687c712fc0d084d687b7068403687aa85d30e2c174438d8a1e0bb44a04309861a0a5a180c35908f50bde07e821c85d3149c28885ca851712dc255822682cb059428e4287888a00b2140c4ef0a4e2152138c2770b220d5418485d6848f0ec41d9840684770ec41d98404845b0e4404784ed05010356049817e81a7034c06a81d48397038c0c54177870a0292096c28706920a2a094c0e30259046622e82e081870e4422140bf865a0ccc41f4081855a25a2032c3f306e608e41234061870a0c02013c2e705ee0bcc2ca80610476009c1f180650a8e08b201ac4950991007615a872a8007000c00e883b016a0dbc0408209101a12fc19883970b56168405d809105b620f401a84d712b606743e0833f07a20ce441784c91071020615a882f01861d5200ec0bf0139000e0ac883b0f22007441e838b010209c408c84950252056441d801d107a0e2c3c8808104e2046424a833106de20bc15a83970b56162c13f8239035a02740c58187018a0f6c0bb82e5103a000c4858901011e238426881cb053b037c12f411986620dbc41782b5072e16ac03a827f099220e408c81e084e3056441d8791003a20f4138808084db09bc4b2826c84e30d0c03a838b0d561aa40d6808504cb00dc0188554825311fc41c4081901a0cc41b783990b4e245c4d0881d0252166a00ec15910760cc41b7879104fe133c27d853b006a00744068075010220bc15a84c9072e20e42d581e1070a046619c817b046e0084217808507e606cc3e0408180ea132c08c8081025303143aa4119827220742628838803b056401a84cf09f614ec41d879104ca007201ac49d04e20ce441c401d86620dbc41782b5072e) (ReplayFast.packedGroup 6 0xdbc1cc85ab0b4216a44a785a70b22245c3d784ef072604dc0a780a501120254049830d02ba000c0218051092a039408d81bd02da029a072c3c30e51029e0de803f03162554072898280a30cc41c9824909a608dc0aa40438726000c15c833106de0e642d38917029e16ac2c585a90b1e0e2c27d83f505ca0fb405382390992014400c825f092a0c3c28780ab083e090c096890b008606120aec45f088505561a183e707de09b401f811a829f206c4d0880a808f1ebc27786a30d4220cc49985a7122e011c217828b035a05d209bc68d134219f208dc7bb13421eda01ac36f09de149c26284f3006a15ba08cc1fd1202134448e40a784721eca045c34310f60212010c0c50041011e40c89a1100d00960ce819680430e4c063805f0662133c010808f004a07ac023853b01160dbc1cc85a7122e15c44ba8067014e06b42658207056e14840cd88ff027e0852053c33106de0e642d389171342071c09b4047804a011c0f5808f038e0cc41c8845501160dbc1cc85a7122e15c44d08975015e0c2c026813706d6101c10384eb06c617741aa817104ee075408e814f0916057449c87ee8117011c3b8402586620e4c0aa85a9004a000c3a6875912ee0dc4276822d084613f424a847f0ea1009619881550b4e245c4d080a70e510086063805f0236065401080250f3e1d22012c08b105a0094401408b888a0804177817104b900860ca84cf072614ec19883a3011616ac2d08021023206b426582070f3e148422e82e1120a0ae43a24119811604dc22281190f9d00860d484330f3e00843df8829104e127410141a98ff611143e54195899e0e4c29d833102aa000c2d4897704a60dc40d4823f084604640b2819509d613f2129c287103d08fe19881550b5616842d489770b1e169c48b83930006133c29d839106e206a415c8423023206543fb84fd014601b425f852b06a60d3411b87bb0f6216540f0825309b904661c984f9088a08041d7851f023225ba0d4c2871031046e063805f023606a4053c30106d500860d68075014e00820d4c1a90e92022c09b41a9899e0e4c0d4844504020bbc2578171047e09763e88331034207b41e6423f81161f2c19883a30b56168425e87cd093a0ef426b87c9034a24dc04c411b818e046c3cf87388237031c02f823f066205542d585a1099e096c40f81951032206c3fb83710992256c40b87bb023600b212dc0c7050d08fe257873882ab0e8c1cc836f106d04d6159877280bf031402f40ad887a04d202fc155047e02b41c981ad099601d406c84ef0712081c217845908ba0e942ee845b06ca05e402f823104420a3c1a182e280bf0eec25b805e849b0bac3f04215842a23aa11fc4e302ab02b406384cf07260552101c1a509a9078e1f68472832b125424e847f103505b606e8490806300c44aa41558a7a0592061c43d0a1d02b605680c301630554012c1a1066201b40f685a3043a09ac04584bf02a600941cc8173069611c44428492804b12fc03685a70b56245c2b485a1134202c40ca84db03c600941f0816d0aed055619883d3034207b41e6848f00da168c10e808b097e0e440aa8399126605cc1a58347092615342d0856b0b0e136c0ca825d077e0f7c07f83d482ab169c2d589170ad216840aa40c3815a030c06380c50406099c11f89330ea108fe1018267097e01b41c483310722169c2d589170b42268429583e50f761a34345881b037a0b9c2ca824d04a61d6412d83e707da205c1a1803f12aa09bc039823f0aa9096e26984950a9200b2129c24d0662127412984d3046e096c1f38817068624f2133c3310f5e08f413383a308f620c2133c47f092a08f425f83890b4e16ac48b85a11342134c1f68935102d080e1c4833104ce20e4101893284cf0e243d7883d0746080e2d38917126a144a056c0c50159062625c854882c713b41b883a3129a1402056c3e502c61ebc101871307120cc421e8549074a151c24a84ab01120d940498231046e05fc14882a902e6169c2d485ab122e253c2d08189015a0cec0ce818301c6099c124c36d05e506260f586770ffa0db40c4420382c6031c3d783310cfa19ec405836d126616a44a782030a9206241d24203818e00b20c4c4ef092a12ac25b82f3044e08dc2a3842b0a0a26520b1c0c707ca1ca409bc737008e1c9a061c4e3018a031c06184bf0e6e12fc18884bd07120cc41d185a7122e04dc02381630f8a10d41d2808906ca0d9c05682910406079c2404163897a133c1c981a8826f12fc39440c3818e0e2419880c30eb21cdc0d081ed07a60f3424a817108fe06243928435074a03ac07483650a8e0a4416682488187031c1f280c3008e022c39340c386620e8c2d389170186268439c40c386620e8c2d489770b4e0dc41c487f709da04dc40582e704a61274061823704ea13f209bc4ed06620e8c2d585a10b5225dc1b8847f047a125440284d309fa0fcc20f87b7005a038c0b181368aa300fc4aa45478712151a2a4c389087a25641d2454786ca0a4a29ec3670749104620880a48a6b1274269450384fa0af4281452b87de24c2289c80d13422072186c4bd06220c3425f80ad100e079c291844908ba220c40444f389de1a7c34e82e889c713bc293898089bb206c0f7880a898b13bc35386a505d1000e0018834894b08e4363449788a2086a23dc2bb02e503de12780f70b4e)))) (q (q (ReplayFast.packedGroup 6 0x1b5c01286c5133e0a3422483830d69041e19b806704660bac1a281b909820dc40ef84ed099e0e3c118800b002a004c007828107fa07a408385a70b5216cc2b8859112ee07fc28089990436086424a819d033e21e430e852d00c2071431a86310c5a11941738329049e0e0c2ca8351031e0742083c371020e0e6c31682a903ae17c2140c37103be13b40f5808f12ea152c48b857312ee169c23181d103a614044cc89330736123c20a83c5055a128c2af8426839b09b408386bf07360aa415981cd03ae1e120f2c071066d073613682af055207940e686be84fb0acc369427b811e1f7213cc6130236181a126c4f906fe025c126427592ee0f5a136c5090c1109ae11881e084cf0cac1f6853480b7093c17382390b2a0c4c2c482c700b50996294839e843f12ac10f425d819a027212dc5090e4909661c283a8848b000c44b42438a5a101a02dc4250056016a0d5c0910355008627d8020847f12fc0d0841307d5016e127827700b508be1c5828082ab06840aa421f89e20bb208cc7eb0231084e1a281c10109027e04f899e841b000c04e405380a602ca0d5c0bb05b5069e05d824482bb031420e41478a121cca09fc003004d047e12d848c8097012c2a0811e827b0a14230825e824301c405940f183d607b43da402980e600a203ec1a70ac6048203cc07d00f20c92075c0bd0139034e15c839a80bf017c2f14025804a05643a84025804a183430584ef01a61de4292823f1319034e069872f04821dd4058822e81a70094306860b0e3a0e2c002402582ba1ddc12087750ef60dc412c874101e213b40ef84cb040e1c7406985a90b6625dc0ff811b0ed2009437b860d0c1603ac0ce81ab043e054c38640eb80ee081c265813d032e066c22c845b02f2051c09f80eb077500962d38917011e07ac4ba8067004904f610384cb0a4601dc05c819b01e6051409e80eb09ed034e1cd839501a60ae43af845d0a061da20aec15d04261bdc04882410ef6083412c874101e205941ac80a4842709043ba824302bb11540ae4181898214bc4ae415d8a5a0604103852d098217643bd815d04261d0212dc3f909ea059a109c0ed01e31cbc3ba825b042605540d080f10ef1084e1b8860d0c1615ec2c0891712e626841d184010dee0c9c3bc84e504261dda12dc7750e5e06740aa858112e610040e0877884270e6c06982a9042507160e285ba81e303b43ba83450c1a182c3f3896703820cfc3bb877b0dee0dc412d872f00ea1e7c3a0808f03d6077c228821b02a603c212dc1c1068a0cfc37b89670ef6183430587e70eee03b43ba81ed04b21d04129c9a109da077c48b846281e303c43864249840e1e82076c52f01d9091603881c11325090e3bc8021804202720fdc1fb016908fe04f856e845f1bdc10ac20b016904b6060812c826314a407640eb81d610ec098417b855a25a40bd85a6841f10a417c820f10e10606260852082eb10540c04121891e048205cc07702ea0d9c05c42138416117402c82a2816702f40594205840a02d20fec3310a71075613b82ad08460a241cd41cb86620fb41ca896109a5071e0e388f108ce23ba0e3c46b08d224920dbc38904fa0afc1e341a989de149c49740258b4e16cc2b881ff03a208640b88024832b0cc40b941858b7e17142c88973073605cc1a48303052d05ee1c7836f048905d6265852282bb13e428d415583d216c2057c08f03d602ba061c3890185053e01b82e2826f13dc206413586e20e6a096c529062d010e0fa804282470ca412440bf866202fa08dc377063504664cb852081cb08043d040d98982022a069c39b126604d2053c45d0115025621a829281170804283406b8246056c099405f92e60e8a023c37106da213a021c5330b8500d624d84a10b3d006601f808a80070314001400589de10bc145845b0719000e010804300060e2c02f80050686006403a81ad044205b41328954803300143d784ef003202c439785f90bf624cc17485a70e66245c4ba8067003a06c4381401d837a154200cc0b10e4d0016277838b066200641b783990b4e16a42d589170ae2163c4a7858b006a023c0f58975061e01ac034801d012a001405381a507e6084a002c2b506de0cc411c84c9008e12641a7822f04f209ec0698004814f1ebc219870c812b06b40b684ef0c0a0ba43b1843303621c2200ec33100320dbc1cc85a7122e00d44ba8311061e16ac2c585a9129e02c43d784ef003a1cbc2fc85fb0e560ba426c85e70e6500d6198801906de0e642d5858b0b52253c2c780b10f5e13bc1c580350e4e06b40b687410bfa1cec17482b504721d1402383ed06a20a7201ac33106de0e642d3859109de079c1fd84cb0a46112439d814308ba1cfa00cc7af09de0cc400c8035035a05b439e808f0ed2181c3ad893305d2169c2d5876d122e16841f6871b12ea084c18881a509a6072c385401983d61cf2002c36d0662092417a826104be127c00c8004808f07f423c82848087000c062879f01621114389403581621cb2001c0c700420e2c02f833104b603143d780470086132c03a81ad01b200d4001834312aa088413240038726000c15c833106de0e642d4894f099e0b9404a82310d4e08ec34f81b702310256277838b02f613bc145842e806b06b4265807501b21ebc277803505d201461a1822080870cc4063805f00420e2c12d80c5008e) (q (ReplayFast.packedGroup 6 0xe431380d90c6a09b431780390c4e112407280b7055a08c411980f7030a18b4239834101970f9c01d826e817b014c04a845502ce03140cc40b98d221a3c19781430b22071205bc62f084618ea059c4450cc9025601c85fd088a17da033c05300ee019c043c0390bf90206224818e80cf01dc01c826d00ce032c346406785a61a5c146868f055e08c40f0869302d616cc0ff85a70b22245c062824f039219e40f283370c4e019c0f684b50b4a01340b0864680ef13e411a82eb012e1982029c0390d32111433940518da61274371403d893a1afa01cc15900a2020403b8053007208240838087004e02cc01e85fb03420b4404a40b38c220a343634095807a181c1328618810f020403b8039020e021c343803d0bf5021e08382090072014c03b8081012a021c319803d0be1021e043857d12ee02cc30880c103ba0b2c13c8618816700f414686c703ba046c36f40958c2600f436d408782aa021c048803d017a0b6c36f40878c22186409685f0810301dc029826d066201440438081042a05cc2d385f1122e26842fd40878072041c01d80c50a7e0b62028c05100710206159861280ef09b4104803900a601dc04a8081046202cc0d4861909da077c05b8495093a021c01240b38412014c04a826d007201dc04080b30042186411785f681670254104805304da00e403b85f101030b4c1bc820d0c5e0cc41b780810b5225dc1d0863b01de08943184095812a00e203bc03900ee025609282290c21021e19a82fe80ef014c01c82090462078411485fb00ee16044b98933004901de012815500b617c40ee861880bb0d0c0dc4053820e0824029826d0072089436a834300ba1b84114861480bb1b7411a82eb04660acc0b585a912ee0884344805b0c6e07740488071016a1b9428b811b07121b2a02dc1e904f5014e083803906b6185201cc26b0071011e31980270d8d00e6120805300ee0ac416e804700b602fc083823b046200e435d86db0da61b241b682390992247426883f3120206f432940398482014c03b82b105ba0824023805b017e041c11d84ef00721124043823107da247404a80b3128e08e42d585a1085e017434240b380160054009800f027605ac21785ab0d06168402ec4bf03420eb201cc10700ba0ac416e80bf047609b4118800b002a004c007803907da24744918515122a07a404a80b302761a0c0b585ad0b8210cc21c864c8167251c4d18142812b1294368403985620b7413686b70d6a1ac40b585a70b220a6c02686b70d6a05ac2d685c10cc610e43258157087200e4325405d85620b7411d826d124a03841f683ef0d6a1ac4325816b0b4e164404a829b0cc601340ab80398c0a00e402e4095924a0ed41d88461038e159449340878d6e0774106862c80ef011c0ee804700b601dc10682cf087a188203bc04704820734167405b820e016a030c2b302d616ac2c585a90b1e0db4197824f04ee08e409e80f680b718540628086808f0904083805304760824136822b0a7609ac03080770dba17ac35e80470dca1b5415980f909da077c2d4897713321404250849b084219cc02d83f107d211b432a83ab01c6154c0678157115101de1db83b10482041c029853b04d612ec11d807701c21b7c16186d080ef0edc1d8824104da041c10480530a7609ac03084bb047608c403b86bf0dae0fb448f892b05e2219a03bc26d020e082402982410a7609ac03082b3017e08ec0ef8371072e16a44bb8999093a1ad41f6890e80c31aec37086db0dc61b4c157816b093a09d42d4405b83be243a029c2410412041c02986bd0d6e083431681070d7a077435f81df09da08c405b8495093a018435a405380a6016c136832f0102169c2c8814d009a245c1b782770412041c04a80b900ee1a240f48121131218da03bc1270c6e01dc059412786fa0e8437240b9865e02042d38591029a0134090832f0102169c2c881430892053402685b303fe16a44bb809d027e02e431d822f0c4102e61b784ed03be13fc1de8155092a02e204ac05300b609b413f8209020e0b7c19780810b5225dc1b780950c3213b40ef84ff0c2a125430c8231093a018401240b98462049c05c816f80c218c2093c23100c21a1204ac615055e077429382450be1016e13680530412041c02d860704da041c104805300b602542fb405b855e0b4c36581270d9a13b40ef837101f216a44bb805b09fd049e0ca85a7122e07741c083a10c5e079c4c4868280b7125411886cb093a0184362405380a6049c3634053820e09b430883b30762014c20586510dba0fcc1558333049e0bac119805b0b2616842c5893104be1a1c11c816f0da1016e36e83f3055609dc1278299009a009c31980bd0166226444a848b00b505be19c81b880a705bc36e80270c6602f4029805b8dba0ccc1c7831900ce01dc34384bf00b60bec3684225866a0bea10dc49d0d4d082628486008173082405c4095871208c411a809483af0ca426441cd887a19aa0e2c5a70101063e26085310795041e0ac8509020e180201fc03f08060892083c241020d049e1698610820f041c0d3812703921a1c036808f03d6259c36f81df0f56067c328815d0c21049e08382410c65041e13681e5020e049c4b3863a824f09b40f281070462130419b806712ea153c48b82c70b4e24cc0c781cd0736049c2e5827c831f08c41a4836f03c2) (ReplayFast.packedGroup 6 0x23c04c802b0e2607bc3ee87af001100ae284801f04b606ac3748715049207cc391802d005625d448b85a7011500ae18780990a1217dc00f825b04921c8c19885f5011606cc2d781ad0b561c841a1807f0b161c6401582bb0f450406292809f0a15007e00f8009070a0ea408085110dd1040600f80090132008417e85110e45007e04c89330b5225dc28485f5013a02ec06386e9005a000c39184c1068a0704067801f0e26016c0828714803f1e7c00f871481b30cc406c840081170264499840101160022070c105019f12cc067818a81970d7c1d140998482142438f401f836a0d1403a82fd0426002400f849509620f5c12d401f8316007c080408b8f5e096a043c5a30b49020e1b881df010d002600482410fe1002600480cb0f15002610687f5001200b44b681bb068a070c0638083088d002610687f50cd2199c07087cd03da259c12d80090faa26840ef84ed122e118c3f387f2801308343fa80e10f9a130433381710fe6022c0cf8099068a00240824171841a1fd433486670fcd022e04b84f9041a1fd407087cd12ce096c0f6806d0982080404580a703b611243f68171056604d42d389170ad216443d8819306a20c22070c79f0faa08343fa824904b6013c12180e082eb08c4160803482e70bf4012412d8126106a03dc12d00f502f61b680bc8237046c37c416f80061e0205cc2b90171058625f816082cf1bcc21186fa82c30db44ab4057806a015c0254155809204da0a6c4bf04cd050e071812f831616dc097404b8762012a00cc3e70031020e00f8082827b18043f3875682770e743a740e582f20392096c495031500361dc800c810716bc0414037868600da034c2b50e95017e0f5808f09da0dc419489330fba017c2d385a90936245c2b8897712ea02bc0e981d10a0201a40c88174820f127402f40f3892a2664079805e80fb0744183806900fa017a082c4c1020a12a40834119892a017a04ac1ef0129017e1b8805f11110166105845d00b20462094c863025223ca01bc1ad00ea00dc0424129850623b2079c0f30bb5049e24e80bc824b0ae43a64109862a0c7c08441218712104203bc29f00ee095c3e3404b876e08d407c804a8047008c14940cd8dce1c3c0018710809708cc0664045808a012a08fc003014103de3be80f70ea5046e013876a8217023c08541178de21bf41f686fa822b081c0a341138ede08e43b24049899a0122087c4bf0342136a029c0e300a5013e0f5804e816714b4087400989660022006c2330165001e0068006821f02dc08f40b387620edc059410d846608d4066410b83d6103a083c17d020b03e4045410388a6059a080c4c3035e139a07fc0e9030502ce059823503e200d207ec3ff022503ee0ab812881f3117401a822681ef054c38740f3860e11da077c1ed00da103a072c4c7032d03863f98433083103664b083e2819f0f3c1ec84e6819b0a9c01a40cb81d6009205ec509004902e625f81fc815308d405440b7846608d414f803480f70dcc03d40a9846602a401a40b388ae00d422740a985920a8204ac08f06f62682041c08300de106a018c0730061023627785250a19021e04781eb08a20862004c1bf001102060a485228097105c025407b86561ea203bc31f0a320a7a008c36f03ad001e0098011000d019e197847a80a7045403d8116809f023c1b881df092d0126079819a8087010c02481d9021a042c42c40498086215c45f810f1191010e021804901fa03fc43040498086216c08288e8808703ec081810110b900ee0ab82a4807312740124035808600e401d80350092009c03b86c68093093401c4043808600ec01a8049004219d2024c4450071010e0fb8039807600d401c8087013a033404e80030d2900ee10a803a807b00f435a403b809200e4313803b0e0218ea01dc26d007618cc02480530072189c27c80150016003c009804f07fa00d41988371072e16ac2d08067008618a2033c4bf046206841f183eb092a05ba029c2af0be208a4316404f8072189c01a859703ee133c11883b70762078425d4049809200d401c86270c6a133c11883b5076e0ec40f0807703ee18c421f80b70c7612ec1344049807600d401c8627099e07dc01fc1590a7500ee01c824d0c4d00d601a8053007200ec297833d086217f201dc0350302014a01ac03500721a54100803500721a5427c824b0cd500d604a80eb00ce00d401c80b30d2100d60298067012a02f4067803904da00ec06582ad06de0e6c2d981ff006a1a6c000899f0f421a3422481e7040e02e433c85a5007e191a01ac3b5076213ec21f84230bd20ab41b78277046208ac1cd81d50b4e16a42c78977050a006c040868d009e112c22680a906a6023427e8049092a151416b80350d2502a6156836f0736169c48b8493039219e2040c59109820e3c0fa85310102147448d829b09d602a413840cb80a6019c04a80bd0076130413682ad019e08c4119896d01ca022c22480d908460d1407b8185009e1a7c0658472809f108c156818508e609dc1b7839b0b52163c14283c103aa006c2d385911106094414d804f08ea03dc0a983f70b72150c02440d9888a096a01dc26d019e00e434b896d0d560ab41b7839b0b6607fc26082010116257422480f70d760d0411882eb04660ecc00781b9007600fc0a3826f0ca603d40f684e1033e231c17b885e819f))) (q (q (ReplayFast.packedGroup 6 0xe429b401180720042040c5ff002d01fe04e807f0ea617fc3778003027901fe04883a480230cc439484bf05ce1274008874b01020d5c1ce874f055a0e1c0d1807e8103160c050873901120d94276817b027501fe1e8870680ef1d5c01cc0bb01921bbc001875280331d5400c80390e9a0e243a983a9041a1bba00cc7530eb2133c3aa853b00ee125403f802506e20cc400c893280ff01dc24a87550ea61d641b88331070a078411b807f0e5212fc0e5874b047a1d3409289470b52163c4bb80a280ff025c0fd811f0ddd01de03b847f004901de267853b00ee1d543a9875906e20cc400c807f072d00662d485ab129e16841798139046e1ca425f852b029a135c26987070e96067400c407f8eaa1d4c1f2812480ef1d6424e84af004900e63ac83770846133c39c84ed007201dc06080910ea600ec2d4897709fa12740bb802480731d641bb84230e7213b422f82410ea601ac19883970b5225dc27e8537007101de377813f0ead006e1c584ef0a4a006c285403382060d8c296845301660a7c084803280770dbc0694033807600ca034c0690ea501ae3a982b90ea901963aa875305661d3a02cc0f308fd015e11b897102450026097800880ab03fc004405183120022026c5490011007e00f8008809703a4004404781c60022022c0c30011010621e8008800b037406b81c1030500060ac80050f3a06ac000400580021b640228041008a125400080091076009c4258005028e00b4415808f0312213419684a707c50016000838b00121b640024045800213bc004838b0a16030c29280448083006c428400180121424429883b0db2010417e8345034e0704260884d0f3a033c1ba84451056011c0a38075040e03940004047811e077c27689a1012a03bc2a5811d02a203dc4bb81428083214c4288041001220ec222821510561e740ef81eb011e24241ed8114808b2144013884a808702b40044041848214ea01ec0cf01ca00f2000c00102a900f600081368077000403b403580020482019c001133900be000828a800b0004002402b800206ca00fc0010859006e000809e802f00043f3401580021552009c00112a5003e0008016801b03144d6400b80da07b41948086800309ac1208001005600d411a8159008e006c00586af0d5a1a9c351849d00221a7c1ce800102b2002c357802b0d5a1a9c24e801b0d460edc1d884bb076a10fc29d88870d55002e023800b001e003400980150042007a00ac035046600cc0284013808e006c005800f001a0054015803508ae08d41ce8012802b00ac36580210c5d004e01786d500221af2007c00b008e00ac0008159006a14ec00786e10042016431a400f80560564000853b0762006c1da843f00160edc25d8035046a003c00988f5125a11b4211892b0c0e0f2411d4013801e00240158159000214ec1d8801b076a10fc00580150846004a00ac02b024e1b2a009c8f31222054c0ef801302d200ec2fe40138be601ac323400f8012002c00d83b100020ed421f83b7005612ec0ab815b048e17cc30a8607004a0fbc211849d1251002e02380010056056436b801b0d9a002c1d883b5087e14ec371800f0c3208c4021815b0251003e0008153001218640b486568017000400d86cd0bda1b5c01586e5008e00d4118822b001608d400a8013001e00341ce845707ba1afc05b813f002208e424c889311221214244888f01ce2232017c04700aa0cc405b82a9072e16ac2d085a912ee13a41f1802f00221a4c0328684805f1a3c0328680803f1274318401b803e0b3c20f827f006a08c4005823505820e24020802f0552006c02883b700560ec400084bb076610140ac853b1256011c02a8331072e16a44bb803d0d561b8c3698295126a1a5a01ec3ed0c09006e15483b1076600ac2028159000214ec02380550462012c0288331009a00f4487891f10ca006c1cb83a70b5a17040f18449008a043447181491232084410d86ae80ab00041b683710dad01460158614808f000436886df0c2200ac36e8035046a05d402386c700aa12b405486b7042e1b6a026c00107da00f2025c0010056014437040438dc60ed41d88441006a08c40ba82d50d9a248415c8239124e0b1435f40018772015c27782eb046a0e2c1b4808903ba07dc09880010012012c0218046809717c401a83b908ba012c05b842f009a0aa403f85a7122e02ac040806d0cf9020605784930cf101fe015819502d61b52029c22f0011011e01580470db900ae01583b900ad010e21e82ce808300d4118823507121f92015c09d0176031c015402d888a0022015c1c9076e00540168041005602da020c0c90012010c18080410982014c03f83b707720ec407c80810095014e1db83b9076203e40a0804a808307041a280350462002c1da83b1001e10fc07e847d090a120c243810d0116010407d814500a5010e0e0823103c200d40e4800b046a00541d983b1001e0e241d283e5036e098c147808908360af409580e301ea010420480430ca2192430e86430c9e03c43ee408b868a171c0af407f82660022016c1f702fe070425881868057117401a401f806a0afc0e74009803e096c004838b0b060e2c04c80bb018a1ba400183e50e021c8c292899f011a137c43f4009803e096c1c580990a1217dc2fa84ef03561ba4004800302021c8a004c5090e2a007c12d81ab0dd2) (ReplayFast.packedGroup 6 0x10c1c5800700120002003c0bb0482002c0664001800a1ebc012809d0176002c01c84e3048200ec0d28007000100461c58008801f0274007806f00ea0c8c190831d00f2106a007c0050716035c00780a506ca004402080228023002c01d800507160c6406b800f128602741208071064601d42e5811b017a000c37d86eb0786011c373400f80e60e2c00a400b92ce0012004c21f09de10bc07c802f086e143a003c4950099001600380050075001e00482410026004410a803100421bac04e804501b10016004801705fa070401289330b52253c002806f00c6024c1d2800f0e7a002c023801d00f60032002c01700120bf40128345098207040028013000e003c04480130836011c005400f8652004410a803103be017c0b3800e8017002c3a2400f83be058a005c0130022085439386ed00161c12003c3e5074a001c20d8361009600a40074009842a090437c80130e62006401d80170062004403682fd038200941ba802d0e8613b40ef8975021602542a58151013604744bb80088033085412086f900261cc400880310342046c16883e50e85004e00980050079004e04e8241002600ec10a801100621be402280190e86077c0f5808f01a20694219870e8033090404c4013807608541208045002200c4001837106620e8c2d489771332026437640118482007c009803b042a00dc02a8011000601244be4011802600ec01880110031004e00f801307ca020a009c02701da00cc03280550982007c10a8037012200c409a83450b4e0e9448b83611342022c03a81b5010a00a4009814f006900ce07680550982085401b803301160bf401280a70f5a020a019c3010609009e07680310486004200fc215006e0244018804f007e0aa4013808d01da015403582ad0066007a013c04f004e0e4c156806b00d2007c0088255073a0d7402e403f809e085401b803f0076009c01d8331006225a42d483930032004410a803700061e7c041822d004a16f4024c367012d00fe048803f007a022a01fc0ed00aa0bf4012816b0b4e245c10a8037134200b4041403180921cdc12087810062085437f803f007600b43a4805b02e50126029803b0c2e00f610381b500ea01241a284cb0079014e26782410f02025c1ac83670752047c37f40518dd61bec37983ef0171000600086eb0df6058437c400180a200040d8874280a324cc05885ab028e16841014045892a11fc012849d02de1bfa01fc6ff01621e0201dc241042a1bf401d87830efe0234016874700a61e1c1b881df00be0164012403b88be1dfc02285a7122e00ec01f80510df900fe0d5803e80a31cd4046846f010101160338933013d00ee22f82050dfa01fc01f84ef0efe011401d81f90e8d01160208045092a01440438057004900ee047808d03d61dfc3b782b900760dbc06f85a70b5216ac2288917129e162c4ba830700fa01da03fc783011a054c219871080fb1dbc1c5808d043a067410f801b001a044c12f807b04c2044403f401b8036029201fc77f0f06023401f878701461bf40168747014201f2051c08d0176052c44081df0e8d027e012800d007608f43b7406b80d6013a01cc159007100460ac80108033056400c406982b201a2035c15900d501960ac80648137056407b409982b2088a04bc15902c902460ac85fe811b05643ab408b82b21ca2041c1590e7101560ac8752809f05643a6403782b21bba018c1590eb1007e0ac874e803705b40188013006e022c02a400d801a006c016809b0482005c04c82150f1e1e64198804f0f36077c00f8793023211fa027c01b042a18ac015800c803f090404c800d002e006c10a8799066200b43c7809b03be041a006c00d00361e5c075800d0ec5006e016800d0136006c412801f1092090404c8083009e06740a8808d028e081c10780c50ec5023600d800d0136007c424824101320084423802d104a023c0f587dd013d007e006801b0d72007c006801b011a259c423408d841a026200dc2410132014c2848017003600843b34017800a005a00dc5090ec9003610a801b001a1bc200dc00d01d6025a006c08d001a1cac00d825d0131006e046800d01360834409801b102a01f4048401b811a19fc00d400d8136028c058800d0eca1444421800b02ba1f0a006c02d0146026c05489670a220034055805b01422112055c0a301361ef400588208153180c054801b0ecd02a604d80a3014200b439d40a183da094a048c02d0ff1023604680a101220084051c24101310246046809b012202860508205012d0286120808d031a026c04c807d005a142439d407d809e07ac04781df09da020c0a98463122e15c403e8974811b0904284876704921d9410286f1049213bc04c845f000610cc18282730e12023417183ef0566225204fc2fd1081026e0ac85090e9500260238008813314243b040978a121bc2048c2410122025c3c98159093a1e5426784fb080203642d4878d12ee0a54111878e812f024428886f08123090405d8259016a08140a580bf03ce024404b81df0ff208fc4104097812e203c08387f8812f068404b898b1041025e0d080ca8123208c408809b107d0236284875c8117025c06a408989820382021c0d701b6010a043c54707490206016874680ff011c38840778f5e0092014c0730052021201cc0c500ed00463a9807f0e9a02043ab8011004a)) (q (ReplayFast.packedGroup 2 0xac08d800312661bcc37d85ab000e045c2d0800d021e018437583050de9001e005803b013a0904000800503560024015811b00061ebc05e8039001e0e2c00e8007034a014410f81ad0035002604e800503560904005803b0c1e000c2f74001800206f400483a5008e04b2004c00500860042000c09d000a) (ReplayFast.packedGroup 0 0x284802d000a13bc005803b048200040d587af004a0cb404e80390012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15839 : (runProg 6 (evenMask 217) (s15839,get4 s15839 0) p15839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h64 h70 h76 h78 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s15839 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5660,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u127 (R u87 Z1613 87) 127),Z2673,(R Z4012 u8 8)⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,Z1949,Z2874,Z4480⟩,⟨⟨Z997,Z7748,Z997,Z997⟩,(R Z2206 u74 74),(R Z3182 u64 64),(R (R Z4784 u8 8) u22 22)⟩,⟨(R u90 Z1348 90),(R u109 Z2360 109),Z3618,(R Z4896 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5719,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1668,Z2736,(R Z4196 u22 22)⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u94 94),(R Z7410 u64 64),(R (R u78 (R Z720 u74 74) 78) u94 94),(R (R u78 (R Z720 u74 74) 78) u94 94)⟩,(R Z2044 u111 111),Z2963,Z4558⟩,⟨⟨(R Z1068 u23 23),(R Z7829 u64 64),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u107 Z2239 107),(R u127 (R Z3262 u111 111) 127),(R (R Z4809 u8 8) u22 22)⟩,⟨Z1420,(R Z2483 u111 111),Z3733,(R Z5316 u22 22)⟩⟩,⟨⟨⟨Z190,Z5803,Z190,Z190⟩,Z1772,Z2782,Z4266⟩,⟨⟨(R u78 Z807 78),Z7507,(R u78 Z807 78),(R u78 Z807 78)⟩,Z2079,(R u127 (R u107 Z3031 107) 127),Z4624⟩,⟨(R u87 Z1182 87),(R u107 Z2276 107),Z3372,(R Z4853 u8 8)⟩,⟨(R u90 (R u76 Z1455 76) 90),(R u49 Z2525 49),Z3829,Z5378⟩⟩,⟨⟨⟨(R u1 Z414 1),Z6843,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1859,Z2841,(R Z4332 u22 22)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z7612,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z2099,Z3096,Z4712⟩,⟨(R u87 Z1233 87),(R u109 Z2324 109),Z3545,(R Z4871 u8 8)⟩,⟨(R (R Z1541 u22 22) u26 26),(R u49 Z2579 49),Z3876,(R Z5466 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5665,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u127 Z1617 127),Z2677,(R Z4024 u8 8)⟩,⟨⟨Z618,(R Z7374 u16 16),Z618,Z618⟩,Z1967,Z2883,Z4504⟩,⟨⟨Z1004,(R (R Z7775 u64 64) u94 94),Z1004,Z1004⟩,(R u43 Z2216 43),(R Z3206 u94 94),(R Z4790 u8 8)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R u109 (R u78 Z2364 78) 109),Z3652,(R Z5193 u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5728,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1675 u94 94),Z2762,Z4216⟩,⟨⟨Z738,(R Z7433 u64 64),Z738,Z738⟩,Z2049,(R u90 Z2976 90),Z4574⟩,⟨⟨Z1128,Z7844,Z1128,Z1128⟩,(R u43 Z2243 43),(R u127 Z3293 127),(R Z4839 u8 8)⟩,⟨(R u90 Z1440 90),(R u49 Z2499 49),Z3759,(R Z5320 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z5812,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,Z1781,Z2787,Z4276⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z7526,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,Z2085,(R u127 (R u107 Z3042 107) 127),Z4636⟩,⟨(R u87 Z1188 87),(R u45 Z2299 45),Z3460,(R Z4857 u8 8)⟩,⟨Z1467,(R u113 Z2549 113),Z3845,(R Z5445 u22 22)⟩⟩,⟨⟨⟨(R u43 Z525 43),(R Z7299 u16 16),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1884,Z2847,(R Z4348 u22 22)⟩,⟨⟨(R u90 Z926 90),Z7647,(R u90 Z926 90),(R u90 Z926 90)⟩,(R u109 (R u107 Z2129 107) 109),Z3103,(R (R Z4769 u8 8) u22 22)⟩,⟨Z1239,(R (R u109 Z2328 109) u111 111),Z3572,(R Z4877 u8 8)⟩,⟨Z1573,Z2634,Z3930,(R Z5470 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5675,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1627,(R u49 Z2682 49),(R Z4032 u8 8)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z7380 u16 16),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,(R Z1993 u70 70),(R u113 Z2928 113),Z4524⟩,⟨⟨Z1009,(R (R Z7793 u64 64) u94 94),Z1009,Z1009⟩,(R u43 Z2224 43),(R Z3210 u94 94),(R Z4796 u8 8)⟩,⟨Z1371,(R u45 (R u43 Z2395 43) 45),Z3680,Z5273⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5759,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u113 (R u65 Z1714 65) 113),Z2774,Z4232⟩,⟨⟨(R Z749 u16 16),Z7445,(R Z749 u16 16),(R Z749 u16 16)⟩,Z2055,(R u90 Z2985 90),Z4592⟩,⟨(R Z1144 u70 70),(R u43 Z2248 43),(R u127 Z3297 127),(R Z4844 u8 8)⟩,⟨Z1446,(R u113 Z2509 113),Z3763,(R Z5324 u22 22)⟩⟩,⟨⟨⟨Z333,Z5863,Z333,Z333⟩,(R u43 Z1801 43),(R u127 Z2818 127),Z4296⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7547,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2090,Z3067,Z4676⟩,⟨Z1201,(R u45 Z2310 45),Z3465,(R Z4862 u8 8)⟩,⟨Z1489,(R u113 Z2553 113),Z3860,(R Z5452 u22 22)⟩⟩,⟨⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z7353 u16 16) u94 94),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,Z1888,Z2859,(R Z4358 u22 22)⟩,⟨⟨(R u87 Z967 87),(R Z7681 u64 64),(R u87 Z967 87),(R u87 Z967 87)⟩,Z2175,(R u109 Z3137 109),(R Z4775 u8 8)⟩,⟨Z1254,(R u45 Z2332 45),Z3589,(R Z4881 u8 8)⟩,⟨(R u127 Z1602 127),Z2647,(R Z3984 u8 8),(R Z5494 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5709,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1648 u16 16) u64 64),(R u113 Z2708 113),(R Z4044 u8 8)⟩,⟨⟨(R u109 Z660 109),(R (R Z7391 u16 16) u64 64),(R u109 Z660 109),(R u109 Z660 109)⟩,Z2018,Z2949,Z4544⟩,⟨⟨Z1039,(R Z7811 u64 64),Z1039,Z1039⟩,(R u107 Z2230 107),(R u127 Z3255 127),(R (R Z4804 u8 8) u22 22)⟩,⟨Z1410,(R (R Z2458 u16 16) u64 64),Z3712,Z5282⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5775,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1742,Z2778,Z4246⟩,⟨⟨(R Z776 u111 111),Z7493,(R Z776 u111 111),(R Z776 u111 111)⟩,Z2063,(R u90 Z2991 90),Z4606⟩,⟨(R u87 Z1177 87),(R u107 (R u76 Z2272 76) 107),Z3302,(R Z4849 u8 8)⟩,⟨(R u90 (R u76 Z1451 76) 90),(R u113 Z2520 113),Z3794,Z5357⟩⟩,⟨⟨⟨(R u87 Z346 87),Z6801,(R u87 Z346 87),(R u87 Z346 87)⟩,Z1837,(R u127 (R u87 Z2828 87) 127),(R Z4322 u22 22)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7600 u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2094,Z3076,Z4694⟩,⟨(R u87 Z1229 87),(R u109 Z2316 109),Z3500,(R Z4866 u8 8)⟩,⟨(R Z1514 u94 94),(R u113 Z2557 113),Z3868,(R Z5460 u22 22)⟩⟩,⟨⟨⟨(R u76 Z597 76),(R Z7357 u16 16),(R u76 Z597 76),(R u76 Z597 76)⟩,(R u45 Z1898 45),(R Z2866 u64 64),Z4472⟩,⟨⟨Z993,(R (R Z7704 u64 64) u94 94),Z993,Z993⟩,Z2202,(R u127 (R u109 Z3147 109) 127),(R Z4779 u8 8)⟩,⟨(R u90 Z1284 90),(R u109 Z2356 109),Z3603,(R Z4891 u8 8)⟩,⟨(R u87 Z1609 87),Z2659,(R Z4002 u8 8),Z5654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5661,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u127 Z1614 127),Z2674,(R Z4014 u8 8)⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z7371 u16 16),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,Z1962,Z2878,Z4484⟩,⟨⟨Z998,Z7754,Z998,Z998⟩,(R u43 Z2212 43),(R Z3184 u64 64),(R Z4787 u8 8)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R u109 Z2361 109),Z3619,(R Z4898 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5720,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1672 u94 94),Z2748,Z4206⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z7412,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,(R Z2046 u111 111),(R Z2970 u26 26),Z4560⟩,⟨⟨(R u87 Z1070 87),Z7834,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u107 Z2240 107),(R u127 (R Z3263 u111 111) 127),(R (R Z4810 u8 8) u22 22)⟩,⟨Z1422,(R Z2484 u111 111),Z3735,(R Z5317 u22 22)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5804,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1778,Z2783,Z4268⟩,⟨⟨(R u76 Z808 76),Z7512,(R u76 Z808 76),(R u76 Z808 76)⟩,Z2081,(R u107 Z3035 107),Z4626⟩,⟨(R u87 Z1184 87),(R u107 (R u76 Z2277 76) 107),Z3373,(R Z4854 u8 8)⟩,⟨(R u76 Z1458 76),(R u49 Z2526 49),Z3830,Z5387⟩⟩,⟨⟨⟨(R Z455 u74 74),(R (R Z6981 u64 64) u70 70),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1862,Z2843,(R Z4336 u22 22)⟩,⟨⟨(R u90 Z920 90),(R Z7626 u64 64),(R u90 Z920 90),(R u90 Z920 90)⟩,Z2100,Z3099,Z4716⟩,⟨(R u87 Z1234 87),(R u109 Z2325 109),Z3553,(R Z4872 u8 8)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R u49 Z2591 49),Z3878,(R Z5467 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5666,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u127 (R u87 Z1618 87) 127),Z2678,(R Z4026 u8 8)⟩,⟨⟨(R u45 Z631 45),(R (R Z7376 u16 16) u64 64),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1969,Z2886,Z4514⟩,⟨⟨Z1006,(R Z7776 u94 94),Z1006,Z1006⟩,(R u43 Z2218 43),(R Z3207 u94 94),(R Z4791 u8 8)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R u109 (R u78 Z2365 78) 109),Z3654,(R Z5216 u22 22)⟩⟩,⟨⟨⟨Z141,Z5743,Z141,Z141⟩,Z1678,Z2768,Z4218⟩,⟨⟨(R Z746 u16 16),(R Z7435 u94 94),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2050,(R u90 Z2979 90),Z4576⟩,⟨⟨Z1134,(R Z7848 u64 64),Z1134,Z1134⟩,(R u43 Z2244 43),(R u127 Z3294 127),(R Z4840 u8 8)⟩,⟨(R u90 Z1441 90),(R u49 Z2505 49),Z3760,(R Z5321 u22 22)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),Z5828,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,Z1782,Z2790,Z4280⟩,⟨⟨(R u78 Z817 78),(R Z7531 u94 94),(R u78 Z817 78),(R u78 Z817 78)⟩,Z2086,(R u127 (R u107 Z3044 107) 127),Z4640⟩,⟨(R u87 Z1190 87),(R u45 Z2301 45),Z3462,(R Z4859 u8 8)⟩,⟨Z1468,(R u113 Z2550 113),Z3854,(R Z5446 u22 22)⟩⟩,⟨⟨⟨(R u43 Z530 43),(R Z7333 u16 16),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1885,Z2850,(R Z4352 u22 22)⟩,⟨⟨(R u90 Z927 90),(R Z7666 u64 64),(R u90 Z927 90),(R u90 Z927 90)⟩,(R u109 (R u107 Z2139 107) 109),Z3105,(R Z4772 u8 8)⟩,⟨Z1242,Z2329,Z3575,(R Z4878 u8 8)⟩,⟨Z1575,Z2636,Z3962,(R Z5471 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5677,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1630,(R u49 Z2687 49),(R Z4036 u8 8)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z7382 u16 16) u64 64),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,(R Z1994 u70 70),Z2942,Z4532⟩,⟨⟨Z1031,Z7798,Z1031,Z1031⟩,(R u43 Z2225 43),(R u127 Z3239 127),(R (R Z4801 u8 8) u22 22)⟩,⟨Z1383,Z2435,Z3683,Z5279⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5762,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u113 (R u65 Z1720 65) 113),Z2775,Z4236⟩,⟨⟨(R Z772 u111 111),Z7463,(R Z772 u111 111),(R Z772 u111 111)⟩,Z2057,(R u90 Z2987 90),Z4596⟩,⟨(R (R Z1145 u70 70) u94 94),(R u43 Z2250 43),(R u127 Z3299 127),(R Z4845 u8 8)⟩,⟨(R u76 Z1447 76),(R u113 Z2513 113),Z3764,(R Z5325 u22 22)⟩⟩,⟨⟨⟨(R u87 Z334 87),Z5864,(R u87 Z334 87),(R u87 Z334 87)⟩,Z1807,(R u127 Z2821 127),Z4300⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7567,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2091,(R Z3073 u64 64),Z4680⟩,⟨Z1219,(R u45 Z2311 45),Z3488,(R Z4863 u8 8)⟩,⟨Z1490,(R u113 Z2554 113),Z3861,(R Z5456 u22 22)⟩⟩,⟨⟨⟨(R u107 (R u76 Z547 76) 107),(R Z7354 u16 16),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,Z1889,(R Z2861 u64 64),(R Z4360 u22 22)⟩,⟨⟨(R u87 Z980 87),(R Z7684 u64 64),(R u87 Z980 87),(R u87 Z980 87)⟩,Z2176,(R u109 Z3141 109),(R Z4776 u8 8)⟩,⟨(R Z1278 u26 26),(R u45 Z2334 45),Z3591,(R Z4883 u8 8)⟩,⟨(R u127 Z1605 127),Z2648,(R Z3988 u8 8),(R Z5495 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5711,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1649 u16 16) u64 64),(R u113 Z2714 113),Z4190⟩,⟨⟨(R u109 Z663 109),Z7398,(R u109 Z663 109),(R u109 Z663 109)⟩,Z2020,Z2952,Z4548⟩,⟨⟨Z1041,(R Z7814 u64 64),Z1041,Z1041⟩,(R u107 Z2233 107),(R u127 (R Z3258 u111 111) 127),(R (R Z4805 u8 8) u22 22)⟩,⟨Z1411,(R (R Z2459 u16 16) u64 64),Z3716,Z5283⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5779,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1749,Z2779,Z4248⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z7494,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,Z2066,Z2993,Z4608⟩,⟨(R u87 Z1178 87),(R u107 Z2273 107),Z3316,(R Z4850 u8 8)⟩,⟨(R u90 Z1452 90),(R u113 Z2521 113),Z3810,Z5363⟩⟩,⟨⟨⟨(R Z400 u70 70),Z6819,(R Z400 u70 70),(R Z400 u70 70)⟩,Z1840,(R u127 (R u87 Z2831 87) 127),(R Z4326 u22 22)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7604 u64 64) u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2095,(R Z3077 u64 64),Z4696⟩,⟨(R u87 Z1230 87),(R u109 Z2317 109),Z3501,(R Z4868 u8 8)⟩,⟨(R Z1515 u94 94),(R u113 Z2558 113),Z3873,(R Z5461 u22 22)⟩⟩,⟨⟨⟨(R u76 Z608 76),(R Z7358 u16 16),(R u76 Z608 76),(R u76 Z608 76)⟩,(R u45 Z1899 45),Z2867,Z4474⟩,⟨⟨Z994,Z7707,Z994,Z994⟩,(R Z2203 u74 74),Z3158,(R Z4780 u8 8)⟩,⟨(R u90 Z1286 90),(R u109 Z2357 109),Z3614,(R Z4892 u8 8)⟩,⟨Z1610,Z2665,(R Z4004 u8 8),Z5655⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5663,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u87 Z1615 87),Z2675,(R Z4016 u8 8)⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z7372 u16 16),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,Z1964,Z2880,Z4492⟩,⟨⟨Z999,(R Z7758 u64 64),Z999,Z999⟩,(R u43 Z2213 43),Z3195,(R Z4788 u8 8)⟩,⟨(R (R u90 Z1355 90) u94 94),(R u109 (R u78 Z2362 78) 109),Z3620,(R Z4899 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5721,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1673 u94 94),(R Z2756 u22 22),Z4208⟩,⟨⟨(R (R u78 (R (R Z722 u70 70) u74 74) 78) u94 94),(R Z7414 u94 94),(R (R u78 (R (R Z722 u70 70) u74 74) 78) u94 94),(R (R u78 (R (R Z722 u70 70) u74 74) 78) u94 94)⟩,(R Z2047 u111 111),(R Z2971 u26 26),Z4566⟩,⟨⟨Z1093,(R Z7836 u64 64),Z1093,Z1093⟩,(R (R u107 Z2241 107) u111 111),(R u127 Z3291 127),(R (R Z4811 u8 8) u22 22)⟩,⟨Z1431,(R Z2486 u111 111),Z3756,(R Z5318 u22 22)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5805,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1779,Z2784,Z4270⟩,⟨⟨(R u78 (R u76 Z814 76) 78),Z7517,(R u78 (R u76 Z814 76) 78),(R u78 (R u76 Z814 76) 78)⟩,Z2082,(R u127 (R u107 Z3037 107) 127),Z4628⟩,⟨(R u87 Z1186 87),(R u107 (R u76 Z2278 76) 107),Z3378,(R Z4855 u8 8)⟩,⟨(R u76 Z1459 76),(R u49 Z2527 49),Z3831,(R Z5443 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R (R Z7030 u64 64) u70 70),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,Z1863,Z2844,(R Z4340 u22 22)⟩,⟨⟨(R u90 Z923 90),(R Z7634 u94 94),(R u90 Z923 90),(R u90 Z923 90)⟩,Z2101,Z3101,Z4724⟩,⟨(R u87 Z1235 87),(R u109 Z2326 109),Z3555,(R Z4873 u8 8)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R u113 Z2602 113),Z3879,(R Z5468 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5668,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1625,Z2679,(R Z4028 u8 8)⟩,⟨⟨(R u45 Z633 45),(R Z7378 u16 16),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1990,Z2887,Z4516⟩,⟨⟨Z1007,(R (R Z7786 u64 64) u94 94),Z1007,Z1007⟩,(R u43 Z2222 43),(R Z3208 u94 94),(R Z4793 u8 8)⟩,⟨Z1360,(R u45 (R u43 Z2383 43) 45),Z3656,Z5249⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5748,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u49 (R u1 Z1694 1) 49),Z2769,Z4220⟩,⟨⟨(R Z747 u16 16),Z7436,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2051,Z2983,Z4580⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R Z7851 u64 64),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,(R u43 Z2245 43),(R u127 Z3295 127),(R Z4841 u8 8)⟩,⟨(R u90 (R u76 Z1442 76) 90),(R u113 Z2506 113),Z3761,(R Z5322 u22 22)⟩⟩,⟨⟨⟨Z300,Z5853,Z300,Z300⟩,Z1784,Z2793,Z4284⟩,⟨⟨(R u78 Z818 78),(R Z7534 u94 94),(R u78 Z818 78),(R u78 Z818 78)⟩,Z2087,(R u107 Z3045 107),Z4644⟩,⟨(R u87 Z1192 87),(R u45 Z2307 45),Z3463,(R Z4860 u8 8)⟩,⟨Z1471,(R u113 Z2551 113),Z3858,(R Z5448 u22 22)⟩⟩,⟨⟨⟨(R u43 Z531 43),(R (R Z7334 u16 16) u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1886,Z2853,(R Z4354 u22 22)⟩,⟨⟨Z932,(R Z7672 u64 64),Z932,Z932⟩,(R u109 (R u107 Z2140 107) 109),(R u45 Z3115 45),(R Z4773 u8 8)⟩,⟨Z1245,(R u45 Z2330 45),Z3578,(R Z4879 u8 8)⟩,⟨Z1578,Z2645,Z3966,(R Z5488 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5678,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1636,(R u49 Z2688 49),(R Z4040 u8 8)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z7383 u16 16),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z1996,Z2946,Z4536⟩,⟨⟨Z1037,Z7803,Z1037,Z1037⟩,(R u107 Z2228 107),(R u127 Z3246 127),(R (R Z4802 u8 8) u22 22)⟩,⟨Z1385,(R Z2456 u64 64),Z3684,Z5280⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5764,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u113 (R u65 Z1723 65) 113),Z2776,Z4240⟩,⟨⟨(R Z773 u111 111),(R Z7467 u64 64),(R Z773 u111 111),(R Z773 u111 111)⟩,Z2060,(R u90 Z2988 90),Z4600⟩,⟨(R (R Z1146 u70 70) u94 94),(R u107 Z2270 107),(R u127 Z3300 127),(R Z4846 u8 8)⟩,⟨(R u76 Z1449 76),(R u113 Z2516 113),Z3765,Z5352⟩⟩,⟨⟨⟨Z335,Z6794,Z335,Z335⟩,(R u107 Z1815 107),(R u127 (R u87 Z2822 87) 127),Z4304⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7583,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2092,(R Z3074 u64 64),Z4684⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R u45 Z2312 45),Z3491,(R Z4864 u8 8)⟩,⟨Z1492,(R u113 Z2555 113),Z3863,(R Z5458 u22 22)⟩⟩,⟨⟨⟨(R u107 (R u76 Z548 76) 107),(R Z7355 u16 16),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,Z1890,(R Z2864 u64 64),(R Z4364 u22 22)⟩,⟨⟨Z986,(R Z7687 u64 64),Z986,Z986⟩,Z2177,(R u127 (R u109 Z3143 109) 127),(R Z4777 u8 8)⟩,⟨(R Z1279 u26 26),(R u45 Z2335 45),Z3598,(R Z4889 u8 8)⟩,⟨(R u127 (R u87 Z1607 87) 127),Z2651,(R (R Z3990 u8 8) u22 22),(R Z5496 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5713,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2720 113),Z4192⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u74 74) 78) u94 94),Z7400,(R (R u78 (R (R Z718 u70 70) u74 74) 78) u94 94),(R (R u78 (R (R Z718 u70 70) u74 74) 78) u94 94)⟩,Z2025,Z2958,Z4554⟩,⟨⟨Z1042,Z7818,Z1042,Z1042⟩,(R u107 Z2234 107),(R u127 (R Z3260 u111 111) 127),(R (R Z4807 u8 8) u22 22)⟩,⟨Z1413,(R (R Z2460 u16 16) u64 64),Z3719,Z5303⟩⟩,⟨⟨⟨Z186,Z5784,Z186,Z186⟩,Z1768,Z2780,(R Z4254 u22 22)⟩,⟨⟨(R u78 Z805 78),Z7496,(R u78 Z805 78),(R u78 Z805 78)⟩,Z2076,Z2999,Z4612⟩,⟨(R u87 Z1180 87),(R u107 Z2274 107),Z3322,(R Z4851 u8 8)⟩,⟨(R u90 (R u76 Z1453 76) 90),(R u49 Z2523 49),Z3813,Z5364⟩⟩,⟨⟨⟨(R Z402 u70 70),Z6824,(R Z402 u70 70),(R Z402 u70 70)⟩,Z1843,(R u127 (R u87 Z2833 87) 127),(R Z4328 u22 22)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7607,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2096,(R Z3078 u64 64),Z4700⟩,⟨(R u87 Z1231 87),(R u109 Z2322 109),Z3517,(R Z4869 u8 8)⟩,⟨(R Z1516 u94 94),(R u49 Z2576 49),Z3874,(R Z5464 u22 22)⟩⟩,⟨⟨⟨(R u76 Z610 76),(R (R Z7362 u16 16) u94 94),(R u76 Z610 76),(R u76 Z610 76)⟩,(R u109 Z1918 109),Z2869,Z4476⟩,⟨⟨Z995,(R Z7711 u64 64),Z995,Z995⟩,(R Z2204 u74 74),(R Z3179 u64 64),(R Z4781 u8 8)⟩,⟨(R u90 Z1287 90),(R u109 Z2358 109),Z3615,(R Z4894 u8 8)⟩,⟨(R u127 Z1611 127),Z2669,(R Z4008 u8 8),Z5657⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5664,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u127 (R u87 Z1616 87) 127),Z2676,(R Z4020 u8 8)⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R Z7373 u16 16),(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,Z1966,Z2882,Z4496⟩,⟨⟨Z1002,(R Z7771 u94 94),Z1002,Z1002⟩,(R u43 Z2214 43),Z3205,(R Z4789 u8 8)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R u109 Z2363 109),Z3644,(R Z4901 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5726,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1674 u94 94),(R Z2757 u22 22),Z4212⟩,⟨⟨(R (R u78 (R (R Z723 u70 70) u74 74) 78) u94 94),Z7423,(R (R u78 (R (R Z723 u70 70) u74 74) 78) u94 94),(R (R u78 (R (R Z723 u70 70) u74 74) 78) u94 94)⟩,(R Z2048 u111 111),Z2973,Z4568⟩,⟨⟨Z1125,(R Z7839 u64 64),Z1125,Z1125⟩,Z2242,(R u127 Z3292 127),(R Z4838 u8 8)⟩,⟨(R (R Z1437 u12 12) u26 26),(R u49 Z2491 49),Z3758,(R Z5319 u22 22)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5811,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1780,Z2786,Z4272⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z7523,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,Z2084,(R u107 Z3041 107),Z4632⟩,⟨(R u87 Z1187 87),(R u45 Z2298 45),Z3413,(R Z4856 u8 8)⟩,⟨Z1466,(R u49 Z2532 49),Z3843,(R Z5444 u22 22)⟩⟩,⟨⟨⟨Z512,(R (R Z7286 u64 64) u74 74),Z512,Z512⟩,Z1867,Z2846,(R Z4346 u22 22)⟩,⟨⟨(R u90 Z924 90),Z7638,(R u90 Z924 90),(R u90 Z924 90)⟩,(R u45 (R u43 Z2103 43) 45),Z3102,(R Z4768 u8 8)⟩,⟨Z1238,(R u109 Z2327 109),Z3557,(R Z4874 u8 8)⟩,⟨Z1572,Z2628,Z3881,(R Z5469 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5674,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1626,Z2680,(R Z4030 u8 8)⟩,⟨⟨(R u45 Z634 45),(R Z7379 u16 16),(R u45 Z634 45),(R u45 Z634 45)⟩,(R Z1991 u70 70),(R u49 Z2902 49),Z4520⟩,⟨⟨Z1008,(R (R Z7790 u64 64) u94 94),Z1008,Z1008⟩,(R u43 Z2223 43),(R Z3209 u94 94),(R Z4794 u8 8)⟩,⟨Z1364,(R u45 (R u43 Z2393 43) 45),Z3672,Z5259⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5757,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u49 (R u1 Z1697 1) 49),Z2771,Z4224⟩,⟨⟨(R Z748 u16 16),Z7439,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2054,Z2984,Z4584⟩,⟨(R Z1143 u94 94),(R u43 Z2247 43),(R u127 Z3296 127),(R Z4843 u8 8)⟩,⟨(R u90 Z1443 90),(R u113 Z2507 113),Z3762,(R Z5323 u22 22)⟩⟩,⟨⟨⟨Z315,Z5860,Z315,Z315⟩,(R u43 Z1789 43),(R u127 Z2815 127),Z4292⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7538 u64 64) u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2088,Z3052,Z4656⟩,⟨(R u87 Z1198 87),(R u45 Z2309 45),Z3464,(R Z4861 u8 8)⟩,⟨Z1477,(R u113 Z2552 113),Z3859,(R Z5450 u22 22)⟩⟩,⟨⟨⟨(R u107 (R u76 Z542 76) 107),(R Z7335 u16 16),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,Z1887,Z2856,(R Z4356 u22 22)⟩,⟨⟨(R Z959 u23 23),(R Z7677 u64 64),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u109 (R u107 Z2141 107) 109),(R u127 (R u109 Z3134 109) 127),(R Z4774 u8 8)⟩,⟨Z1246,(R u45 Z2331 45),Z3581,(R Z4880 u8 8)⟩,⟨Z1584,Z2646,(R Z3982 u8 8),(R Z5492 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5708,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1647 u64 64),(R u49 Z2694 49),(R Z4042 u8 8)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z7387 u16 16) u64 64),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z2017,Z2947,Z4540⟩,⟨⟨Z1038,(R Z7807 u64 64),Z1038,Z1038⟩,(R u107 Z2229 107),(R u127 Z3250 127),(R (R Z4803 u8 8) u22 22)⟩,⟨Z1409,(R Z2457 u16 16),Z3708,Z5281⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5766,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1731,Z2777,Z4244⟩,⟨⟨(R Z774 u111 111),(R Z7492 u94 94),(R Z774 u111 111),(R Z774 u111 111)⟩,Z2061,(R u90 Z2990 90),Z4604⟩,⟨(R (R Z1147 u70 70) u94 94),(R u107 Z2271 107),Z3301,(R Z4847 u8 8)⟩,⟨(R u90 Z1450 90),(R u113 Z2518 113),Z3773,Z5353⟩⟩,⟨⟨⟨(R u87 Z336 87),Z6796,(R u87 Z336 87),(R u87 Z336 87)⟩,(R u107 Z1827 107),(R u87 Z2823 87),Z4308⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7587 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2093,(R Z3075 u64 64),Z4688⟩,⟨(R u87 Z1228 87),(R u109 Z2315 109),Z3498,(R Z4865 u8 8)⟩,⟨(R Z1513 u94 94),(R u113 Z2556 113),Z3866,(R Z5459 u22 22)⟩⟩,⟨⟨⟨(R u107 Z557 107),(R Z7356 u16 16),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u45 Z1892 45),(R Z2865 u64 64),Z4470⟩,⟨⟨Z990,(R Z7700 u94 94),Z990,Z990⟩,Z2178,(R u127 (R u109 Z3145 109) 127),(R Z4778 u8 8)⟩,⟨(R u90 Z1281 90),(R u45 Z2337 45),Z3601,(R Z4890 u8 8)⟩,⟨(R u127 Z1608 127),Z2652,(R (R Z3992 u8 8) u22 22),Z5653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5715,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1651 u16 16) u64 64),Z2734,(R Z4194 u22 22)⟩,⟨⟨(R u78 (R (R Z719 u70 70) u74 74) 78),Z7406,(R u78 (R (R Z719 u70 70) u74 74) 78),(R u78 (R (R Z719 u70 70) u74 74) 78)⟩,(R Z2043 u111 111),Z2960,Z4556⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z7826 u64 64),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u107 Z2238 107),(R u127 (R Z3261 u111 111) 127),(R (R Z4808 u8 8) u22 22)⟩,⟨Z1418,(R Z2482 u111 111),Z3721,(R Z5315 u22 22)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5802,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1770,Z2781,(R Z4256 u22 22)⟩,⟨⟨(R u78 Z806 78),Z7502,(R u78 Z806 78),(R u78 Z806 78)⟩,Z2078,(R u43 Z3009 43),Z4616⟩,⟨(R u87 Z1181 87),(R u107 (R u76 Z2275 76) 107),Z3325,(R Z4852 u8 8)⟩,⟨(R u90 Z1454 90),(R u49 Z2524 49),Z3826,Z5365⟩⟩,⟨⟨⟨(R Z405 u70 70),Z6840,(R Z405 u70 70),(R Z405 u70 70)⟩,Z1858,Z2840,(R Z4330 u22 22)⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z7611 u64 64),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,Z2097,Z3091,Z4704⟩,⟨(R u87 Z1232 87),(R u109 Z2323 109),Z3521,(R Z4870 u8 8)⟩,⟨Z1523,(R u49 Z2578 49),Z3875,(R Z5465 u22 22)⟩⟩,⟨⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z7364 u16 16) u94 94),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,Z1943,Z2870,Z4478⟩,⟨⟨Z996,(R Z7747 u64 64),Z996,Z996⟩,(R Z2205 u74 74),(R Z3181 u64 64),(R Z4782 u8 8)⟩,⟨Z1306,(R u109 (R u78 Z2359 78) 109),Z3616,(R Z4895 u8 8)⟩,⟨(R u87 Z1612 87),Z2671,(R Z4010 u8 8),Z5659⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15839 ok15839)
