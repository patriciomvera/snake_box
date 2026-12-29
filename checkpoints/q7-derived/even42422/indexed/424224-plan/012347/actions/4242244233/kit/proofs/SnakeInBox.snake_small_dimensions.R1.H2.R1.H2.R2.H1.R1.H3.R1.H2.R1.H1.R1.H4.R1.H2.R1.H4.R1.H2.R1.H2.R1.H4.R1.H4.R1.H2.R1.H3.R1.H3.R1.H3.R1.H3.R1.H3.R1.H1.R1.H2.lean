import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s25386 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 210255) (lf 5639) (lf 5639)) (node (lf 30644978820) (lf 48788508) (lf 30644978820) (lf 30644978820)) (node (lf 33849919) (lf 7327988395808776) (lf 33849919) (lf 33849919)) (node (lf 118375) (lf 8386959566732326) (lf 118375) (lf 118375))) (node (node (lf 10464723799172) (lf 26894700572) (lf 10464723799172) (lf 10464723799172)) (node (lf 14914706959) (lf 17341499861032) (lf 14914706959) (lf 14914706959)) (node (lf 61709003) (lf 5850795049756684) (lf 61709003) (lf 61709003)) (node (lf 17486886575278) (lf 16791473518642) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 6581132813) (lf 6415532250651664) (lf 6581132813) (lf 6581132813)) (node (lf 15717393941) (lf 7260786652640308) (lf 15717393941) (lf 15717393941)) (node (lf 28105347729) (lf 8319473550413836) (lf 28105347729) (lf 28105347729)) (lf 65922747)) (node (node (lf 48049811) (lf 8948808133663768) (lf 48049811) (lf 48049811)) (node (lf 16794286651) (lf 34144844876) (lf 16794286651) (lf 16794286651)) (node (lf 108187) (lf 6203878945082404) (lf 108187) (lf 108187)) (lf 203021))) (node (node (node (lf 99987) (lf 212315) (lf 99987) (lf 99987)) (node (lf 14103629321) (lf 66649116) (lf 14103629321) (lf 14103629321)) (node (lf 5840189336398889988) (lf 8314800089090056) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 31333140680) (lf 8315766725174314) (lf 31333140680) (lf 31333140680))) (node (node (lf 7118946179815563) (lf 48842298) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 32123999887) (lf 17344721098792) (lf 32123999887) (lf 32123999887)) (node (lf 27567950477) (lf 7329638200133644) (lf 27567950477) (lf 27567950477)) (node (lf 33872433) (lf 16245742149692) (lf 33872433) (lf 33872433))) (node (node (lf 28089589389) (lf 7049675586696208) (lf 28089589389) (lf 28089589389)) (node (lf 8470160935) (lf 33870116916) (lf 8470160935) (lf 8470160935)) (node (lf 6128983214008076308) (lf 6204150870201358) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 34560400093)) (node (node (lf 15482395) (lf 25809682456) (lf 15482395) (lf 15482395)) (node (lf 32799261) (lf 14523468636172) (lf 32799261) (lf 32799261)) (node (lf 66435797) (lf 12116655366180) (lf 66435797) (lf 66435797)) (lf 202021))) (node (node (node (lf 51712645) (lf 207221) (lf 51712645) (lf 51712645)) (node (lf 16015915) (lf 6415946446563358) (lf 16015915) (lf 16015915)) (node (lf 52792967) (lf 12112897269768) (lf 52792967) (lf 52792967)) (node (lf 121453) (lf 8319477576945706) (lf 121453) (lf 121453))) (node (node (lf 73231) (lf 66684542) (lf 73231) (lf 73231)) (node (lf 25129) (lf 6768204634420270) (lf 25129) (lf 25129)) (node (lf 14919441935) (lf 8174475453420556) (lf 14919441935) (lf 14919441935)) (node (lf 8813030826419378) (lf 8390123883911230) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 40708755) (lf 28491950096) (lf 40708755) (lf 40708755)) (node (lf 50687669) (lf 8950049647657018) (lf 50687669) (lf 50687669)) (node (lf 126681) (lf 8596276678510612) (lf 126681) (lf 126681)) (lf 34560931567)) (node (node (lf 16530959) (lf 11978407427100) (lf 16530959) (lf 16530959)) (node (lf 17062196783) (lf 14523476500522) (lf 17062196783) (lf 17062196783)) (node (lf 118501) (lf 16239836559396) (lf 118501) (lf 118501)) (lf 205107))) (node (node (node (lf 52240007) (lf 217471) (lf 52240007) (lf 52240007)) (node (lf 28604965) (lf 8879677144858654) (lf 28604965) (lf 28604965)) (node (lf 28104298121) (lf 8317823746088968) (lf 28104298121) (lf 28104298121)) (node (lf 29152847) (lf 7331429738380336) (lf 29152847) (lf 29152847))) (node (node (lf 27824824975) (lf 37763088) (lf 27824824975) (lf 27824824975)) (node (lf 5516420955041973266) (lf 8880503926069294) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 107089) (lf 14312462645260) (lf 107089) (lf 107089)) (node (lf 66973427) (lf 9023998516062316) (lf 66973427) (lf 66973427))) (node (node (lf 28628560517) (lf 6766277536267288) (lf 28628560517) (lf 28628560517)) (node (lf 5660817894048289818) (lf 8880506341988416) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 111305) (lf 8597238751192084) (lf 111305) (lf 111305)) (lf 34560932545)) (node (node (lf 17054225) (lf 12805191785500) (lf 17054225) (lf 17054225)) (node (lf 34276212399) (lf 31730751548) (lf 34276212399) (lf 34276212399)) (node (lf 27576901) (lf 9023988852385828) (lf 27576901) (lf 27576901)) (lf 213313)))) (node (node (node (node (lf 71301) (lf 218447) (lf 71301) (lf 71301)) (node (lf 5299825134215644166) (lf 50364444) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 67470015) (lf 9776435043336) (lf 67470015) (lf 67470015)) (node (lf 62771943) (lf 8390120662685734) (lf 62771943) (lf 62771943))) (node (node (lf 13764334260870) (lf 12391424747550) (lf 13764334260870) (lf 13764334260870)) (node (lf 25682075307) (lf 13768878748712) (lf 25682075307) (lf 25682075307)) (node (lf 10354461197) (lf 10189288777740) (lf 10354461197) (lf 10354461197)) (node (lf 29153873) (lf 13494536666172) (lf 29153873) (lf 29153873))) (node (node (lf 10876100105) (lf 8878438315219984) (lf 10876100105) (lf 10876100105)) (node (lf 15717386773) (lf 7190830224801844) (lf 15717386773) (lf 15717386773)) (node (lf 43603) (lf 8601223407130636) (lf 43603) (lf 43603)) (lf 17346914925)) (node (node (lf 6414433838244998) (lf 7190001832978456) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16021021) (lf 34145369166) (lf 16021021) (lf 16021021)) (node (lf 17209452237978) (lf 8385310030842916) (lf 17209452237978) (lf 17209452237978)) (lf 206095))) (node (node (node (lf 5509637) (lf 220075) (lf 5509637) (lf 5509637)) (node (lf 14105727497) (lf 13765120643102) (lf 14105727497) (lf 14105727497)) (node (lf 30788651653) (lf 11425702497288) (lf 30788651653) (lf 30788651653)) (node (lf 120427) (lf 14316489177130) (lf 120427) (lf 120427))) (node (node (lf 20193805) (lf 51216448) (lf 20193805) (lf 20193805)) (node (lf 6697148857535630) (lf 55617576) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 31867642573) (lf 8596275604768780) (lf 31867642573) (lf 31867642573)) (node (lf 33858097) (lf 16248963387452) (lf 33858097) (lf 33858097))) (node (node (lf 23794621065) (lf 8949631693648912) (lf 23794621065) (lf 23794621065)) (node (lf 50163379) (lf 25817546806) (lf 50163379) (lf 50163379)) (node (lf 8600134121530516) (lf 12113702576142) (lf 8600134121530516) (lf 8600134121530516)) (lf 17626208790748)) (node (node (lf 49100435) (lf 8880226095370264) (lf 49100435) (lf 49100435)) (node (lf 8740697631) (lf 28357195790) (lf 8740697631) (lf 8740697631)) (node (lf 48671) (lf 8174890991509540) (lf 48671) (lf 48671)) (lf 202023))) (node (node (node (lf 43330181) (lf 201607) (lf 43330181) (lf 43330181)) (node (lf 11291149) (lf 7260371382986782) (lf 11291149) (lf 11291149)) (node (lf 102985) (lf 8315624722817032) (lf 102985) (lf 102985)) (node (lf 64109) (lf 8390121199556650) (lf 64109) (lf 64109))) (node (node (lf 10611334667) (lf 6554757911556112) (lf 10611334667) (lf 10611334667)) (node (lf 12866065) (lf 7471892081439790) (lf 12866065) (lf 12866065)) (node (lf 6020685853485730830) (lf 9018900389843980) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34021435061) (lf 9023443391535172) (lf 34021435061) (lf 34021435061))) (node (node (lf 7400970914441363) (lf 10878086297624) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 50425012) (lf 27429214266) (lf 50425012) (lf 50425012)) (node (lf 108183) (lf 6204151675507732) (lf 108183) (lf 108183)) (lf 34291441343)) (node (node (lf 25543128214) (lf 14177439071260) (lf 25543128214) (lf 25543128214)) (node (lf 17062194719) (lf 15971283161130) (lf 17062194719) (lf 17062194719)) (node (lf 117411) (lf 7331428127767588) (lf 117411) (lf 117411)) (lf 213303))) (node (node (node (lf 70153) (lf 13426105548816) (lf 70153) (lf 70153)) (node (lf 6589011471) (lf 8880501778585630) (lf 6589011471) (lf 6589011471)) (node (lf 31325522569) (lf 8389841758244872) (lf 31325522569) (lf 31325522569)) (node (lf 29138479) (lf 8317829114798128) (lf 29138479) (lf 29138479))) (node (node (lf 27829018251) (lf 6132957760207888) (lf 27829018251) (lf 27829018251)) (node (lf 32664022707) (lf 8880641365023790) (lf 32664022707) (lf 32664022707)) (node (lf 10892382737) (lf 16786373244940) (lf 10892382737) (lf 10892382737)) (lf 17487962426550)) (node (node (lf 14588969297028) (lf 11977602125848) (lf 14588969297028) (lf 14588969297028)) (node (lf 33738815147) (lf 34141699136) (lf 33738815147) (lf 33738815147)) (node (lf 63069) (lf 16237689075732) (lf 63069) (lf 63069)) (lf 197891)) (node (node (lf 22051) (lf 17340694551580) (lf 22051) (lf 22051)) (node (lf 34275686071) (lf 32779583036) (lf 34275686071) (lf 34275686071)) (node (lf 26511909) (lf 6696735304340518) (lf 26511909) (lf 26511909)) (lf 198981)))) (node (node (node (node (lf 71303) (lf 214357) (lf 71303) (lf 71303)) (node (lf 15828877395078) (lf 17481623703580) (lf 15828877395078) (lf 15828877395078)) (node (lf 35395) (lf 10188751906824) (lf 35395) (lf 35395)) (node (lf 62770855) (lf 7330466860392490) (lf 62770855) (lf 62770855))) (node (node (lf 37558923) (lf 25007256616) (lf 37558923) (lf 37558923)) (node (lf 23802498703) (lf 17479744648232) (lf 23802498703) (lf 23802498703)) (node (lf 5984586550283113540) (lf 8313701114325004) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 29151793) (lf 16380765699132) (lf 29151793) (lf 29151793))) (node (node (lf 6581131785) (lf 24196966416) (lf 6581131785) (lf 6581131785)) (node (lf 64318131) (lf 7191379980619828) (lf 64318131) (lf 64318131)) (node (lf 108227) (lf 8595176361568270) (lf 108227) (lf 108227)) (lf 6849983639570143324)) (node (node (lf 40185481) (lf 7471614250740760) (lf 40185481) (lf 40185481)) (node (lf 8740170269) (lf 8954176305952852) (lf 8740170269) (lf 8740170269)) (node (lf 24422941) (lf 11704338502692) (lf 24422941) (lf 24422941)) (lf 217373))) (node (node (node (lf 9705989) (lf 205711) (lf 9705989) (lf 9705989)) (node (lf 25144678027) (lf 17338547064862) (lf 25144678027) (lf 25144678027)) (node (lf 7473132551373956) (lf 8385306272746504) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 65919723) (lf 16790399776810) (lf 65919723) (lf 65919723))) (node (node (lf 27552717451) (lf 54085198) (lf 27552717451) (lf 27552717451)) (node (lf 8386960790473870) (lf 17488603052072) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 31867640461) (lf 8174200575511564) (lf 31867640461) (lf 31867640461)) (node (lf 12956659812966448) (lf 16386939738172) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 12114126772360) (lf 8879675265810448) (lf 12114126772360) (lf 12114126772360)) (node (lf 50163367) (lf 8950873744513078) (lf 50163367) (lf 50163367)) (node (lf 42567) (lf 7331425174977550) (lf 42567) (lf 42567)) (lf 130687)) (node (node (lf 3899402765) (lf 27688737816) (lf 3899402765) (lf 3899402765)) (node (lf 17062723127) (lf 16246155302932) (lf 17062723127) (lf 17062723127)) (node (lf 34417520848) (lf 9019315927932964) (lf 34417520848) (lf 34417520848)) (lf 204075))) (node (node (node (lf 3936775) (lf 215421) (lf 3936775) (lf 3936775)) (node (lf 28595725) (lf 24469072926) (lf 28595725) (lf 28595725)) (node (lf 14114132489) (lf 15961199507464) (lf 14114132489) (lf 14114132489)) (node (lf 34019330765) (lf 13080339183664) (lf 34019330765) (lf 34019330765))) (node (node (lf 4866635141830415366) (lf 20438855696) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 46488720) (lf 7261198164197422) (lf 46488720) (lf 46488720)) (node (lf 27836386959) (lf 8174887770284044) (lf 27836386959) (lf 27836386959)) (node (lf 17350255036628) (lf 9023582441102416) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 11422413333) (lf 14039194286104) (lf 11422413333) (lf 11422413333)) (node (lf 50423960) (lf 27697650746) (lf 50423960) (lf 50423960)) (node (lf 16934037458070) (lf 8596688995374100) (lf 16934037458070) (lf 16934037458070)) (lf 17626476174526)) (node (node (lf 8141337) (lf 17475986537500) (lf 8141337) (lf 8141337)) (node (lf 25954186935) (lf 16246162642992) (lf 25954186935) (lf 25954186935)) (node (lf 118435) (lf 8388196248887332) (lf 118435) (lf 118435)) (lf 215355))) (node (node (node (lf 9808654857) (lf 26212317208) (lf 9808654857) (lf 9808654857)) (node (lf 8468059687) (lf 8951420279105566) (lf 8468059687) (lf 8468059687)) (node (lf 7614145052117128) (lf 9023985094289416) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32139746991) (lf 8600953361059888) (lf 32139746991) (lf 32139746991))) (node (node (lf 6132957785691270) (lf 21244165136) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8527424074368146) (lf 8951422426589230) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 21271057) (lf 8316587332369420) (lf 21271057) (lf 21271057)) (lf 33355323)) (node (node (lf 14592728181380) (lf 39866392) (lf 14592728181380) (lf 14592728181380)) (node (lf 17205419664554) (lf 8951013599386696) (lf 17205419664554) (lf 17205419664554)) (node (lf 63003) (lf 8598063384919060) (lf 63003) (lf 63003)) (lf 206083)) (node (node (lf 87715) (lf 47212572) (lf 87715) (lf 87715)) (node (lf 25683648159) (lf 16383606840388) (lf 25683648159) (lf 25683648159)) (node (lf 61196965) (lf 13491315439654) (lf 61196965) (lf 61196965)) (lf 213321)))) (node (node (node (node (lf 75403) (lf 214359) (lf 75403) (lf 75403)) (node (lf 5513169417) (lf 54041628) (lf 5513169417) (lf 5513169417)) (node (lf 100933) (lf 6203737748031496) (lf 100933) (lf 100933)) (node (lf 119401) (lf 9019316733239338) (lf 119401) (lf 119401))) (node (node (lf 44899979) (lf 47269428) (lf 44899979) (lf 44899979)) (node (lf 25681548967) (lf 52465704) (lf 25681548967) (lf 25681548967)) (node (lf 5984586549879670796) (lf 6203738284902412) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 33872489) (lf 16244131530812) (lf 33872489) (lf 33872489))) (node (node (lf 10884489737) (lf 6767925729979408) (lf 10884489737) (lf 10884489737)) (node (lf 64318101) (lf 8880504731375668) (lf 64318101) (lf 64318101)) (node (lf 15725791765) (lf 7329638468569102) (lf 15725791765) (lf 15725791765)) (lf 6849983638762731580)) (node (node (lf 14863981684872) (lf 25004373016) (lf 14863981684872) (lf 14863981684872)) (node (lf 16794286621) (lf 14527762571272) (lf 16794286621) (lf 16794286621)) (node (lf 113365) (lf 8315216164049956) (lf 113365) (lf 113365)) (lf 217375))) (node (node (node (lf 18106885) (lf 216433) (lf 18106885) (lf 18106885)) (node (lf 16103756350602) (lf 6556271619103774) (lf 16103756350602) (lf 16103756350602)) (node (lf 101959) (lf 8174474916549640) (lf 101959) (lf 101959)) (node (lf 62772939) (lf 8316591358901290) (lf 62772939) (lf 62772939))) (node (node (lf 14038137640068) (lf 17483234322499) (lf 14038137640068) (lf 14038137640068)) (node (lf 8737021481) (lf 7260510969424942) (lf 8737021481) (lf 8737021481)) (node (lf 8318658068976780) (lf 11701117277196) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 65923827) (lf 17624968783932) (lf 65923827) (lf 65923827))) (node (node (lf 14317311563912) (lf 27418204176) (lf 14317311563912) (lf 14317311563912)) (node (lf 33199842983) (lf 33870641206) (lf 33199842983) (lf 33199842983)) (node (lf 60951) (lf 5992633124538388) (lf 60951) (lf 60951)) (lf 6886012574026480702)) (node (node (lf 16005645) (lf 8951419473799192) (lf 16005645) (lf 16005645)) (node (lf 8471211567) (lf 28362962980) (lf 8471211567) (lf 8471211567)) (node (lf 67219664) (lf 13078728570916) (lf 67219664) (lf 67219664)) (lf 220463))) (node (node (node (lf 39654023) (lf 210303) (lf 39654023) (lf 39654023)) (node (lf 16015885) (lf 8949633572697118) (lf 16015885) (lf 16015885)) (node (lf 5912387943877871624) (lf 7331424369671176) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 33885115596) (lf 16241447172144) (lf 33885115596) (lf 33885115596))) (node (node (lf 27821153931) (lf 11976528377872) (lf 27821153931) (lf 27821153931)) (node (lf 91699) (lf 8880229048160302) (lf 91699) (lf 91699)) (node (lf 14321487285390) (lf 9019312706707468) (lf 14321487285390) (lf 14321487285390)) (node (lf 8883330578753716) (lf 8601373194116200) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 4974933053048890372) (lf 17475181230104) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8202774059) (lf 33871689786) (lf 8202774059) (lf 8202774059)) (node (lf 23368217) (lf 8174888844025876) (lf 23368217) (lf 23368217)) (lf 17347443265)) (node (node (lf 17055257) (lf 28476198940) (lf 17055257) (lf 17055257)) (node (lf 25954184879) (lf 25523158076) (lf 25954184879) (lf 25954184879)) (node (lf 124611) (lf 9023164218658852) (lf 124611) (lf 124611)) (lf 197951))) (node (node (node (lf 20573393541) (lf 51195928) (lf 20573393541) (lf 20573393541)) (node (lf 14910510607) (lf 45636648) (lf 14910510607) (lf 14910510607)) (node (lf 8177645701662856) (lf 9776971914252) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 34288279215) (lf 13080607619122) (lf 34288279215) (lf 34288279215))) (node (node (lf 7259959083474566) (lf 13213483683856) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8201201173) (lf 6556824327711796) (lf 8201201173) (lf 8201201173)) (node (lf 54894281) (lf 9020687096252428) (lf 54894281) (lf 54894281)) (lf 66451131)) (node (node (lf 41759383) (lf 6415533324393496) (lf 41759383) (lf 41759383)) (node (lf 8809174868251802) (lf 34143796296) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 128733) (lf 8601224480872468) (lf 128733) (lf 128733)) (lf 201993)) (node (node (lf 5263726380768838660) (lf 17479207775260) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8950050334534830) (lf 5850244757067784) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 64342725) (lf 16377544472614) (lf 64342725) (lf 64342725)) (lf 212301))))) (node (node (node (node (node (lf 34323) (lf 213327) (lf 34323) (lf 34323)) (node (lf 15692243223684) (lf 17342305170460) (lf 15692243223684) (lf 15692243223684)) (node (lf 33849917) (lf 8172413332232200) (lf 33849917) (lf 33849917)) (node (lf 29151847) (lf 8317827772620838) (lf 29151847) (lf 29151847))) (node (node (lf 7047339141565572) (lf 83484) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 5444222897855681550) (lf 47737896) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 53843595) (lf 5991532539160588) (lf 53843595) (lf 53843595)) (node (lf 17486885526702) (lf 17616110385202) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 10876100109) (lf 6556269740055568) (lf 10876100109) (lf 10876100109)) (node (lf 8201194005) (lf 25011713076) (lf 8201194005) (lf 8201194005)) (node (lf 54893201) (lf 8389842295115788) (lf 54893201) (lf 54893201)) (lf 65918651)) (node (node (lf 41758343) (lf 6556683130660888) (lf 41758343) (lf 41758343)) (node (lf 16021045) (lf 28508203086) (lf 16021045) (lf 16021045)) (node (lf 128715) (lf 11429460593700) (lf 128715) (lf 128715)) (lf 197903))) (node (node (node (lf 6836920372497540) (lf 217435) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6587435529) (lf 12390725865502) (lf 6587435529) (lf 6587435529)) (node (lf 5840189336935760900) (lf 8385168833792008) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 31333140680) (lf 8597241703982122) (lf 31333140680) (lf 31333140680))) (node (node (lf 72205) (lf 51213370) (lf 72205) (lf 72205)) (node (lf 32128196263) (lf 14596199980072) (lf 32128196263) (lf 32128196263)) (node (lf 31863445133) (lf 8174063136557068) (lf 31863445133) (lf 31863445133)) (node (lf 33870417) (lf 16383181627452) (lf 33870417) (lf 33870417))) (node (node (lf 23794622089) (lf 7190413076100112) (lf 23794622089) (lf 23794622089)) (node (lf 10911423350197270) (lf 34138553396) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 32939281045) (lf 11701385712654) (lf 32939281045) (lf 32939281045)) (lf 34021432029)) (node (node (lf 41760403) (lf 8879676339552280) (lf 41760403) (lf 41760403)) (node (lf 97855) (lf 28356671500) (lf 97855) (lf 97855)) (node (lf 66435789) (lf 6697147352768548) (lf 66435789) (lf 66435789)) (lf 207141))) (node (node (node (lf 39131781) (lf 203659) (lf 39131781) (lf 39131781)) (node (lf 12867085) (lf 6556683935967262) (lf 12867085) (lf 12867085)) (node (lf 60661447) (lf 6697143594672136) (lf 60661447) (lf 60661447)) (node (lf 28625485) (lf 8389846321647658) (lf 28625485) (lf 28625485))) (node (node (lf 6316368399) (lf 10464695169040) (lf 6316368399) (lf 6316368399)) (node (lf 33329) (lf 7049679613228078) (lf 33329) (lf 33329)) (node (lf 6020685853485732934) (lf 8315212942824460) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 125557) (lf 8177094309748804) (lf 125557) (lf 125557))) (node (node (lf 47000211) (lf 33860679696) (lf 47000211) (lf 47000211)) (node (lf 48065177) (lf 7472855764734010) (lf 48065177) (lf 48065177)) (node (lf 111255) (lf 9018489146722324) (lf 111255) (lf 111255)) (lf 34560931519)) (node (node (lf 5155429569463331854) (lf 13215362726940) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062196767) (lf 14523744937002) (lf 17062196767) (lf 17062196767)) (node (lf 120549) (lf 16377276037156) (lf 120549) (lf 120549)) (lf 207155))) (node (node (node (lf 43855495) (lf 219519) (lf 43855495) (lf 43855495)) (node (lf 28592653) (lf 8950045889560606) (lf 28592653) (lf 28592653)) (node (lf 31327621829) (lf 8388192490790920) (lf 31327621829) (lf 31327621829)) (node (lf 29150799) (lf 8175854674803760) (lf 29150799) (lf 29150799))) (node (node (lf 27829019279) (lf 17336668010512) (lf 27829019279) (lf 27829019279)) (node (lf 25146780339) (lf 8950872670771246) (lf 25146780339) (lf 25146780339)) (node (lf 10892384841) (lf 15961736378380) (lf 10892384841) (lf 10892384841)) (node (lf 64874167) (lf 9023998784497774) (lf 64874167) (lf 64874167))) (node (node (lf 28635902613) (lf 7469964983286808) (lf 28635902613) (lf 28635902613)) (node (lf 5660817756472759322) (lf 27699223616) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 111257) (lf 9019451219403796) (lf 111257) (lf 111257)) (lf 67501761)) (node (node (lf 17052177) (lf 13217510218780) (lf 17052177) (lf 17052177)) (node (lf 34276212383) (lf 31999188028) (lf 34276212383) (lf 34276212383)) (node (lf 27576869) (lf 6204154091426854) (lf 27576869) (lf 27576869)) (lf 219457)))) (node (node (node (node (lf 75397) (lf 221519) (lf 75397) (lf 75397)) (node (lf 5299825684776764422) (lf 17343110479900) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 34544647857) (lf 7328125834763272) (lf 34544647857) (lf 34544647857)) (node (lf 61198023) (lf 12117460672554) (lf 61198023) (lf 61198023))) (node (node (lf 13764334260868) (lf 13426109218846) (lf 13764334260868) (lf 13764334260868)) (node (lf 23802500751) (lf 14181197181992) (lf 23802500751) (lf 23802500751)) (node (lf 14649955853) (lf 6695219986180108) (lf 14649955853) (lf 14649955853)) (node (lf 29153841) (lf 14319173532732) (lf 29153841) (lf 29153841))) (node (node (lf 12853775) (lf 8948807059921936) (lf 12853775) (lf 12853775)) (node (lf 10844766129644564) (lf 7261198969503796) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 58963) (lf 9023435875342348) (lf 58963) (lf 58963)) (lf 17346914877)) (node (node (lf 78361) (lf 24199063576) (lf 78361) (lf 78361)) (node (lf 32799291) (lf 8954175500646478) (lf 32799291) (lf 32799291)) (node (lf 113245) (lf 9018628733160484) (lf 113245) (lf 113245)) (lf 198933))) (node (node (node (lf 9703941) (lf 197987) (lf 9703941) (lf 9703941)) (node (lf 87595) (lf 14039999598622) (lf 87595) (lf 87595)) (node (lf 30791801541) (lf 7329775102217224) (lf 30791801541) (lf 30791801541)) (node (lf 29153899) (lf 15965762910250) (lf 29153899) (lf 29153899))) (node (node (lf 10342373893) (lf 52512328) (lf 10342373893) (lf 10342373893)) (node (lf 8386960926004390) (lf 17483234322472) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 31864494733) (lf 9018488072980492) (lf 31864494733) (lf 31864494733)) (node (lf 12956659814027344) (lf 16386402865212) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 28089588361) (lf 7190825392963600) (lf 28089588361) (lf 28089588361)) (node (lf 48064167) (lf 26891292726) (lf 48064167) (lf 48064167)) (node (lf 8599858840176788) (lf 12251141530638) (lf 8599858840176788) (lf 8599858840176788)) (lf 17626208786652)) (node (node (lf 49100427) (lf 27420301336) (lf 49100427) (lf 49100427)) (node (lf 17062723131) (lf 14522665423892) (lf 17062723131) (lf 17062723131)) (node (lf 58045137) (lf 8315628480913444) (lf 58045137) (lf 58045137)) (lf 204071))) (node (node (node (lf 51718789) (lf 211325) (lf 51718789) (lf 51718789)) (node (lf 28595749) (lf 24200636446) (lf 28595749) (lf 28595749)) (node (lf 14114132549) (lf 8597099701624840) (lf 14114132549) (lf 14114132549)) (node (lf 55885) (lf 9023439901874218) (lf 55885) (lf 55885))) (node (node (lf 10611334663) (lf 6765864145661968) (lf 10611334663) (lf 10611334663)) (node (lf 17064465) (lf 25010140206) (lf 17064465) (lf 17064465)) (node (lf 28105873039) (lf 12113434140684) (lf 28105873039) (lf 28105873039)) (node (lf 34021427893) (lf 8319482677219408) (lf 34021427893) (lf 34021427893))) (node (node (lf 76309) (lf 20411594776) (lf 76309) (lf 76309)) (node (lf 25817606296) (lf 8880505536682042) (lf 25817606296) (lf 25817606296)) (node (lf 126663) (lf 6274520420209684) (lf 126663) (lf 126663)) (lf 17626477227246)) (node (node (lf 25543128206) (lf 14589757504540) (lf 25543128206) (lf 25543128206)) (node (lf 17062190623) (lf 16246161070122) (lf 17062190623) (lf 17062190623)) (node (lf 120551) (lf 8316590553594916) (lf 120551) (lf 120551)) (lf 214327))) (node (node (node (lf 5509489161) (lf 14044983498768) (lf 5509489161) (lf 5509489161)) (node (lf 6589009423) (lf 8950870523287582) (lf 6589009423) (lf 6589009423)) (node (lf 31329723081) (lf 8390116636153864) (lf 31329723081) (lf 31329723081)) (node (lf 17074789935) (lf 8388197859500080) (lf 17074789935) (lf 17074789935))) (node (node (lf 23529856647) (lf 6344063994313744) (lf 23529856647) (lf 23529856647)) (node (lf 6556824359486610) (lf 8951010109725742) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 21274129) (lf 17611010111500) (lf 21274129) (lf 21274129)) (lf 128635)) (node (node (lf 14592728181394) (lf 12389920559128) (lf 14592728181394) (lf 14592728181394)) (node (lf 25145726619) (lf 27432884296) (lf 25145726619) (lf 25145726619)) (node (lf 42571) (lf 16375128553492) (lf 42571) (lf 42571)) (lf 199555)) (node (node (lf 26147) (lf 17478134029340) (lf 26147) (lf 26147)) (node (lf 25684696735) (lf 34393335356) (lf 25684696735) (lf 25684696735)) (node (lf 62247653) (lf 12116923801638) (lf 62247653) (lf 62247653)) (lf 200005)))) (node (node (node (node (lf 75399) (lf 217429) (lf 75399) (lf 75399)) (node (lf 15829951136902) (lf 53516316) (lf 15829951136902) (lf 15829951136902)) (node (lf 101059) (lf 7328538151626760) (lf 101059) (lf 101059)) (node (lf 64868007) (lf 8174891796815914) (lf 64868007) (lf 64868007))) (node (node (lf 40704651) (lf 83496) (lf 40704651) (lf 40704651)) (node (lf 32124526247) (lf 50364456) (lf 32124526247) (lf 32124526247)) (node (lf 5984022775292528652) (lf 8595176093132812) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 33873489) (lf 16793084132412) (lf 33873489) (lf 33873489))) (node (node (lf 21242381) (lf 8878850632083472) (lf 21242381) (lf 21242381)) (node (lf 32930883237) (lf 26890768436) (lf 32930883237) (lf 32930883237)) (node (lf 124627) (lf 5992632319232014) (lf 124627) (lf 124627)) (lf 6849983639570143292)) (node (node (lf 40184457) (lf 24467500056) (lf 40184457) (lf 40184457)) (node (lf 16794286645) (lf 34157427836) (lf 16794286645) (lf 16794286645)) (node (lf 32815693) (lf 6696735035905060) (lf 32815693) (lf 32815693)) (lf 218397))) (node (node (node (lf 18094597) (lf 211313) (lf 18094597) (lf 18094597)) (node (lf 31590276779) (lf 17475986542622) (lf 31590276779) (lf 31590276779)) (node (lf 8036082504795268) (lf 6204150064894984) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62248651) (lf 17615036643370) (lf 62248651) (lf 62248651))) (node (node (lf 27552717445) (lf 54101582) (lf 27552717445) (lf 27552717445)) (node (lf 90673) (lf 24204830766) (lf 90673) (lf 90673)) (node (lf 8318658068976836) (lf 9018625511934988) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 12956659544530992) (lf 16799258171452) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 14313150027912) (lf 7472850127589392) (lf 14313150027912) (lf 14313150027912)) (node (lf 64847543) (lf 7473267544726582) (lf 64847543) (lf 64847543)) (node (lf 61011) (lf 8317824551395342) (lf 61011) (lf 61011)) (lf 17347436095)) (node (node (lf 8194897421) (lf 8880638412233752) (lf 8194897421) (lf 8194897421)) (node (lf 8740691487) (lf 16383594257428) (lf 8740691487) (lf 8740691487)) (node (lf 57782480) (lf 12254094320676) (lf 57782480) (lf 57782480)) (lf 207147))) (node (node (node (lf 10228231) (lf 217469) (lf 10228231) (lf 10228231)) (node (lf 16015909) (lf 7471889933956126) (lf 16015909) (lf 16015909)) (node (lf 5912387943877872708) (lf 16236078462984) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 17349179197644) (lf 13492657616944) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 4866635143709728266) (lf 8876926486720528) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 25816292496) (lf 25815449646) (lf 25816292496) (lf 25816292496)) (node (lf 32132404879) (lf 8315625259687948) (lf 32132404879) (lf 32132404879)) (node (lf 17350255036596) (lf 8390129521055848) (lf 17350255036596) (lf 17350255036596))) (node (node (lf 11422415381) (lf 14588952197144) (lf 11422415381) (lf 11422415381)) (node (lf 95803) (lf 28502960186) (lf 95803) (lf 95803)) (node (lf 111193) (lf 9018901463585812) (lf 111193) (lf 111193)) (lf 17557085609150)) (node (node (lf 8141329) (lf 24172843036) (lf 8141329) (lf 8141329)) (node (lf 25954186927) (lf 23912544306) (lf 25954186927) (lf 25954186927)) (node (lf 124651) (lf 9021514951204900) (lf 124651) (lf 124651)) (lf 217403))) (node (node (node (lf 4757210232804084740) (lf 12391423174680) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6319525391) (lf 33864349726) (lf 6319525391) (lf 6319525391)) (node (lf 8177095005538440) (lf 5780013988191244) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 34288291535) (lf 9023165829271600) (lf 34288291535) (lf 34288291535))) (node (node (lf 7258857692533894) (lf 8877338803584016) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8527424342803602) (lf 33868544046) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 28105874121) (lf 8598062311177228) (lf 28105874121) (lf 28105874121)) (lf 66976507)) (node (node (lf 14430743) (lf 17337741758488) (lf 14430743) (lf 14430743)) (node (lf 17205419664538) (lf 28506630216) (lf 17205419664538) (lf 17205419664538)) (node (lf 6237280849675981850) (lf 8388194101403668) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 207763)) (node (node (lf 91811) (lf 12806265531420) (lf 91811) (lf 91811)) (node (lf 34275684015) (lf 16799283079276) (lf 34275684015) (lf 34275684015)) (node (lf 64346853) (lf 14315952306214) (lf 64346853) (lf 64346853)) (lf 214345)))) (node (node (node (node (lf 83595) (lf 217431) (lf 83595) (lf 83595)) (node (lf 14103629349) (lf 17482429013020) (lf 14103629349) (lf 14103629349)) (node (lf 11428729413) (lf 11288263542792) (lf 11428729413) (lf 11428729413)) (node (lf 27562537) (lf 12254899627050) (lf 27562537) (lf 27562537))) (node (node (lf 53288587) (lf 51210292) (lf 53288587) (lf 53288587)) (node (lf 23533014671) (lf 17344184225832) (lf 23533014671) (lf 23533014671)) (node (lf 5984586550283110412) (lf 6274107029604364) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 28627537) (lf 16381571008572) (lf 28627537) (lf 28627537))) (node (node (lf 21258769) (lf 7260506942893072) (lf 21258769) (lf 21258769)) (node (lf 32930876053) (lf 27696077876) (lf 32930876053) (lf 32930876053)) (node (lf 6128983214411523140) (lf 8314800894396430) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 34560407277)) (node (node (lf 79387) (lf 8879264022688792) (lf 79387) (lf 79387)) (node (lf 16017949) (lf 14518905216012) (lf 16017949) (lf 16017949)) (node (lf 113357) (lf 8385584908751908) (lf 113357) (lf 113357)) (lf 218399))) (node (node (node (lf 37032581) (lf 218023) (lf 37032581) (lf 37032581)) (node (lf 16105366963338) (lf 6767377853209630) (lf 16105366963338) (lf 16105366963338)) (node (lf 20746823) (lf 8315212405953544) (lf 20746823) (lf 20746823)) (node (lf 62772907) (lf 8598066337709098) (lf 62772907) (lf 62772907))) (node (node (lf 27418237578) (lf 66143868) (lf 27418237578) (lf 27418237578)) (node (lf 12869161) (lf 7471617203530798) (lf 12869161) (lf 12869161)) (node (lf 8318657665534092) (lf 6696731814679564) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 64349875) (lf 7331843934292030) (lf 64349875) (lf 64349875))) (node (node (lf 75283) (lf 8880499899537424) (lf 75283) (lf 75283)) (node (lf 25683644055) (lf 34139077686) (lf 25683644055) (lf 25683644055)) (node (lf 6165082517612825622) (lf 6203739358644244) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 6886012573489609790)) (node (node (lf 8194894349) (lf 33862776856) (lf 8194894349) (lf 8194894349)) (node (lf 8471211551) (lf 16246159497252) (lf 8471211551) (lf 8471211551)) (node (lf 52837) (lf 13491047004196) (lf 52837) (lf 52837)) (lf 197939))) (node (node (node (lf 43848327) (lf 211867) (lf 43848327) (lf 43848327)) (node (lf 28604977) (lf 7050089782607902) (lf 28604977) (lf 28604977)) (node (lf 31325523653) (lf 8316586795498504) (lf 31325523653) (lf 31325523653)) (node (lf 17349179197644) (lf 16378886649904) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 21378702983) (lf 12801165244432) (lf 21378702983) (lf 21378702983)) (node (lf 7933291059) (lf 8950597792862254) (lf 7933291059) (lf 7933291059)) (node (lf 16383207117966) (lf 12250873095180) (lf 16383207117966) (lf 16383207117966)) (node (lf 17350251358388) (lf 9023997979191400) (lf 17350251358388) (lf 17350251358388))) (node (node (lf 24333593235) (lf 10878088920088) (lf 24333593235) (lf 24333593235)) (node (lf 8202774043) (lf 34140126266) (lf 8202774043) (lf 8202774043)) (node (lf 111317) (lf 8315626333429780) (lf 111317) (lf 111317)) (lf 33881665)) (node (node (lf 17055249) (lf 20508) (lf 17055249) (lf 17055249)) (node (lf 25954184863) (lf 28369779772) (lf 25954184863) (lf 25954184863)) (node (lf 124579) (lf 8390120394250276) (lf 124579) (lf 124579)) (lf 203071))) (node (node (node (lf 27015844485) (lf 26213891100) (lf 27015844485) (lf 27015844485)) (node (lf 8468057615) (lf 17340694551592) (lf 8468057615) (lf 8468057615)) (node (lf 104011) (lf 8172551308057612) (lf 104011) (lf 104011)) (node (lf 17486886587598) (lf 13492926052402) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 74257) (lf 14587878461456) (lf 74257) (lf 74257)) (node (lf 15719492147) (lf 7260511774731316) (lf 15719492147) (lf 15719492147)) (node (lf 28105872017) (lf 8177086793555980) (lf 28105872017) (lf 28105872017)) (lf 66975475)) (node (node (lf 40185479) (lf 6556270813797400) (lf 40185479) (lf 40185479)) (node (lf 8740173365) (lf 27702369356) (lf 8740173365) (lf 8740173365)) (node (lf 113307) (lf 9023436949084180) (lf 113307) (lf 113307)) (lf 206089)) (node (node (lf 30783392389) (lf 13219120837660) (lf 30783392389) (lf 30783392389)) (node (lf 98881) (lf 6202088480577544) (lf 98881) (lf 98881)) (node (lf 64342693) (lf 16789862905894) (lf 64342693) (lf 64342693)) (lf 215373))))) (node (node (node (node (node (lf 4650039322884967428) (lf 215375) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7394316839) (lf 17479744648220) (lf 7394316839) (lf 7394316839)) (node (lf 11267803901884464) (lf 8594625800443912) (lf 11267803901884464) (lf 11267803901884464)) (node (lf 27577895) (lf 8319477040074790) (lf 27577895) (lf 27577895))) (node (node (lf 13763258682500) (lf 99868) (lf 13763258682500) (lf 13763258682500)) (node (lf 5444222897855679502) (lf 17341768297512) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 8247326714725514) (lf 6202638773266444) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29153897) (lf 8316592432643122) (lf 29153897) (lf 29153897))) (node (node (lf 4464137) (lf 6767375974161424) (lf 4464137) (lf 4464137)) (node (lf 15719492133) (lf 8879267780785204) (lf 15719492133) (lf 15719492133)) (node (lf 54891153) (lf 9023160997433356) (lf 54891153) (lf 54891153)) (lf 8954181570909370)) (node (node (lf 48053911) (lf 6767789364766744) (lf 48053911) (lf 48053911)) (node (lf 8202775069) (lf 8951426721556558) (lf 8202775069) (lf 8202775069)) (node (lf 104091) (lf 7329778860313636) (lf 104091) (lf 104091)) (lf 200975))) (node (node (node (lf 68101) (lf 218459) (lf 68101) (lf 68101)) (node (lf 14105727525) (lf 12803044298782) (lf 14105727525) (lf 14105727525)) (node (lf 28642218693) (lf 9018487536109576) (lf 28642218693) (lf 28642218693)) (node (lf 61197512) (lf 13079533877290) (lf 61197512) (lf 61197512))) (node (node (lf 7610893) (lf 17479754382394) (lf 7610893) (lf 7610893)) (node (lf 32123997839) (lf 54041640) (lf 32123997839) (lf 32123997839)) (node (lf 31864494789) (lf 8314800625960972) (lf 31864494789) (lf 31864494789)) (node (lf 33870385) (lf 16795500060732) (lf 33870385) (lf 33870385))) (node (node (lf 28089589385) (lf 7260781820802064) (lf 28089589385) (lf 28089589385)) (node (lf 10915272581735462) (lf 7471893155181622) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 8600134121530564) (lf 8315213211259918) (lf 8600134121530564) (lf 8600134121530564)) (lf 9024618900871388)) (node (node (lf 41760395) (lf 7472851201331224) (lf 41760395) (lf 41760395)) (node (lf 8740697655) (lf 16374054823436) (lf 8740697655) (lf 8740697655)) (node (lf 48719) (lf 6908253586874404) (lf 48719) (lf 48719)) (lf 197927))) (node (node (node (lf 43326085) (lf 215971) (lf 43326085) (lf 43326085)) (node (lf 28598827) (lf 6767790170073118) (lf 28598827) (lf 28598827)) (node (lf 54365831) (lf 7330462296989704) (lf 54365831) (lf 54365831)) (node (lf 55909) (lf 8600952555753514) (lf 55909) (lf 55909))) (node (node (lf 10611335695) (lf 10464698314768) (lf 10611335695) (lf 10611335695)) (node (lf 25105) (lf 7190417102631982) (lf 25105) (lf 25105)) (node (lf 6020121941324106766) (lf 8385581687526412) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16807930421) (lf 8319481066606660) (lf 16807930421) (lf 16807930421))) (node (node (lf 47001235) (lf 34129116176) (lf 47001235) (lf 47001235)) (node (lf 50687641) (lf 26892341306) (lf 50687641) (lf 50687641)) (node (lf 108231) (lf 6203876797598740) (lf 108231) (lf 108231)) (lf 34560929519)) (node (node (lf 25677346447) (lf 13765120637980) (lf 25677346447) (lf 25677346447)) (node (lf 8470158879) (lf 28364535850) (lf 8470158879) (lf 8470158879)) (node (lf 124645) (lf 16789594470436) (lf 124645) (lf 124645)) (lf 214325))) (node (node (node (lf 52252295) (lf 26210220048) (lf 52252295) (lf 52252295)) (node (lf 28604941) (lf 26885001246) (lf 28604941) (lf 28604941)) (node (lf 28104297097) (lf 8599298724896776) (lf 28104297097) (lf 28104297097)) (node (lf 33349199) (lf 8386960908909616) (lf 33349199) (lf 33349199))) (node (node (lf 23529856651) (lf 17474107488272) (lf 23529856651) (lf 23529856651)) (node (lf 25146254995) (lf 7473266470984750) (lf 25146254995) (lf 25146254995)) (node (lf 21274189) (lf 16236615333900) (lf 21274189) (lf 21274189)) (lf 66973415)) (node (node (lf 28635900549) (lf 21246262296) (lf 28635900549) (lf 28635900549)) (node (lf 25684698779) (lf 28504533056) (lf 25684698779) (lf 25684698779)) (node (lf 56988313) (lf 13076581087252) (lf 56988313) (lf 56988313)) (lf 67500737)) (node (node (lf 18979) (lf 14179586563100) (lf 18979) (lf 18979)) (node (lf 25684700847) (lf 32779576892) (lf 25684700847) (lf 25684700847)) (node (lf 30722629) (lf 6274522836128806) (lf 30722629) (lf 30722629)) (lf 220481)))) (node (node (node (node (lf 83589) (lf 211285) (lf 83589) (lf 83589)) (node (lf 12530342511750) (lf 17480549957660) (lf 12530342511750) (lf 12530342511750)) (node (lf 67470001) (lf 8313288260590600) (lf 67470001) (lf 67470001)) (node (lf 61197991) (lf 6697148158074922) (lf 61197991) (lf 61197991))) (node (node (lf 3938827) (lf 51199006) (lf 3938827) (lf 3938827)) (node (lf 32124526251) (lf 48788520) (lf 32124526251) (lf 32124526251)) (node (lf 10891856397) (lf 6906326220285964) (lf 10891856397) (lf 10891856397)) (node (lf 33873513) (lf 15968447265852) (lf 33873513) (lf 33873513))) (node (node (lf 10884489743) (lf 7190000759236624) (lf 10884489743) (lf 10884489743)) (node (lf 47539877) (lf 7472305203609652) (lf 47539877) (lf 47539877)) (node (lf 42515) (lf 9023985631160332) (lf 42515) (lf 42515)) (lf 17346910781)) (node (node (lf 6564361) (lf 8878851705825304) (lf 6564361) (lf 6564361)) (node (lf 16793237021) (lf 33878505556) (lf 16793237021) (lf 16793237021)) (node (lf 24422989) (lf 6204153822991396) (lf 24422989) (lf 24422989)) (lf 206101))) (node (node (node (lf 18092549) (lf 202083) (lf 18092549) (lf 18092549)) (node (lf 15490603) (lf 14177439076382) (lf 15490603) (lf 15490603)) (node (lf 28642216581) (lf 8174200038640648) (lf 28642216581) (lf 28642216581)) (node (lf 29152811) (lf 16240641865770) (lf 29152811) (lf 29152811))) (node (node (lf 20199949) (lf 52528712) (lf 20199949) (lf 20199949)) (node (lf 8386960926004366) (lf 66123816) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 29715958413) (lf 6203875723856908) (lf 29715958413) (lf 29715958413)) (node (lf 12955422593949744) (lf 16798721298492) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 28097979021) (lf 7261194137665552) (lf 28097979021) (lf 28097979021)) (node (lf 48064151) (lf 27428165686) (lf 48064151) (lf 48064151)) (node (lf 8600133718083732) (lf 14312731080718) (lf 8600133718083732) (lf 8600133718083732)) (lf 17419646130396)) (node (node (lf 12803069781130) (lf 8880500973279256) (lf 12803069781130) (lf 12803069781130)) (node (lf 8740695599) (lf 28358768660) (lf 8740695599) (lf 8740695599)) (node (lf 67484369) (lf 8385997225615396) (lf 67484369) (lf 67484369)) (lf 207143))) (node (node (node (lf 51726981) (lf 212349) (lf 51726981) (lf 51726981)) (node (lf 16012813) (lf 8878852511131678) (lf 16012813) (lf 16012813)) (node (lf 10890807817) (lf 7330599735944200) (lf 10890807817) (lf 10890807817)) (node (lf 32823885) (lf 9023989657692202) (lf 32823885) (lf 32823885))) (node (node (lf 10615537167) (lf 7188076613873680) (lf 10615537167) (lf 10615537167)) (node (lf 25950510737) (lf 8879266975478830) (lf 25950510737) (lf 25950510737)) (node (lf 28105870991) (lf 6908250365648908) (lf 28105870991) (lf 28105870991)) (node (lf 34021419701) (lf 8390126299830352) (lf 34021419701) (lf 34021419701))) (node (node (lf 7121154581) (lf 12802238986264) (lf 7121154581) (lf 7121154581)) (node (lf 47802520) (lf 8950874281383994) (lf 47802520) (lf 47802520)) (node (lf 102039) (lf 11702191019028) (lf 102039) (lf 102039)) (lf 17626477227198)) (node (node (lf 25543126158) (lf 41434140) (lf 25543126158) (lf 25543126158)) (node (lf 5730834862954798110) (lf 16795916888106) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 124647) (lf 8177090014781476) (lf 124647) (lf 124647)) (lf 210235))) (node (node (node (lf 9804456457) (lf 42803216) (lf 9804456457) (lf 9804456457)) (node (lf 14911036967) (lf 27690310686) (lf 14911036967) (lf 14911036967)) (node (lf 31327621769) (lf 8601222870259720) (lf 31327621769) (lf 31327621769)) (node (lf 34288293583) (lf 8599304093605936) (lf 34288293583) (lf 34288293583))) (node (node (lf 27824823943) (lf 6414432739015696) (lf 27824823943) (lf 27824823943)) (node (lf 8527424343074466) (lf 28499814446) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 21273161) (lf 6909212438330380) (lf 21273161) (lf 21273161)) (lf 33356411)) (node (node (lf 7471476828873860) (lf 12802238992408) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 33737762475) (lf 7473269960645704) (lf 33737762475) (lf 33737762475)) (node (lf 63051) (lf 16787446986772) (lf 63051) (lf 63051)) (lf 199939)) (node (node (lf 84643) (lf 12805997094940) (lf 84643) (lf 84643)) (node (lf 34275686063) (lf 34415116348) (lf 34275686063) (lf 34275686063)) (node (lf 64344805) (lf 6697147621204006) (lf 64344805) (lf 64344805)) (lf 202053)))) (node (node (node (node (lf 83591) (lf 218453) (lf 83591) (lf 83591)) (node (lf 8104935922943110) (lf 17344721098780) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 102083) (lf 5851894024521736) (lf 102083) (lf 102083)) (node (lf 60657319) (lf 8315629286219818) (lf 60657319) (lf 60657319))) (node (node (lf 44898955) (lf 99880) (lf 44898955) (lf 44898955)) (node (lf 32128197295) (lf 17480549957672) (lf 32128197295) (lf 32128197295)) (node (lf 5984585725245949964) (lf 9017388561344524) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 33873457) (lf 17617720998972) (lf 33873457) (lf 33873457))) (node (node (lf 12853769) (lf 8949219376785424) (lf 12853769) (lf 12853769)) (node (lf 47532693) (lf 8880229853466676) (lf 47532693) (lf 47532693)) (node (lf 108179) (lf 6203738553337870) (lf 108179) (lf 108179)) (lf 6849983639570135100)) (node (node (lf 56963733) (lf 8878989144779800) (lf 56963733) (lf 56963733)) (node (lf 17070621) (lf 14522662278152) (lf 17070621) (lf 17070621)) (node (lf 24418845) (lf 7330053738222628) (lf 24418845) (lf 24418845)) (lf 220445))) (node (node (node (lf 9710085) (lf 213361) (lf 9710085) (lf 9710085)) (node (lf 12805221467274) (lf 6345165384997918) (lf 12805221467274) (lf 12805221467274)) (node (lf 8036632260609156) (lf 11700580406280) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62248619) (lf 6909216464862250) (lf 62248619) (lf 62248619))) (node (node (lf 19364385924) (lf 55674452) (lf 19364385924) (lf 19364385924)) (node (lf 12869161) (lf 6556823522405422) (lf 12869161) (lf 12869161)) (node (lf 7754883078391948) (lf 6204150601765900) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 30729779) (lf 17623895038012) (lf 30729779) (lf 30729779))) (node (node (lf 14317311564940) (lf 26881331216) (lf 14317311564940) (lf 14317311564940)) (node (lf 48058007) (lf 27696602166) (lf 48058007) (lf 48058007)) (node (lf 60999) (lf 8388193296097294) (lf 60999) (lf 60999)) (lf 6886012574028586078)) (node (node (lf 7612941) (lf 28494047256) (lf 7612941) (lf 7612941)) (node (lf 17062723119) (lf 14522669618212) (lf 17062723119) (lf 17062723119)) (node (lf 67221720) (lf 8597240898675748) (lf 67221720) (lf 67221720)) (lf 210223))) (node (node (node (lf 10231303) (lf 219517) (lf 10231303) (lf 10231303)) (node (lf 12864013) (lf 25005945886) (lf 12864013) (lf 12864013)) (node (lf 5911824443228325896) (lf 16785836374024) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33885115620) (lf 14317294483504) (lf 33885115620) (lf 33885115620))) (node (node (lf 4866635143709728262) (lf 10877012555792) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 25816292496) (lf 7472854154121262) (lf 25816292496) (lf 25816292496)) (node (lf 32132402831) (lf 8385994004389900) (lf 32132402831) (lf 32132402831)) (node (lf 17350255028404) (lf 8601235755161704) (lf 17350255028404) (lf 17350255028404))) (node (node (lf 4974931403244577796) (lf 39860248) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 8471737907) (lf 8881055292500026) (lf 8471737907) (lf 8471737907)) (node (lf 23374409) (lf 12114507882516) (lf 23374409) (lf 23374409)) (lf 131713)) (node (node (lf 17055261) (lf 25786601500) (lf 17055261) (lf 17055261)) (node (lf 25954186911) (lf 28366633010) (lf 25954186911) (lf 25954186911)) (node (lf 120515) (lf 8319476771639332) (lf 120515) (lf 120515)) (lf 219451))) (node (node (node (lf 4758337232222555140) (lf 12803740038168) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14910510631) (lf 34132786206) (lf 14910510631) (lf 14910510631)) (node (lf 8177644761352328) (lf 5991120222297100) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 34288291503) (lf 8601228238968880) (lf 34288291503) (lf 34288291503))) (node (node (lf 7259957204161670) (lf 8947707548285968) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 92725) (lf 34136980526) (lf 92725) (lf 92725)) (node (lf 54894285) (lf 8316999649232908) (lf 54894285) (lf 54894285)) (lf 66451187)) (node (node (lf 14433815) (lf 17475181236248) (lf 14433815) (lf 14433815)) (node (lf 17205419660442) (lf 8951425916250184) (lf 17205419660442) (lf 17205419660442)) (node (lf 113363) (lf 8600949602963476) (lf 113363) (lf 113363)) (lf 220075)) (node (node (lf 84517) (lf 13218583964700) (lf 84517) (lf 84517)) (node (lf 34275683999) (lf 17624163474515) (lf 34275683999) (lf 34275683999)) (node (lf 62245573) (lf 15965226039334) (lf 62245573) (lf 62245573)) (lf 216393)))) (node (node (node (node (lf 99979) (lf 218455) (lf 99979) (lf 99979)) (node (lf 6587436553) (lf 55617564) (lf 6587436553) (lf 6587436553)) (node (lf 13576213061) (lf 7329637663262728) (lf 13576213061) (lf 13576213061)) (node (lf 31333140680) (lf 6908391831135274) (lf 31333140680) (lf 31333140680))) (node (node (lf 44906123) (lf 12806293058614) (lf 44906123) (lf 44906123)) (node (lf 32123999911) (lf 17481623703592) (lf 32123999911) (lf 32123999911)) (node (lf 31864494795) (lf 11288800413708) (lf 31864494795) (lf 31864494795)) (node (lf 28627505) (lf 17618526308412) (lf 28627505) (lf 28627505))) (node (node (lf 19499129481) (lf 24465402896) (lf 19499129481) (lf 19499129481)) (node (lf 16791892478100) (lf 8880642170330164) (lf 16791892478100) (lf 16791892478100)) (node (lf 6128138514200037396) (lf 8385169639098382) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34023009005)) (node (node (lf 8141339) (lf 8949632767390744) (lf 8141339) (lf 8141339)) (node (lf 32799285) (lf 14521858017292) (lf 32799285) (lf 32799285)) (node (lf 129757) (lf 9018903611069476) (lf 129757) (lf 129757)) (lf 198949))) (node (node (node (lf 39129733) (lf 219505) (lf 39129733) (lf 39129733)) (node (lf 8245948290253962) (lf 23395327006) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 54366919) (lf 8596687384761352) (lf 54366919) (lf 54366919)) (node (lf 65918635) (lf 9020691122784298) (lf 65918635) (lf 65918635))) (node (node (lf 27417449604) (lf 66160252) (lf 27417449604) (lf 27417449604)) (node (lf 17064495) (lf 24473267246) (lf 17064495) (lf 17064495)) (node (lf 8318658068973708) (lf 6907838048785420) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 64874163) (lf 8317830993846334) (lf 64874163) (lf 64874163))) (node (node (lf 13380115) (lf 8950868644239376) (lf 13380115) (lf 13380115)) (node (lf 33201942183) (lf 25818595386) (lf 33201942183) (lf 33201942183)) (node (lf 111315) (lf 6274108103346196) (lf 111315) (lf 111315)) (lf 6885977045520137278)) (node (node (lf 5119330265992800268) (lf 34131213336) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 17062196791) (lf 17620549042212) (lf 17062196791) (lf 17062196791)) (node (lf 54887) (lf 14315683870756) (lf 54887) (lf 54887)) (lf 199987))) (node (node (node (lf 52236935) (lf 213375) (lf 52236935) (lf 52236935)) (node (lf 28598797) (lf 7261196016713758) (lf 28598797) (lf 28598797)) (node (lf 27030030985) (lf 7331836686534664) (lf 27030030985) (lf 27030030985)) (node (lf 33885112524) (lf 16791205083184) (lf 33885112524) (lf 33885112524))) (node (node (lf 27821153927) (lf 13213483677712) (lf 27821153927) (lf 27821153927)) (node (lf 5516420955310679586) (lf 7262022797924398) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 16383207115918) (lf 13075507345420) (lf 16383207115918) (lf 16383207115918)) (node (lf 126583) (lf 8601373730987116) (lf 126583) (lf 126583))) (node (node (lf 28628560531) (lf 6132958833949720) (lf 28628560531) (lf 28628560531)) (node (lf 8471209515) (lf 26893914176) (lf 8471209515) (lf 8471209515)) (node (lf 56994505) (lf 8597101312237588) (lf 56994505) (lf 56994505)) (lf 33880641)) (node (node (lf 7614993) (lf 34124353564) (lf 7614993) (lf 7614993)) (node (lf 34276212407) (lf 28371355708) (lf 34276212407) (lf 34276212407)) (node (lf 8530729332999330) (lf 9023439096567844) (lf 8530729332999330) (lf 8530729332999330)) (lf 209815))) (node (node (node (lf 27017941637) (lf 25007256604) (lf 27017941637) (lf 27017941637)) (node (lf 14914706983) (lf 13218315528232) (lf 14914706983) (lf 14914706983)) (node (lf 20748875) (lf 8313288797461516) (lf 20748875) (lf 20748875)) (node (lf 17486886587566) (lf 16241715607602) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 2285640201) (lf 37769232) (lf 2285640201) (lf 2285640201)) (node (lf 7126927893) (lf 24474840116) (lf 7126927893) (lf 7126927893)) (node (lf 54894225) (lf 8317824282959884) (lf 54894225) (lf 54894225)) (lf 66975467)) (node (node (lf 48050839) (lf 23393754136) (lf 48050839) (lf 48050839)) (node (lf 17070651) (lf 28507678796) (lf 17070651) (lf 17070651)) (node (lf 108235) (lf 9023986704902164) (lf 108235) (lf 108235)) (lf 208137)) (node (node (lf 24202527876) (lf 14043757704220) (lf 24202527876) (lf 24202527876)) (node (lf 17071677) (lf 9638996088840) (lf 17071677) (lf 17071677)) (node (lf 60132005) (lf 17614499772454) (lf 60132005) (lf 60132005)) (lf 216397))))) (node (node (node (node (node (lf 69253) (lf 216399) (lf 69253) (lf 69253)) (node (lf 5298136284355380230) (lf 14044563013660) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 50691761) (lf 9016838268655624) (lf 50691761) (lf 50691761)) (node (lf 29150759) (lf 8389845784776742) (lf 29150759) (lf 29150759))) (node (node (lf 13764332424324) (lf 34142485532) (lf 13764332424324) (lf 13764332424324)) (node (lf 23802500775) (lf 13219120837672) (lf 23802500775) (lf 23802500775)) (node (lf 105037) (lf 6273007517968396) (lf 105037) (lf 105037)) (node (lf 33873517) (lf 9023990731434034) (lf 33873517) (lf 33873517))) (node (node (lf 6581132809) (lf 23391656976) (lf 6581132809) (lf 6581132809)) (node (lf 15719492117) (lf 7050092735397940) (lf 15719492117) (lf 15719492117)) (node (lf 14390073069712) (lf 8390117173024780) (lf 14390073069712) (lf 14390073069712)) (lf 129661)) (node (node (lf 48049799) (lf 7049264343574552) (lf 48049799) (lf 48049799)) (node (lf 16793237045) (lf 33876932686) (lf 16793237045) (lf 16793237045)) (node (lf 128667) (lf 8174203796737060) (lf 128667) (lf 128667)) (lf 203023))) (node (node (node (lf 3412485) (lf 207763) (lf 3412485) (lf 3412485)) (node (lf 14103628297) (lf 13215362732062) (lf 14103628297) (lf 14103628297)) (node (lf 30791799493) (lf 6203875186985992) (lf 30791799493) (lf 30791799493)) (node (lf 61196488) (lf 13491852310570) (lf 61196488) (lf 61196488))) (node (node (lf 10342375949) (lf 50415168) (lf 10342375949) (lf 10342375949)) (node (lf 32128196239) (lf 17482429013032) (lf 32128196239) (lf 32128196239)) (node (lf 28105345677) (lf 8385169370662924) (lf 28105345677) (lf 28105345677)) (node (lf 27566641) (lf 17620136927292) (lf 27566641) (lf 27566641))) (node (node (lf 28097979023) (lf 25002275856) (lf 28097979023) (lf 28097979023)) (node (lf 10915272581735446) (lf 25012237366) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 7755433910044820) (lf 8385581955961870) (lf 7755433910044820) (lf 7755433910044820)) (lf 17626208790764)) (node (node (lf 49102491) (lf 26883428376) (lf 49102491) (lf 49102491)) (node (lf 8740697647) (lf 14519711049742) (lf 8740697647) (lf 8740697647)) (node (lf 65119) (lf 7330466055086116) (lf 65119) (lf 65119)) (lf 200999))) (node (node (node (lf 51714693) (lf 199555) (lf 51714693) (lf 51714693)) (node (lf 16012837) (lf 7190002638284830) (lf 16012837) (lf 16012837)) (node (lf 8106588688450694) (lf 8174887233413128) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 32823885) (lf 9023165023965226) (lf 32823885) (lf 32823885))) (node (node (lf 10615529999) (lf 6343651677450256) (lf 10615529999) (lf 10615529999)) (node (lf 17064489) (lf 7260785847333934) (lf 17064489) (lf 17064489)) (node (lf 6020685853485732878) (lf 8596687921632268) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 6705727163172169780) (lf 8390124689217604) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 47003283) (lf 8954167179147280) (lf 47003283) (lf 47003283)) (node (lf 50686617) (lf 8950599403475002) (lf 50686617) (lf 50686617)) (node (lf 126675) (lf 11427313110036) (lf 126675) (lf 126675)) (lf 34560925375)) (node (node (lf 21381065870) (lf 14039999593500) (lf 21381065870) (lf 21381065870)) (node (lf 17062194735) (lf 14526160865322) (lf 17062194735) (lf 17062194735)) (node (lf 117443) (lf 17614231336996) (lf 117443) (lf 117443)) (lf 219445))) (node (node (node (lf 6977933276680327) (lf 12803737941008) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 89647) (lf 27421874206) (lf 89647) (lf 89647)) (node (lf 31329718981) (lf 8319473013542920) (lf 31329718981) (lf 31329718981)) (node (lf 33349167) (lf 8317004481071152) (lf 33349167) (lf 33349167))) (node (node (lf 27824823947) (lf 10877015178256) (lf 27824823947) (lf 27824823947)) (node (lf 32664021683) (lf 27694505006) (lf 32664021683) (lf 32664021683)) (node (lf 21274185) (lf 16374054811660) (lf 21274185) (lf 21274185)) (lf 66973367)) (node (node (lf 12389946041476) (lf 8877339877325848) (lf 12389946041476) (lf 12389946041476)) (node (lf 25684694683) (lf 33873262656) (lf 25684694683) (lf 25684694683)) (node (lf 47691) (lf 15962810120212) (lf 47691) (lf 47691)) (lf 34560669888)) (node (node (lf 20003) (lf 45636636) (lf 20003) (lf 20003)) (node (lf 25684700831) (lf 32804497468) (lf 25684700831) (lf 25684700831)) (node (lf 30722597) (lf 11704606938150) (lf 30722597) (lf 30722597)) (lf 222127)))) (node (node (node (node (lf 99973) (lf 212309) (lf 99973) (lf 99973)) (node (lf 15829952974498) (lf 52465692) (lf 15829952974498) (lf 15829952974498)) (node (lf 34410429616) (lf 5991532002289672) (lf 34410429616) (lf 34410429616)) (node (lf 62770887) (lf 6908254392180778) (lf 62770887) (lf 62770887))) (node (node (lf 11279883) (lf 23371471912) (lf 11279883) (lf 11279883)) (node (lf 25682075303) (lf 17342305170472) (lf 25682075303) (lf 25682075303)) (node (lf 14649952781) (lf 8172963624921100) (lf 14649952781) (lf 14649952781)) (node (lf 29151825) (lf 16243326221372) (lf 29151825) (lf 29151825))) (node (node (lf 4463113) (lf 7260369503938576) (lf 4463113) (lf 4463113)) (node (lf 47539861) (lf 25817022516) (lf 47539861) (lf 47539861)) (node (lf 109267) (lf 6202639041701902) (lf 109267) (lf 109267)) (lf 16807942717)) (node (node (lf 20574972553) (lf 6767926803721240) (lf 20574972553) (lf 20574972553)) (node (lf 17070645) (lf 34146942036) (lf 17070645) (lf 17070645)) (node (lf 32815701) (lf 6274522567693348) (lf 32815701) (lf 32815701)) (lf 212253))) (node (node (node (lf 5511685) (lf 207203) (lf 5511685) (lf 5511685)) (node (lf 5372024291182003210) (lf 41439262) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8036632798268098) (lf 8314937528044552) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62773995) (lf 16378081343530) (lf 62773995) (lf 62773995))) (node (node (lf 4830534739116168196) (lf 53577292) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 8386960926002318) (lf 66649128) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 31863442061) (lf 11426239368204) (lf 31863442061) (lf 31863442061)) (node (lf 12956659814015024) (lf 17623358165052) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 28097979017) (lf 25807585296) (lf 28097979017) (lf 28097979017)) (node (lf 64843443) (lf 8880504999811126) (lf 64843443) (lf 64843443)) (node (lf 61017) (lf 16236883769358) (lf 61017) (lf 61017)) (lf 17626207213788)) (node (node (lf 7616013) (lf 8950869717981208) (lf 7616013) (lf 7616013)) (node (lf 8740695583) (lf 14526155098132) (lf 8740695583) (lf 8740695583)) (node (lf 67482321) (lf 8597103459721252) (lf 67482321) (lf 67482321)) (lf 203051))) (node (node (node (lf 6907426824589445) (lf 213919) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 28604971) (lf 6556821374921758) (lf 28604971) (lf 28604971)) (node (lf 14112033289) (lf 14311925774344) (lf 14112033289) (lf 14112033289)) (node (lf 34019333837) (lf 12255704933424) (lf 34019333837) (lf 34019333837))) (node (node (lf 4865508142411944966) (lf 7469551592681488) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 50422446) (lf 8949635720180782) (lf 50422446) (lf 50422446)) (node (lf 32132931215) (lf 7330462833860620) (lf 32132931215) (lf 32132931215)) (node (lf 32943483573) (lf 9023445002147920) (lf 32943483573) (lf 32943483573))) (node (node (lf 11416121877) (lf 13214557419544) (lf 11416121877) (lf 11416121877)) (node (lf 50424984) (lf 7473268081597498) (lf 50424984) (lf 50424984)) (node (lf 126615) (lf 6696732888421396) (lf 126615) (lf 126615)) (lf 17626477223102)) (node (node (lf 13078081645710) (lf 17338547059740) (lf 13078081645710) (lf 13078081645710)) (node (lf 5733016363415919646) (lf 28366108720) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 118467) (lf 8317827504185380) (lf 118467) (lf 118467)) (lf 212283))) (node (node (node (lf 9808650761) (lf 51191824) (lf 9808650761) (lf 9808650761)) (node (lf 14911036943) (lf 28495620126) (lf 14911036943) (lf 14911036943)) (node (lf 8177645701663940) (lf 9023435338471432) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 34288293551) (lf 8319478382252080) (lf 34288293551) (lf 34288293551))) (node (node (lf 27829026447) (lf 6766276462525456) (lf 27829026447) (lf 27829026447)) (node (lf 8527149196461202) (lf 8881053681887278) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 21273105) (lf 8175849842965516) (lf 21273105) (lf 21273105)) (lf 32831035)) (node (node (lf 14592727393412) (lf 14588952203288) (lf 14592727393412) (lf 14592727393412)) (node (lf 13081846043802) (lf 27701320776) (lf 13081846043802) (lf 13081846043802)) (node (lf 38427) (lf 17612083853332) (lf 38427) (lf 38427)) (lf 203659)) (node (node (lf 85667) (lf 14042952394780) (lf 85667) (lf 85667)) (node (lf 34275686047) (lf 16246167885892) (lf 34275686047) (lf 34275686047)) (node (lf 61196997) (lf 8174891259944998) (lf 61196997) (lf 61196997)) (lf 209221)))) (node (node (node (node (lf 99975) (lf 213335) (lf 99975) (lf 99975)) (node (lf 6587436581) (lf 17482160576540) (lf 6587436581) (lf 6587436581)) (node (lf 104131) (lf 5992631513925640) (lf 104131) (lf 104131)) (node (lf 8671741968485542) (lf 8597104265027626) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 53287563) (lf 12805219316782) (lf 53287563) (lf 53287563)) (node (lf 32124526223) (lf 14595394670632) (lf 32124526223) (lf 32124526223)) (node (lf 5984586550283113484) (lf 5992632050796556) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 29139505) (lf 15969252575292) (lf 29139505) (lf 29139505))) (node (node (lf 21242377) (lf 6556819495873552) (lf 21242377) (lf 21242377)) (node (lf 64318117) (lf 27427641396) (lf 64318117) (lf 64318117)) (node (lf 109141) (lf 11289068849166) (lf 109141) (lf 109141)) (lf 6849983639568037948)) (node (node (lf 56963721) (lf 7049676660438040) (lf 56963721) (lf 56963721)) (node (lf 32801341) (lf 28355622920) (lf 32801341) (lf 32801341)) (node (lf 32815645) (lf 8174478674646052) (lf 32815645) (lf 32815645)) (lf 213279))) (node (node (node (lf 18098693) (lf 215409) (lf 18098693) (lf 18098693)) (node (lf 16105367754402) (lf 6415534129699870) (lf 16105367754402) (lf 16105367754402)) (node (lf 8036632797480068) (lf 7330049980126216) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 65920747) (lf 8175853869497386) (lf 65920747) (lf 65920747))) (node (node (lf 14038137640068) (lf 17483234322467) (lf 14038137640068) (lf 14038137640068)) (node (lf 25135) (lf 6767929756511278) (lf 25135) (lf 25135)) (node (lf 8317833031813260) (lf 6274519346467852) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 64875251) (lf 17624163474492) (lf 64875251) (lf 64875251))) (node (node (lf 14317311564936) (lf 8950593766330384) (lf 14317311564936) (lf 14317311564936)) (node (lf 64843431) (lf 28501911606) (lf 64843431) (lf 64843431)) (node (lf 36375) (lf 8390117441460238) (lf 36375) (lf 36375)) (lf 6886012574028577854)) (node (node (lf 16005653) (lf 8881050729097240) (lf 16005653) (lf 16005653)) (node (lf 17062723103) (lf 14523474927652) (lf 17062723103) (lf 17062723103)) (node (lf 67221712) (lf 9019453366887460) (lf 67221712) (lf 67221712)) (lf 216367))) (node (node (node (lf 37556871) (lf 221565) (lf 37556871) (lf 37556871)) (node (lf 28598821) (lf 8879264827995166) (lf 28598821) (lf 28598821)) (node (lf 5912387943877872648) (lf 17610473240584) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31871060172) (lf 15966568216624) (lf 31871060172) (lf 31871060172))) (node (node (lf 21378702987) (lf 19337852944) (lf 21378702987) (lf 21378702987)) (node (lf 50422416) (lf 26889195566) (lf 50422416) (lf 50422416)) (node (lf 16383207118022) (lf 8597100238495756) (lf 16383207118022) (lf 16383207118022)) (node (lf 16868812368052) (lf 9023448223373416) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 4974933052512019460) (lf 17337741752344) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 8471737899) (lf 8951424037201978) (lf 8471737899) (lf 8471737899)) (node (lf 23374361) (lf 7330463907602452) (lf 23374361) (lf 23374361)) (lf 33881725)) (node (node (lf 8139281) (lf 27400359964) (lf 8139281) (lf 8139281)) (node (lf 34276212411) (lf 23915690034) (lf 34276212411) (lf 34276212411)) (node (lf 120483) (lf 8389845516341284) (lf 120483) (lf 120483)) (lf 220475))) (node (node (node (lf 20573393543) (lf 14590446446616) (lf 20573393543) (lf 20573393543)) (node (lf 14914706987) (lf 13217510218792) (lf 14914706987) (lf 14914706987)) (node (lf 8177645701663880) (lf 6202226456402956) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32138698415) (lf 9023440707180592) (lf 32138698415) (lf 32138698415))) (node (node (lf 7259959083474570) (lf 12801165250576) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8201201189) (lf 8954171205679150) (lf 8201201189) (lf 8201201189)) (node (lf 28105874065) (lf 8387368393934860) (lf 28105874065) (lf 28105874065)) (lf 66451179)) (node (node (lf 40185491) (lf 6345164579691544) (lf 40185491) (lf 40185491)) (node (lf 17205014647962) (lf 33875359816) (lf 17205014647962) (lf 17205014647962)) (node (lf 113355) (lf 8390118246766612) (lf 113355) (lf 113355)) (lf 198921)) (node (node (lf 13914661) (lf 47737884) (lf 13914661) (lf 13914661)) (node (lf 34275679903) (lf 5216926054750216) (lf 34275679903) (lf 34275679903)) (node (lf 62245541) (lf 16240104994854) (lf 62245541) (lf 62245541)) (lf 211277)))) (node (node (node (node (lf 83603) (lf 210267) (lf 83603) (lf 83603)) (node (lf 14105727527) (lf 66123804) (lf 14105727527) (lf 14105727527)) (node (lf 5840188786643076100) (lf 8174062599686152) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61197540) (lf 8175029235770410) (lf 61197540) (lf 61197540))) (node (node (lf 53302923) (lf 14592999467062) (lf 53302923) (lf 53302923)) (node (lf 32128196267) (lf 53516328) (lf 32128196267) (lf 32128196267)) (node (lf 28105348749) (lf 6696319497816076) (lf 28105348749) (lf 28105348749)) (node (lf 33872465) (lf 15970863194172) (lf 33872465) (lf 33872465))) (node (node (lf 23794622093) (lf 8949356815739920) (lf 23794622093) (lf 23794622093)) (node (lf 93751) (lf 28501387316) (lf 93751) (lf 93751)) (node (lf 6128983214411523092) (lf 8314938333350926) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34560404205)) (node (node (lf 15481371) (lf 7472301445513240) (lf 15481371) (lf 15481371)) (node (lf 16793233949) (lf 14522663326732) (lf 16793233949) (lf 16793233949)) (node (lf 58043085) (lf 6274934884556836) (lf 58043085) (lf 58043085)) (lf 199973))) (node (node (node (lf 43324037) (lf 199029) (lf 43324037) (lf 43324037)) (node (lf 12867109) (lf 8948808938970142) (lf 12867109) (lf 12867109)) (node (lf 60658375) (lf 9018899852973064) (lf 60658375) (lf 60658375)) (node (lf 61707947) (lf 8317828309491754) (lf 61707947) (lf 61707947))) (node (node (lf 27418237572) (lf 66668158) (lf 27418237572) (lf 27418237572)) (node (lf 12869137) (lf 8878992097569838) (lf 12869137) (lf 12869137)) (node (lf 106063) (lf 7330050516997132) (lf 106063) (lf 106063)) (node (lf 65922739) (lf 8319480261300286) (lf 65922739) (lf 65922739))) (node (node (lf 39660179) (lf 27686640656) (lf 39660179) (lf 39660179)) (node (lf 8668436843023510) (lf 8879680902955066) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111303) (lf 11289874155540) (lf 111303) (lf 111303)) (lf 34560931575)) (node (node (lf 81439) (lf 21216902172) (lf 81439) (lf 81439)) (node (lf 8471207455) (lf 28363487270) (lf 8471207455) (lf 8471207455)) (node (lf 6381115388755739682) (lf 15964957603876) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 202035))) (node (node (node (lf 43851399) (lf 215423) (lf 43851399) (lf 43851399)) (node (lf 16009741) (lf 25811255326) (lf 16009741) (lf 16009741)) (node (lf 31327621831) (lf 8177086256685064) (lf 31327621831) (lf 31327621831)) (node (lf 122479) (lf 17615841949744) (lf 122479) (lf 122479))) (node (node (lf 23529857679) (lf 13763241588752) (lf 23529857679) (lf 23529857679)) (node (lf 5516420680164066322) (lf 27426068526) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 16383071587470) (lf 13487825778700) (lf 16383071587470) (lf 16383071587470)) (node (lf 33353271) (lf 9023586199198828) (lf 33353271) (lf 33353271))) (node (node (lf 24333593221) (lf 6344065068055576) (lf 24333593221) (lf 24333593221)) (node (lf 5660817894048293914) (lf 27430787136) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 56994457) (lf 12251946837012) (lf 56994457) (lf 56994457)) (lf 67501821)) (node (node (lf 17054233) (lf 12530312829980) (lf 17054233) (lf 17054233)) (node (lf 25954180767) (lf 31193878588) (lf 25954180767) (lf 25954180767)) (node (lf 117349) (lf 9023576535522340) (lf 117349) (lf 117349)) (lf 211265))) (node (node (node (lf 27017945737) (lf 26222821404) (lf 27017945737) (lf 27017945737)) (node (lf 14910508559) (lf 47212584) (lf 14910508559) (lf 14910508559)) (node (lf 54368971) (lf 5780426305054732) (lf 54368971) (lf 54368971)) (node (lf 16455422287022) (lf 16379155085362) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 4464141) (lf 17474107494416) (lf 4464141) (lf 4464141)) (node (lf 15717393957) (lf 8878992902876212) (lf 15717393957) (lf 15717393957)) (node (lf 54893257) (lf 8388193027661836) (lf 54893257) (lf 54893257)) (lf 66975419)) (node (node (lf 41758355) (lf 8878439388961816) (lf 41758355) (lf 41758355)) (node (lf 8740173341) (lf 33876408396) (lf 8740173341) (lf 8740173341)) (node (lf 128723) (lf 5992772710976548) (lf 128723) (lf 128723)) (lf 199949)) (node (node (lf 30648912546) (lf 14593515615260) (lf 30648912546) (lf 30648912546)) (node (lf 17071665) (lf 6905775927597064) (lf 17071665) (lf 17071665)) (node (lf 8601235784829092) (lf 8316590822030374) (lf 8601235784829092) (lf 8601235784829092)) (lf 218445))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4780aa2de845d3b6c072626879a6328d6a012983a17f982662c84ce0f28516143851a6059856631864202a8c0e16e8ed61054c0314385263b6986d1e6c79a300980263185266158c0a3ed58033008c063edde3a62f4f531aa989d1e6d82662c84ce01c989a012983a0f2989e1aa848e12f986e6008516143981661580aa19084163d490863ed9ea61e685ad62ec416000845d609d89e6099ea261b5827012983a1448c155ccc13a2c44c571448c6a11b417f04a8c5505dc176004817d1e6c7f61e646730f98d7a19c9e46109529f2fc8da5311c3a64a748b74ed83ba47e465f2cc8a51196c0ca10844f704c98b901ccc4601c989e79983e6012983a5cc9e8a130848e60098c261b812a31a86d61b684727a0859a05d40736278072195985619498b279985d2197865a171863e31183e6012983a0f29732797982676d806a79a986e1b586da22d9e8a13084f660098c204a9e8231a8472146851663198163038cae02a8bd610598be3d284364238f3a0fc48b7012983a5cc8bce2f188b579ac04a79a983922dd8be22d98c9797d89e012983a7979e997a8c04a1239839797c3e601c8656615865262c84f67aa989e799863e1a98c46012983a0f297321b586da31a9e8a6009e82021812a7a8817211c8fb608f851a42198166318f527975eab627804a60e84c26304b7b2de84157a8c0867a981720489ea17a9c23e7a8d8161fe879b0e0879922dcbda22d4073012983a01c98c2130989d79bc7f61a449432c4812e250817901cc04a60e9e667a880721b59e6d7a8de66012983a1b69e6d7a6c48e61b40735cc80727a098027a2c04a60e84be62758bb145847101cc3e6012983a7a68c6a627807211c812a12f980101ccc6a7a28c460f9804a60e83ca133850e146851661598c66058c0e02a8cae2e28bbe2fa8bd617798ba62f85ea01c84360fc84127a7d07e3ce5e9b0129e6e60e5e972f58cae7a4cb9630f451f203851e1675e8f2e28ba632b5e8b00c80160a3989e799804a60e973212f848e130980261b98c21b69e8705e9e8325189622c45e7f0c5869922dc6a23698dae2d088b579ec28679dc0860b348b72af88b62935e730c5869579bd86e79ac48e6275e670f9804a60e989e12f848e130980261b98c2798c12a31a8475797cc0e02a8415796c80e16a5e572208045794cb9a2e28c3d793c82228c8841792d8be2f59e35791c02617954831d4874a5204c47012983a305d88a129989d22dc8b62a88c163115e43182989d78fcbd630f5e3b2f68c3d420c0ca1094f7b3178ca93bfc3560d480453b9d0923bf4edb31698c53b4ced2002442b14d80be11c8b9610a4e5f3b68009363cbee32a497b1fd869521bc826257886d211c8222f28a32211404b012988a0f68f7a25e84010accd8e0ac8ee64204e4f3938af23975e373068c3d78cc82621b5e2f0328aa178ac0be1085e1b2fd83da18b83fd3decbee3de507f4238f493ded8c20128f7a62250570f6809a2fe84053decbe23de4edf3048c3d307cede3d4497b022897a60049ab20a80c226a8c1e2234fdb3188c662c44f7b34e98bd25ec4b262744fb0f6850e13e84022e08b8625e44fb00380121088b9611c44f7138986e13384fa13d9e193ddc8260268bfa2194f1b209809a2fe88693b9cee63c64f0331a8cad3b5cf4e4248f7925ec422008847125bc97a2bb896d0fdcf024218fd9012c3da78998ba41f8012012808a024980260983f60ff85ea186862e62698ca62783d609e8d6a28c83760ac8f163b58f7617086a61ac86aa61b98b2315c51211a43f702498260229802012801600488220f68b862e28bbe2f88bee2fd83f662f98c2632891e28c88463f48ed63d2905631584a261b4c5711c84ce146851614398c660598563158c0602a83ce2df841635a863e177989941fde2662e83da0fe840217a862a186862e2e18bbe2fb982662698ca62798c209e8a320f58d6a3878d8e41f8ed63dd85c21a986b21aa986e62c851211b5e270f6809a2fe8401788c08a05a4f434218f41787cc7e04f8475786d8166318132785cc7611c4cbb2cc8ab62d94cb332c8b8632e5e130f480aa139841107ccb0a25a41ef07b802207c5db760e989e181982576cddb676c5dbb4889282362928576dddba76a8d0e76d5db376e9db1771c0a6302841176eddba34c8d0a7715dbb76e8d1a7704c4f31394c93fad0763fa5e0f2b08a0a2d94c4f30d945d312cc4e2e08c49782ca1e2ad8aa160fc43e10b983d781c9ea23f89b1780c3ce0f283d26bf5dff04a8169233c53a77e48b723388b62a85dfb31d8cfd77dcc7a11c48f30d28045239c8f229f88e531ccc7231b8b11404d09e4074eeb3ba9011279c87a23f89e626c5df321e89b977bc87a27c89b177acdfe3a75de727f8b362d85de337c8e5951fc7a61eb947d777cdfe35f85e1341cc7611e4d033418b9634046e30cf870a1af46df1b88b0e1b75ddb2f68c39775cc9e3288bb9774c34e0e45dcf3478d12754412f049812e2c45dcb0a185dd) (ReplayFast.packedGroup 6 0xbf82912dfc00a2df547f3af947d7f1cbde2195fc334289857decb2e377871a38a5dc73b48f1560fcc7611d547f3739eed42dcde63a5509f23e8985424c096219508f333878e39d508b24e8b11421ccca261507701e8082293505f2cc8b610c0c30201150532728c8e413c922261904b4008fed311c3ae311442b0f88429315c3e2315504710e983d410c4427714fcf1ea947d103c3ce10345bf0f585bd170c3d617044130f38411105c3ce105445f0f4845d20fc82220f48432088841262cb4a2624a3f2848a3d28dca1228d4a432848a4139bcb4e39b43872d4838539ccb4e39c4e6b2d38e6939ecb4e39e49932d28991261cb4a261498f2d2898d0fcc3ca0fc4faf3f38fad40fd052410503b41490393c9d0523c94ef34218ef1397d0923974fd74248fd53cfd0923cf4ffb41d8ff940cd08a40c4f8b4228f8940dd09e40d4ff34278ff13f7d0b640f4f9b42d8f993dad0b63da4fbb3ee8fdd3c4d04e3c44ef74138ef53b4d08e3b44fb34238fb13c1d08e3c14b7f4178b7d2b9d0462b950434128ae540fd03e2b950374108ae529dd03629d503340c8a7540ed03a29d502f40b8a7578ac2f20e44e772d38e75309caca7de41170f9811519ccc2619c484701b884513dc3e213d5df70f79e293d4c3e23d448cf30888cd777c3e277d583b0f99ddd341c3e234144070f68405217c826217486b2098869360ca26360429328a82910ffc3da0ff44030f684010fec3da0fe44270f7842511ac3e211a44230f78421107c3de107441b0f78419296ca1e2964a4f2878a4d295ca1e295490b20b8909218c82621848672098865223c82a223447b0f8847911bc3e211b44770f8847511cc3e211c404b0129839178c3e617845e70f985e5177c3e617745d70f985d5176c3e61765dcb0f99dc97e7cac27e75e630f89e61787c3e27875de72b09de57efc2ee0cc5fbb2b08b697edc1c67815fb321e89f623b5faf23f89717eac1be0d387d60e55fa701d81017d6c7ea7c24fb73728fb540acde67db501f362901d408caee2d94ff73588fe77d68fe528ecaaa2848b2e32388367e98a3a40a9022414908a42a8ff638b837224d5fa72cb836e0da8e2e24d9fa342a8fff4148ffd407ca122cb873e40750a37d190a9407ce2a0a990a1229d01e22941af06b81b60115f9f2cd89fe2d95f9b23f9f972cd89ea2595ed30f69ed17e4c40a6f55f8f3e088097e2c7e20e650b342c90b63ef9f8716388097e0cdee37a8bb97dfd08a3f94f2b3f38f297dec2f203f8331416cde22d3877a36f8e6d3e7d05a3e75f77378877a1b85f733af9f61294cabe2945f6f1fa8c057dac1660115f672848a397d8cb3a7d05f5f21d88ad7d6d08a41b4ee320d88a5002c00a4138ee1294cd9a2945f570cc82fa1a45f532b280fe09c826e048817a02380862389f4f2a683317d2c1c677b5f4741490297d0cac62da5f3f03081e9618d8d26118436618500342d9001791cdf27915f3b01d816962fc3e262f5f3762e906541cd07641c5bdb1f78f5d621d8866f684326d14a532878b422945f332d18e553dccfce3dc5f2f4308f6f41d8f6d7caca1e2945f276008fc17c8c8fe2c45f1f3c9905242a5f1b1c38e297c5cec27bb5f132bc8af61b95f0f26781ed7c2caf67855f0703c80ee0115f030d0864e1af8f933e49eff4278f9d7becdda61b4cdf3378dc33708dca2ee5ef72b08b613f2cfce3f25ef3430900f41d900d7bbcde63a65eeb3a69ee72a783917b8ceca7b546e316d86e17b7c7de7745edb3af9ed72ce8b69294c2c62945ed32f883fd7b3c7aa774465f287865d7b2cb362818b657b1cb0e3945ec31829b6d7afc64e3e5d08a3e5509b427909a38b5ebb2ce9eb737c8e513e0cf8242c5eb31f19eaf3a68b0e0e45eab02182ce7a9c03205e4c432f58c417a8cdfe1f78ea57a6ca1e2945e8b27b88fe25a5e6b2f58ca9292ca1e29241170a185d5044c1120038115799cb3a3944ceb3378cea2ee5e5f17186dd792c5b673c5e4717186e578ec7b6785c30a0e45db70d281ae0e358bf31a847162ed0b642c589b2d38dbe1d88e6d61bcb4e36f879239b585721e88ed600d09e42650a3428980228f58274088e2a42290a1605c8b2407d01e4278fe1600d08a40850831f3830a7744f7f2d38dda3ac8f7e39b9063426905b42790b93edcc123a54f374148f353c7d09e3c74f8342d8fbd3dfceb23d8cdda38a4f5f0bc9dd13d5c34a0e44f5304a853a7854f4b03a8edb3d2908e3bb4c2b30a8c262a84c1731d8cf9301cdce3a64c030f78c2a420465b0f7869219b8aa230a86592decba62eb828e1784007012983a0018c151e6c08605e45bb021812e05a40732f58cad001d82662c80726268f5201c989a1e698ca35a804a60e8bce17f84ce0f28eda61b85ba61585261488c026319816047845e3d790863df905a17080062df84963019e4a63045bb3b6986e01c989a1e698ca35a804a60e85fe60998b213383ca19085ba3e090623d58f622de981614b98c63168c0e62e4b7b)) (q (ReplayFast.packedGroup 6 0x1319cb1234c0822f788d2219624f31a8bee32b61fb1798639613cbea2fc8e4d60ad84e112843e1149829613e1fa113843661361fb87e9831892db6212f99b1891db5e12f99ad890cbf618b8dad88fe23a7159b7e11f9cad88ee23a12084a66cb623b6d4848e709623731da0cd6c7db1e6df99c612a9cad6c7db1e66884a66515b1f12f84b26d4596f2d18ca2395407b01e810d64dd9366c79c3612f996d6c7c48e12499b564ddb1e6d9849a64d623388c9b7a12499c188cc49a123994165fdc5265f84be6ca622f0e08c4d883e22e88399721259939883c4a2883622f6729b821249c5988ae22a12684be6cc622b661848e65262272fb8e4d888c01200c82d1887c00e00982d1723dc8e1239bb1706c43610f9b41678dc1a8879c7212699e1887c49e1329975706dd1e71284a266e5b477069b461239ca1886c07e885cbee100621327a8b614fecbf60ff52474fe815a05292454fed1b605493f9883c4c66c8620b02283f9881c01a05a5f177c58a827b86203146a1ff31d846d87ec4426c061f704ba1a605a61f32fb83fd87bc0860b761eb2ca815a0de61e72cc8ab62da4e070d386e61b78e060e561e30248a59877c0920268a4d876cb920068bb60b38da67a661d72e18cfd874d07235761cf3248c9658c61cb2b68985871c3ba4c561bb0e68b0a2a689bd86dd0c24039085827c8fa332892e8278e69772cab62cca1b635d9dca86e61c335da1bf2f98da586cca4a86c9e9986ecda62fc8a4d86dde9a292828686cc0960b361af2bc8af61ba61ab26e89b62a68b0a0e761a7021808e2935ff3335887623e9ff239e41af86181ad80ed8660c69a9129dd00e29d48f31baa03a1b741af06b8307861839a0e5830623c61a33708ea1867cdde38a619b04881e9337ce9a3378e9d865cb0625961931ea834e1b9618f0d38395862cba636b61870d182fe0e4464f36f864d860c5f61935fcb0d19fc985fc47e727617b1ea839585ddf763e7905985cc07605b616f23e898d85ac2a66b6616737c86e5858c2a24aa5fef0e89495421c9da23e88764215fc327688fa7f09fed857e136856c3ba4a061571ea881d854c3a2537614f06f839584dcb3684d4a3b2768a396b8c9fa2db5a230a99a220e09ae17b9cec67b9614b5c28cd257861471ef81be0e661433338cca5725ee77b98b6a7acca822a19eb17b9caf62bc87c67b987c63a6613f1ef839984ecac22828b7122bcb4a21d88ad84dca062db61333778c8e38b612f077839584ac90a2c460d78358385849cd8a6b8612340f90a93e3ca3e3e38615847ca862da6113844a1228479c1612f9969848c47e12a84a665c611f123849266561138449b4264c849a6c66113844992e12c9b21846c47e12b84a67166117123849672c6113121848264e610f7b08c3a2e68dad70bdcba66b849a70b610b024a1072fd840552cd4b259396761e0957952cd4b2565877651e54b31e287721e394b1840cdea39560ff071826d22fc8d622f8aa1838c9b215389ad7b0cbda8385d0f12384a670c5bc36f09d0e7b09d05743c5f617f9b8d6f0dbc27439d7183ecbee10160eb4c5a0ea52560f720d9f65428d0a23d860f30eb927583bc01211c60eb0eb9221743c5ee7434f8f7d18f8d73ddabe28c9cf57afd05a1de82e616d8dbe7af90bd3e4c2e616d877a36f9f763e4864d832e0ca23742e33c98fa90b5c2e200582d5839caaa7fb442b04c8429838cbd639360df376901d836cc6a36360d78078991834cde21e08e6d833c12a11c60cb0209e31831c82e2c460c329f89ad82fcd8a7c660bb1e0a015791c34e79160b702284057c6cdde7c64ce7306800e1094cdb3398cda2ee60b32fa8865073c34a073838d82bccca37698ba8138e7206087460e660ab2238aa1829c2a66b760a33348d5d412d04a24b609f3ff90c5826c2ea7be8dbe40c90bd825cbda776a0932e68da5823c6be3ebcfae42b608b35c8da5821c12205a608337f8ea581fc87a26b607b2b6892d81dc54277e607323e8fdd81bca822a7833181ac08e21860670238bf221a606321d909d06ec1ba011605f07281d6011605b1748d81815cdbe7f760532fe9e31813d8ba4008dda3328e6a29a8991812cc5e32b502b3af9029811c7ea0e4604340390c239d581720d8b1a6059f6580fc08e219603b35f9dc940ecb4e0b98dbe40e90c639a60372619ef239a6033048817180bcb0625d602b37387ea3a9410702b8105809c0260b3602337f8e99807d00e3cc601b7e08b11805ccce39c6013020807625b600f259808e21a600b02181693facada39a48af29d8fea22b505f2ad905d381ce0613d600700c82cd31cc02204149a731c89a6242600321e89b17ffc8762625ffb02088610c3cbe632a43030c383017fdc08e05e5ff37bc89857fbc8367d989223fe90257fac9927bc8e71229cb1a20d88a67d95fe740f90c57f8c986355907b3ba90797f7cdda39b5fdb0e3834e1fc5fd73238d5d7f4cbf22195fcf23f89ad36dccd22644dab36d8b8a36a5fcb) (ReplayFast.packedGroup 6 0x2385e5720a9e55832cab6869a3bd615c9f221e8ac28329855901c832361a331900c9fa32e42a30a898258ffc47e6e363fb096824215663f73b3a1e55a0cdda37796818fcc8fa8da63ef3658d9233a5df327d9df1807c9ca06683868079fbd2b9d00e2b963eb23e90023f78a63298909d8f9cb922ed8da58f8c2722678261824cb828245f1b8239f198f7cb8e2ec8da58f6cc2a1095dab2e78bb23749da9703cb9e20a8baa20b9c0d4b7cada249519f4b780de4676053026a051613d84e2175e932e19e91101c62a02484058f5cc9635948db2368c4983ec09283e63d304881e18f3cb862e28e090a1c28617863cb2e48bae32b63c73dda3318f0c41a10780c630a63bf2ad865e7f4a2f98eec8ca41d886524dcc6a11d492b24a8ace24d4ec33b0a3958e2cec61eba38a2da63378cd90a57f1c8c67f14ca70a186e5265c9962c44c3b2f58c3a2e58ca58e9cb862e98da586fe3a686f525335c8e0a2e1a08948bd2521e1879248b63b73b18c071ee8c058eccb862e98da1548cdde37695218ebde1e04a8b1237e84758eacbe62fa8a598e9cb8a2e98ca58e8cc6a11b41bb04a817106cc1b206e639f326873a389639b7199c321299b398e5cde6395639307189b58e3c7ae77a60231eba0218e2ca8280863872fd8da5174e08a36985d21b9618b2e1a1898e0c7c27c5637f11686c18ded0760cc63772029f263894d5f3349fbe41e8d5d81ec9de3349fbe41e9fd57efccd285b58572b089f26154ad32b48e2d51fd06641a98ba3fc8e6e2b4cad281e47e71f9947d7bbcebe7bb5d0b6d5a11670a5c436979a361239a491acdc4271c9d0a1ac9d1d710dfbe71686aa7105fbf1ae86ae73e5dab20a8a222a85ce33258d5d722cabe0ae9fbd172c5ca0a459af7389daa1229c890bbd9ae28c99090a4c2ee0a45ca77299cba28c9aa9744daca7448a327495f4f29f9f4d8dcc8ee2388bde78c636f02b8076042636b2848b1a40d4c8741e8d6120ec9da321883a24863673328e767bca16d8d8ded62a0a361847c3960e68af6847636337987ee3a6600327da0018d7cac227c8b658d6c39a0e58a862bd8b657e2c30a7e2635727ea34e8d4ca7e2d9634f0718cf226e634b27e8b6629f8a8626c8b0a0e360f72c6a0f58d1cba20f783e22eb8cf615561332c9a131813ceae81358172aa9815229caaa229508f36f908d0bfc2fe0e3611711fa115311c3b631162f7376a2f5884cb36884634301f83f9811c30a8115e471f39e4505fc3e205f633f0bc9ecd8becab68be633b2b19ee1842c63684261cb332a1ca39c633741c8d65269cb1204d89a522ec0ba22e888d413c8fa413505323e8b2641463270d38df22d18b118c8c34e0e3609f1c0a1317e5ceca8794c3f2e78b8e30f5827362982628f5d8f272a09d618c82620b9f95616e3228c9988e6188ec68c5a32e6c4917a4578826763985a45aa3332ad8b32292585b2e388262ec8da23698ab62cc8a4e0b198598c5c82e2ea882a2e789fa8c589b1763cc8e2e788262ea8cf64568836763918233291658cbc82620b8b3628189656c4c82620a8b9e2e38ac22828c3e23758632e78b8e879a13684e8c3a45e915e3239862456883645a58632099d8a4568c3644a582b60a9862110844e6c4632b2098bb22e38abe2938a4a0b18da58c9cb8e2ea988e32a6323437a31f0e991098c6caaa45a63170718cfa26b5c0f33e89bd6c3cb0e395588f2ce8eca7d0985b43c83a2442582b6349c0e10c9bad411d82a62390466c3844661662332b288e965fe23265f63130faa20e130a2298c3c6ce2c4630b1ec881d8c1c15a64e630337c8e5585fe17e6d962ff373a2fd6f7c0fe2b288e1623d82a6239b5210c9bdd8bfc2fa2a84fe72739f5e3f98d657f0c8762ca8ab220d829e7d988a640690027f05fd72779fd58becb3229362f73ac989931bcc1231b8bb938cc58a8bd4e273898ad238c62f73248d5d3eec13231d8fb98bcc86a25962ef04a98be1e99e618bac02205a486f0238bea21b62e733296c5494d2521dd923d8b8d6d233596c58b7c12a62f62db0f983e21bb50430f390418b5cb9611c62d30f884762ea80458b3c08a88562cb04a84698b1cbe28b0c08a10045c335a85c18afcbe28aec07e1004f4703a8ef63d162b72e58cad8acc62e39462af02d84258aaccca57462a7308841d8a8c0be106629f568818a482629b02d84218a5c0b6106629330684218a3c1fa02880e57a7de9e8a0552b1e19529519c756519628b0e0819d89dc0a689d628730884218a0c0aa13fa27589fc76e548627b14b8d0189dcc0e104627347e83a64ed612704881e5465d19647783a246e4d0704c8d05192c2a684946471928a7219143f704c853611c4067019883e0fd815d89bcc6a13d4fbb15084713becfba3be626b1efa14d899cac67b262633358e7180ccd76177431f01d823a80c40b302c831e01e601b2d1a01982ecde282e557355c905a563625f0c287b60e6625b332908636fa041895cabe03c82c20cc62536659b42))) (q (q (ReplayFast.packedGroup 6 0x2c58af62bc8ac62b9945e0ea95260e18ec63a7a13a2dc8cbe54c89fa20d954a21d90512b9c2f20e3a36606f9bda060954a53c951a2d288fa7ef833e3778ae52d4d55a0b8955e3ab8dda2cc95522848b3654f93b62c58af63238a3a54ca13a3b395220e1945e32c87921d09d1d0e1d3b62bd8b162cd953e2cc955228482e2548945e0ce8b522bb8746933951a1e887ae541955e0ba8dda36f8eae39b90ba431a36a3cd88fa0e1954a0609dee28e9531933d3b62bd8b162cd953e2cc955228482e2548945e0ce8ac61c6a4ce1a29505933c74651782ea9338ec61f08b7253c89fa8079549933d45e5578eae7bea16b42e980284c55238d9a33e7b99e3a78aa26a552951a5579522541874653c8b4a23e8cd60cf8dbe40d90ba39e42e32cc95522cd953e4ed8b162bd91fa0f0814e0e99526517a33e7b99e3a78a951a54895061d1833e1c6868e53f82a61b882e20de512755691262b18b662709f423aa955a0bc838e0e481822049526933954a85aa26606f953e53ca19b323857a357616b0bc83927d0881285a952544ac0ae86651270d3951a4ed871a0d19f4244991fa0f095267b988121a3868a55794fe54185d61de9e49449c34e5468dde4ed834a0d18ac62d989c27d08eaa0bc912a449a3668999e0e7c1954a54f95320cc836628e955e5549ee68de82c606b87ea1a45b6f933954a0bc8ac66db9f727d88b3a8999e0e5578eaa2d9953e54c8cca42193b6405900e3f290c293d834e5468de21d58e7193de4ce552955e332838e0e481be09382421d194f2340857a66a837220264f309283460e35b6f47ea33a6db95250d7c35e27389ca54c9f9e54f435f3b2955a3b1955e3aaa4f254f836654ca42e554835e0e8945d0d9cc8e23e8b2e3328dda2d38876421a0364018a663fc980240d892e0d98e2d0d7ceca556a4f254f8c8e23e8b2e3b1955e3768b4e3aa8a127f095327838af678ea26a54194f236f908e76390ba0d7903593ccec65578cca3b2955a3768eaa7e79eca90e95322a9955221d8a12407903a53f868254164cf6db91fa8d9c9fa933616b47e9b6f0f093b50bdc2f606d838d6b1c9ca8d95a8785a9ac66a185f26db5ac718185ee6b1616b6e39ade17e9d05810c03a007817134ecd2234e9dbd0a2c9ca810411717581160a283313becd8a85a447b04c847920fcefa20f64ef04c846993aca2a28782dd8decabe0b0a379939c16609c41fb028804e07e80e9894cbc2410883e3f58f4d54be25254b5f2b2af9f29938cc7a11d498f40098ba26364df3b1a1e5936c40a14264d718ba105104c0aa1358411894e4d689484a612a99c9894e4d666984be89464d713084c612b999554be4d654b9932132a25154bc4b654b64d76d5994a12c9b8130acc2a82a64d33798b3a3af8e51771cc7a11b42ab77182a97f6c2820b34feb0bc9fda932498f264898e29a8fe9933c1c28d28aee2bd89b22a6838d932c2f20e65c031e3840a70064c737f8e953dfc2a61cd9911297ca5e3df4c7f31f84718d8cebe8d85fbf2729fbd827ceba827605b371a05983dcaaa83d636f08ea36d0bfc3460bf61f7287a1f5876c03e876610f843a09582bceae82b5ff32719ff1826cb4e8265fc32729fc1827cb2682764539148969544c0d654464c336296a592fc7da82064bb1cea4ad54bc4ba64e4ffb3628ff947dd1f6036952d92aca4692a64b73768e2d835d1fa036953129cce7239d8ae229c8a6a83561cb39d8a6a87264b333295cd221c88626c64af3248e2d92ac30e25d646b27da469929ca8619f64a3326892d831ca22831649f1269c31910cdde324a441216c85a293649b14386dd925c1123129045924c7da337648f37387ba3a85ddb77690b9810ccca810909d22ad00a7df88a9922c29e28f6487006803e0b363d77a68a5a2ae8f75776defe1b04fb7160a3d5392cfb63109dda39264371d7a435920ca7e26c627f1d4a27d7f4ca4e7f49e9991fc7521db940991ec0920fe43530ad835191dc3e60f7867d91cc7da7b68a827bb646f10ea27591ac87a8d364670f983e21b764632bc8e9922ac87627188a9917dc8a011645b2fa8be62924f8b3348f89915c0860b464532fa8ca9913cb9632a644b0ba8385609cb1e60964472e48ca9141ccd21414db721d8db53fec73a3fe64431c58e2d0a8cb1e0a8643f3b3a139172c0560fc43530d485c990eca0632e64371d995693fecc923894f23248a4063884ad33c88f2a3fe90ae2b46063271a0618d4cb363b39f41212c84a2395d7336a9d717f3cb3627aa3527f3643327a8b6590bca0a32e642b2b18b65501c8f62614857215a33141ec7225014f8b358907a26446173e286154a7ca4e4a79e99909d0724294fc726a8aa13baceea3f152df1d4875e57c5027406902662e8ffa4b78e6d1f4cdce1f4a081761dd86908cbea2175f277c988098dcc87a27da371365cd963648bb93b8c9da3b8641f2b089f22d8641b31f8909905c75e747641341a8d65903cb8233f465f2ad865d902cac221e89f2) (ReplayFast.packedGroup 6 0x4f3902e3ab95e940bd02e57aa05642e980256595ae1c69f9e84c95bd40bc2e62ac902e57a8a122d38dbe81590be40c8876573502f57a95da32ea43a27095ce0d995bd29dcf9e1ef87c629d95ee8d99ee23b295d62b08ab684d95b657895c67f093d529de4b23aa8b4e3e787b61efa366879a13a84d8a7655f95d257795b257082e636f8a122ab8b1a21d883640b90127d993d129dceaa84da13a879a3663e787b61ef9ee22a98b4e55e95ae56f95ce57682e636f88764218a1229d64b31ea87be565a3663788f9e5fac7c61ef8d021ed957a57995ce92c9ee23b297ea2a98ac240e887656b4f9f1ef8f9e4be622718ba2261004f9f1a387aa1ef95961ed87be55e87be55987c61ef87468d995ce3e793cd56ae1e684e95a960fc7be204a1e65764f9f57a8cca3e7455f06f9faa89aa146166855e2c0834a2a18a9e0318b963088476156455f06f9faa89a859a154855e0d2983d95bc3720db991d7c8cb467c85f8f7e3a0b995ad0c2403a061959dee22a19ecd392cde639265632c28965957c7ee956c1be932643f7838b3a90f655714b85a593fe4fe64065532728c8e37688b6332a12e425654f3fb892d848e12284c654b7e78a0a84e881a7d45ea70219ea60b45ff336f878e7fc65473aa8b71950cb367d0653f27e9901903cc5e903a04978be1de8414c2b78b8c297ddc51693b4f9f36f8de27dd8e7b3e78e798a9cb1e8a9582303898218a9caaa28f4663198a2a5218c096218653b2af82f284fa37a76aa05d94dc03a010835a8315817038829e60565330e9928122bc0e222b652f87c93fa3935e4b1d29e497c0c5b67c0652b2ce9fc73aa9f41784c4e602a9e120678f123d64f672539fc5250c08e250445f04784f22608f661176287149a285949c3d204780a23b465232af8a49793c06e79345c309e85c14a8c52a42d519b4a8814a0569199947e51e0528152509651f49c815a47042b328c806e09e8d6a18082b14a8d18605492a1946c9ce21d9fe9942e50a83d61e3026a1e180ae0462c3a029945c1be7e2499321d89d22645feb3359fe9944c7d63d75f670a79f65943c7827bd650b406900281849a77b787de37f8a9e26983957e8dfa238b648b2c8a489941cb3627a8969940ceca2db64ff2ce8ecd7c7df1e0de613f0bca13d93cc2f276da4f27c164fb1e08cd63788e7993dc99e3404ea70d38dfe1f786e90e7c7ee0778ea62c18b0e26f8a9a0e764cf15d8cd214264c37878c6a5cc847537bcd9a2d08eca417a3323938e522fa894a37b8cad1d7c75e1d4964d92be4c25ac46f30f983e21bc644f28985e190dc2f20e34f8b0638f8990cd25e15f95a547cc586160858a47c63ab58d8cd2559637f3ba880982cd472525549f04d81e951cd4e636294dd51be0b251c949e1d3946d51cc74a1d6947189ccc3649a622b0b88c365b560b31d4a435560cd8a556556f1289b192f3cb8291348c38ec830d223d6ce5b28d8a58740bb23080ba22345cb2f385c9265d58251d877655b438b0e28995217cbea2528cb282c885e025a1e638f865d773e22a7739d3e3429d4188add467558d36758611788aa11a8459c1588adb426e0848a6c8620f1eb9f15196e3c219a8659872c2f28c8612f40098ba4278a6b29a8e69823cb3690c60172cb874292b5fe72a08b697c6caf27d05ef70cf87128df5e9f37787168df5e9b376a01577bdf6e2c3a045269c9a63a9499b2b1830a37387ea8119f5a9328f562c08b662a8899a7cf46c30cf86c138acdde8238e296dbcdde16d870e7c65b6b3e090596b0dd6a6e384967195a8337090b541dd0768ef595f3768eae39a526711c87a611d51f78ea8a5a7a6895e2aea03d467d19e47d80e20359265467d19e4d2590b2f78869640cac62dc58ff1b59e8122fc8be31255532a1866a031cc0210980c62a855237a783f1182c16a049838d042c022004810917dc5f669e836a0db995e10b999517dc5f663f837269f45f717d83726aa842e6a345f7642842e64045ef17d9522554860a17b9ac169ec36a0db993917dc5f669e9b8a1809b6569ec5f21839b6917dda7a69f85f66a055535489abe17f9ad9548c61218185fa740550700880120405127883a22a132849e64b4d7b35b8d7a18e42af09e82ad235c8d631245bf35a85bd01acbce184806a0fc4f670688f123d950c7004840122dceb292d435f2829ef50b8c2e24b8835e22d4f371efa12d0d7c2e24b8835e54983be4ed4b537bca2610d7c2e24b893b60e8945e8d9954a0d782e24b893b60e8945e8d9954a879a13684e955254f9fc254c4ae71e4a259263c7c67c5438762e9002332898e0e0a1c90b8c2e28ce95266db945e0ea93b50b8c2e2449945e89c82e2449945e2b18b662709f42556a26678389fa54f953255293b63aa83aa0d995263b1955d0b8d55a2bd8b162cd8b324ed953e5548a120b883865578b522d38dda3ab95060be868a54983aa517838e8d981be4209f0a55294f2546874623e833e7f9a2610e1c2e22cc95522848b3654f93b6)) (q (ReplayFast.packedGroup 6 0x2bf86e63418ed612c97aa5f3975a5ef97b65d485be5df4ed714ea1fd16fc27a190843e8fa8ed616f573f2898a223048be22ee572b5d8891e5d753ff12a84b25dc534b2248f190b6d7825da9e1a5e682da5e09dc25da42db5e0976a2c08afe2879756789978e28c82da5e4a2c67b4973e186978a5e186ee0dd82b21c593fd0b6d7565e0976a789978e28c82da2a48a7a0cc8a8a29e82da30c88ea5ca978e2278a1e0c693490b6d7825da807e2c08afe2878aea935979a0b697568aea3427898bee186978e5e58e5a5e297861bb8a3238782b21c496a90b6c07e2878a2a18a83260b663eb30284118d2c4da91b57838d297828fa973e16b8aea29e825a2d963eb12f97898dac43254845c31a985c185ec89e85e634b5e08aea29e881a2da632f38f88c18caca262878dad5e0d78212997898c9c0a208380e98c7ca7a2c4631b260a2828c5cf5a3c481a18c3c482672594b652a30e65a849e665630f13284a2705594b6699c2a1269cb164bd92e12a84ba1219b3164bd92e652847e661592f12284ae64b628f3dda10a29262872e08b8633e41e300b803a07862570a5a0f5894ceb63ae9725268ca8a2688b11523d43e36294394f7d3de58483aa523599b2f68dad1b4c6d28c342ef0bb9999210c89e21055532a7955151bcdfe924499751b899585ec05a894607b15fa0797d9c04e8a3599f08b999d574e20e57442b32f282b134ecaae7d946633528d39180c54619845c318085c1848caae9225e4f2f29e4d703dc0e26260e78c58989832c1c28d25df704fa41931fc13e31f586361889890fdc53677d8b960fd60c72d2a3e9357c9ca357607b063a07982fcb26928605b2c6a0e52c7cb1e82f5ef32cca0c939ace6a7bc8991815c2f289581ad7d7c0768215ea3380a0597a6c0b68a15dc3024862a0fe5dab4dd83ba50f485b2cf8859764c3e28619d928b4846a00b81d60c15d930f8801200e81320c15c230ff83fa2e1801211d5b132b280fa0cc599f08a821e6674d071508d056bdceba1da9e990e7ccf20e7588f281a359616cb3e92a55d71e9859a207517b2ce8b6d42dca8242d4a4f7709d9228c9af518dca4a18d8a4d45ac82600780420b3a3de29551677a88a9e7b749278cea0550d8e0624018ff22ca88fa2d28836942a36a0d8892539dccca3ad8e7544dcdbe65750f33328dbe39a4b9f30d9f5d262c98a45190f24468b9e20b8a2244da3262ea8b8e32aa32d43cd10a45983a243c513744d916726291462b1916644682f24209bda76a516744283aa616915144dd16644d8b9d456ca326b4513744290f245795d64549b12272915a7f0916a815a1e6937917a3aa83664604b9f4378b9e44d90f1407c34e85e4b9f4378b9e8c791192e7c98a451803a00ba1ca94481e9262d1662628b9e407911a2639182332a33a3b29ee287990f22b0916a45688aa457a13643791370ee9109407d88e2e7d17a2628b9e3ab91827b98c3f61691192e7cc3e442917a1c6898a4598baa2e78b8e32a8c92937918233d8cca7584c3f45e910a1c6801e010916a30f90f20b4829e26291662ea8b9e6b78ec64608cf63329ad530fd16645e910a1c6833e2cb916a2849fde457898a3779f9e456a31a407868e44d48df2b2882620a8c3e23755d326395d16c3c45a6c3588f62389896c3c40a15a9bc560fdc5270884a66ca57eb0f09281262d1525fa910a6c48989566ceb656657eb45491666c397ea60f6057209801e010a2fa8cc8d9a0b3583f57591095fadf725fa957e442917a45a86fe0cf8b222849fde60f915d7f7cdde2d288fa8485b0f4549166456910a4608eb656690c2403908645795d660fe26626257eb3ae9179577c1be90d55d70ef90f1262c3c243744f37199cbe1229d69137c9c623e8876818898a13f84de13c9bc5574cde694d55c78bea10a8cc51278c49125570dc12701898268f55b71c6a13128dcfee40689223848a35566c75656348ab20d8aae942a0620c688a9563cde23328e71561cdf256142a32ab87260a8558b2af8a4d561c34e831557f2cca32955ac7be07a53d32bd9b0d4bde1a6821527b056814a49e52131489df5481cb3a2d84a773f69e6924ac87620d90511f1ca761ef87c67e795ad1f1c7be29d87c656b95e62b09ee11f1c7c61ef95ea56f892a1ed87be4f38eae1c6a13242598ba41695793e7cb4a23e8fde9534a771ef87c657a8f9e29d87be3ab920648493d20ee957d481e33a1ef8a7648392064be4f9f1ed87be55e892a416956a4bd90ba404892a378983e2aa8a761ef8f9e3b28b3a5fa8b6e27a95be20d8b1a7d993cd3e7c3163e7921155ac7be55a957f4bea33a579556b24a905a4bdd83e24a90ba6008b1e91052070ee93cd24ac8121ea87b61ef956a1f1959e36f8a76481874687995924bd9ee22dc8b6a56693c22708b162cd8dda3ab9fde56290ba323814e3fc9d8e24a958e20d89f256152f72b192f60ee93c140cd88240bc2166044f9f4f483ba4bf4a771ed87be55ea36629d8f9e1ea87be1f18746) (ReplayFast.packedGroup 6 0x2458ab67b29e0e4b3a4e2265503f004a0053a0cda6811931e0ee9231369d1960ee83a64b044ef3798dfe11e875225c814237d8b0e3758afe2bc911e8798e8239f8e8678a84ee20049977189b223698be68c4491711589161ae9d26369a3862f9a3126dc4917740a38664d480352f86c70e9925d13be1e63aa8abe2d988020a182961c6833e8999e0e27e92124b3907a5eb9cf25e99cfe6d989161b1845613b8996124a3fa66d49172cb8faa3e68f2640f90960de8e2e24596bd4b3e3868f152130be91a730a867d447d11e379847a1d489721c681422238daa5f497ca1c6833e2cb8b0e3758af27d08eaa3a1a19e78a909642a8fde7d196ca52f82a629083a63a48912497a2665af511f050961d41ed61e16d96513f5c29a6b749730508dfe59e847a2bc8ed637f93327b983a252a447b25c847a2bc8ec67d092a92bee4de36a447b4f88dfe50087521c38de62be8daa0c5943a52384792bee4de25cc14250447532be897237981421d496cd3b5cec67d04a232f78bda292497328889723b1a48e1a64a233b58a220508de60e894c13b5dee62c3a0461a54a23379937525cc9723a081423798af22889f424d14a232bc8dd63798cbe3a089727d09ee64b383a62dba1e67ee91a62708a0627e936e4d4935a0d8936525cc1423798dfe25c967e7b983a252b49733a0a1e625c427f2e08afe2bca1b2292802609f884e82a49733a08af2288835e0c582d625c870a0a681423798b6a36a897a7ac83a2345cc4a51c8c4e6ba4a230c582d625c870a0a68e820508de62bc8b6a25e9eb20ee83a2479497b36a888e6b647533b19f19050c1421d4897337996411d4cb0e25e87522888e8678a47533f58dfe1d4814234589723a18a237c6897925ccdfe1fd814225c97b2288897a2bc8ed62cb83aa0f0948651a91d60cfa35689994927f793dd288cfd625e875237f814225c8a223b5c1424f84a232b18dfe3b58a222c38af20ea83c27d08b663a19d2278a91d633489fa5244fd725e8af27f1497b1d489793b5c74e1d695f1345d4824b794851d4cb0e81181424f881421c9c3aa52544eb0b585ed11eca2e0b59ada0a9a161050c1422c3a0462bc84ea25e414337f847a05087520ea87262cb8af252a833e0ef83c24b291e27d08ac68998eaa3a18b6653397b227e9fde536475337f94021d48e862bc9f424e68aeb0ec92a91d4c14211e87262bc97b24e683420ec83b64aa91c27d08ac68998eaa2d9942627e8b267f79431176caea6fa41432c385da8118dfe050939a1d49401050c3aa2c385da81181420ef92c9302cab64a7414337f814230283aa5004c0b17681422c3a0463b541432c385da811847a1c98de637f87f637d8af21d481420a1880236a94726b687fe72e939a3028ac67d54c0b0f082a60da928209499d1200cabe4a741431d387522c385da81182fa373874611e872637987f62bf8af219f87fe200814251c939a51e8abe0f08c0a47841431d182fa373867e2bf81427409cba1ae9c6214384fa196832a17b41431d182fa373867e2c3a04691d8de637d8b062bf8af236aa3de8248da68e18be62af929e8de82ba8bf865a0a580ca0118d16143921205081464e68e932cb833e7c79f79345dc9e1ae9c1604a952d176c74611e872637f8df62c385da3458e92792897a78a94a13a4cd163a48ed737f94a93a4c7461fd8b0e0e482f21a54d1737f875d341c3aa5394c0b783a35630a447b2be847a0ea8de65394a233a48e8274a46479148cb111ecafa37f8de62c3847a19183920bc83be4cd46473798dfe2bc8e860ef9f424cd447b2be8dfe37d8b0e81185da3798a222bc847a16d8c0a3a183920bc8645302df42191c3be4ca447b2c3a0463798af20ef847a4ca84eb0bc9f423a1839111ecdfa3798dfe3758af21d286e273c8fa23a18e921fb8f9673f864611e9f424bf447b13f84ea695847a70d4afb379943d2bac44e6c14a231bd907925cc7321c093d9247ca2a91348c727a88fe8039fad211cc8e8cda09d180c9fa83f45bf0b5a0a5088df9e312405f4ff822201784b25f18d225ef441318f869d088c1460888602104805e16f88465ca837623197de28793b228c862e5f94847017841208885be0518aea2be860225d93ae0dd9766345976116fd7c234597c5088c22212182da8368afe2baa2b1088c4860b6a24e243a0da16f8c1a8af84120178a1e38f84b25df972e5d697c65f38222013a34a0298f4e3d68fd63bd884634148c72478d165f8441312c84ba5f084b2104843a4ffa21a5cb441310484b25df48932248c49104d3fe12182da10485be12c84ba5f046032be8a1e2baa0523c688c625c45bf0f88a262888c6a2fb8bb9104cc1a104845212c97bd104c41212c972d104cb828ae405f12c805d0f5c43e8fa405f01784aa5dc405f12182da31d83e25cf861a16f853e18084b25ea975a5ef977e0f5827a017843e3028fba5d4811a13580aa1048f4e4478e5d341c0ea4d297b916fc62e18684860b683e231d973e17a8b02)))) (q (q (q (ReplayFast.packedGroup 6 0x90b96ee17a948e839a1e63aa94865398ae61a2967157bd5aa5c58cd257b55ab333a2a9527d49e55bdeaa54b549f7bc952d4b3ccba27e8b322ada42e2878f7687792ce8bea3322e98d7244f5493877a28e841a3d5523cb928f98a75521c81281554832ada1be9168a75020de3a2c287b67c2830a8d9898a7b2a1362818a8291d81ae059896a0208273206827137dcac637d49a30308a8a2c489a252754738be894e417546b62b9b8e1139d5d128d9d675a84a2719426b09b807609a54474b0a1ed4ffcdf27ad86ef2bd86ed4f7d3de4ff84a612a99d14ffe24672e53df6e29b5e12c99514d2c60672e847e718460f69d860e6d750772af832641d534760f934a12393454d2d34a6de4d6f35b8dd14f6e2a28a582614ecc4264ebc00e00881794dfd88212398654dbdaaa11f9a99181c48e12986066a4536729f8a8230b53534d49c6612c99914d4c48612099d54d2d83e1209b4d4d1dc5211f9ca94cfe39a4cfa3fe72f533f74384826d849af20a882e26b8989360e116360933e12084b66cc533f6d5849e6c64d83845a11a1309d0935ec12a11d45cf37c85ce3648d7a360533704a92654cae3a27718e554c7dafe6c084826c14c5b3169bce11f9bd5316c4a61239bc5117cc5a117530b4c2a24a12984b2655530b6759b8e12a9cbd4bfcb4a8fc52ef70b92ee674848671852ef12c848266352df4b7843e10e98054b7d7f211499614b5d7f6656844266852d365292d24b584868c352d74b49c5a12c99854b4c4b612e848a65c52c300c801605e52bf81783054aec13a4adcb3a8c79ee1182c0767d7860931bd92e31b445b0cf84594a5c46a93b813a0e3445b378845a1e09dda83452333b2a1352d0cb4229651cf78b8a4931bcc6e47384c655b51cf64c849665a428f005828e7a1519700c801605a518f2fda0b5462c8fa816513f40f9fda84a50b742d9ed5444c9ea2db50ef8a18ede340a28661550e73ab8e7d424c2ea80742df87982dd41ed4464b583a24e94fd7050a3b53e8de2a2bd9f413e3cf8e3e892b53e3cf8e3e891893e3c3ae3e34fa33e883ae0e891ad3e8d1ce0ee937d3e3c3a64a54edb1a381113a1cece2db4e7f416871a85a4e132778c8e1854df70bc8331350c7c678a4d176579f363554ceb2cd8b6d31bd92e6d59c2a12499a51bdcc6e1c886f65004c6f4f886fe581475f1d794a21d294a90d5c47231f846e0d58b112b7e382883846d29de332424865d25ccc8e3ae8e2507ac54202b899e092813207a47bb0398eda89d4753124849a5dc467f2e0a2b5192cb3a8d746172b78ae27e8892d152c9fa8e4447b166827109fc536098414305086163a1827e0509ee6384861611e875225c8df63798af2302854a82c85b30e89369152caf23028daa1c6936a0a69ad909fc142384827e185847a1d489721c68a2e0b5854a3738699152cde628b8daa0a98d8a7b98ec61f08b2e2bc8ea22da9fba2a18aa61a68f8e34585b239f854a19f45db37d8dfa33aa1a109fc616050847a37d8de62c38af217683e60f6a48609f8dce1eea4768118a864a78daa41e427f18585da050847a09f90e67b98fa109fc616176a4862e4814211e875225c871a37d8de61928a2e36282a609f464b1c6864a3aa8a7693790ed29dc3e60a68a76879913d29dc5b66af464b0f683e63b19a85176c61644482d6384814225c847a1d48a7619283a24da93260a98d8a37585d9192c3a21ee8de636a936a192877e4be4a77185814229d9ee64b24a77050918e18591120b58e1229d847a37d8de60a68ec67b9a48e51c8daa6be9aba3508d4a4469af26ba8bd631b4e13465861611e9fee4c54a77050880e29d4afb62a98ae38498a529dcdfe37e846e1689196185814211e875225c871a2be8fd629d92be4ae92b6324845a0fb9c5a87c9b2129dcdfe37e846e1c692324bb92d232483ee29d86b26e0983a00583f929dd2d24bb8de62c38afe2bca1f229d9b8a6df8d8a30d8ec656a5233116877e7124fd737f8dfa11b847a0e8814211e875225c8fd63aa94960a686163798af27eea1e60b58d153f5c71a37d8dfe3b19c66245845a0a18fd651a4afb0508de62be52132ada1b1465dee6050491774a891674145570f783e2155518f1858699444e4de050507b17b90e63e8c3a24444e8793782d53a0c00e8094e7f3629a21265c3a20e9918d245c6ba71946bf0ee91d5185caf23b58141176c71a0cf85b61dd86be1858fa113bc5da614427f0b58db26b6414311e81422c384ee09f930a0e8948a811869909fc4ee379847a1d489721c6814237d8b0e2bc8e8641e89163a08d862239e0e265a3328798cba2ada43a025886639f89fa09f4e8713b847a1d489721c6814237d8de637f8af20a18995245c4ee379847a1d489721c6814237d8af241e89162658e86447e1e60b5507b18f8695245c4ee11e875225c871a0508df63798b0e2bc8e8226582d6245a1e5265cc0a25e82a60a6933d245c4ee40f82d60a58de637f847a1d489721c68df62bc8eaa3a48146) (ReplayFast.packedGroup 6 0x640868a27e94de576970659b877e424415709ca33a5c68b065a98156064ce324a0415709c8082952815627e8e6a64041575be8dde1c681563aa85b22b18b6a2bc87c28ed8e9a537966e36e868e0ba87767c0963d055c71a84c90a641c90aa3ff90964008c8e3778b2a0d994e245b91725c296ea23e9fde272a0627ff892e20e8a162868cc2331819206581562df43673b58ec61f08af26408e9e2708cbe8318d565b68c36551427350e936a85680823eb8fee4dc8eaa7b9834e8d9a0e61ea9dd22a68a8695996fa4c88af22d686f206b971e0d980f6238808e09c43670d997054c8c0823eb8fee4dc8eaa0d3a26a7b9a36634093221ea901e420a5665be9e0e5c7a2a20d995ca5519c0259943670d996e54dcc7aa7748a864078b72093a1554c8e14285252cf27c8b710d9d71a27283653ebd6a63fb8fae3b28b3a7ee96e64daa15a02096fa7b9a3665c188fa2d29ee22a1a146340833e28889c23b28b2a4b393223788cca818900640390364308a665d2a4fa09090394c8d5e2334a0624029f7e2e795554b3c08205696f943cc7be077a11d298d0ba43090364038a613ebcfee3eb90f14b1d64a5a19ff25a750f34da8fee43c971a44f96a602096fa4a9ce7e59b513f7b9971d43ccfee7b980825be83ba4a0a5165c6971e5a9871a84c909662ea0ba5764b070ce833e52946e72c18b0a1b9507b2bb8b063944c070508c05020c0823aaa5424da943a0208eaa857503b1f1a11d3ebdee616cd71a3ab971d020c08216c903a8ce8fad40ec5b2020903a95992324e5a15a4b1503b16c80823ebdf9e2cda38a5c6971e53796e637690827b3901e59b8a860608dbe7b28b664a089ea36d970516cc5b2899a53250e408302096a538cc3a6537418b805a42638c40832cd818a0204e2f1f1a4c9020d43a0208e2e4a0a13639acec65c74e2f3eb83ba7b99371020c08250e8de239a92827b292322a1907a38b905a851903a4c8507b42e98028059719020d43a39a92820208fef85493693ebcfae0ee92c539ac3ba4da4db73328e6935bc33e2cb8d6d062e2662b1a33a3b58b664a08db67e789ea1a281893e2c57e3e2418b59b971e5b997063fb8dbe3328e6a060818a84f94dd3fbd71e5c195da06387823fb4fd71a08fd540ee15250e4fef5b9a51a5c145b316c94393ebc3ae0e992a53e0c46a8444f23861a05e0e64e732eb804538bd05a82e9575388c7be2074db73788dde5c84d6f9108fae7a74d170668db530acf824234ae726f8989292c1627da4a232cea50102ce42e2ad8b3290e80b2345949102ce1e620680b11e1cc92325954119ec67a1e19b7e13299451e1c4c213199c519eda026ea84be75440b32cc8ab602ca1a690e9f9632c952d02cc0b290ba43a7e5a3be19e86328f9467b19ea42e90ea3be02c8a2218c86991c3ddf61b4467b90ba43a8ef80b22888b32937a0e632e89fa7e58a1e292867a1c3a3a62b9470f90ba43a8ef863202c467b90ba43a8ef80b22888d9e19ea026043467b32e89fa9378b8202c8d9e90b8c4a288870e2ad8a1e1e1907902cc67a1a080b1292c7b606b40b32ad80b2937a43a90b8a762e08b8a3128a1e37480c622ed0460b8467b2ad8b3290ea42e29da45a1978a2255b40b332e89fa9378b3290ea42e29d8b822ad8b8a292865e0258a2202c810e22e9e0a0098dd21a0a1b119dc67619e8c29345cf7618d4ae7822913d288e1e632ea4de839a42e7e5a43a1a3948e521870e27e868a5918cba270a1e63aa8ae6288962d2b9d49a58c962a58e8ae657f4a233c896351e1d0465548c2a19b8d6d1c3c70e90b8ab62cca43a9379f9617a948257c87865c08c8e5bc85ea557949230d83ee6ea47872cc8ab68258a2229d470f57ca42e7e5a43a17a948e937a0e632e89fa8798eaa1c394861e196f65368b263238ace1a296692b3cdda36f82ea1e4986e42e90be6008f96388a18238b47878798cba90ba43a57c8dda2708eaa3328f225b588761e1965a36f90f280d90ba2b3980292e47871a2870f57c8dda32e89c28798eaa90ea42e345870e3c896d64d588761e1969239c94ce945a25e56f81821e09fe939cd67e42f9f7e2e7953d1e1c70e90ea1e63aa8cba27095f23c88d1642094ce4d583a2509470f34595f290e8b3290b9f9617a948232e89fa8798eaa93796f6323903a1c396a21e890823fb94da34095ce1e59d811c3cdda1c3a13242598ba39ca0ba1e195ce94594d940eccba27e93623458cce573a51640e4fef7e5a43a17a92ce166a42e2cc94825274d1757ca43a90b8cba27e89c28798eaa3fb936259a9ebe5a88d1633395ce7ea903b53683a250c4d1732e89fa90ba43a8798eaa27095f23fb966a5bd8c8e36f96de3458c365524fef3768cca3c8965a5b5935636f88762ac8ad780d8ad640e4f233328dda2c98c8e23ea12e3fb90963c855f357c9f9632e89c290b96ee27e970e937972690e96fe421900a7df93762e7955959fc7865634b9f2ac80e22e755f37e5a4de5c9a43a5bf8cba27e970e)) (q (ReplayFast.packedGroup 6 0x15c86162c8948694491e2539873242454874689faa4b242a315c8dda0a889321da92f951fc7621d5964d517d4e642096714e5c76a1d595954dcd49653394ca53682a64c8ccca94252f352594e638989314b1ccce4be51771a187f145bc352872834e06da2da3c750a70d494e645da1ca06d8f1f0bc9db68d9898a3c750a38969689424ce0e1fd8ece3ed9f4206f82f23eb4fdf89694d93edce0e89994ce1fd8ece954a53e5364f83613883674e457318587f60ef83c20ea937a4a294ea3ed85721bf836e5ada5123e04fb759182a63da8f8357aa3665c4a2665c08cd2942a43e5bc4f6b945869115ce3665c487f61a196765578f8257a8fea15c875a10281822028fbe3daa4cd3e0d17e460955e89997020bc9db695681be1d1838e7e18af60d18fc27839f0640496f28958df52d2cb4a81c4f1f7c180460af8df53a4c7621db94a1389c76a1db9479070c1c28724c2b1da8eb615e8c2935bc6fe7e34d073788cca0d84c332d19e89231cb362314c2b30a88092c7e2f66bd92012b8ccd22644a5f6da9f85290e2624bf90b928fc7e278549333ac87322c88d8a297a0dd244c76a1d892f11c9d0a228f46171c9861645b9f7228b8daa0f086f62c88a1224c92224a1924e76e82a6377833e5f48eba2c798263a4909642a8aaa3f79f4649a8a427e7891249c493345b9f720ea86161c986f62c88a2e284a2662b885b251794aa533a0b25398932163833e3778c8e7f78a3a8dd94da532a46a4b14ae31859e6d1c9d16e6f6872a45b9bda1858b2228ba2667dc87260a987220ea893282c94e6533897232390aa4299f4641ca2a629094ca20c80fe28288e69028c3253689ca1618d651c9d16e6f686161c949333ae94e5185c6161a1916d185d16e7dc86162b88932341472b0f08729341ceba0f0928524cc6163aa916e7d099022bd89320bca55e0e39db6090824e0928df618a8f812b8c61645b9bda24cceba341492f15e858e53c477f1bf87325ac472b0ea91e1185d16e1df861659c957a0ea94a26f6909235b964d185c77e18583c2424872a493928635b920d1cad16e1fd872a8998cb2161892e3258c925bf492f1679cb1185c72a45b87f66f683c20ea94e651e91e2161875a89994ce185892e3f0880924bc15a3248b223c78ff2600837a8058e262b68a3224c4617533815a3248b222b8861628e89c2532859e7d4477f1ca916e2c88a124c8877e0f083aa47894aa539a2660cf8dde5338a3a7f794ca91a94d91dfcac60f083aa53991e2899892e53394da0b8815a27288fa82f8ff241a8fb630c8c4e03f8a0a1df53231fda55e94487ee1ca83c24c8858616b9ca14dacb46379996e3958e52327a3ee6a048a721d89c62295093424964e1d695954c8d23a1d2924d45cc57a165920d45bc3be45b83be4c8933245c936a4be874e1bf8dce1fa830a0f0a0467d6a02a77b839a4688b020709e0e4d8934e26a89ce2a88b5e745536b45ba51644f53230ef916e42091714b1d47a1d394a94a9d24e1d3920d45cc7f61a7516f0ea92c9345c9ce345513f0f091a1431d0c611c50931d3874a55e4a9f1fb839e861898a4af439f1fb839e0778a9e0e650532a08a867ab44e74d49cbd05bda1e6a484e66a2410b01d810a05b4fff1fb8f213fbcb020e34faf2bd838d3b5c25e25b4cc730d8d612e7c9ce2e741db07381da0114cc32bc9fe516ccac61fa9f0a811a02a9329e0e2c089aa8bf43670d980825b28cc25768cc616c971e3ad876a5faa2668d996fa5c186f25a99082872966e298c18236f9ac51bcc8fa2728b2a3338b4e0cfa0ba3788a6116cc2f22b196ca7b79eda5a985b25c686f25fa4e6b3348e3306389911bccdde2cb833e899a3665be86f25c14cc75b283aa5374cc30d980825b28cc2537a5125a98cc65c78eb61d597ea0bca266945a36606f96fa59b97060e3a25a2bd9e0e5b94cc702096ca0d98cc2537a55e5fa4cc30ea96c92d6d28294594dd2c1cb3609c8b65033c1b60334ad32679f3d1bcc9ca56d8cd21bc4a9b2ce8a1b3af8b6d279d07e410483b07789e50d9c36620e4a177b78a867b2492f1f689fa33ca34e2a5a08120ec0825b2477f23b88e62a5887220ca4be32f90511bce0c642545b35b28eba5c643670ef936909cc7ea0c28dce27fa04680a839a2c08b0e26a9f6e2d78aa1020c08250e41932b2815703fa371020c2728ce827206483661a3827205580825c685b28cf96fa2ca8c8e5c794de59b8ace58f43673b181568e28dfe1eb8e9a8e38dca0d9928209c81568cf8e310d9c272640815627e95d677ea1ad064c68a09c415709ca33a06481565aa83663ab9ee65ab436702096fa06496aa32381562ca82727b9868a5ab964a3768dbe0d9928205389de763969e1bc8cce15f878e51f9fd51bcd5920778e2d0d9dee65ab82721a282f202096fa851a54a8d992c6565419309ca33a055819244f41972b48379055c2728ce96a6055819309c80825be8e6216c868a4a99719055c1925a981565c782722c180825be8ec6) (ReplayFast.packedGroup 6 0xc28ab694489329329f9e823a1862c18182262a05e45090da45fa47645891563788dba36d42fb2cc81da0be830a1f8a5160f083627e2a1868de90da437a05d0bec72a07683be0ea8cba879a42e53392ca53289c227e8eaa2ca86865368b1e0b88c4e525858e1c882fa52a865a53a87e61f494e632f8c8e213465b3328c8642142fb21194e61f994ea86d9599076c2a20d982fa2cc8ab607687f61968b6a2c18ecd196c2fa0f083aa90e91e10becb322ad81da1fd83c20ef83aa2da82fa48392fa51e85b23b342fb2cc8ab62da8eaa2d983aa0f081da1fd865a0c28ece373a04680a87ea782834a0e682fa2b4465b27094e647894ce2cb873278389fa2c794da3138c8e334884d0bec7ea0c29e0e80a89aa0e641db0a883662ce8ab607683be0ea83622da9eda4be92ca7b2a0ca4208eaa4de93564d886f24cc41db2ad8a1e2ce87f60be8a52076a2fa1978b660cca37a232865a93590760b8a26625385aa17d41db2948ab62ce892e07683c20ea8b662da9f72478947a52589c23aa94ea7b2a402783876a333872253394da2c7880a3ba909d076c92e2948ab62ce9f6240a90823aa8b661bd83c20768a064a2920e49392a67e341db0f08ab62d98a1e076928a45f95ea460a0ca90ba05693c8d025c48676557a28e3128cd260a41db0f08ab62d990820ae82c228781da451924e4509596832a42e815a4f23338d0219d951a8a38c4a60a41db42093960f086f624b833e37881da2028fbe62e8e6e299866622d8b2a2d2466782e95cd076c2fa27e81ce43790da01181da222a4ca1999e09335c2fa1f88f2130accd638c4b1f53688765324ae70ea94e92b6c82a20b8ae5298c94a75a45db1768cdd295e1e64a049733238ff26008922901897128fcfca7e149330b08859213cd567f8906a2b690991fcc76289642f7335a56a89841c30bc9db60d38df207082f62c48e72242461726c898915cc84e295450b3f68ca90a8c2a218583be102ceb63aa937a7d8a2510d8c3be44f42a315c82a214293960d887220f0840a483924e45c9f8d102c50a1028ac60a8836217a83aa15ca2661fc947a52a92f253386f22ce94da27e8b651fcc40a0d885720a8850a4e589321c882a618587f68d987f22ce9e0e899939624b880a3ef8fc262e901222da0f65a2a0ba56b48b75a4a0ba56f47f33408ece57b9d6d142c40a0a883621c885ea0f085721fd850a3da924e1d5a17648e9f8a077927e0b890b2563440b0a883620a985ea0ea83c20ef85721858a2e46882d64b293328d9833e378875685d936224c93264dda5162ce92fa7838d022908cd64d393562738a066b942a30d887220ea83c215c87f20a891e2483908230a92390a8c36215c82a21fc8e2624c8ac61c882a617a83aa89988b610292f122de1ca06090828d9a26638988b62ce9e0e28f8a6259a8c2a5734a63332a50a6b18dbe5954a3f56f8c2a59648b75798c2a51747f30a8a512142c3aa0f091e28998ac60d8872217a85721858b2242494e6102cb3a7838b6627e93710a8c3620ea83c20ef857252189120a893750d8c3aa0f083be15c87f60d8922252593168998f6a8d9962e55996361da840a581833e3788a41102d62e420a1ca29895f90d8c3c215c840a0d89396142920e45c8d6e493450b15c83624e5850a2ce8a3e2b18b660ea861689989fa1fc947a52a94ce1bc94d91fcc7f60b8892e1a187f23faa18606d824a093a2a23c783da621436328f83c215c836249386861bf875622d92390d8c50a2ce8a3e2b18b6627083aa15ca26627e9e0e0d894aa53394da34194c90d8c50a2ce9e0e28f8ac62d989fa89989c215ca55a94582e21d18b1e0d886fe0db96a24c896890d8c5720d896a229796690d8c5723328e92593965637883613a4ca5e4284b1f5a4965a1bf8a5d28fc50a2ce83aa0f083be15c861646892ca4cca36678386fe37893624d38cca27383624d58a0628f8d027514a3f1d5a5164c988b729782e1142c3aa0f085721858b221df850a28f88b614286161fd8ece7d08af645d9e2922dc50a1df83aa0f085721858b2222d8a3f4788fb653948b714283c215c86161fd8ece7d08af62cd95de28f92724a1923a39f924d142c77e0ea83c20ef85721858b2246892ca8d99491102c3aa0f083be15c88b62ce89122b18b662c78e2610291e28999e0e27e94ce53294da8968686528440b3898df2791a1ca45b8182483917248e8cce42390c23db850a10282e12c7cb3a94491e2899868678389fa53394a23a48fde532491337c8b3a46892ca521a3664209e0e0d392fa4d89326244934e333a25a42389ce21d93564309eca40394068c748b70ea83c252688b6429928522dc73252383aa0f085721858b221fd8ece22d8fb647848b764089c27d08b362bc87320f085722c8908287281822c7909622d8c8e45b92712c7cdda62ea04e2c7989a94f9669389c7463d78e25526c3aa0f083be15c86162c891a24b293768d98732524d3624dd87f69548ece84d9355523c3aa0f083be))) (q (q (ReplayFast.packedGroup 6 0x2c82f28cf868a82b80ba48da17649240bb32e89c2376a01642582f282b957e1a2a33e62e8c920f08ac682380b2052818a3338d4238b95720d2834682180ba817a44667242a30a882b90e2cc9232593590aecb064c542a302c82a232c82ba05d81da159952d0aec0b20a88cb246681764b281da0ae912666587b6420830a7dd83990a8c0b24688ab645a8b3287680b2052858a7e7a08e4b282fe8e982ba1ed908278e92522c2834a222985a0a842bb772838a02c8ab62cc87aa381901e4bd999505ec1d605e82ba2ce8136175860a0d989122b185b6783961e5ae96be2d982a632589da81689fa23e96c5182cb3a04d860a9009e0e5af96ba5b18c962ca815a27688fa4129085182c1c205d8ab62ce81367b583a64958c966728e3e916a04a29d99ce1928cca49645d704d85b6899934116dc1361b142bb04d89120aea26658796ce5afa3f6056888e36a96ca67494463be42bb04d85b68fd888e36a82b916dcece95089110a1cc9232596c105ec13652f81d624485d605e8ac616d83662ce8b6604d828628289fa3da87d22b58d0274d860a0a99ad6511899a05696bd0a1c3662ce9f4204d8176070961e49796be3df858a325999667285a67a38e3e83ea5120a182ba64e85fe66d499b2b58d02673460b584883658341c304d81c1175c17a04da26652f82f21759196182a1ee37d45d78998ac68238136497814a5b18cca16299ce665a556340852a93245b705e813626642bb04d817667481c3052815a495417b2b181362878b32076a3f6175a266839a40290b94be0bc85b676da37a2b58d0205e9fd20ae81c24a5892f6e199ce1249c5d175c13617594be05d8ac68fd81da2cc85b6169952e844a45a3c045d72b1a3f604da08e52f925e16285b61698ad63409cb516de51217541d7075892e4de96468ce85b6020833a0a98a3e0e98b5a87a97263ca90ae8e74b5b4a2a2665c045b702c83a64a241d7591892e07580824dea33a36a97268ce8a3e0a98c923fe9d6642a8cb27d19f9e8a996f1075cb5a24b937a53aa33a879868a16d881a07545b78ce85b52d6c92e4dea33e53a45bf3b2a33a16f4b5358b8a3a5894b1f0e992852b9c3a62b98b070208daa0b58efa4dd4ae702c91a12b8e1e60d94ad30c58ad116fdf9616f404b0129e426324ad73338cca5684ad302082d60a79add1afc0b21af4ab358b8e7e58142ff02c8b32197921240f8e820bf956a8614a9359ca1765ac4a672738ab236f8a650bdc7820bd4a6733288762b549ab0ee925d25cc57693645d78ce8136454967a45396d258785d625c490b0638909175c7e20bc9f0a8de8cd5065c9de3848195075cac613382f23508e2e1ef8af62c0834607781d6175a34694e808236aa3da5918a3e26a967528fcd8a5c949ab7499d021909bf5269c7be3cd81de86e46e336286e1268c1368fd899b2238ece75c497385d96511b8cb2e3d845b759d96465c98ac62cb86e20208d8a5ad833e16d8e2a1dc95e91b8cb2e02c928a5ad95ea0cf8dde1dc86e26db8fa63ea8f9a361900e3c9909619795b60a597020de9f9e82381fe5bc8ae25c4438b0e2932516fc5be020493332396bd24bc1365b4491304d9341242cb527ef48cb023896522dc036881488b05d8b3e87d4863376a015213cb222ca96f9210e286231480b1d88e751f4dffa2188df5030cfae7d040bb2878b962eb8ba63748aa203080ba91740db03680de4ba477f03680de4b6436327283611d7e2260fe43332c983311ccd17290c47232758f891bfc5b226646932f088410c0c7be0c046772a49551199cebe42d455f2c88d390f0cabe24c43bf0238f650eac52e0939f0d0d8ceba86643333aca5510c0e51615742fb0479e110b2dace0da99c50a8cb322ad8a1e1978c0a2168dc635d830246941db41595c504dc2a20d986928798eaa32e83be2ad81da04d82ca0be9eda29483624c993564dea42e27e86761c842fb0b281361a4a1e63aa8cba0ea8b322ad81da1df83c20be82f27ca82c60cc8d9e8eea2f90bec1da0efa1e63aa81360b2877e4dd93264cc9356827874a0be43c31d794e652a94ce82782fb42b8a3e0b842cb04d869287983aa0f08ab628781da1fda43a0b28362437923a43691e24938a520bc86fe3b38ffe45c920e16aa3c27e482e104dc3aa0ef83c207687d290e866604d82f9199ccba1f489fa90ba43a8798eaa27083aa2cc8a1e1fd8ece19994e653394da2cb873232388fa0b88c4e25c858e90447d31a4a1e60ea83c21fd83624788a526f68ecd0e2d3324c5a1764de41372ad9eda8798eaa32e8b322878df2561834e2c487d23d7a5120bca1ca8de81360e2890a2e58ba63748aa226880ba72281c11f4c9124de42fb8798eaa0ea83c20be94cd1a4c7f607686911cac7ee17647234d8a25a4d346771d2947e5ad46670d389a50becb322ad81da47894a29009e0e5369eda53287f22b941db0a881da0be83c20ea8b590bec1da0be83c20ef83aa879a43a46891e23aa86650b2c2ca216466794587e2) (ReplayFast.packedGroup 5 0xc582a23b381d602c82d60208daa0a79ada0e8a0b28d982a694586990a9cd028ea9ad5075cece0a882a60208aae2c8829e0ee81d50a9c3160a88ece0ae82960e886be0a986990aec1da2ad8b32197929e8e98d720c3a1f60ae42a30c5829a79f82a20b582fe0208daa3be9ada28f83ba76e83a282c87b6420a5166b2a4ae1e095e50bfc31616d82a30768ece02c82fe0c5829a79f8ece0a980b20769f9e32e82a240fa00a17581da11645d70c5903e802a3a6825830e19e83a231342a702c81da2cc87b60c290828618f560a9921232c81768e9847644945b70b5829a04d8979116e33225282b90bfccb205d82bb206952d0a9ccba02c81da2ada08e0a882fe40fa00a8e984760c391250a8cab68be894a69f9ad221684c6125991277f9a99075ddba48a8726489418b0e894bd05ecabe4159e2e94840bb075817a02e82ba2cea33a3b2818a0a89f964c4808205699d605d835e3e0930d0a8c18a8ce9232265418b3b2a33a2ce82a27e580820b582a6062835e6b88a2227093563259362462934d0a8d2328ce82a10aec0ba0ae845a16d85d6020860a95296423768b51182e1ce32c83a605d8daa4869dba0569a11175c0b205d8cb20e992264868c9216fc15a67245b7116a2660e99221116c33a11685b6020884e0a985be95285d65bf868a5bb815a59c89da20da0f61e48dbe40945d70a98ffa83790aa2aa8f2687a96d516fc08236a8cb22c781763248d8a9479a1116dc45a02c817632c83a616d92760568c9667245b72cb8c922b3868a48e445b8998b1e2b18b362d989c2823a266376a01642583a60e1927d0aecae64c542a30e991a102ec0ba8ce931616f80b9062d19a05d992902ec2a206280ba5258cb2873a33e1a295fa36f8ab2582877a11687c674740bb06280ba0ae8cb202082a636a85b682c94d20568c966bc944668442bb32c80823628c9236a9d65062c0ba2b18b36899a08e2d989c20ae9642376a016425818a62e82f28cf868a82b960241695f50aecac62cd8b66270a08e7e78082175a0de1b88aaa42594ca5b782f282b40bb2cca1e607680b202e817632c82ba1ea91e65348c9618247ab32491e2182c14a67242bb0bca33e8de952e449881676440bb0ae96420ae8ac68238cba27080b202e818b06291d502ecdda80590962b1a08e32e89c202c82f282b80ba48742bb0ae85d753985b78cf868a2a442bb02c8cba2708ac682382ba478818b376818a33294d90aecdda80590962b1a08e32e89c2)) (ReplayFast.packedGroup 3 0xa9d08259442a323e8cca27282a1065cb2e323814e06542a32d3903640190ba29a898502ec0ba0c582a644782a20a980ba6b7829e87981362b496190a8c2a602e83160a845d77788e5a9388d810a9c0ba0a981d516dc2ce7f68ca50bfc90278792661b942a73b283161a841d70a989a202e81d62b480b20c582fd116c07631c81690bfd05e0769b8e116903e80299d613184920bf9d6a719a33231a830d116c1da6e3905e8be82fe675947205d42ff052815a1318a6248642bb1ed881d0a9c0ba0c581d60a8c29a4479add075c0ba))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(2,7298155903778819076),(18,8599298715445768),(23,14524141822477),(25,923708835992394799626),(26,20081801185813),(28,31871062732),(30,13764335571590),(32,55673428),(44,55935633),(46,17478939867165),(48,17613566848142),(49,8671190059674791),(51,3572702457211719815),(54,8947292801606153),(65,7047339143139972),(66,14045654620809),(68,26883465353),(69,3897666902407590536),(75,17209452206731),(77,33309),(80,66975412),(85,1996074709655455343236),(91,1626381777028373306900),(93,53551245),(94,15146920528537),(95,13150431041165),(98,13215362726425),(100,3826349694823768708),(101,2310246355185182737),(107,6838846670840452),(108,3735817411837107844),(110,14041762306692),(112,14044580821517),(115,27824827531),(117,8954172011477021),(118,55928997),(120,13423693340815),(122,16452051345033),(123,14179607584911),(124,7754883076798092),(126,9293627406424585),(136,119501),(154,14317311564933),(156,17551571906207),(159,3176703176267339912),(161,17344738941504),(162,2310319543990651966),(163,4511952778709244554),(164,12252776573075),(168,1182883748154728815130),(169,13219279962166),(170,203411527983025379720301572),(171,4974933056136686084),(172,4370911592200213),(174,17618138128543),(178,8172963624941597),(181,28501422229),(182,55399466),(183,17616384369796),(184,40),(187,2254039801739206746124),(189,1182883747260702946863),(190,1838984329988415503),(191,7226772282758794),(192,25949978257),(193,6838846670838916),(195,33887214314),(199,27417975433),(204,4477015813292604),(212,25146241683),(213,8812202962803883),(215,34417513105),(216,4403485701594638),(217,55617565),(225,14539958832373279),(226,17344728455704),(231,34279874207),(234,16452052925583),(239,31327619725),(240,28642194053),(245,20217631886863),(252,10280715587439108),(253,44912271),(254,47270532),(255,59861157),(256,59853444),(257,59853461),(258,34125152792),(259,10347922430381574),(260,50409527),(261,10351222040579590),(262,24473325190),(263,30917876903),(264,30915776134),(265,30917873286),(266,24472538767),(278,13764334262921),(279,2002452160196910598),(282,25010198154),(283,31455796395),(284,31452649098),(285,31455794826),(286,7331635779672200),(296,9023439905030204),(311,3083782787208475611695),(313,9019316736426044),(314,4402984716636074037),(315,4185192348230111782),(316,9023440718200892),(317,31453435535),(318,23801450149),(321,5443132182320927758),(322,8882778941793434),(327,50160295),(338,16383071575697),(341,16380783058595),(343,23376048437785),(348,8600752596816532),(364,17548070171281),(365,4510297532808637060),(366,8811239531946125),(367,8313147055437853),(368,21053289293333),(370,10281883818543625),(371,8918370117568660),(372,2328711316040910203034),(373,4566244057059248266),(374,4620673727438872226),(375,16654588274322),(376,16655125145234),(377,16655125669522),(379,16791486146613),(381,3176386033330704925),(384,14248599954056),(385,6204151678921253),(387,2253679091545940451364),(389,14320815146638),(397,7755433906367141),(401,4547983230514599052),(402,66428617),(403,10915891057026070),(406,1182883114010994315824),(408,17624191783473),(409,66976494),(412,33200629415),(413,60378775),(414,16248978085992),(415,62246604),(420,11406963394220548),(428,8316592448919611),(432,5660817894048289821),(433,13213483679261),(436,7755020111804075),(439,25550480554),(441,27296102066),(443,17209580414122),(444,2310316863657893405),(445,25011716669),(447,17548074106521),(451,3970570573867480747),(456,4510757074525713),(458,4620673727434933407),(460,25815490609),(468,28362954253),(471,34426145412),(479,6554748382093833),(481,33876400680),(486,27419548298),(494,524607676662008246438916),(497,25954172462),(500,7473132551356057),(505,34291936943),(508,2310316863661572663),(512,13215383715869),(514,13449173369913911),(526,14252499099295),(527,9330740770671108),(528,2347050256713058193582),(529,1182847085213703763504),(530,8177439544283784),(531,28507683357),(533,32809265869),(535,31864492229),(536,26130614385181),(537,15695473642116),(538,15696547383940),(539,31865277069),(545,15902170780814),(546,17208916123789),(548,119369),(553,3665026476184084),(554,3876132708717081),(555,285798432680011037745099286),(557,42803341),(558,15966584522888),(559,16936319165078),(560,33887214292),(561,8319208362187464),(562,4259152931316112005),(563,32132126375),(564,31326309001),(565,61190865),(566,61186697),(567,27970078361),(569,15970888681608),(572,3429327725530789013),(578,1182883747260700057105),(581,4618383304041723963),(583,28368791731),(585,34013021889),(586,4405617082800713),(587,8385584916651068),(588,14044575881792),(589,31858448010),(592,8811239544534157),(603,16245767637132),(604,5444222898795205134),(610,105667),(611,34291942047),(612,11759150042456590),(617,16383069216415),(618,13213483678233),(619,62496963),(633,26745981390345),(645,17551030304401),(646,34291955920),(648,66429121),(653,996765215220675970566755396),(654,2310249450929689117),(656,605636478808724117937690),(658,3699788614818142854),(659,2365587071671864449109),(660,34013014681),(661,34397530128),(662,16797136160916),(663,1182881740580977405481),(665,2310319818867502617),(668,1805126879781321694526990),(678,66976464),(679,17546997218948),(694,62490254),(695,17557485093547),(696,67151901),(698,20418149916),(702,4620287241299982344),(720,17418832677012),(722,7444245411029359130),(734,16174088808091),(735,276136600307031751799606276),(743,22550610727449),(755,66181863),(768,52260007),(769,17626462252724),(770,8883121463584916),(773,17486885510315),(775,203559),(777,13833995626641),(778,11760318273576465),(780,8915898636247692),(782,17349178923208),(783,51217054),(784,31870799048),(785,25809665553),(786,119496),(787,26885018142),(789,16312200422059),(790,12117488454693),(795,16241463478412),(799,53304491),(812,66181836),(814,109264),(816,67237623),(817,6633809821015760937),(822,4602202692574348450),(825,31320526469),(826,67215565),(832,34154060974),(837,22962927590943),(855,2309648360585321998),(862,31455794829),(864,31721608356),(867,33885115557),(869,4566279105339288226),(873,6766277557256221),(874,33887201460),(880,8989020060222626),(891,34013020853),(893,21380802696),(904,17618136293023),(914,9024756739586248),(915,34426185964),(919,7081983121665035268),(922,22962927590929),(926,11091820987079742),(929,17488627736768),(937,34274628767),(944,17557485631681),(948,7009925527627107332),(949,4258624337328019593),(950,13769846890633),(951,62771940),(952,5912387944550011462),(953,201485),(956,203529),(957,207625),(959,6838640511356036),(960,31869474987),(961,199439),(964,207631),(966,28506688165),(969,219933),(975,201509),(976,203557),(977,5280754788997532676),(978,5316783586016496644),(980,32122949261),(983,25550470809),(988,221999),(989,27432946341),(990,33885641444),(991,5216919218305548),(995,21246320680),(996,4472477100292633),(997,215863),(998,211771),(999,577126495305366597022732),(1000,34409627289),(1004,199487),(1006,62740111),(1009,4439965969907002511),(1011,6803734364970014),(1013,66945719),(1014,16318114931866),(1017,1182540840989068910600),(1019,28361698446),(1020,213837),(1021,11584469301502000),(1024,211791),(1027,217935),(1028,213845),(1032,56729803),(1034,34291936927),(1035,5005534751367688),(1036,6202225922679304),(1038,17618131819566),(1040,20217631100425),(1041,8174891275718697),(1043,1016519721563463126084),(1044,17626468547743),(1045,51734693),(1046,26268053304887),(1047,67218128),(1048,196477),(1052,217969),(1054,34426185931),(1055,199463),(1056,49114783),(1058,4511953470081047194),(1059,26268053302831),(1073,16111004898981),(1081,4477015540133405),(1083,8953282973242030),(1084,17620019797663),(1092,34417516237),(1095,34407002261),(1097,31720032396),(1098,7259957204163209),(1101,26267918588983),(1110,4256613390003505724),(1113,34288006815),(1118,67238608),(1123,32930613901),(1125,38609037),(1127,7472851217065993),(1139,7755433906366629),(1148,50405425),(1149,8601302889474189),(1153,34426171600),(1163,4582214040905596432),(1164,34010923665),(1169,14043775529997),(1177,16106311734922),(1182,8950868644215309),(1192,4620675452405375663),(1197,17419635098266),(1198,8918853170321035),(1199,3501490389229839492),(1200,53552781),(1201,11977623395864),(1203,34416467657),(1204,31721608332),(1205,2142998696932736520716),(1207,4185190698959786508),(1211,16791219279988),(1215,14680278366460442),(1218,17615851427968),(1223,6204154121833508),(1226,9024614859103403),(1229,16106311734925),(1231,17615853013120),(1233,14317318129744),(1234,4401717388006943269),(1236,17615039823921),(1241,16386434642598),(1242,2365785828814457495202),(1243,6204151678650900),(1247,6204150064892424),(1259,53549703),(1260,15832907861645),(1268,34426181787),(1270,6415673745810060),(1271,16791217707124),(1278,64317605),(1279,9024618080593066),(1305,4581220827435651102),(1306,4619860081033377833),(1307,4620673727438085794),(1312,4547982267501351092),(1324,8949636806556735),(1345,20438914697),(1348,3609428950698435081),(1352,1025597568283200200196),(1354,4582417027367194655),(1355,31721605260),(1376,17333033921064),(1378,15146924716692),(1386,8880641365833839),(1389,13378874284209693),(1392,2199421272595589275174),(1393,55937189),(1396,17557481424577),(1403,8954175513229423),(1440,8950049647425088),(1484,8811239545853579),(1536,213885),(1541,960764735757178124825),(1544,2670921078593040916),(1555,9024613790093509),(1560,61971139),(1571,14113035854478),(1582,211839),(1583,31855302282),(1599,2310119824491218294413),(1600,67215513),(1602,16040144767620),(1613,12254926936114),(1631,14316511238224),(1638,16868813678772),(1639,14317310190089),(1643,4403832714712115304),(1656,16243342514238),(1694,11288794118677),(1712,9023439911321660),(1720,34417516177),(1725,26267918565935),(1731,3176526896290356777),(1732,13833189533829),(1735,15966583986280),(1745,6697148184820784),(1776,9023990740877365),(1782,34274623129),(1783,7332188635869841),(1795,34142510222),(1798,6203733590430247),(1800,25011771045),(1808,8315216172996622),(1827,4619860497108357181),(1833,4402421487757457456),(1848,12956659806673456),(1853,3537095112298625074),(1860,4402422449830132796),(1889,1121344505137535272394820),(1898,33862776849),(1900,9023998812868724),(1901,21380014731),(1902,8881054492453392),(1904,84629),(1905,33737497771),(1907,16386971770940),(1909,4566173758384342178),(1911,33734350474),(1912,17418838718651),(1913,67214025),(1914,17626474052795),(1915,34426678943),(1916,16383071298190),(1918,16454879108267),(1919,22989052548),(1920,22860613667),(1921,27836910734),(1923,57774737),(1926,125605),(1927,53310635),(1928,22183746186),(1929,101029),(1930,25543128217),(1932,15696548432516),(1933,61196455),(1935,62247654),(1939,22280832846357),(1940,124649),(1941,7085755747341444),(1942,25682074768),(1943,13081847360170),(1944,31858448013),(1945,34426189044),(1946,33885115625),(1948,25817606169),(1949,12389946041485),(1950,12393570708109),(1952,8812407777735821),(1955,63822540),(1956,120553),(1957,62247628),(1958,32124522121),(1960,32812922551),(1961,14595949406861),(1965,17626207205563),(1966,34426185915),(1968,34426180325),(1969,17626207205531),(1970,56728209),(1971,25953123990),(1972,61171877),(1973,67238616),(1974,66976472),(1976,66433217),(1977,66945695),(1978,9024756325629594),(1979,34291969214),(1981,11056284949044765),(1982,13449243309403679),(1983,213819),(1985,3500503712831706249),(1987,8423450695245967),(1988,29712021170),(1989,34291942078),(1992,8918854247750298),(1993,13414050599303216),(1995,196399),(1996,17626208786637),(1998,19364385929),(2000,67221657),(2001,219989),(2002,14252096446097),(2003,26749511816),(2006,34283548319),(2008,67238553),(2009,9291426235685385),(2012,66976409),(2015,215881),(2016,8918925657080994),(2018,24607800974),(2021,66431681),(2022,31729752772),(2023,105161),(2025,10464724849286),(2026,25144671889),(2028,8177645567419016),(2029,14252498312849),(2030,67221705),(2031,22962928639502),(2032,2996110820129305),(2034,23932512403),(2035,62496461),(2038,12390349482628),(2039,605617491527142007141914),(2045,27432131210),(2048,14252096430734),(2050,20036262538),(2052,16245767606917),(2054,1196884210420189793698970),(2055,1425850945823847446),(2056,17626476151483),(2058,34288004767),(2059,8847524772546700),(2060,16860746704530),(2062,3176525669672703001),(2063,15695473642125),(2064,27431608461),(2065,34273574554),(2066,32140282060),(2068,28507736741),(2072,22967089928777),(2073,16864778488461),(2074,14595962014349),(2075,33191962760),(2077,16454879106703),(2078,4512200185372177),(2079,16383207118025),(2080,17556546616507),(2081,19364911748),(2082,17351061129396),(2083,56729293),(2086,1182883853432964804127),(2087,26130198594107),(2088,6633809683578380335),(2094,26268053304879),(2096,16384415342282),(2099,31452649101),(2101,13763233198601),(2102,33885083301),(2104,7332601490144943),(2105,66684561),(2106,12390752133172),(2107,31452649093),(2108,4546815948563168793),(2109,23376050819604),(2112,17626206951644),(2114,64309909),(2115,9024066854949044),(2116,23666968716),(2119,34409627278),(2120,23380213643801),(2121,7258857692535430),(2124,13378874284210235),(2125,67213969),(2126,67211921),(2131,13080230442129),(2133,17618139177119),(2137,17411578094746),(2139,11759150178277902),(2140,14038137640073),(2142,3699591022661129),(2143,6274934887179307),(2145,49888915),(2146,32945055924),(2147,25550470798),(2148,17205822317727),(2149,8847524773337796),(2153,15147331820165),(2154,8388202041261710),(2155,29712021162),(2160,17350253701299),(2161,12389920553489),(2164,14962169023078448),(2165,16454885153966),(2168,16797136145029),(2169,131285),(2172,62220453),(2174,2254868818256349702290),(2176,32126886571),(2178,47270541),(2180,34416467661),(2181,62212740),(2183,28494080647),(2184,28494080651),(2186,27432899148),(2187,13765129305615),(2188,8176613566001800),(2189,32123737741),(2190,8174891812573245),(2191,15966585571432),(2192,32946890917),(2195,31863166629),(2196,34157429313),(2198,2310316863661571127),(2199,25952075406),(2201,53818001),(2203,31856088719),(2204,13763250246160),(2205,10351839440555529),(2206,17486879220367),(2207,8949621073924127),(2208,20218434833935),(2209,34154072750),(2210,4866107376249082886),(2212,31318429318),(2213,24473325193),(2214,30915776137),(2215,1903479536090854473231),(2216,24473325199),(2219,30917873289),(2222,59853449),(2223,61164169),(2224,59853453),(2225,61164173),(2226,25010198157),(2227,62212749),(2228,6556063871077508),(2229,31049995914),(2231,31855302285),(2232,8951012521705519),(2233,14182015360576),(2234,19364384388),(2235,16312470165133),(2236,1116585389422719347036292),(2237,26267918565943),(2238,55937172),(2240,17626205108411),(2241,5779868099823645),(2242,17618138128559),(2245,5316995104567464966),(2246,524930602805904386298886),(2247,17209454072986),(2248,25140472974),(2249,4758337853920645636),(2250,32943220404),(2251,34558302932),(2252,64072388),(2254,66421401),(2255,25953123993),(2256,47270537),(2257,8951012270366371),(2258,20218437193225),(2260,17488623796377),(2262,27967176334),(2264,34291932831),(2265,54345361),(2266,1025597568214206517764),(2267,26881104521),(2268,1996074709655453241476),(2270,15146913442949),(2271,11795569483216944),(2272,34291942063),(2274,34283291323),(2275,17626474054331),(2277,17626478008540),(2280,31858449579),(2283,4601426637876966541),(2284,33887213268),(2285,34291155639),(2287,14664681465988),(2288,14871640497319),(2290,62232739),(2291,17488635873978),(2292,6132957785692806),(2294,7614279932783750),(2296,8423313521318024),(2304,55942801),(2306,27835861128),(2307,16455818647726),(2309,4258090509378022943),(2311,34417516233),(2312,16315023724741),(2314,57778329),(2318,55941777),(2320,26130613844027),(2322,10066998415078414),(2325,14588969297037),(2326,16317309628629),(2328,17626476165822),(2329,49903267),(2332,34291938991),(2334,47270549),(2335,8949621073919516),(2336,14940098106510),(2341,3609083580868796457),(2342,6697905176272551),(2343,4617890167421952013),(2345,8670293209736358),(2349,6849983777409644604),(2351,17556546614959),(2352,8812409121240235),(2353,17626476174523),(2356,66976500),(2360,33737496202),(2361,7332460547608709),(2362,28367202948),(2363,25010198159),(2365,17486880005263),(2367,17484463833241),(2369,14252499372172),(2371,11056636599492125),(2372,25144671897),(2373,24607800977),(2375,53551117),(2377,7009926146103710212),(2378,66400897),(2379,34426153125),(2383,34414080657),(2384,67213977),(2385,56729729),(2386,27028435601),(2389,16449771217039),(2390,13080230441617),(2392,8318658068973723),(2393,34007774879),(2395,8172963624942109)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25386,get4 s25386 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25386 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3acceb247f477345d87724f94cc715d8cc5421c9da30d9815414c33a9124ff73fd8dda28b905242190ee0e88dda28e934d43bde0e2bb90ed421c33a0e892fa2909361366cb3a2889fba283478f1e39185361cd863669085455cc365bb41d73aa8ec607548af69f9b7628c9b891e3c8ae474878e455518748f91ea1e29215460d1824a242bf1e38cce0af51833ab928522bc79245548a7515945231388a651642e759697025b596f60b98dbe30d88ad43bca0a7d290ee81f517f50f8eae5104c07301869945dc7724ef87824fc4e1b38698d91dcd1761dc878e50251774f0877a4f5517338f881d45bde52666516b3b2881d1ebc7ae3b1881d459d0463e351632e285dd455d2021e591d9451e33e42086993fbc73e07541e30789c0d309d4fe30d962525ac9668b7896925cc11235b470b2b28c490afc97242342b71c2961d033c0fe3098aca0bc9db60af82b61a18fee0119e5603351431ef8fb544fcb0e2bd93fa87c8e593fbe2a23fba3c144ac36e0dc9929437c78e7324fbf04d967a1c690253a9caf67b14e831f791663ef8ea5141c57e14149070498e810bfc9060bf4a930808a913b8caaa3b84a5f3ad8a5d42dcde2943503f271903d38bc21238b48633ab886142cc13691f4a772578a7542bcb32520428f00c828d196c9ca1964a5f1d58a5d211ceba21150a74b792d5316cc5a4c74c0b2cc8c0925cdf2e25c4507063850539de4ee11aa2ca39d50a34e881365314943256894139ec77a36f8de23338e79427d4024209399426dab67338a3273a509315b858253b4abb2c99fdd15ccaba15c417f04a817d421e12202050770e990630e891a1414c3a24d5504f4e691c20ed941140fc8362c6903d28fc7ee28f90522da504b2829901369c13636947f33ad87f139ece7a7bd440b102934140fc87641350370ee902140ce33a50f502f5b48eae5b3502750f81365b350234dd8eae4de501f5398eae53a50070ec939926ac9aa4d04fff0e893413d8cf62498480320094113fed4b604d93893fdd37a0e894e93fae40a5b14b9f30d8ff62e743af47083ae4e64fdf0e891e10bdcde20bd4fcb513952a5434fc3418a4b53efcfba8634fb786192bd3ebca069394fab0a581953e9e2662ba484b27f88493d5c1363d591c124accd224a41c707189fa26d4f8b04d87f678387b53e0e4828234227667988a08997f53dbd4be0e894113dac76e4e04f670e994bd3d8d4160e994c13d5c3b64e64f3704d91c20f192a926dc9b626e4f2b0ee934126dc9b629f90213c8e2e25694f1f3c780d6037934d3c7d26a3c0c0e24684efb50780e24aa4eeb83592e13acc0da54e4e2f028845d19bcbee101421b31a850e0868f0232a8b460d5403700d8e2d19ac66a19b4493691849268b469301686913a4c23a44a4e83465835939fdc4e6a68a327184e77043826139cdc561249b7d39bdace28c9d59185c82a20b86150d5cc6a0d5a3a111bc7a21ec846d12ad7725e784aa5d1435737c8355017c05e5e74e3364499be28c99d138bc03e0d647530b687525d14e2b6df99c61249c552cadb72712849266e44c72558ab10cbc4c6675432302d83221a2832e8f64b072c19b42620844e72b420f0838b2a620421b2e08b860868421389c00e8ba4e1304a9e2131cd266207420b08290312cacc7272a420b2ca820a6944e0b482813646c42930a49f05381caf69584d6f35b98f208297f9373c3fe0fe8b8683b4dc72bca02d335da7a69f417f2b3a38e05fa38e3354dbb3468d327584db76e184967174d3b34e9d51367d836629849661a4c873219d4135cdc4a6dc84967474d6f07f821e6044cdf107841a2e0800e10044ef33784ed355da5e63c84c668b4023106841e008a2d5350ce969319dc534edb7e1259c55337ccde10d844260d4d0768b84966914cdf6df98a210c9be9335e4e23a74ca77509b7a13199c1321dc521259b7931cc2126944c473048c15043c022004810d2f0cbe23b74ba71509f0d086c02211c420f083989e08698112bfc89e8c94a8f2a38afe3a5405f01797452d6dbf66f88a326a34b532f89e352d3d7ce5ee8a325d64b2b08a902d2c8c4ae7544b1f14c881d2c1cb0660d84526df4b071128446628423308d9d41083c2320839a592b9cc5e146a3a20d58df237fa28632a4ad714685a12b4c51a31d90c52b3c51a88d4ab3096817519bc66e2a8420704682060194a9304683d602aa315019c8962468bc20194a772faa03d29ac4427574a6306f87ee8474a3f2bd8af21fb9ee91d6ca3e1d693c21d293bd28fd3f64f187724fa475b1d3875a4f94a1f27789da46f49a32b092cd266c97a3328cce4f240c30bc80c1265d24203891ed061c9968a781860669259265d1de52e818e51d4987332943125ed3d63349435244d42e20d9421223c492675485b2de8b110ebc3ae4aa47b71ed938646a83c64a447b731191ba0ec91851eacc9232594291c9d1c64e783ae4ab46e38cc894a32e46bf2e28ba632a465f31e8e09182c1365af96ba7f096c5) (ReplayFast.packedGroup 6 0x130849e6cb421b056a229045c322009859a045868a20698ae5f68ac6412a3c23128a6a6fe4117086a20a009821a096841a0c8859a0c98aca1a288e623b880e2068a8a7d38882112a2ca04591ee21b895e2918cb26f08171112c01e023802a3bf88f204a9dde25087990c9c41a0aa8325086c41a0c98322009844a206821917ccc365a2444b789a47a7d3a2320aa421b475882e0cb84be612977a6ce84420869b15106c3220099ed23129e92112841a20b832e7a59e6a280817209983ee89b9b39112de920099ed21668616833881a47b4327009859a0c9841a112a20a6ec444b0fa84c2723a2de76b441b20680250c9c81a68284ca12f9dae87c9bb10c8c026097881a640427f09f8ca50a4dd3e13299f509fc6ba13084ca65040ef0948ed5009c0269528c49009c0261a2868e03b93fa8d09c220fea1f20ff8dce005808a2e2827e1e985de429881e7c49de2952829226284b212e9d510a4cc2607580f103bc01e009868e00a829204a80ee0c980fe7c18a2a0c8832a30983ee0aa9c1a6c1432b0ca9b7e2c89cad0c9c29203b8b060c9832b0ca84a61309cdd0cadbaa12d9b510c9c29200990461a283f609b8c022c1812a1a382aa2b28a027fd88e90aacc261cd80f10a4c0261a39b1e0a490460fd82610a4c0fe0c98c260fb80f21cd8cd503ccc3650740ef00780261a3802a1a29e6204a82aa03b80f27c18efe28a82921b6828d0aad0460fd826e255867e4ec40271a2868e106a11236086160aa8c0226b8b06112a2667a38cb219f817219d841e10983ee8e080265db8dd21778aa26cf832a17c9a7526bc01e1a3802a1a280ee0c8a2ae28a8a4a19f444b88f84521128b0621fc48260b42ab1a3841a8448d82185a23e316843e0aa461778f9e96312887e25789566f742ab1a3841a3169e02360a1121a2831688f904610d9c1a03f8326185a36e6c6873629d9a761839a2a6d285f201b8be602a811e2089b3e80c8d7609d8dae28b82a9262dcde72b84ca66840bf8a580bd249c74202e460f1839b410a4c01e0c98291075c5ea1cd81d5247da1a67c8a3264a48df7269aa628c9c79216c91e216488f6cd84be662482f20b848e223482f6e3849a655432f0cb9b8e65584ca6ee432f20b832e75a482f13084be68546bb6e784be67e4557324855509fe34209f45ff3258c9259745fb3258c925a5455732594d100ac02a138d1ea45344978c78b650b7c3e20f6a11100acbb60f6803e0068b920f9913200a849687982de36c85ed125c02a20681032eb83e20f68b9232a8d8100ac02a20383e20f6a1121ae8d8100ac3e20f986de44c849600a873643e402b0f883e61b79f164528bae2e8802a33e912e1388cce717402b0f89f160f7802a8d18552155899e288402b17e83e20f986de0f6801a0f7802a16690ce44883ee6dc9b06190913a1a290ea04080d660d44e30f883e61b7914a2eb83de2e88cfa44b8cce74884e26fc45fb0f883e61b783da6d983ee448449744c83e20f683e61c185fe20b85fa64d9b6612586b21aee3ca2558a2117ec82e44c87060f6803e00686ba6dc881a17e82de6b2482f44c87060f883da00f801a0f99c366c885fa6a6881a0b745ff44c87060f883da0f98d8220b9c366c885fe45c9c6120bc3e20f6882e1ae9b4611f9b7120bc3da0f9a17d20acb8287548272bca195106e1f20fe808a4b440bf10693da33780be4eb8d82255826d185c0fe8d08c26312a23d150cdf277141e312f9b2d05ce33a010d61e00ec1364f8402f4fb94024169441007d0d2010802e209801e2ea803a2e380b2571816a47f8cb5010d0d2249802f00b8136442402f4548baa2e3802e32a898a010a36630f4043618a0422e3801e1008ad900bd10a00b898a01089ea2eca0e643290d63b2817100bc3a600b9119010cbb2839802e078911218589ae150852e2378042445813643d40432eca0e600b81e218589ae14b898a20b882a83890e204d804244350e34448bb283989ae00b81e2185854214b9152237c01e00e8eca05a84e5010c7f604d876e43290fe0ec9cc243889e2237910100bd0d2444898a007804200e802e2ce8eca6b8a56643c816a8b485a2139d2161394bb34428bb22ce95d1457cb3a90751134868eaa2ce898a444915d486ceaa05c50d34428bb304d915105cc98a2ce890e0078baa2ec803a2e39ae232b8172393a2422b650cb43281364344cb732d8ad9485d35292799b12b6cbaa00e912654b8ada11c51ff262882620ba50513cd1fe13c9c321279ced43fd0fe16590c9484ce3e36a42fb0e082f9482dd3a0dc99f1480cec684d51ff13c848212d9c9547bdac247b9bba1279b3947bc48e1309c9547ac13644151e759e813650051df3478d126ea91db702843263351d760399561139a09474d3c650687964e151cf1279a25471d1c663984ca68d51c713084be63e51bf12091b36418a3265e51a712c849a6a48a32707519b14585a1462d52e8b28d81461d52e77f8d8118dde2618d517741591cd2b6c51a1458ad9)) (q (ReplayFast.packedGroup 6 0x203a52e1d7862e18680120228b4239380821e189360acd2ee0ac879346991be0bb47871e998be4ff42b34bb9ca638c9cf61219a9a713836a0ac472b3e3a4d201e46bb1ac849e1ae86aa70f84426f246bb1ae84426f4470f2698ce233b84191aedd7e71b849e74646771279c25185c6823b2a52d17dc16606b44bb7298e3212e9ad274c8a3275945db4c187164c645bf3d183f1007c01e45040cf00780cd15ac01e3ed4567007872914dc01e4da45030078a49137c01e17641b300781b1106c01e3654323007946d0c1c01e80641af00781ad0b9c01e0c1426b0078cd9086c01e7e0416f0078dc1056c01e77541030078bb9011c01e01140bf844881a02cc82e719999212f9b3901ec16e01e859a0568d0204080b2020802602f9ee22888b3a48c8eca6138a7a312825a097824e09a82e6755821a67342e7312832210a87120dca22a0e899ee20d82e631343230dc9a0509acc4a09a83221068d1a0dc9805106c372603432362b8d1a628426b312984e0c8841a7578d0e754835609a441b61383223128712203837295b99de68298f60b5863239985027ad959d0c8cd1a482889e56b8cce33496e109ac2ca10699c502fc07a09a80be32c426b05b807a166815a3408102312826a2818b36773874257b844a76984c21278321112d15655643236eb9c867898c7e25a426b04080b2020844a0a7816e01e859a0568d02009832257b826a32596fd112c0264dd816e01e859a0568d0204080261d08c4a10a9d564b1937910ad34e30d92e1106c66e39c432332487423129dce754825a16fa22909adaee7589ea60dc9a0d056c0b20569f9e43b415b27e8a22040807a16680b2020802609a815a557937a5c090865bc415b01e89fa28880b2166826a32c8c4a0b8832245596ee05696fd0c8c02602c808201e810227e8a22166826a8d98c4a32c83221d08c923ab9d5231387963fd432331295be0c895ae30d94f10c8cc960569d521d095b1056c9da3259d95040c07a166815a05b93b6040832227ea3662888c4a03c917e1ea8cb27659dae2059d7e10687964f3441b4e389da4e243234ed816e056807a166802634083222888c4a03c825e4f38cce3be98d10c8c07a16681024ed816e05687aa32c8d0231280f27698cce4f3430342793ed09adfce8a18f7a231416f05b8079056c07a056816f206a139056c0b202080264ac8aae01e93ba166856650880e230d810250b89122c689da32588b23f89f7e3fc906e2488d5a35988f632f897a3aa89fa8308b71040c07a02fc81a84d407b01e944201e93b601e80b202fa13a2829f9e43b8eca1ea8cb21609cd250989ca50c40bf01e802631280f216080be45f941e4aa80b20208aae73988127319cae038943e1ce8c924f88fe61a094324fba3661e4939902fc07a02c80820098a2248c89fa26194324aa941e22a942501ec102160807a02c808200992327b88ac228889fa04080be05b83a22708aa6020829e3b28a1209a815a421844a53287120b9e5665a2426b0b982ba533416f4d58c964d39362332903d02fc0b2020802602f829e4de40bf040807a45a9ee22b0923202c808200983020c880be05b858209a416f1e98fce0e8930102fc02602c808201e923245a81020c0832228889fa7b88ac23128a7a3b28b3a133856a09a87a21c39eb61a680be18b8632411824a05b43234d783a25354303040807a7b88ac23b2916a48c80b2020802695983020ae87c639d856a02f826a5a69b0e598426b056844a1c4933a421968d040c07a45a80b23b29ee22b0923228889fa02080264b8829e0e888a695983020ae87c639d80be54f810254e9fc2553410354ca0f64068f9a40090b6137951501ec0b202080260c8807a4b995620a78102207a13a84d953655083a283d9462406a1561f18f9a42d951d040c0264b9956220481d653f868254283a251883028d994f656a8d0215b90dd01ec32202c802601e826a4d68cb20e28582040836e72c426b02c80820a7807a0c8802632c85825bf81030568c966ad9ea6669407b0c880b202081020a78079040c0264dd407b007a1362049f9e3128102009807a10a810e1068a06059826a804807e84485f614d98bd10ac01e7e78c4a3eb841b06b83a231385826ac407b007a13620480b27e78c4a28181020099dc20b5a21e187807a1a08fae2c1826e41181ae0e8871210a86de52b43231d08322557841a02c8082009937a5c0829e0e8815a53a830257a856a112daaa7a99995106df9e312858272b8c365bc43233ab87422498682324886242598ba0b8858272c8cb22f39f9e2819e3e72a9cae30d8d1e44d9655009c0264ed868e8ce80b236a80828998cb200994fe1cd95821e19d65009c68e8ce8026045e26632c40270c881163aa8026950904a6408c4a096867a0aa8c2603ca22a0fba3050c8c1163aa8322009859a1068016024808a1a3a06e87c83fe373868a2038b8a67885de1b79f423e88af23a694b1106c68e0fe41171a381150c9c3266ea848e7204327) (ReplayFast.packedGroup 6 0x32c867e01c8b3a21f9fba7d08c421d88b1e01e888e07883ae947882e346870e8128be61ca842a0eea2711c3c70e24b488f0038cb1026e112878809a02480d6020470f223849a2a8407322b870e01c84c632b8bee078881a32c898e01e8d9a94790f220b8c9634699ce2238aa3123994d1c3c8ae2068cb22639e8e8f28b86318a1e601e8d9a7998dae1c385a122bccb21d884c705d84c60958a2232c44c71318cb222ba2ee45a48af131a2ce7a5817622b8cb200992c22a89ea637b9e752a8e23e009847e282842922bc67e78f8aa2131a2ce204a2ee22b4aa3131916a32c48af4cf9346351a23d131ccb21318a2121fceca32c447f11f8aa222b831a21f983111fcbce11f831a4db447f4df847e61a4bcf69f831a60d4aa3129848e80e48af69d848269c4427319881a8448cc20aa8e3e32c895e0c38c6222b877216ea2fa23042ab3b28c66206a1120aa868e3899fa61a08cc22f3842678f91650aac81a8448c664658cc222b8cd679d8eca2a8886e2f38c4288f82aa3e34cd7319881a330a11205d895690a88af390896232c486f84491f6844808221b9ca639f847e22b4cc32068d8132dda3a1239a4d210c9ea7f38cba2104ca769b84c268e4c978a1a049321cd363478b8d31cd8ce628849e61c4c673b180792a8ceca2a84c5b3b28bce78f4bb32ec9d5130fdf9e05d4a4b2928d71142dc4234184c21424bbb3218bba12784c26ca4bbb71f848e6e74bb760b849e610450b4739c41124c4922d3416b05d816a258812604b8e361424bb32ec99821329c812ecc49e1269a012ebcb722db8a829184b433a88cc23a74b1f32c8b1e7c541e338a81e21268b412eac07a1eb881e1f0918a32c8b3a1999ae29034ba32f9a0492e7cec62e5c07a05d4b937249d621239bb52e3da0e75884be6ed4b8b1558c96324a0f20e245d336a85d22e28c092c7cb1e1994b4f63a98e612398f12d0c48e6514b2332c8c6641e8be632b4b1f32ca04a14a8be6934a2852c6d18245f83a64074b0b40891820ee917d26bcb3a26b446b31f86d211a43270c98d392bed9ce65384a666a46372ad8b3218d482f20b999111acc7e771973211a4adb2f38c412b2d27a6724a8b3128b3a2a24aaf54089264e94aa748080792a8df9e32c4a9300e94f92a2de0e2b09ee216b41e3078998129dd1c63554a6b0fe83fe0059161292ca4a127848e6e54a4b6c984c271c4a4704a9f3928ac95605d4a038e8918926bc542395480b36f88090c1cb860c149a71fd91d1231c68a231463718d9175262c4d62a4465f35f865d1ebc7ae01e497b2738b9d0a3ca2a0a3496b908a05281a952d259c21a39546ef2bc86ed254d37e60c448b0b6848a120849e5e8448b5e7848a5f042d30b48639250d2d27888d81248d6ba04d941d244c5ea3fb4903415a20a87c896d23dcd7a7878b868bc46db85e8e6d197c6da19748f31f29e5d12bc4ae5db977612d977112bc4ae12984c25e844af5f084ae5e748ef2be88ee38698e123bce1638798dd231c68658748ab04d91c1229ca7e82347f704d87f63da93d51fdc7f61d9876a42848831a885c61a7482722088a62099831229c4ae12d9835220d89261084a6629482713098811edcda61ed46af6ff9b9610c98b5189c0a63d2a349140ca8292941b7254908901fe13601e81b6022807e2818fae09981be16741b73b38b4678388828858a062d18b662a183da25b896620986ae2c2918e84286260e39fca06d8501220e43a3c643072e589020c1481701d8086629831a6b447932038763003a111193c76219347877369aae1849b4d1dcc2da1dc848211f97711dcd79e123976d1d7c32a2559b1d1abcb3a39646ab7298e7e122915a74c40230b8800e051a11254b8c6a008846e45a40233b2800e1aa8022411a33a1ab800e051952e8448c6a5418c711abc00e051a11254b8c6a2b78079008c00e051a1122c780211aaceca00381460bb952d19dd1924b680de4cb461762b987e126980d12ed80e67c996685e9a090bbcc4a7799e950b2cf1e3ba42b30ac867673742b312084b6720421f02084ba0ac84b212d81e767a9a1228c9921035d2ee1e49ca638c84866a68a32713400f78681e6003821e004893603542b342684ca0bb421f1e1821e1869f123b29eb5087c78618583fe0fe913e2e28016177a165003c7860038df21b786ea186913d003c00e00481e73b2875d003c00e035ceca393400f7709e262d080821e186163838bee87ca2ce100a2ba186800e035881a0ac40d71a38b420209f162078ea60359d122d38b3a7b88a2201e8fda7ee8a86235839232b89ea0798d6e48b8c4e0b291a9035c0d6087998e64999e61ab9809087c3721269aa261e9c76711831a1aa9299035c0820358372126881628c9a9e6079a961dc821e1aa859a46d481771a9c3a1aa9401035c08246c80d664699da5ff86af0db831a1ab9299035c08228c990e5fb99161aa8816647889e0b893325a280d62398a0a49348173129e921e5dde632b47877709e263838812))) (q (q (ReplayFast.packedGroup 6 0x4658b661798a7a2a19ece0e282a9263c81a54b8d8204a898e1a38c667ce81762099f9e0b246131849aa9216de1e2168d79263c81a54b8c6605d892e2068eca7e781d631285fa0ca492f206952e05d9f9e3098c4a0ca48ef67e99f634299fd23ace8a3f1489f029889e01680ea15b89e63bb48cb51994491e1db9a3449bad08dc23634d8d1e6ed42376e78d0a6e8417f3b1817d012c04a1e1822e625404b08d822a01248bf50e81365b248af20686a10d2c92230d834a549488f90a93411e6d6be04d942516dc40a02e41430b5812a1e68b3e0219fda93a81428eb8b1216d87da31f47831958a690b4d5a659e87825b4413304c812231b416f2f98e3e137816e4a8403f3d68f128a2401b0f9801a00f82d11ebc70e34681e11eae136182440b1ea840a1df81365b487ae1ea840a1df813622396c68d98189223ceaa84d897e1ea840a1df81363aa902e2ce835e1828ae11ebc3ba0ae47ab1df813694a902d1dfd4123ad94411dddde67e689ea417a0651d8cb3a1b6c9562db46bb8628dae32ba101131c4c62ca43db0f683e236046ab2558cb119dccb22558bea02745ff54b9186232817517ec0f24ed45f330d96b9158ddea3a68c5e05b41c33afa395054c1c205443af2e483ae12784c26cd455719486561584523395850b37ca4e1123cd9e2ed84c21239875036ceb20368f0113cd8ae13098dd054d1ba054940d0ead0261cb83a90d2c1364ed41cb0d281ca0e344b76c284c270143eb13083ea14391da113843661743eb130848e0fa832611398750ebcdb62e443ab4098742504438b19798fd0acdbb26c5844261241e734c852105fc6ba05f82b22038b4213c8bc22ac817e3f582b22038b4213c9e1a1ae87622239ee607989fa84e8026166838a20a8c0631d840218699e20eb83aa2ec86b217c82e1079c17e18d9dc20208fd60ac880e2d084f21aea05278687622239ee61688ad633c99e22838ac27ee8af286b8e9a2a588ea8d0861a0ea86b249181e50eac5fa17f8776155438b05f84f20ac880e2d086ba1d8888e7b9a13a009859a27e8cfe20a8dca43183aa2ec838a15583a21ea43ab1d882b220399e27b98b4213c83aa1ae888e88a8c4e112838232684b6692849a69744f30ac880e2eb42b305f863677086ba8149e1a1d8821e05f863677086ba8149e1a1d8888e8b1a2c22e181761eb8d7a13ca13a02082b288a844a3268d4a42642b30ac86aa66b417f1ae876205f952e2ea817505fc7622038b4205f912619d851a2a08dca2dc9dfa27e85a105fc80e1ae87627b9817e292817684e823e31285091aec7621b686ba8b088be1df88ad22fc6da1aea2c27798b361d89ee6203817e2d08b6a2db8a4a0ea88d6142c50a88b832522bcaa61b686ba8b08762461477f779a54205980760b288251b6dde62cd87621b6952e4b486363c6897637182fe8ed861a29a46db2cd87622038b422daa38a8808a824498e9a7898dc51aeccea27a8a067798b361d8888e7b9894e1df880e05f8b422daa38a0ea882a29e8a822a184ce14988be1ae8326292a22e14246bb9509de687981122439e1a8829dc220b861a12c919e3e386ba2d686da1109d2d1dfccea2818b867798b369508762223877e786a2c6044a38a35e887d1dfcb861d88d824cd881d1d8c02277987629348ada2cda5427b9a1362daa38a2db8a7a2a089561df8bee22b8ea2207a2020788c4e3e3907603c48af20387c211aa1111d8c0222cda1e62db89562308b362da8a828e2a1367bba3824ca9e5a1d8488f2ce8ec121fc2ca20bc8ee1128c7112dd8fa63c84b612798ee19d98e9120d8ee63c848263a47c72cd812d1dfccaa3de8dfa3a54677808a2023a887c235045233468b9112cc52219d44ab0159521129c4a612a84b212f976d1a4cc763178d81148c9961df9511011c0ae011441b2c98a350aec29a3ad925d0a6ce6246091c23aa8a56398882e0088692468841a488829a1cd8eaa28b82d614891e29598a2249389ea3e4927e48e8cca89782ba89e9ad5148c692418441b20b80222d186923aa91a21068ea67ad924e0e891e21a09ee248e8a8639e87c5106c82e008869246890da3278eaa1068d864068f9a148924e9598fdd148c3a242d91e2483903a7b88a22388852e1488a7e2a088d630b482f1a48eaa20b8e4e4f491c22cea302468924e36183a240691e23e69ee242d8a861f1c7c60e4482f3aa869247092222ce91a21cd829a7ee9f9649a81120b5982247e4693398a33a460406f208806e1a4a5263f444870b684865d184825d0448712684865e746ef1239739131c6ee6c984be13144a712984a91cacb4e12f9a251bbcb2a12684c519fc67e6688d1a66a467f19f84826718d22673467f6628d2266044c72ca9976123993d129d742129973901cc51a305402332c807231a8cae21fa24e1318022207a26e2c88c6a2b78a227b58b5601e8d9a29e8a7e2b989bd008cbe62f59eba8e88c5614f930a6c780223468af910ac61a87c43af1bb86de203809901cc4c6) (ReplayFast.packedGroup 6 0x2e68d7624e89ea4ada10e33d809e93083561b3850e109409f1eb80b1007c04a879844a008a54213a804a11280222cd8b6e2528b6a9509de60fd832a879817e01e802a0b5869a23585a2044865602784ee0078f8d112c04a39383f6449832e0ca817e01e844a0b883ee9479939112c04a05f807a779a542466897246043f701283fa11282b211983f50acc04a879807200a8daa36b8b9a0ac4467393817e01e9de69508112312887d112c3fa01c832a012a1e600a812a2b383c236a844a35ea0ce14383f62cd9de69508b6a312869a4d99ea2040444b31e804a0ca817e01e880e168846614383f62cda5422da885a109c5021a643f705f8b950cac04a01c881e0ff83f60fe8d8204a92661a49e920ca866236e9cbd0fec04a008895633a43f701c804a0ff881e54ba1120088c6a950846e1a643c32ce85210accb3a25941db31a8ca901cc04a01ca47a05f80722fd8bee41581da01e83c205d808239382b20c443c305f80722fd8bee3938be241581da2e18b8201e9f9a9508cf676c9dba02083123629da90ace51e38c8f7e1ce943d01cc3c201c8022012a54205f807a1a686520ac85a220743c301c80222f98856012a54213a817e01c80222cd8bd6328804a2db86aa9509de601e869a30982b21689b1d0c4d6465908eae24993e101cc04a01c41e70ae922901cc31201c8b8605f807a079817654b912613d9ec20e5c17e01e918245f8b1a0ee80c2408431301c817e01e832e05d81e72cd831101ccb8205f807a0798bfe01c8176256894e2db41e72e081e601cc32e19e912654b817e01c83933468d322e341e78798b862e0817e01e81762cd877633d8daa8c08d7a47b81e60c943130129fba31242b301287b205f807a2f980222cd8856779a542044a30a2db8022328802a1aa890e2fa8bd613382d619d856a2c68f8e02f946a14382ab12e84be0ac416b05a8cba282885d06ecd021c38f2204d8999069ca0a281886505acab622285a6844410f47987121be9411035cd7a880952d012c16a0128c66291804a05a80d6206952e8d088121a3810d04fcb86499813a04f846a1b48b121f0a3cd043d52e8ae8bf62e1a3427899dc2186821e29685727c4810e11d4003069800206a404b05a80d620683c254b812a209804a0f681ba0aa801e021831218e914635e84260b8431320681ba05a83c201280d654b812a0aa87be0f6801e0c48af22c3a4e21428e020e483962a183f68698da22f688b90c4c81a06e816a0f0804a035952e04a82aa0f6801e02380868648d7a3b2a2fa8ec42ab2809dde86441bb31982aa112816a035881a0f0952e04a83fa9388e021428af220983128228daa2f68c0a02181ba21282c90c4c16a012881217780d620684ae54b868205d8e264658f8e17f9f9e0c4a4962d7a3d90aac16a035881a0f0952e04a804a17682aa18e45db31983c2035881a05a85da54b444b05a80d620683c254b812a0fe850a009868e1128af28228daa8028bf256245df1b99e1d0fec0d620683c254b816a0fe80261a38eca2b185de2228da9177c81a54b8026176c12a112c81a54b804a80285ee24b43fb03583c22068826206952e31983fa05d9f9e3c7442716086927a4832a1139b563429b590fecc663e343c305a80d62069e267869dc20f0863608743c33198e110c1dcb2089dd523489d6105ec7421c5940105ac81a03592d2360808a0fe800e8b0848a204861a1b7817e31981768f387c678840d7206816a0c1808205ea1122fb84067899e1a035417b3b2802208982fe31a817a05a881a3199f9e2cd8c5a3638646044875e11282e203c87422c1430f1209a421269a510c1c0220c18c6a3b28caa0c388550c1c02205a881a8448cba25295c505ec81a05a80221a383062cf817a2afa45a8448c6a3b28ca90c1c68e05a8022206a1f23b29f9e36a8ada4f79b1e0208c26362844905ac306109816a00983060088962089881a0bc88b6204a2ce1a3838a02183c26c4921221b85ee3098c4a88e45d318e8029109e2ce109438b82182e505ac02225589622d98a8629e8cba3b288c23198c3e0c182262069196116a45605a842611f886e18e85ee7b385d905ac08a2fb81690c1c02225589622578226798a2ce0c1838a319a2fa2d9a32e2a1863a17b9ece83a438b0088956258a4290c1c12a0aacc66802422f8149f9e3c64227012861a87c804b206804a089822e54b4227012822608bce3e188a1c1089c04a35d83e62068d8212b812a1888b9e08b9e1e35ea4e22de822508bc04a1888d7608b85de319919508bc81a36086d60128812188868a79e8eca17442272e18b120c18b3e36841d708b91a1012c98e008881a05f8eca2cd804a90a895684484a619781b61b5a4c1012ceca319817e26380222068eaa0899f9e1b88ada02082d61a6811219590462ab958207593de46b8956012422726380222cd8eca319817e2069f9e1a08eda31282aa8449b1e129865e93086d60b881b6160822689c42ab2638eca1af80222cd8c6605f8956)) (q (ReplayFast.packedGroup 6 0x33982e5029c08a6e0952e0169d6272c8d2e75082566298056111830607d8892189408b72c805a7588d2e0c19d428b188da0238261016c0a66fb80d62d49d520299bee72c812a4b4818603580a66fb812a4b4808a0239a5e72c83da6298452016854674782e61ff83823529d6a012944d016dcb203580a66fb812a71698a6023826e016882a8b092d1016c4520239a5e028811e13481f625f89f627b81a23dd8f0e74c8ef20168afd04acc2214e88ce88da29a8f840d70299bee3608f5254b40d32349d31029c0a672c80d210e842e629a2be6e040d30299cb20239a5e03498a68af8d8254b8692035a2360959faa14f824e747804a1ff838251340d30298c120239a5e72c84d602a81f6034826e09883be74c805a04c80e60c5831a6b4a2c66e08d821a480d62f4a2361a9853e74787fe0e0812a3ce83f217a81421808cf504acf063ec812904cc0a602380d20988c126979cb213580aa07d8eee3c18fb28b18d821a480d688d86a614f9d1e1ff838204ac79e06a8e6225f8cf5029dd5202992d2360812a09598a60229cb2754843e07d889e74c8bfa069412b04c9cb1029dcb275480a6629812a061c25604ccd4e750412b72c808e69783d63d68f1213580aa07d99ca046898a067897e0e09d1e14f8d023a38d4a75a40a70349cb2023826209b812a10f81f62279d322539ff5023c1fe02382424b48fba023824a6298242672804e07f952e72c81f675883062f88b526fb818610e80a613687b9023c1fe72c824e012826a32e822e360952e023823a04c9f9e2b0a37278c8b822f7a076089413332e822e54b808e04c8d8225a886a819895a7b28b862a08fba17588f611ca4be3a1426b75081fe74c824e01282ba04d826a7e782ca24689ca672823a3fa42cb04d81fe093804a5af426b75081fe74c824e012826a24842bb07f824e7509cb234b9d620ae9d3209a941d0aec04a07f9cb27838b3a3b3804a3a39d1e1ff941109ac89609a424f7509cb23549d6907fc24e75081fe75aa13a3128d4675441ff07f85160a6c81a16742937899d3107fc23e672824e750824644981fe11e9e2674c896e246879909acc4a75441ff036859d061c31a1019ad1054ddc26b440db0129d6a05f807a054829a47280da05d8ac9036c17e01e815275a829a779a54249b811203698a5054c17e01e815205d9de6950845a07998a5054c17e75a99ca0528152003917d054d126672858a72c815214581fe697415305f807a168408784d8b3a7998ba2070405f16b8086017813647c8152665405f3a0805e04d87423d84153052925d021c1762cd82ba37fa42a28a85ae0218e12788848a04b40870ae81762cda42a28a893e7e78ac6823813646184ae360807602186d281ba0822338c4a4119525017c2ba37f8ac66f68b3a3af9e6648181c22f982d628a8ebe7998b3a07085a60a48be648181360b7815228984862a3a32a0178ba609a81865d383765cd41531698ebe2ce81c27998be604d82ca0d5915e88484e63928152812867d0b5c7da91983210b2c136169818607b8356120830e052856e38242bb3a087b50a4ce4638f86327d0911d09fc77216e412704a81261dc9e8108dc58642441e705da54277982c906bc1ae72584ca66441af126849e685417306b8389048d5067ce404701d812201140b702da291001c51a079823605c80062069ed20a48d0e75384c26e9400705c8236079850e145851a1448c8a7b485ae09f8252001829234382ba6e49ba668c9b7a0e088ae1fea55a52242bb1308056696a36a6f9429375184c26e8417308d81e61468d1234f8c927b4829222b8172590429375b84c26ef4237079850e145851a14482360a482b300785ad0a4ded2166829229d8b8e2608c4a77c803a58542931669ed209482921ab8a910a4c03a53e82ba0ac8432570829268f42b36ed82b268d42930e082910aed81a63582b30e089820a4d48a86a961508dc1e67b4850e1449b9e7509d7a701827e00785ae09498c21fe843253e41e7143851614681e60a49dce0ac823612f82d67669c0667e8d1a10d9d9e0ae881a09485ad0b5c2363218d1e3519dbe704881a10d85ae09482b90acd0568d088e630942931469dce34d84c2132823688288ed079c51a77381e60b582b288282910b5cd1213282b28829a05079c50e146851275f9da67659dce0b59056882a34224088e67629a02079891a22696210b5cd2676b881a16b867a09491de1fe94f90aec2361308bc60ae98c212d9d9a12a9a650aecbc61308d1e32998d6028821201588a216f42b31308785079d8ce0018d1263440730ae928d007c01e4f880720ac83fa012a1e68ce82d6007817e01e831287181e50c4d12a02e42b301282b23934073007817e0c4401f007873a1cd903200787361c1873a012817e01e94021a6908201c9eba1c9407301287a2207a1e601c817e01e8daa36b9ee235d85a29268501007c0720ff83f60ca804a879807205f801e36aa32a8628dae0ac8b3a7b8a33a2888dea1ae8796) (ReplayFast.packedGroup 6 0x15ce26849404f3af804632789ea7f3804e1698cfa8448062389a3d1013c04638d8e3e3288c9e00a8b4633b804e46588a6781a556074877209f9f2201681021738359013c9ea23fa1129558f81011cd8201380460158b462009e0e312834a0c9405736091262d181360118056096a2667838bba4aa83b23fe89ce4e440573d580470018d824499f9e01d816608f825a90e9eca6238a86015838e011990a381406323f8885010cfca89f88c900ac02a899801e1a8402b02180422d19f32007802a01840430078086010802a37c8dea10291ee02c8e3a6f091961784087010801e2d1808638f8e360ac808a47c860e4d28606184408b09fa111021c01e01dc5ae360406f16b806b844895636040670b6875212686ed010c01e010406310286da02c402b05f802a360a1122558b46286402b018802a001a4d2327816e169a2661a540630188de63af808619940631f985a5016c3e6174405714a8d01014ccba90aa455013c0067e789ea23f9fce823884214ba481011ca060c983ae3478bb9009e0f622f40072ce81c1000c0020368006009400b0128ecd001c00672c8056014800672c800a7588046267804d011c05a01d805200183da0029d62000806269780ae011831e3a4a1260d189fe1539e2a0414063001821672c405b014800672c800a75899ca4b4820207a9a5d015c22a6294053001823272c404f0859a5d00fc52e93d402722a925d002c00672c800234a91f20129d69001c00203685ad000c002629803e0224003016805207d808e69799ca04680060979d420099bee0139d620009d520028d4675a400b016805200291261468299009c05a097800201540070009d520029b82016844e10d98a60199bed000d7c2000806e2e080066fb841e10880ca19a8ac231240070239a5e00198a6028800201b8bde74c88222f69d662e18052672800a6e080620f29126046805a10c80923cf8e5e172806a09d85ea11c9ad2004859e00982cd024c08e6978052672800a6e08062000806e2ef8bde74c800662984320249d423d3a28275889fa20a4093226891a20f81f9001c0920019d61024c05a00080520029126311817e1674007000806e2f79d3201499ca016825e750891a02d9bee03b808e6978cbe13f898256e9df2312400301499ca0029b8201891260239a5e046805a07d84ce14685121439d627479bee30380aa00f98a60979d420e0804e26080020fb8f0e3c280063078ee6105864273e861e6b4836a057890e24680d100fc08e69780520029126016850e6fb80aa1449d1e1469d621339b82672811a07d843200fa27501bc08e697805a78d9bee02a8052672811a07d806e629825e7508ede7588c0e13f89820688d263c39d6a307881a312841603f841101bc08e697805a78d9bee02a800a6e08052672811a07d84323b79d6213fa2823d68ef63c49f6606783820ec9d1e20394ed002c00a054404f02a84fe8c6400b016800a2d4804e019c25e015de9a773404f629805a00284fa2d49d52716808e0159a5d002c00a0239a5e01499ca046805a07d9bee02a804e750825e629836a0c680da7d98eee41f8f068a09d6202284ce14a840e067a4164ea404f014808e27082660239a5e01499ca04681f60daa2be7899d520199d31002c05a00298a60979d4201499ca0239a5e8af9e267549d32081836a054400b0239a5e01499ca046805a028804e01b9d522f880a671684fa2b49e267b484026fb9d6274c801202483ce30388226b49e1a1869d6673e8bca09e8d6a2df800a3148f861708475029c06e7548be21019ad20298a2e0319d6628c8291031c62e45b40a701b9d522f884066b483d201499ca013808e69780a20469e267b49e1a74c85ea1869d662089cfa09e8ed23c58fd20ab80e2793406f0239a5e01684426fb84fa71680577899e1a7709d327599ad228c806e09e9cfa1868781014c05a0239a5e07d825209698a675080a203680568b19d528828052110859e6fb861a143851e1499c5a1ac845e75840530168252629805688280a6014862a6b440a7016825a750825262980568b19d5222880da0239a5e02881f603a8eee41f859e133904277385266fb405701682526299b82015825a750808e69781f602284ce02980c66fb80d67168ace1449d6274789828a083823d68f1200040d70168252629805602980c66fb84ce036808e69780a20969d4207d811e0359d1e14aa31a75840d7047805602882fa0e08b760678f0e3d08c1e3bc83f210380e617a863e79c40c701684ce0239a5e09498a6028825a75081f60f7850e14785267169d1e758811e0e0898238b819e1ac8f0e1558ef230080e626e881615a9459029c05a036825a7508252629808e69797c210c844e6fb9d52143851e1498c1a7169d6238b86a61ac855619c80c61c2869d022c0da167805b0229cb20169d6234a9d6a0128235022c05a7589cb20f6808e697808a6e08d8254b8d2e34a83067509d6a095804a62984460299bee14c9d1e1ff8382513a516)))) (q (q (q (ReplayFast.packedGroup 6 0x1693421c68b2e0cf806642aa441019c00e0a78f267d1837a83d855e05196be20ca0467d6827207c405b003806a0d9804201893423aa8059018c00e01a8366011871a2cb8dde0cf8042015801e2b1806e3aaa5467d080c22cd87d2019883601889325b180022678c3a74d8d1a74b406f003801e01a83662aa80462b18dde01082e230d8a3a5afa266823925e5b180de1648c923f9406b00380461c68042015801e2ad8b3201a82f27d0a37a3aa806e497807282396c613888762a795a61c88c360b84073003871a8ef829606596bd01bc00e2cc82f28dea2668ef82c642b8932000406b003806a01096be01a80461c68056014406b003804290e89a9019c00e5af406327188fa2848aaa20d8b4a106405b0ee925e8d987a9015c00e3af9f6240a869d011ce8200391e5010c00e0108136011805a50c806201591e5018ceba04d839e4f3874e3cd8ac68238022509405b003813601191c2010801e01591e61c085963ae805a4f3874e8df8e69016c00e010804601591e604d870201687ee01882724fb874a31285fa74640630108136470870200789d20b88c4a03c9d3d016c136470859600789d250985fa21140576f68f35011c00e01081368d9943201191e61f79faa8638a164f381820d89425011c13601580464fb4057010870204da36650c801e0c2a5161faa04677ba02a4f3839a2c089ce1d388ea2d78049011c13601087028d99432383801e1d28046273804a2819426014cc8e013ccb2000404b74587ee3a393ce3349d45011c01e8d9943284d8a6287994264f3892a50e404304d801e50f8ebe0019f6232092aa0f191c284da366199a1e6509943232f903e50e4017324872e00540333b39d2900ac7da3af80069348be601140231c0a09e15e9f25007c00e248401b15ea0a1005cfc28bd400f003817e01e400f01280160148056145851a143880e13383e2003801e05fa11e1a38f8e00a806200882ee2438b367798b6a2db8eda4d9894a13b82aa2c28ca2006402b014801600a8462007868e015880e145a11e05f83fa04883c22c6804100ac052015880e0058516847801e1a38f8e146850e00380327988d7a04881e67a4804213b83ea00a40330059e1e01480562038516847801e1a38f8e879868205f851a14384ce003806200882ee24d890e2cd803204ea2225418b6a2db84ee8c7894a05e805a0aa804e01c40630cb8b0a0e48a8a19e40570148016003881e05f87be14c801e1a38f8e9259fba7798b3a00881762c6832d014c016003801e1a380528b7812207985a22094053014801600380560088b3616881da20784a604f4057007868e05f80520038b0a0cb4053005854231f80524ae98bd014c9ae0054043003832e0798041005c00e014802200583fa01580bd014c0620038052449406300391ee4498176015c17e9508b09014c01605d404313c984900ad8423439845003c056014804a789800e05f95c6020802a0088bee19ba5422cd9de6100a2ba230809a10a880e1b78b0a237891e185849a24584b100ac0620158052012802a05f801e00391821a3804276a40630158052007861a4b486de1e985a1015de1a0149e265718062770821e2038082007868e015804a003919a0e5a11e2e28a4d018c00e83640570149e26015861a00740570bf8b3625d4053384a20a1a3804a8b08bf68b1a2ce00381e605d9de6044882d013d03645f404737f8561010c17a32480d900dc7121b0402b06b84a1006cb46086801a3648e51006c21a0569f31005c016004804a8ce8aa677983fa11681e6123401700480161e49f15005c0120129de61e48a22844804a1318a8a078809e00f8062847a22d004c036004816205980462578946255804e38d8e3e00a8b46899a3320068b668c78056014863a220835a05c86521a74013011804e38d8e3e00d802a2d18066010806a0048016281a4d206e8c328d99f22025835a18e86ca13189a61fd818a223406b01080460138e3601a816a011804e38fa33101ac0427e780460138036328886a30c8ebe06e404300da2661a7802a23ca11200d9f9e08881e2011804e38f8a06934a51665f8c4e347870e14a84c601090b217c40632d384921268729015c2820a38639013e13600dc046328802a0138056018a11202c8066169806a1028de60b5853600d81b501ac04e45e4063013876201140572d1804e0158b6d016cdea38ea1f9015c04e0118ca201a895616980b210284e2159404f01b805a2d1804638d804e47c9196014806204b9f3a37d85ae4d1895211f81d5013cebe0118e3638f802a2d1804e0158076169a1121dc806a09f81264659e8218e85a64d1a11207b835a7ce85c61b291f26d189521e387f608382123c88cb501dc04638d8b4601689562518496011805a015804e38d8e3e00a8b462c085ba18e89061b28e2684985ae1564057015805b16ba111015c04e015805a018c5ae1dc405b00a80462518e364658ebe3278cf63088d0238f8b462c4812e16e863a0d686ca16b8551) (ReplayFast.packedGroup 6 0x8d9925d00bcb3200c40274239651005c00e50483a60ee94be4d08ac60058eaa2daa1e62dc9f622c58b3622f89c24098056284814e10289326f6804647989f20cf8dde3e78029005c00e50483a652f83ba4d08016009800e6f69f723ef4027003802e00a80360159412005836e0ee934200095a65b4804e4798fbe82e803e19290ba294801e4048025013c00e00095a650483a652f83ba4d082f2420a32259481820af82e100bc00e00d805650483ba4d083a652f8002569a07a0639fbe5b3900e7dc90c200b96d100dc00e50483ba4d08ac60e994be00095a67e7a08e007804600a96d230a900e430802f82e908e0a991e5005c00e50483ba4d08ac607d800256980165b39f725b48732333802e8238d0216a9cb500bc00e07d80022b187322ce8b667dc805605385aa72d9996340a4f6192810a082401700394120e994be0ee93423838016003a3527e78045005c00e00095a615f94120e994be0ee93420bc81f6015814e065a07a0a5802a37d81ce85c85aa665400300384e2005802e504800200d925e01390260168eaa01894be01183ba2a79f9e4d080fa0158faa37d4063003802e504800200d86c5016c00e00b800200d925e5048f6628f8015013c00e00b800200d925e5048016138805a1fb8f65000c00e000810d00dc00e00b801600d94be504804e5b38b3a3af9f423ff404f003802e38380624d0a26624c804d018c00e00b94120058036062405b93480063af8be6137405387988bd00dc0461fb81be282a35900bc01604d802e00d80524e68af61fba14d00bc02e3cd405304d801600d939a783804100dc1362ba802f005802e00a8cf207180160e78f5500bc136005802e3ae9f7250f402f003801600091e6138802e0bc80421fba3622a79f9e78a90266c480560cd87020b08aba28488bd00bcf5600380024798ac6005a2660159eda4098702014401700380162ce840a00b803604d944201692aa2b1a2667838b66015801e27e802a0b8834a1638659016c00e00091e600d81365108de200b840a0058b3a018802a0ec939a9459e0e01693ed018c03604d802e017e3664014037003802e10280162ce800247994125b4833e00f8de200d9342017802a8d98031017c00e37883a252fa5167839652016ca6600740370038b3a8998a52015884e90a88be27e8a120a8802900bc00e00b81364978f660038002479840a00b81365b4805a594905a42e9efe1de925e37880162ce810e05291f200d84560ee93420bca42a07285ae2508a2a665405b003802e04d925e00091e600f86863ca403f00381360ad85b500bc00e0058b3a00091e6504944247085961d5805a0178f3690a802e1f89f8a1a181de1bd8986728803e748402f00382e2504800247994421d58de210280164fb802e36f8a5e42e90be43086f67df8f9641c8a5222f80621929f9e00a80560a292fe29b86b619340630039412165801e03c80de2aa8d6222c8cbe26188367f38055017c9de27589e2015802a20e801d016c00e413402b003943204d96c5005c00e3b3800e102800e00a8056005805a409941200091e63ef97d600380ba0cf96d22ae90e65b196528d9868626a402b003805a504a35284d89a9005c00e000805a5048fbe40994be1028ece005805600a9d4e28186c5005c00e5f5800247994120cf8aba0e983a200596c5016c00e4098136894800a017939a04d83b6470805a003800247983421c097d604d8aba0ec943294f92a9017c00e04d902600091e61c094421d5a25274a87e200b800e42e980204d902600091e61c0805e470a25284c83c6015a3524aa405f003813651090268d994323b38332016e136015c00e1e6403b2cd803300394be50483a20e9888e27e925d005d34294f925d000c00216082e1000c00e0058136000925e0e9803252f4003003801604d800200e96bd000c00e00581367ea805e00096d2016805627ea2e5017c9c2016c00e016801604d80025b4803200e8cba52f96be5b2833a0e983a2497934222399022bb8b3a3aa854a40989125b18dda58792fe1a190ba7be9651016c00e000801604d8cbe00e96be00c94be0e8934201589c293f888d015c00e04d94be0e9925e0e896d21029ce2419906a0e198025b1886227e96ce2ce888d00ec00e2cd801604d803252f83a60e8925e281888d00cc00e04d87d63d79faa26a402b00389c22cd81367798b620078a7e27889ce4979fb65b14003005800e017813691c9faa40983aa52f8c920e880020459341005c00e504805a4e6805600a94421db806200593ee1f2803250f8aea0038b3a1f286867838c4a0d2803a1c79d19005c00e504876e0ec92aa0198b162ce801650f406789994262b19e0e2d9801e27ea25a50c406300394120168f5500cc00e383872e00c402b00394124e68f560039412138802a0ea943e32480023e98cb1016dfaa9448f35015c00e04d91063ae840a00a943d011c00e0109412003805601096ce0188046003869d011c00e01a836601880420078046)) (q (ReplayFast.packedGroup 5 0x2ce98c6783a42a009cefa0b84007004813647089d600980062cda42a3cd4027004813647089d600093ce063899285b801b0079f9e0154017004813600093ce270801a00591c2063899285b801e27f8055006c00e40390c2270801204d939a00093ce005800627f80421df944282e880a0c04007000801204d93ce470818e015836250f8b3a0018eaa7d08f35001c00e004813600093ce063836250f900e430900241990163dc801a3208006510876a82e880a242850647993ee37584560d387ce1ba4017003801204d939a00093ce2828a060078042015877e51087f20bd8301004c00e00094125698016497802e00a801200c94be2828a06007804601596d23c8840a81886f240391e6430908200940330038012270802e00a801649780025698a0a281801e01588763458cd240290027df90660b88cc630d8eaa3b88051004c00e000802e00d8f2200c802a005925e50484e22ce803a52f9e0e32ea42a2d98d0200788be4d08a7a273860a751807e0dc801267f846a17d403b00380322ce941200383a222340372a6803300d80323aa990100cc00e00c8036409941200e8912231403b003803600c9026003802e00a80164978002569a26616c805624c82e252f85760668d5d00dc00e00c801649794124d08036002818a7d69e0e0114037003803a00c93424098016497941241788be0e894be84d8b6e00d805500ec00e00c93423aa840a003941277b818900dc00e00b802a00095a650490827d691e65a096d20b4833e2904033003869e0039652409802e00a8016497941200084e232ea26622f805600c803652f80ce58789ca0184037003802e00a800256994120ce82ea1e2a01d00cc00e00b802a00095a624a801d00bc00e005925e00095a650484e200d94be00b803a27e804e00c805a4d0a266015a42a2ce9026018961e23196521e2806606090523cb8f3260090720a195b647983520b881b215d803e0d28d65019c00e27ea42a2ce8aee8998a2e28489b680089b200788722aa883682696d23a3828675da42275e406328b85ea1cf8d8a36a9d4900cc00e005925e27e941200d803252f404f003801649789fa013403b00388be005a402497402f00d802e00e805500bc02e276801d016c00e00d8f6d013c03652f94123aa80336408ffd00bc02e00389c200d8016497803200fcac221e80f623888527ec8aee3b7a07d00bc00e00b8016497803652f941200f8b360648ffd00fc03600c402f00b80370038016) (ReplayFast.packedGroup 4 0x4f39442333840a15e90263b39af632389a294f90c2287a1d1001c00e005800a000801204d93ce001819a0df8f560ec8a064aa80567dc8031005c00a270800200481364f380061d9819a0df897e26694423ad8a723d590c2282900e345801d002c00200481364f38006066837e25f800a2668f560ec92aa00ba2662728055002c00a004813600183b264092a9002c00e002800200481364f38006066837e3af8e8e409857a0d880562cd80162cd800200481364f380061d9819a0df897e6989cc207b824689998b27838025002c00e000801204d93ce001819a0df897e334800a3af90260d880560069a6a3e981ed006c01200081364f3800606683620158b360df801727589ce470801e8998f89002c01200081364f38cd200289d627289ce47080560078b360d7400b75188067684007000801204d93ce334801204d939a005800627289ce00640070038006004800204d93ce15e897e00d81828d6803a1df8d02768800a2ce9e0e90a801e4aa897a0b8403b0038746004813601187de2b0a13a4799eda012870240940370038006000801204d93ce00b80462b09f9e7b6805600cc362409402f003801200081364f3857a25f877e3409da27359a6a0028246))) (ReplayFast.packedGroup 3 0x3800600a800200481364f380162b1800a8239eda01590263ae801a3d586fe6f6875a00891e5006c00e001802a0058ac682380560029eda4098c8e27ea40290a88be006801e27688360038c4a0d29d86765401b90089fa2b1803e0554017001802a00481364aa805e3cd400b003840a0048136510800600a80024f3800a2cea42a27e91c20ed801682e908e0c04017003800600a800a2cea42a270864a007800200481364f39442333840a430907233182e1002c00e001802a2b1a08e01580020048136)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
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
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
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
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z673:=zu 13 0 [12,15,5] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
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
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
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
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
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
  have Z1148:=m.sepC 22 (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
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
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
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
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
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
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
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
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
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
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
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
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  intro h16 h22 h56 h60 h78 h84 h92 h94 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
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
  have good : Claims4 f s25386 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 38 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R (R Z932 u84 84) u86 86),(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u16 Z1635 16),(zp false [3,5,39] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨Z2575,(zp false [18,30,54] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R Z188 u84 84),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1168,(R (zp true [19,25,61] [] 0 0 (by decide)) u84 84),Z1168,Z1168⟩,⟨bk109.1.1.2.2.1,(zp false [5,9,18] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2837 u120 120),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z356,(zp true [7,22,26] [] 0 0 (by decide)),Z356,Z356⟩,⟨Z1317,(zp true [25,28,38] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2088,(zp false [5,51,53] [] 0 0 (by decide)),Z2088,Z2088⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,22,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1523,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1523,Z1523⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 44 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z999,(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z999,Z999⟩,⟨Z1755,(zp false [3,17,53] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R (R Z2677 u84 84) u120 120),(zp false [20,24,53] [] 0 0 (by decide)),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z244,(R (R (zp true [28,59] [16] 1 0 (by decide)) u60 60) u124 124),Z244,Z244⟩,⟨Z1190,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),Z1190,Z1190⟩,⟨Z1976,(zp false [5,17,39] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R u56 Z2855 56),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z383,(zp true [7,28,35] [] 0 0 (by decide)),Z383,Z383⟩,⟨Z1371,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1371,Z1371⟩,⟨Z2180,(zp false [6,20,23] [] 0 0 (by decide)),Z2180,Z2180⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u60 60) u124 124),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u22 Z1539 22),(zp false [5,23] [40] 1 0 (by decide)),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 57 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u22 Z1097 22),(zp true [14,25,26] [] 0 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2734,(zp false [20,51,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z300,(R (R (zp true [59,62] [32] 0 1 (by decide)) u60 60) u124 124),Z300,Z300⟩,⟨(R u56 (R u22 Z1214 22) 56),(zp true [22,28,31] [] 0 0 (by decide)),(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨Z2006,(zp false [5,20,51] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2942,(zp false [30,53,54] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u60 60) u124 124),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u92 Z1440 92),(zp true [28,31,62] [] 0 0 (by decide)),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk107.2.1.1.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨(R u16 Z732 16),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1587,(zp false [20,23] [40] 1 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 62 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u22 Z1113 22),(zp true [14,31,61] [] 0 0 (by decide)),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1870,(zp false [3,39,53] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u56 Z2790 56),(zp false [23,30,39] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z335,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z335,Z335⟩,⟨Z1279,(zp true [22,37,61] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2049,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2049,Z2049⟩,⟨bk107.2.2.2.1.1,(zp false [53,57,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z500,(zp true [11,14,31] [] 0 0 (by decide)),Z500,Z500⟩,⟨Z1490,(zp true [31,37,61] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [9,24,57] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨(R u16 Z791 16),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1607,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1607,Z1607⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,57,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 38 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z959,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z959,Z959⟩,⟨(R u92 Z1658 92),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk113.2.1.2.1.2.2,(zp false [18,53,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z192 u84 84),(zp true [14,25] [16] 1 0 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1176,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1176,Z1176⟩,⟨Z1950,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z1950,Z1950⟩,⟨(R u56 Z2843 56),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z360,(zp true [7,22,61] [] 0 0 (by decide)),Z360,Z360⟩,⟨Z1327,(zp true [25,31,37] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,53,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨Z559,(zp true [11,25,37] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R u22 Z1527 22),(R (R (zp true [38,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [17,18,54] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 10 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1008,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1008,Z1008⟩,⟨Z1773,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1773,Z1773⟩,⟨Z2681,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u22 Z263 22),(R (R (zp true [31,59] [32] 0 1 (by decide)) u60 60) u124 124),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1195,(R (R (R (zp true [19,41,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1195,Z1195⟩,⟨Z1983,(zp false [5,17,57] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨(R u56 Z2860 56),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z391,(zp true [7,28,62] [] 0 0 (by decide)),Z391,Z391⟩,⟨(R u92 Z1387 92),(R (R (zp true [26,31,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2204,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2204,Z2204⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,35,61] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1575,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1575,Z1575⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,23,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u22 Z1101 22),(zp true [14,25,38] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1837,(zp false [3,23,53] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R u56 (R u22 Z2749 22) 56),(zp false [20,53,54] [] 0 0 (by decide)),(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩⟩,⟨⟨Z315,(zp true [7,11,28] [] 0 0 (by decide)),Z315,Z315⟩,⟨(R u56 Z1220 56),(zp true [22,28,41] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2021,(zp false [5,20,63] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2979,(zp false [33,53,63] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨Z455,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z455,Z455⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R (zp true [28,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨bk107.1.2.2.1.1,(zp false [9,20,23] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1591,(zp false [20,51] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,30,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [7,31] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1151,(zp true [14,37,61] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1879,(zp false [3,51,54] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u56 Z2797 56),(zp false [23,39,53] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z342,(zp true [7,14,22] [] 0 0 (by decide)),Z342,Z342⟩,⟨Z1293,(zp true [22,38,61] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2056,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z2056,Z2056⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R Z507 u78 78),(R (zp true [11,19,22] [] 0 0 (by decide)) u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1507,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1507,Z1507⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 0 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1611,(R (zp false [29,57] [46] 0 0 (by decide)) u94 94),Z1611,Z1611⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,20,30] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 41 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z985 u84 84),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,23,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1180,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),Z1180,Z1180⟩,⟨Z1964,(zp false [5,9,53] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u56 Z2847 56),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z365,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z365,Z365⟩,⟨(R u92 Z1337 92),(zp true [25,35,37] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,9,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u92 Z599 92),(zp true [11,26,41] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1531,(zp true [41,61,62] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1082,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z1082,Z1082⟩,⟨Z1779,(zp false [3,18,54] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z277,(R (R (zp true [38,59] [16] 1 0 (by decide)) u60 60) u124 124),Z277,Z277⟩,⟨Z1200,(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),Z1200,Z1200⟩,⟨Z1989,(zp false [5,18,51] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨(R u56 Z2865 56),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z400 u80 80),(zp true [7,31,61] [] 0 0 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u92 Z1391 92),(zp true [26,37,62] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,30,39] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z676,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z676,Z676⟩,⟨Z1579,(zp false [9,53] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨(R u112 (R Z2482 u111 111) 112),(zp false [17,23,63] [] 0 0 (by decide)),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 61 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u22 Z1105 22),(R (R (zp true [14,26,59] [] 0 0 (by decide)) u60 60) u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1856,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1856,Z1856⟩,⟨Z2777,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z2777,Z2777⟩⟩,⟨⟨Z323,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u60 60) u124 124),Z323,Z323⟩,⟨(R (R (R Z1250 u84 84) u86 86) u120 120),(zp true [22,31,38] [] 0 0 (by decide)),(R (R (R Z1250 u84 84) u86 86) u120 120),(R (R (R Z1250 u84 84) u86 86) u120 120)⟩,⟨Z2035,(zp false [5,23,51] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨(R Z2993 u124 124),(zp false [39,54,63] [] 0 0 (by decide)),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z475,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z475,Z475⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R (zp true [28,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [9,20,57] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R u16 Z778 16),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1599,(zp false [23,53] [40] 1 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.1.2.1.1,(zp false [17,39,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z161,Z161⟩,⟨Z1159,(zp true [14,41,62] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1885,(zp false [3,57,63] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2829,(zp false [23,51,57] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨Z347,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u60 60) u124 124),Z347,Z347⟩,⟨Z1305,(zp true [22,41,62] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨(R u56 Z2068 56),(zp false [5,30,53] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R Z511 u78 78),(R (R (R (zp true [11,19,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1514 u94 94),(zp true [35,38,62] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,30,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1615,(zp false [33,54] [40] 1 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 42 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z992,(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z992,Z992⟩,⟨Z1731,(zp false [3,17,23] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2628,(zp false [20,23,63] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [25,59] [16] 1 0 (by decide)) u60 60) u124 124),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1185,(R (R (R (zp true [19,35,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1185,Z1185⟩,⟨Z1968,(zp false [5,17,23] [] 0 0 (by decide)),Z1968,Z1968⟩,⟨(R u56 Z2851 56),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z372,(zp true [7,26,31] [] 0 0 (by decide)),Z372,Z372⟩,⟨(R u92 Z1349 92),(zp true [25,37,61] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2175,(zp false [6,17,39] [] 0 0 (by decide)),Z2175,Z2175⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [11,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1535,(zp false [3,39] [40] 1 0 (by decide)),Z1535,Z1535⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp false [17,20,53] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 55 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1091 u86 86),(zp true [14,22,28] [] 0 0 (by decide)),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1784,(zp false [3,20,51] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z296 u86 86),(zp true [41,62] [32] 0 0 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1206,(zp true [22,26,38] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1993,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z1993,Z1993⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z405 u80 80),(R (R (zp true [7,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1401,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1401,Z1401⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,17,20] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u16 Z685 16),(zp true [11,41,62] [] 0 0 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1583,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1583,Z1583⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 62 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u22 Z1109 22),(zp true [14,28,62] [] 0 0 (by decide)),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1863,(zp false [3,30,39] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R (R Z2784 u86 86) u120 120),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z330,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z330,Z330⟩,⟨Z1254,(zp true [22,35,61] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z2044 u111 111),(zp false [5,23,63] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2997,(zp false [51,54,57] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨Z484,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z484,Z484⟩,⟨Z1471,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1471,Z1471⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,23,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1603,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),Z1603,Z1603⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,51,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 30 0 (by decide))⟩⟩,⟨⟨⟨Z178,(R (R (zp true [11,59] [32] 0 1 (by decide)) u60 60) u124 124),Z178,Z178⟩,⟨Z1164,(R (R (R (zp true [19,22,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1164,Z1164⟩,⟨Z1889,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z1889,Z1889⟩,⟨Z2833,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z2833,Z2833⟩⟩,⟨⟨Z351,(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),Z351,Z351⟩,⟨Z1313,(zp true [25,26,28] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨(R u112 Z2080 112),(zp false [5,33,63] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,bk109.2.2.1.2.2.2⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,22,26] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1518,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1518,Z1518⟩,⟨bk109.2.1.1.1.1,(zp false [9,53,57] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 3 2 (by decide))⟩,⟨⟨Z907,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨Z1620,(zp false [3,5,18] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk113.2.1.1.1.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 38 1 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R Z933 u84 84),(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u16 Z1641 16),(zp false [3,5,51] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,39,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z189,(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u60 60) u78 78) u124 124),Z189,Z189⟩,⟨Z1172,(R (R (R (zp true [19,26,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1172,Z1172⟩,⟨bk109.1.1.2.1.2,(zp false [5,9,20] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2838 u120 120),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z357,(zp true [7,22,28] [] 0 0 (by decide)),Z357,Z357⟩,⟨Z1324,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1324,Z1324⟩,⟨(R u112 Z2090 112),(zp false [5,51,54] [] 0 0 (by decide)),(R u112 Z2090 112),(R u112 Z2090 112)⟩,bk109.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,25,28] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u22 Z1524 22),(R (R (zp true [38,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk109.1.2.1.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 44 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),Z1001,Z1001⟩,⟨Z1756,(zp false [3,17,54] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R (R Z2678 u84 84) u124 124),(zp false [20,24,57] [] 0 0 (by decide)),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z247,(R (R (zp true [28,59] [32] 0 1 (by decide)) u60 60) u124 124),Z247,Z247⟩,⟨Z1192,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z1192,Z1192⟩,⟨Z1979,(zp false [5,17,51] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨(R u56 Z2857 56),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z385,(zp true [7,28,37] [] 0 0 (by decide)),Z385,Z385⟩,⟨(R Z1381 u28 28),(R (R (zp true [25,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2201,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2201,Z2201⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,31,61] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1572,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1572,Z1572⟩,⟨bk109.2.1.2.1.2,(zp false [17,23,30] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u22 Z1098 22),(zp true [14,25,28] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,23,30] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u56 Z2746 56),(zp false [20,51,54] [] 0 0 (by decide)),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z308,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z308,Z308⟩,⟨(R u56 (R u22 Z1216 22) 56),(zp true [22,28,35] [] 0 0 (by decide)),(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨Z2017,(zp false [5,20,53] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2946,(zp false [33,39,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u60 60) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u92 Z1442 92),(zp true [28,35,41] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,17,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨Z750,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨Z1588,(zp false [20,24] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1114 22),(zp true [14,31,62] [] 0 0 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1875,(zp false [3,39,54] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2793 56),(zp false [23,30,51] [] 0 0 (by decide)),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z336,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z336,Z336⟩,⟨Z1281,(zp true [22,37,62] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2050,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2050,Z2050⟩,⟨bk107.2.2.1.2.2.2,(zp false [54,57,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z501,(zp true [11,14,41] [] 0 0 (by decide)),Z501,Z501⟩,⟨Z1491,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1491,Z1491⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [9,24,63] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩,⟨⟨(R u16 Z794 16),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1608,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z1608,Z1608⟩,⟨bk49.1.2.1.2.1,(zp false [18,20,23] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 31 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 38 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z962,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z962,Z962⟩,⟨Z1660,(zp false [3,6,39] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z193 u84 84),(zp true [14,31] [32] 0 1 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1177,(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),Z1177,Z1177⟩,⟨Z1953,(zp false [5,9,30] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨(R u56 Z2844 56),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z361 16),(zp true [7,22,62] [] 0 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1330 u28 28),(zp true [25,31,38] [] 0 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [5,53,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨Z565,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z565,Z565⟩,⟨(R u22 Z1528 22),(zp true [38,61,62] [] 0 0 (by decide)),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨Z2329,(zp false [17,18,63] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 48 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1042,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1042,Z1042⟩,⟨Z1774,(zp false [3,18,39] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z265,(R (R (zp true [35,59] [16] 1 0 (by decide)) u60 60) u124 124),Z265,Z265⟩,⟨Z1196,(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),Z1196,Z1196⟩,⟨Z1985,(zp false [5,17,63] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨(R u56 Z2861 56),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z392,(zp true [7,31,37] [] 0 0 (by decide)),Z392,Z392⟩,⟨(R u92 Z1388 92),(R (R (zp true [26,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2205,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z2205,Z2205⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u60 60) u124 124),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1576,(zp false [9,20] [40] 1 0 (by decide)),Z1576,Z1576⟩,⟨(R u112 Z2472 112),(zp false [17,23,53] [] 0 0 (by decide)),(R u112 Z2472 112),(R u112 Z2472 112)⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 61 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u22 Z1102 22),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u60 60) u124 124),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1849,(zp false [3,23,57] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R u56 (R u22 Z2750 22) 56),(zp false [20,53,63] [] 0 0 (by decide)),(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩⟩,⟨⟨Z318,(zp true [7,11,31] [] 0 0 (by decide)),Z318,Z318⟩,⟨(R u56 Z1221 56),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2026,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),Z2026,Z2026⟩,⟨Z2990,(zp false [39,51,53] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨Z459,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z459,Z459⟩,⟨(R (R u92 Z1462 92) u124 124),(zp true [28,37,61] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,20,24] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1592,(zp false [20,53] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [7,37] [32] 0 1 (by decide)),Z158,Z158⟩,⟨Z1154,(zp true [14,37,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1880,(zp false [3,53,54] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2807,(zp false [23,39,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z343,(zp true [7,14,25] [] 0 0 (by decide)),Z343,Z343⟩,⟨Z1301,(zp true [22,38,62] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨(R u56 Z2059 56),(R (zp false [5,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z508 u78 78),(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1509,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1509,Z1509⟩,⟨bk45.1.2.2.1.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1612,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z1612,Z1612⟩,⟨bk113.1.2.2.1.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 41 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z986 u84 84),(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,9,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.2.2.2,(zp false [20,23,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (R (zp true [19,59] [16] 1 0 (by decide)) u60 60) u84 84) u124 124),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1181,(R (R (R (zp true [19,31,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1181,Z1181⟩,⟨Z1965,(zp false [5,9,57] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u56 Z2848 56),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u16 Z368 16),(zp true [7,25,61] [] 0 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1342,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1342,Z1342⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,17,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨(R u92 Z605 92),(R (R (zp true [11,26,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1532,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u60 60) u124 124),Z1532,Z1532⟩,⟨bk45.2.1.2.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 55 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1083,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1083,Z1083⟩,⟨Z1780,(zp false [3,20,23] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z286,(R (R (zp true [38,59] [32] 0 1 (by decide)) u60 60) u124 124),Z286,Z286⟩,⟨Z1201,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z1201,Z1201⟩,⟨Z1990,(zp false [5,18,63] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R u56 Z2866 56),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R Z401 u80 80),(zp true [7,35,41] [] 0 0 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u92 Z1393 92),(zp true [26,38,41] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk43.1.2.2.1.2.2,(zp false [6,39,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨Z679,(zp true [11,38,61] [] 0 0 (by decide)),Z679,Z679⟩,⟨Z1580,(zp false [9,54] [40] 1 0 (by decide)),Z1580,Z1580⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 61 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u22 Z1106 22),(zp true [14,28,41] [] 0 0 (by decide)),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1858,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z1858,Z1858⟩,⟨(R Z2781 u120 120),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z324,(zp true [7,11,61] [] 0 0 (by decide)),Z324,Z324⟩,⟨(R (R Z1251 u86 86) u120 120),(R (R (zp true [22,31,59] [] 0 0 (by decide)) u60 60) u124 124),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2038,(zp false [5,23,53] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R Z2994 u124 124),(zp false [51,53,54] [] 0 0 (by decide)),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z478,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z478,Z478⟩,⟨Z1466,(R (R (zp true [28,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1466,Z1466⟩,⟨Z2242,(zp false [9,20,63] [] 0 0 (by decide)),Z2242,Z2242⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1600,(R (zp false [24,29] [40] 0 0 (by decide)) u94 94),Z1600,Z1600⟩,⟨bk113.1.2.1.1.1,(zp false [17,39,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 28 3 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [11,25] [16] 1 0 (by decide)),Z162,Z162⟩,⟨Z1160,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1160,Z1160⟩,⟨Z1886,(zp false [5,6,17] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2830,(zp false [23,51,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z348,(zp true [7,14,61] [] 0 0 (by decide)),Z348,Z348⟩,⟨Z1306,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1306,Z1306⟩,⟨Z2076,(zp false [5,30,57] [] 0 0 (by decide)),Z2076,Z2076⟩,bk109.2.2.2.1.2.2⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,19,61] [] 0 0 (by decide)) u84 84),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1515 u94 94),(R (R (zp true [35,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2312 45),(zp false [9,39,54] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1616,(zp false [53,57] [40] 1 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 42 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z993,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1742,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1742,Z1742⟩,⟨(R u56 Z2647 56),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [25,59] [32] 0 1 (by decide)) u60 60) u124 124),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1186,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),Z1186,Z1186⟩,⟨Z1969,(zp false [5,17,24] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R u56 Z2852 56),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z373 16),(zp true [7,26,38] [] 0 0 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1353,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1353,Z1353⟩,⟨Z2176,(zp false [6,17,53] [] 0 0 (by decide)),Z2176,Z2176⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨Z618,(zp true [11,28,61] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R u22 Z1536 22),(zp false [5,6] [40] 1 0 (by decide)),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u112 bk109.2.1.2.2.2.2 112),(zp false [17,20,54] [] 0 0 (by decide)),(R u112 bk109.2.1.2.2.2.2 112),(R u112 bk109.2.1.2.2.2.2 112)⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 9 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z1093 u86 86),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,30,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R (zp true [59,61] [16] 1 0 (by decide)) u60 60) u124 124),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u56 Z1208 56),(zp true [22,26,41] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1994,(zp false [5,20,30] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨bk113.2.2.2.1.2.1,(zp false [30,33,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z406,(zp true [7,37,61] [] 0 0 (by decide)),Z406,Z406⟩,⟨Z1403,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1403,Z1403⟩,⟨(R u43 Z2225 43),(zp false [9,17,23] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨Z688,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z688,Z688⟩,⟨Z1584,(zp false [17,53] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 6 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u22 Z1110 22),(zp true [14,31,35] [] 0 0 (by decide)),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1866,(zp false [3,30,53] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R Z2785 u86 86),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z331,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z331,Z331⟩,⟨Z1255,(zp true [22,35,62] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R Z2046 u111 111),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2998 u124 124),(zp false [51,57,63] [] 0 0 (by decide)),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z488,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z488,Z488⟩,⟨Z1472,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1472,Z1472⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [9,23,53] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(R u56 (zu 63 0 [62,55,31] (by decide)) 56)⟩,⟨⟨(R u16 Z785 16),(R (R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u60 60) u78 78) u84 84) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1604,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z1604,Z1604⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 30 2 (by decide))⟩⟩,⟨⟨⟨Z180,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z180,Z180⟩,⟨Z1165,(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),Z1165,Z1165⟩,⟨Z1890,(zp false [5,6,51] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2834 u120 120),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z353,(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),Z353,Z353⟩,⟨Z1314,(zp true [25,26,38] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2082,(zp false [5,39,51] [] 0 0 (by decide)),Z2082,Z2082⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,22,28] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1520,(R (R (zp true [37,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1520,Z1520⟩,⟨bk109.1.2.2.1.2,(zp false [9,53,63] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 3 4 (by decide))⟩,⟨⟨Z929,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z929,Z929⟩,⟨Z1625,(zp false [3,5,23] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 37 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 38 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨(R Z1647 u28 28),(zp false [3,5,57] [] 0 0 (by decide)),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,51,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u60 60) u78 78) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1173,(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),Z1173,Z1173⟩,⟨Z1939,(zp false [5,9,23] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u56 Z2841 56),(zp false [24,30,53] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z358 16),(zp true [7,22,31] [] 0 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1325,(zp true [25,28,61] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R u112 Z2093 112),(zp false [5,51,63] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,25,31] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1525,(zp true [38,41,62] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk109.1.2.1.1.2,(zp false [17,18,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 44 4 (by decide)),Z35,Z35⟩,⟨Z1002,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1002,Z1002⟩,⟨Z1768,(zp false [3,17,63] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u22 Z261 22),(zp true [28,62] [16] 1 0 (by decide)),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1193,(R (R (R (zp true [19,38,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1193,Z1193⟩,⟨Z1981,(zp false [5,17,53] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u56 Z2858 56),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z386,(zp true [7,28,38] [] 0 0 (by decide)),Z386,Z386⟩,⟨(R Z1382 u28 28),(zp true [26,28,41] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2202,(zp false [6,20,53] [] 0 0 (by decide)),Z2202,Z2202⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,35,41] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1573,(zp false [5,54] [40] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,23,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 8 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u22 Z1099 22),(zp true [14,25,31] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u56 (R u22 Z2747 22) 56),(zp false [20,51,57] [] 0 0 (by decide)),(R u56 (R u22 Z2747 22) 56),(R u56 (R u22 Z2747 22) 56)⟩⟩,⟨⟨Z309,(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),Z309,Z309⟩,⟨(R u56 (R u22 Z1217 22) 56),(zp true [22,28,37] [] 0 0 (by decide)),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨Z2018,(zp false [5,20,54] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2965,(zp false [33,51,53] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u60 60) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u92 Z1445 92),(R (R (zp true [28,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨Z764,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨Z1589,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1589,Z1589⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u22 Z1115 22),(R (R (zp true [14,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1876,(zp false [3,39,57] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u56 Z2795 56),(zp false [23,30,54] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z340,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z340,Z340⟩,⟨Z1286,(zp true [22,38,41] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨(R u56 Z2052 56),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z505,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u60 60) u124 124),Z505,Z505⟩,⟨Z1504,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1504,Z1504⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u112 (zu 63 1 [61,47,31] (by decide)) 112)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1609,(R (zp false [29,57] [40] 0 0 (by decide)) u94 94),Z1609,Z1609⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,20,24] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 41 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z983 u84 84),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u92 Z1669 92),(zp false [3,6,53] [] 0 0 (by decide)),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨bk113.2.1.2.1.1,(zp false [20,23,30] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [14,59] [32] 0 1 (by decide)) u60 60) u124 124),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1178,(R (R (R (zp true [19,28,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1178,Z1178⟩,⟨Z1956,(zp false [5,9,33] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u56 Z2845 56),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z363,(zp true [7,25,37] [] 0 0 (by decide)),Z363,Z363⟩,⟨(R u92 Z1335 92),(zp true [25,31,41] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [5,57,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨(R u16 Z576 16),(zp true [11,25,61] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1529,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1529,Z1529⟩,⟨bk45.2.1.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 48 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u22 Z1044 22),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1775,(zp false [3,18,51] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.2.2.1.2.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u22 Z267 22),(R (R (zp true [35,59] [32] 0 1 (by decide)) u60 60) u124 124),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1198,(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1198,Z1198⟩,⟨Z1987,(zp false [5,18,23] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨(R u56 Z2863 56),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z395,(zp true [7,31,38] [] 0 0 (by decide)),Z395,Z395⟩,⟨(R u92 Z1389 92),(R (R (zp true [26,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2206,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2206,Z2206⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R Z665 u78 78),(zp true [11,37,61] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1577,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1577,Z1577⟩,⟨(R u112 Z2475 112),(zp false [17,23,54] [] 0 0 (by decide)),(R u112 Z2475 112),(R u112 Z2475 112)⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 61 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u22 Z1103 22),(zp true [14,25,61] [] 0 0 (by decide)),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1850,(zp false [3,24,39] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u22 Z2754 22),(zp false [20,57,63] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z320,(zp true [7,11,37] [] 0 0 (by decide)),Z320,Z320⟩,⟨Z1235,(zp true [22,28,61] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨Z2029,(zp false [5,23,33] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2991,(zp false [39,53,54] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨Z471,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z471,Z471⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(zp true [28,37,62] [] 0 0 (by decide)),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1593,(zp false [20,57] [40] 1 0 (by decide)),Z1593,Z1593⟩,⟨bk113.1.1.2.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨Z159,(R (R (zp true [7,59] [16] 1 0 (by decide)) u60 60) u124 124),Z159,Z159⟩,⟨Z1155,(R (R (zp true [14,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1155,Z1155⟩,⟨Z1882,(zp false [3,53,57] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2827,(zp false [23,39,57] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z344,(zp true [7,14,26] [] 0 0 (by decide)),Z344,Z344⟩,⟨Z1302,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1302,Z1302⟩,⟨(R u56 Z2061 56),(zp false [5,30,33] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z509,(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),Z509,Z509⟩,⟨Z1510,(zp true [35,38,41] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 0 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1613,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z1613,Z1613⟩,⟨bk113.1.2.2.1.2.1,(zp false [18,23,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 41 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z988,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,17,18] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,23,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (R (zp true [19,59] [32] 0 1 (by decide)) u60 60) u84 84) u124 124),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1183,(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),Z1183,Z1183⟩,⟨Z1966,(zp false [5,9,63] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u56 Z2849 56),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u16 Z370 16),(zp true [7,25,62] [] 0 0 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 Z1347 92),(zp true [25,35,61] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,17,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨(R u92 Z607 92),(zp true [11,26,61] [] 0 0 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u22 Z1533 22),(zp false [3,20] [40] 1 0 (by decide)),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨bk45.2.1.2.1.1,(zp false [17,20,39] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 55 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1089 u86 86),(zp true [14,22,25] [] 0 0 (by decide)),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1781,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z1781,Z1781⟩,⟨bk113.2.2.1.1.1,(zp false [20,30,33] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (zp true [41,59] [32] 0 1 (by decide)) u60 60) u124 124),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 Z1202 22),(zp true [22,26,28] [] 0 0 (by decide)),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z1991,(zp false [5,20,23] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨bk49.2.2.2.1.1,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z403 u80 80),(R (R (zp true [7,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u92 Z1394 92),(R (R (zp true [26,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,39,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u16 Z682 16),(R (R (zp true [11,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1581,(zp false [17,20] [40] 1 0 (by decide)),Z1581,Z1581⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(zp false [17,24,57] [] 0 0 (by decide)),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 61 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u22 Z1107 22),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1859,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z1859,Z1859⟩,⟨(R (R Z2782 u86 86) u120 120),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨Z325,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z325,Z325⟩,⟨(R (R Z1252 u84 84) u120 120),(zp true [22,35,41] [] 0 0 (by decide)),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2041,(zp false [5,23,54] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R Z2995 u124 124),(zp false [51,53,57] [] 0 0 (by decide)),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z481,(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z481,Z481⟩,⟨Z1467,(zp true [28,41,61] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R u16 Z780 16),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1601,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1601,Z1601⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [11,28] [16] 1 0 (by decide)),Z164,Z164⟩,⟨Z1161,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1161,Z1161⟩,⟨Z1887,(zp false [5,6,20] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2831,(zp false [23,53,57] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z349,(zp true [7,14,62] [] 0 0 (by decide)),Z349,Z349⟩,⟨Z1307,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1307,Z1307⟩,⟨(R u112 Z2077 112),(zp false [5,33,53] [] 0 0 (by decide)),(R u112 Z2077 112),(R u112 Z2077 112)⟩,bk109.2.2.2.1.2.1⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1516 u94 94),(zp true [35,41,62] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z883,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1617,(zp false [54,63] [40] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.2.2.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 42 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z995,(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z995,Z995⟩,⟨Z1743,(zp false [3,17,39] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [20,24,33] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [26,28] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1187,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1187,Z1187⟩,⟨Z1972,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z1972,Z1972⟩,⟨(R u56 Z2853 56),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z380,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z380,Z380⟩,⟨(R Z1358 u94 94),(zp true [25,38,61] [] 0 0 (by decide)),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2177,(zp false [6,17,54] [] 0 0 (by decide)),Z2177,Z2177⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,28,62] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u22 Z1537 22),(zp false [5,17] [40] 1 0 (by decide)),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u112 bk109.2.2.1.1.2 112),(zp false [17,20,63] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 55 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1094,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z1094,Z1094⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,20,57] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,33,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (zp true [59,61] [32] 0 1 (by decide)) u60 60) u124 124),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u56 Z1210 56),(R (R (zp true [22,26,59] [] 0 0 (by decide)) u60 60) u124 124),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1995,(zp false [5,20,33] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨bk113.2.2.2.2.1.2,(zp false [30,39,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,37,62] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1404,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1404,Z1404⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z696,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z696,Z696⟩,⟨Z1585,(zp false [17,63] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 62 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u22 Z1111 22),(zp true [14,31,38] [] 0 0 (by decide)),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1867,(zp false [3,33,39] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R (R Z2786 u86 86) u120 120),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨Z333,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z333,Z333⟩,⟨Z1276,(zp true [22,37,38] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨(R Z2047 u111 111),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2999,(zp false [53,54,57] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z489,(zp true [11,14,22] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1477,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1477,Z1477⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u56 (zu 63 0 [61,55,31] (by decide)) 56)⟩,⟨⟨(R u16 Z788 16),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1605,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1605,Z1605⟩,⟨(R u113 Z2521 113),(zp false [17,53,63] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z182,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z182,Z182⟩,⟨Z1166,(R (zp true [19,25,31] [] 0 0 (by decide)) u84 84),Z1166,Z1166⟩,⟨bk45.1.1.2.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2835 u120 120),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z354,(R (R (R (zp true [7,19,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z354,Z354⟩,⟨Z1315,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1315,Z1315⟩,⟨(R u112 Z2084 112),(zp false [5,39,53] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u22 Z1521 22),(R (R (zp true [37,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,57,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 3 5 (by decide))⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u16 Z1628 16),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.1.2.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 38 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z957,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨(R u92 Z1656 92),(zp false [3,5,63] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,51,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z191 u84 84),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1175,(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),Z1175,Z1175⟩,⟨Z1943,(zp false [5,9,24] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u56 Z2842 56),(zp false [24,57,63] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z359,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z359,Z359⟩,⟨Z1326,(zp true [25,31,35] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R Z2098 u120 120),(zp false [5,53,54] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(m.sepC 61 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,25,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1526,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1526,Z1526⟩,⟨bk109.2.1.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1005,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1005,Z1005⟩,⟨Z1771,(zp false [3,18,23] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z262,(R (R (zp true [31,59] [16] 1 0 (by decide)) u60 60) u124 124),Z262,Z262⟩,⟨Z1194,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1194,Z1194⟩,⟨Z1982,(zp false [5,17,54] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨(R u56 Z2859 56),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z389,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z389,Z389⟩,⟨(R Z1383 u28 28),(R (R (zp true [26,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2203,(zp false [6,20,54] [] 0 0 (by decide)),Z2203,Z2203⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u60 60) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1574,(zp false [6,9] [40] 1 0 (by decide)),Z1574,Z1574⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,23,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u22 Z1100 22),(zp true [14,25,37] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1833,(zp false [3,23,51] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u56 Z2748 56),(zp false [20,51,63] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z310,(zp true [7,11,25] [] 0 0 (by decide)),Z310,Z310⟩,⟨(R u56 Z1219 56),(zp true [22,28,38] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2020,(zp false [5,20,57] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2971,(zp false [33,53,54] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,61,62] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u92 Z1451 92),(zp true [28,35,62] [] 0 0 (by decide)),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1590,(zp false [20,33] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [7,28] [16] 1 0 (by decide)),Z139,Z139⟩,⟨Z1148,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1148,Z1148⟩,⟨Z1877,(zp false [3,51,53] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u56 Z2796 56),(zp false [23,33,53] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z341,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z341,Z341⟩,⟨Z1287,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1287,Z1287⟩,⟨(R u56 Z2055 56),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R Z506 u78 78),(zp true [11,14,61] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1506,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1506,Z1506⟩,⟨bk45.1.2.2.2.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1610,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1610,Z1610⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 41 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z984 u84 84),(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1675 u80 80) u94 94),(zp false [3,9,20] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.2.1.1.2.1,(zp false [20,23,33] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [19,22] [32] 0 0 (by decide)) u84 84),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1179,(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),Z1179,Z1179⟩,⟨Z1962,(zp false [5,9,51] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u56 Z2846 56),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z364 16),(zp true [7,25,38] [] 0 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1336 92),(R (R (zp true [25,31,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,9,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z593,(zp true [11,26,31] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R u22 Z1530 22),(R (R (zp true [41,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk45.2.1.2.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 48 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1068,(R (R (R (zp true [14,19,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1068,Z1068⟩,⟨Z1778,(zp false [3,18,53] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.2.1.2.1,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z269,(R (R (zp true [37,59] [32] 0 1 (by decide)) u60 60) u124 124),Z269,Z269⟩,⟨Z1199,(R (R (R (zp true [19,59,62] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1199,Z1199⟩,⟨Z1988,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z1988,Z1988⟩,⟨(R u56 Z2864 56),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z398,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z398,Z398⟩,⟨(R u92 Z1390 92),(zp true [26,37,61] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.2.1.1.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u16 Z673 16),(zp true [11,37,62] [] 0 0 (by decide)),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1578,(zp false [9,33] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨(R u112 Z2478 112),(zp false [17,23,57] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z87,(m.conC 7 (by decide)),Z87,Z87⟩,⟨(R u22 Z1104 22),(zp true [14,26,28] [] 0 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1853,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z1853,Z1853⟩,⟨Z2768,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z321,(zp true [7,11,41] [] 0 0 (by decide)),Z321,Z321⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),(zp true [22,28,62] [] 0 0 (by decide)),(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨Z2032,(zp false [5,23,39] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2992,(zp false [39,53,63] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨Z472,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z472,Z472⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(zp true [28,38,41] [] 0 0 (by decide)),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,20,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R Z776 u111 111),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1596,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1596,Z1596⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨Z160,(R (R (zp true [7,59] [32] 0 1 (by decide)) u60 60) u124 124),Z160,Z160⟩,⟨Z1158,(R (R (zp true [14,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1158,Z1158⟩,⟨Z1884,(zp false [3,53,63] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2828,(zp false [23,51,53] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z346,(zp true [7,14,31] [] 0 0 (by decide)),Z346,Z346⟩,⟨Z1304,(zp true [22,41,61] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨(R u56 Z2065 56),(zp false [5,30,51] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,bk45.2.2.2.1.1⟩,⟨⟨(R Z510 u78 78),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1513 u94 94),(R (R (zp true [35,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.1.2.1.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1614,(zp false [33,53] [40] 1 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 42 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z990,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,17,20] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2626,(zp false [20,23,57] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [22,28] [16] 1 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1184,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1184,Z1184⟩,⟨Z1967,(zp false [5,17,20] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u56 Z2850 56),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z371 16),(zp true [7,26,28] [] 0 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1348 92),(R (R (zp true [25,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2155,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨(R u92 Z611 92),(zp true [11,28,35] [] 0 0 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u22 Z1534 22),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨bk45.2.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 55 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1090 u86 86),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1782,(zp false [3,20,39] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.2.2.1.1,(zp false [20,30,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z295 u78 78),(zp true [41,62] [16] 0 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u56 (R u22 Z1205 22) 56),(zp true [22,26,31] [] 0 0 (by decide)),(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z1992,(zp false [5,20,24] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z404 u80 80),(zp true [7,35,62] [] 0 0 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u92 Z1395 92),(R (R (zp true [26,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,53,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u16 Z683 16),(zp true [11,41,61] [] 0 0 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1582,(zp false [17,23] [40] 1 0 (by decide)),Z1582,Z1582⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(zp false [17,24,63] [] 0 0 (by decide)),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 61 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u22 Z1108 22),(zp true [14,28,61] [] 0 0 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1862,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z1862,Z1862⟩,⟨(R (R Z2783 u86 86) u120 120),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z328,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z328,Z328⟩,⟨(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (zp true [22,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (R Z1253 u84 84) u86 86) u120 120)⟩,⟨(R Z2043 u111 111),(zp false [5,23,57] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2996 u124 124),(zp false [51,53,63] [] 0 0 (by decide)),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z483,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z483,Z483⟩,⟨Z1468,(zp true [28,41,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.2.1.1,(zp false [9,23,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u56 (zu 63 0 [62,61,55] (by decide)) 56)⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1602,(R (zp false [24,29] [46] 0 0 (by decide)) u94 94),Z1602,Z1602⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 28 5 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [11,41] [16] 1 0 (by decide)),Z172,Z172⟩,⟨Z1163,(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),Z1163,Z1163⟩,⟨Z1888,(zp false [5,6,23] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2832,(zp false [23,53,63] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z350,(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),Z350,Z350⟩,⟨Z1312,(zp true [22,61,62] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2079,(zp false [5,33,54] [] 0 0 (by decide)),Z2079,Z2079⟩,bk109.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,22,25] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1517 u94 94),(R (R (zp true [35,59,61] [] 0 0 (by decide)) u60 60) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.1.2.2.2.1,(zp false [9,53,54] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u22 Z894 22),(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1618,(zp false [3,5,9] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 37 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 44 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z996,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z996,Z996⟩,⟨Z1754,(zp false [3,17,51] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(zp false [20,24,51] [] 0 0 (by decide)),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [26,41] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1189,(R (R (R (zp true [19,37,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1189,Z1189⟩,⟨Z1973,(zp false [5,17,30] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨(R u56 Z2854 56),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z382,(zp true [7,26,62] [] 0 0 (by decide)),Z382,Z382⟩,⟨Z1360,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1360,Z1360⟩,⟨Z2178,(zp false [6,18,53] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [11,31,41] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1538,(zp false [5,20] [40] 1 0 (by decide)),Z1538,Z1538⟩,⟨bk109.2.1.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 57 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u22 Z1096 22),(zp true [14,22,62] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,20,63] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (zp true [59,62] [16] 1 0 (by decide)) u60 60) u124 124),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u56 Z1211 56),(zp true [22,26,61] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1996,(zp false [5,20,39] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨bk113.2.2.2.2.2.2,(zp false [30,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u60 60) u124 124),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1412,(zp true [28,31,61] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨Z724,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z724,Z724⟩,⟨Z1586,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1586,Z1586⟩,⟨(R u49 Z2505 49),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u22 Z1112 22),(R (R (zp true [14,31,59] [] 0 0 (by decide)) u60 60) u124 124),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1869,(zp false [3,39,51] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2787,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z334,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z334,Z334⟩,⟨Z1278,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1278,Z1278⟩,⟨(R Z2048 u111 111),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk43.2.2.2.2.2.1,(zp false [53,54,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z499,(zp true [11,14,25] [] 0 0 (by decide)),Z499,Z499⟩,⟨Z1489,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1489,Z1489⟩,⟨bk107.2.1.2.1.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u112 (zu 63 1 [62,61,47] (by decide)) 112)⟩,⟨⟨(R u16 Z789 16),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1606,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1606,Z1606⟩,⟨Z2522,(zp false [17,54,63] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨Z185,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z185,Z185⟩,⟨Z1167,(R (R (R (zp true [19,25,59] [] 0 0 (by decide)) u60 60) u84 84) u124 124),Z1167,Z1167⟩,⟨bk109.1.1.2.1.1,(zp false [5,9,17] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2836 u120 120),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1316,(zp true [25,26,61] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨(R u112 Z2086 112),(zp false [5,39,54] [] 0 0 (by decide)),(R u112 Z2086 112),(R u112 Z2086 112)⟩,bk109.2.2.2.2.1⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,22,61] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1522,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u60 60) u124 124),Z1522,Z1522⟩,⟨bk109.1.2.2.1.1,(zp false [17,18,20] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 5 1 (by decide))⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u16 Z1633 16),(zp false [3,5,33] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2574,(zp false [18,30,53] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 37 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
