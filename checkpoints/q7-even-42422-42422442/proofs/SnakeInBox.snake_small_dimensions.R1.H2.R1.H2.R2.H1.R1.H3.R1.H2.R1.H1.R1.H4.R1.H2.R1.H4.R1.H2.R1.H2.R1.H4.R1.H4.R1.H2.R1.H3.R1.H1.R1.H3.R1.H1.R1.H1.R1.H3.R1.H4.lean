import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s38520 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 107764757299268) (lf 57349)) (node (lf 57727649128487) (lf 1116999922454822970) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 8265006123018195828766) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 1004380791624548364) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10268778629) (lf 3211601) (lf 101166210285606) (lf 10268778629)) (node (lf 16040419495) (lf 1134990677302804504) (lf 16040419495) (lf 16040419495)) (node (lf 15101206735) (lf 8855392010868080934952) (lf 15101206735) (lf 15101206735)) (node (lf 140203907735759) (lf 15839518828) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14027202721) (lf 3391869) (lf 1062977068025610344) (lf 14027202721)) (node (lf 66524816023577) (lf 9298086838244058185752) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368537) (lf 139654889193596) (lf 14564368537) (lf 14564368537)) (node (lf 16980582645) (lf 90169349013516) (lf 16980582645) (lf 16980582645))) (node (node (lf 3959676955) (lf 1008913529518686238) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047669808) (lf 1080973869248479260) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714698912) (lf 9150666030031676768320) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105067245805) (lf 96766955749396) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1335443) (lf 3309867) (lf 13959954512) (lf 1335443)) (node (lf 92919941079177) (lf 927851487487967304) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 9150512888952648220702) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 14966439950) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476770955) (lf 3440987) (lf 1044938479052324906) (lf 11476770955)) (node (lf 7583703081) (lf 8264898033328603856920) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400632900) (lf 131953878499386) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 10738532360) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46730922074117) (lf 878288798956634136) (lf 129755526299716) (lf 46730922074117)) (node (lf 34638576115755) (lf 900806791724777500) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 9371846811632964010042) (lf 1007643) (lf 1007643)) (node (lf 17114800375) (lf 101164465455116) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960982613777399830) (lf 1008913530189774888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 869299194305052832) (lf 1144027563506122780) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925315) (lf 9371873840927309676616) (lf 1925315) (lf 1925315)) (node (lf 14093884494345342271550) (lf 1062939682751217700) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 6494019616045590200356) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 139651063988300) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695823) (lf 116559507521576) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 116011094540324) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789794823) (lf 3178857) (lf 1098981674983522352) (lf 43432789794823)) (node (lf 1378164161560985618) (lf 7600896311467144855576) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 974919) (lf 123158724870216) (lf 974919) (lf 974919)) (node (lf 132506789224625) (lf 855787292420718600) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910023) (lf 1080947480969371672) (lf 1677910023) (lf 1677910023)) (node (lf 138001528610987) (lf 12482723868) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810525) (lf 9372026955618059157562) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 130851279847436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12953329817) (lf 14228676692) (lf 12953329817) (lf 12953329817)) (node (lf 97926681115941660810297348) (lf 92369580261406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1117015860944044108) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 103365502828586) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 936852087592583204) (lf 7305658333200028598407)) (node (lf 7315267597) (lf 1144037463741677664) (lf 7315267597) (lf 7315267597)) (node (lf 44535523156041) (lf 9150449844055423057960) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957302051044) (lf 14966734898) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14026924173) (lf 3228021) (lf 7674728341350577111096) (lf 14026924173)) (node (lf 12416491669) (lf 900803493458673688) (lf 12416491669) (lf 12416491669)) (node (lf 2023575) (lf 138552290541646) (lf 2023575) (lf 2023575)) (node (lf 68727329415253) (lf 828750301762093068) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10330573028832560988168) (lf 13086851100) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956063) (lf 1080966172666970140) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 1116998268757835840) (lf 1040479) (lf 1040479)) (node (lf 17114833147) (lf 1062952875682791438) (lf 17114833147) (lf 17114833147))) (node (node (lf 15369314469) (lf 16913031292) (lf 15369314469) (lf 15369314469)) (node (lf 13490512007) (lf 136350046027806) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 9371954912317672259668) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 11812470832) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 130854501482606) (lf 1106053)) (node (lf 31339370061861) (lf 900825489529700416) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668906181) (lf 9371810767442782191646) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 1004392886252634124) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13490135177) (lf 3391829) (lf 1062952877293404198) (lf 13490135177)) (node (lf 12819161231) (lf 6862900447727854010392) (lf 12819161231) (lf 12819161231)) (node (lf 16174948553) (lf 9298167911833444024360) (lf 16174948553) (lf 16174948553)) (node (lf 17114718443) (lf 720654014831771656) (lf 17114718443) (lf 17114718443))) (node (node (lf 936845490254889100) (lf 3506557) (lf 1071986466303623276) (lf 936845490254889100)) (node (lf 12953526441) (lf 9371900836136794882072) (lf 12953526441) (lf 12953526441)) (node (lf 16711885001) (lf 7822284280641524072506) (lf 16711885001) (lf 16711885001)) (node (lf 16980549861) (lf 6789167508031340363788) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627475) (lf 1134996726899245086) (lf 12550627475) (lf 12550627475)) (node (lf 175926222979120) (lf 113254932774940) (lf 175926222979120) (lf 175926222979120)) (node (lf 942183) (lf 9372062987713613070400) (lf 942183) (lf 942183)) (node (lf 1139548161054703836) (lf 12617678868) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 15570567272) (lf 1409359877)) (node (lf 128105521160359) (lf 1117002669690388552) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388921869) (lf 9150539910550412492830) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855486620552901755048) (lf 122607358967856) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624500363) (lf 3375457) (lf 8707718980185845383210) (lf 13624500363)) (node (lf 12953460905) (lf 109961363914776) (lf 12953460905) (lf 12953460905)) (node (lf 8117540287063797563540) (lf 109964048269376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510992464) (lf 7231862342004387381256) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182981046450943836164) (lf 13087473688) (lf 129756331606096) (lf 10182981046450943836164)) (node (lf 11585104751532957909018) (lf 1080950779503951900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810635) (lf 1135009369000869946) (lf 1810635) (lf 1810635)) (node (lf 1144050661371822310) (lf 1062952875548573708) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 105014166282391) (lf 12886237248) (lf 105014166282391) (lf 105014166282391)) (node (lf 565315) (lf 1135023662652096540) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 9371900862525073948744) (lf 1876069) (lf 1876069)) (node (lf 1148555359906676926) (lf 765703206855852070) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 8707628904894762926116) (lf 11074183301)) (node (lf 12550758539) (lf 1080980471888609364) (lf 12550758539) (lf 12550758539)) (node (lf 61028197556239) (lf 138549740404776) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250155) (lf 1004399485067329574) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671480971) (lf 3342697) (lf 8560172052492199690288) (lf 10671480971)) (node (lf 1089973376418857106) (lf 9150422813661565763608) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777875) (lf 139651399532616) (lf 1777875) (lf 1777875)) (node (lf 1085498367650955440) (lf 1062952875280138248) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10671562903) (lf 1135014318682636312) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 13825064988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321693) (lf 900825483691229248) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521802424) (lf 747685508603494414) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1008911880453079192) (lf 15033983072) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377182341) (lf 8264898036627138740254) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676901) (lf 1135043453861691468) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 1062942981286101034) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926082057) (lf 3539273) (lf 12617809956) (lf 40134926082057)) (node (lf 11879669927) (lf 1135043458626453624) (lf 11879669927) (lf 11879669927)) (node (lf 62127843434569) (lf 7600959370658021179432) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 127555966140499) (lf 1957999) (lf 1957999))) (node (node (lf 11879587983) (lf 3252619) (lf 134152767569976) (lf 11879587983)) (node (lf 16443220133) (lf 9150485864056349065240) (lf 16443220133) (lf 16443220133)) (node (lf 5973385289) (lf 136353669906516) (lf 5973385289) (lf 5973385289)) (node (lf 68727329300565) (lf 936836692819181580) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 101715631349897) (lf 123158389325852) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691405471) (lf 900825483422728220) (lf 106115691405471) (lf 106115691405471)) (node (lf 2089183) (lf 8265069192104676802624) (lf 2089183) (lf 2089183)) (node (lf 17114816755) (lf 792721505279934484) (lf 17114816755) (lf 17114816755))) (node (node (lf 10847144904496058220550) (lf 864793393975787578) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259987013) (lf 7379535385880762466334) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 9298240000213807661152) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408153) (lf 1044932980823097394) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 936856485370658884) (lf 1597573)) (node (lf 57728185999397) (lf 954870336271843392) (lf 57728185999397) (lf 57728185999397)) (node (lf 7969930299079227113608) (lf 9150485867354883948574) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 122608164110348) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1138699) (lf 3539285) (lf 846773498377797674) (lf 1138699)) (node (lf 855780697633505422) (lf 7600770210677578252312) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 942163) (lf 9298275998224501112872) (lf 942163) (lf 942163)) (node (lf 9372026984762366017742) (lf 765699906710355976) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3422724115) (lf 3408255) (lf 16376103028) (lf 3422724115)) (node (lf 16711622825) (lf 9150666008041444212760) (lf 16711622825) (lf 16711622825)) (node (lf 761931) (lf 9298023806540972556346) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 93467883945996) (lf 2023543) (lf 2023543))) (node (node (lf 1279038238836817932) (lf 13087604776) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691323553) (lf 136347495530524) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990885) (lf 1080973869248512072) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 747687708834709540) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 3227955) (lf 1099009161700474990) (lf 2483134469)) (node (lf 128104984289445) (lf 1144024269602144328) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162573) (lf 9150666011339979096094) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 127554087092307) (lf 1925227) (lf 1925227))) (node (node (lf 42333143932939) (lf 3490145) (lf 7674647272159237783600) (lf 42333143932939)) (node (lf 16174817457) (lf 123155503644696) (lf 16174817457) (lf 16174817457)) (node (lf 729171) (lf 123158187999296) (lf 729171) (lf 729171)) (node (lf 13577312604388730732592) (lf 846767998537875464) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268876933) (lf 878304192119652376) (lf 134155988795496) (lf 10268876933)) (node (lf 105016045559987) (lf 11274616860) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826971) (lf 8855364999165921312826) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 7231979437793722482700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8191210140627843072142) (lf 13423370312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663171) (lf 1135030259721961500) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 9298276015816687157320) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 103365234393126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 8560081973902582349860) (lf 1006706695)) (node (lf 3288686629) (lf 1144030862041055299) (lf 3288686629) (lf 3288686629)) (node (lf 100949364644900102929465358) (lf 8264979106917989695528) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 1004399485335765034) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171591) (lf 3342703) (lf 8707908134668730171440) (lf 1171591)) (node (lf 16443187379) (lf 864774696439644184) (lf 16443187379) (lf 16443187379)) (node (lf 1777815) (lf 16107044940) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 846754804666581004) (lf 7852679219) (lf 7852679219))) (node (node (lf 711652314142883974) (lf 107212987154460) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559227) (lf 16643981340) (lf 12953559227) (lf 12953559227)) (node (lf 8389369933) (lf 8855337980866691924032) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 1098966279539032078) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 16107724912) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 102265185058846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 9150539936938691559502) (lf 7449944167) (lf 7449944167)) (node (lf 3195149) (lf 828759099197292592) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 127554355527716) (lf 79791760605869319544422404)) (node (lf 12819243175) (lf 864774695634042904) (lf 12819243175) (lf 12819243175)) (node (lf 62128917192781) (lf 9298059825442386935848) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324303) (lf 14161526846) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879424137) (lf 3424633) (lf 936856487249707076) (lf 11879424137)) (node (lf 1098981675520901284) (lf 954846689524023320) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8120967257) (lf 136354475212896) (lf 8120967257) (lf 8120967257)) (node (lf 13724936103172250566740) (lf 10738565132) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7969822186296669536392) (lf 138551552344092) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200686117023) (lf 1080969471201902620) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 9371873836529263165504) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16846250171) (lf 882793497827508244) (lf 16846250171) (lf 16846250171))) (node (node (lf 1035920284480454790) (lf 102259682205754) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120437257) (lf 8264979101420431556638) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642341) (lf 9372081028500401651824) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522841) (lf 103366442352696) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 13154648132) (lf 1597575)) (node (lf 57727649128457) (lf 1135012670153392192) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443753096) (lf 1116979577060163614) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899561) (lf 1004399483456716814) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812062219) (lf 3490135) (lf 8707664936990316838954) (lf 1812062219)) (node (lf 1071961176731336846) (lf 9297870665461944008728) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1990867) (lf 12482871354) (lf 1990867) (lf 1990867)) (node (lf 62129856946225) (lf 936836692550746120) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15944596496403) (lf 3539327) (lf 8560226106682844512324) (lf 15944596496403)) (node (lf 136902151184537) (lf 9372080980121890029592) (lf 136902151184537) (lf 136902151184537)) (node (lf 1007699) (lf 8265042167208377647162) (lf 1007699) (lf 1007699)) (node (lf 8523800691) (lf 96766418878476) (lf 8523800691) (lf 8523800691))) (node (node (lf 10478164980977407000588) (lf 107213658619944) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288670369) (lf 1008919572671741980) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990887) (lf 8265069196502723313736) (lf 1990887) (lf 1990887)) (node (lf 69826975227967) (lf 828752502127525924) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4630814725) (lf 3227961) (lf 6789149506826970382372) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 123158389325900) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827885064449117683724) (lf 102265856147496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 1004393987374891044) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797112474035109892) (lf 3195235) (lf 882808892869345328) (lf 9887797112474035109892)) (node (lf 16174686377) (lf 139648178307096) (lf 16174686377) (lf 16174686377)) (node (lf 680007) (lf 139650862661696) (lf 680007) (lf 680007)) (node (lf 132507192074449) (lf 8560081958509419560968) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954846693886673028) (lf 954870333587488792) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001394393259) (lf 927833887449874460) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056395) (lf 9298167921729048674362) (lf 2056395) (lf 2056395)) (node (lf 113643491687329514818043960) (lf 8707800028486463782924) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123705863954585) (lf 13826023502) (lf 123705863954585) (lf 123705863954585)) (node (lf 55531042086981) (lf 1144046255204073500) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 1080977167783411788) (lf 7852564517) (lf 7852564517)) (node (lf 3260675) (lf 11141382182) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 8707664933691781955620) (lf 11208302727)) (node (lf 7315218469) (lf 1135030259721961507) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092566125297806) (lf 7600923341861002149928) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091627) (lf 1004403883784994864) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892837519) (lf 3482023) (lf 134152230699056) (lf 13892837519)) (node (lf 16443138213) (lf 8855301930079440338968) (lf 16443138213) (lf 16443138213)) (node (lf 1827015) (lf 116562057658446) (lf 1827015) (lf 1827015)) (node (lf 9224480056519836713138) (lf 747685508469276684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 107214866432028) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551351550138) (lf 900822184887795740) (lf 138551351550138) (lf 138551351550138)) (node (lf 16980386013) (lf 927847081589702720) (lf 16980386013) (lf 16980386013)) (node (lf 8523833459) (lf 846770197963816974) (lf 8523833459) (lf 8523833459))) (node (node (lf 1466531) (lf 16644595832) (lf 1466531) (lf 1466531)) (node (lf 6912860231) (lf 113260301500446) (lf 6912860231) (lf 6912860231)) (node (lf 7986864231) (lf 9298276019115222040654) (lf 7986864231) (lf 7986864231)) (node (lf 3244303) (lf 1044931881311469616) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11342520455) (lf 3408207) (lf 846773498109362214) (lf 11342520455)) (node (lf 16040583345) (lf 954846689523630104) (lf 16040583345) (lf 16040583345)) (node (lf 123709085573321) (lf 1144006672785178664) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 1062963868517163088) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14027202701) (lf 3539321) (lf 1044949475376562256) (lf 14027202701)) (node (lf 1098981675520786580) (lf 1134990677303197720) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 8120901657) (lf 138554572243056) (lf 8120901657) (lf 8120901657)) (node (lf 16980549875) (lf 846766899294666764) (lf 16980549875) (lf 16980549875))) (node (node (lf 2080612379) (lf 864780749256523806) (lf 2080612379) (lf 2080612379)) (node (lf 17114325151) (lf 109956263641116) (lf 17114325151) (lf 17114325151)) (node (lf 123709622460577) (lf 9298113881832055013440) (lf 123709622460577) (lf 123709622460577)) (node (lf 1711436586065756252) (lf 1098966279941685268) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 22542605918217) (lf 1008913531397734458) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 9371783745845017919518) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 1004399483054063624) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473693) (lf 1062950677867495480) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90117) (lf 3440927) (lf 114361827065936) (lf 90117)) (node (lf 31338833174537) (lf 1135014320964337722) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 8855301933377975222302) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487591464) (lf 950340894631034892) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11342520453) (lf 3244369) (lf 855787294433984550) (lf 11342520453)) (node (lf 12819193999) (lf 1143997876691763224) (lf 12819193999) (lf 12819193999)) (node (lf 16174948559) (lf 9298113868637915480104) (lf 16174948559) (lf 16174948559)) (node (lf 17114734831) (lf 16376389748) (lf 17114734831) (lf 17114734831))) (node (node (lf 792721504878035080) (lf 3416479) (lf 1071984267280367720) (lf 792721504878035080)) (node (lf 66524279021593) (lf 9371873814539030609944) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272265) (lf 7379562422871689527354) (lf 15101272265) (lf 15101272265)) (node (lf 16712114405) (lf 846767998806310924) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671579283) (lf 1080971123556745246) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028280) (lf 1117002666804314140) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976446263456) (lf 9298239982621621616704) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139105067180221) (lf 101165002326036) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597587) (lf 3391789) (lf 1062977066146562152) (lf 1597587)) (node (lf 128104447402149) (lf 954873085252239432) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 9298086841542593069086) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 14966489108) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624254603) (lf 3490139) (lf 1062952877561839658) (lf 13624254603)) (node (lf 7583834161) (lf 8855193843688383250456) (lf 7583834161) (lf 7583834161)) (node (lf 102762089264516544363790356) (lf 136351925076026) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695729) (lf 6125057697579801018376) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46731190509573) (lf 10200834072) (lf 130855037943876) (lf 46731190509573)) (node (lf 34638576115739) (lf 86866519113756) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608356753915930) (lf 927843783054819386) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130791) (lf 882808890453426188) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960982613777399822) (lf 1080971124227833896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 869299194036617376) (lf 1008922871206674460) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925283) (lf 8265096218100487585864) (lf 1925283) (lf 1925283)) (node (lf 140204310388927) (lf 1071946882005975076) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10000375941) (lf 3277119) (lf 6567806592340562624548) (lf 10000375941)) (node (lf 8560118009301034107016) (lf 1008919579315667022) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535523139655) (lf 123156577386536) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726059) (lf 122608164306980) (lf 15906726059) (lf 15906726059))) (node (node (lf 1215988393071165446) (lf 3211625) (lf 12617908272) (lf 1215988393071165446)) (node (lf 11289920815357025861650) (lf 7822257240352062128152) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 581655) (lf 131954818023496) (lf 581655) (lf 581655)) (node (lf 1085498367919587504) (lf 882808890184990728) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2080563219) (lf 1080971123154092056) (lf 2080563219) (lf 2080563219)) (node (lf 102816351084699) (lf 12885426204) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 9298276008120105762874) (lf 6510321749) (lf 6510321749)) (node (lf 136904835801273) (lf 134149814779916) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813465) (lf 15033172003) (lf 15100813465) (lf 15100813465)) (node (lf 97926681115943859833552900) (lf 6862945487022662680606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 1135030259721961548) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 882798996190953514) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3424585) (lf 1044938478649671716) (lf 1122313)) (node (lf 7315169293) (lf 1117024662070427760) (lf 7315169293) (lf 7315169293)) (node (lf 53331750412365) (lf 9298023796645367906344) (lf 53331750412365) (lf 53331750412365)) (node (lf 138554573168874) (lf 1004407182856798264) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10805698697) (lf 3277173) (lf 107764488110136) (lf 10805698697)) (node (lf 16443187365) (lf 7822320290746845429784) (lf 16443187365) (lf 16443187365)) (node (lf 9076798002143725928598) (lf 139651802185806) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867109) (lf 103364831576076) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10330573028832560971784) (lf 116559171977244) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823216705567) (lf 1116994970222805020) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 1135012667535753280) (lf 778271) (lf 778271)) (node (lf 16980599027) (lf 12617629710) (lf 16980599027) (lf 16980599027))) (node (node (lf 1026913085091496068) (lf 17046683683) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893165191) (lf 138549069316126) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 9298239993616737894484) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 828760198708920370) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 134153036365940) (lf 1138821)) (node (lf 26940786647049) (lf 900827140743299136) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 7600959365160463040542) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 1004396184787566604) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13490266249) (lf 3424597) (lf 12617826342) (lf 13490266249)) (node (lf 16040583335) (lf 7084261376612771282968) (lf 16040583335) (lf 16040583335)) (node (lf 16175079633) (lf 9371954888128416448552) (lf 16175079633) (lf 16175079633)) (node (lf 140203773452495) (lf 720657313366704136) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 936845490254889096) (lf 3539325) (lf 1099008064067895404) (lf 936845490254889096)) (node (lf 12953526425) (lf 9150593950447406153752) (lf 12953526425) (lf 12953526425)) (node (lf 14564270233) (lf 8265006138411358617658) (lf 14564270233) (lf 14564270233)) (node (lf 16980549845) (lf 846770197829599244) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550627467) (lf 1135014319085289502) (lf 12550627467) (lf 12550627467)) (node (lf 106115691421873) (lf 116553870311452) (lf 106115691421873) (lf 106115691421873)) (node (lf 106994141370981130044981282) (lf 9372081002112122585152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703804) (lf 127553281785876) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2483101701) (lf 3260721) (lf 1071986464424575084) (lf 2483101701)) (node (lf 128104447402121) (lf 1117002671837872200) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 8855446048566051340318) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150634525732254580904) (lf 14161510560) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 104465013653546) (lf 7453250302387237781643)) (node (lf 1450153) (lf 10201169944) (lf 1450153) (lf 1450153)) (node (lf 9003002018649834406036) (lf 12885524544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992432) (lf 8560027915313891016712) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268876947) (lf 837753097467224088) (lf 130855843250256) (lf 10268876947)) (node (lf 11585104751532957843482) (lf 1116979577059786780) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056413) (lf 1144016568389828666) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 1071960074803331084) (lf 2039929) (lf 2039929))) (node (node (lf 8191075032088930599054) (lf 13087801408) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 614467) (lf 1144030862041055260) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 8855446071655795523656) (lf 7315726437) (lf 7315726437)) (node (lf 1148553160883421374) (lf 792724804620124198) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 93469494558756) (lf 13221666949)) (node (lf 15772115115) (lf 1117009268907638868) (lf 15772115115) (lf 15772115115)) (node (lf 61028197523471) (lf 139649252048936) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772246187) (lf 1004403883113906214) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171595) (lf 3162479) (lf 107763951239216) (lf 1171595)) (node (lf 12685090995) (lf 9297996766251510611992) (lf 12685090995) (lf 12685090995)) (node (lf 1827033) (lf 13825065036) (lf 1827033) (lf 1827033)) (node (lf 1085497268139327664) (lf 12617580552) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10268893319) (lf 1143997876691820568) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 14227767324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 7600959383852160712768) (lf 6241820749) (lf 6241820749)) (node (lf 9187586568371679461560) (lf 765699907113009166) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 303139) (lf 16107044899) (lf 303139) (lf 303139)) (node (lf 1026937276696404162) (lf 8855193846986918133790) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 1144050653250650188) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 1098971778305130538) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061028098481635332) (lf 3375437) (lf 8707718976887310499876) (lf 9740061028098481635332)) (node (lf 12819243179) (lf 1144052856904466556) (lf 12819243179) (lf 12819243179)) (node (lf 62128917192783) (lf 7822320299542938452008) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929871) (lf 1728700) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14027071631) (lf 3277175) (lf 882809993186279486) (lf 14027071631)) (node (lf 16443220117) (lf 9298059816646293913624) (lf 16443220117) (lf 16443220117)) (node (lf 8120901717) (lf 138552693194836) (lf 8120901717) (lf 8120901717)) (node (lf 13724936103172250681444) (lf 1044923083876270092) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 6789122479188201341064) (lf 131954482479132) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200686117051) (lf 105558217064476) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826975) (lf 8855365002464456196160) (lf 1826975) (lf 1826975)) (node (lf 17114816747) (lf 801728704534691860) (lf 17114816747) (lf 17114816747))) (node (node (lf 11342766215) (lf 878307492936286266) (lf 11342766215) (lf 11342766215)) (node (lf 40136939708425) (lf 837756397210255390) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 9372081019704308629600) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 1062947379332612146) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1044942876427747396) (lf 1138823)) (node (lf 57727112224777) (lf 1008913531800387648) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 9298059819944828796958) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 14966423564) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 3359063) (lf 8707655929791062081578) (lf 1006739467)) (node (lf 1071961176731369638) (lf 8264852997332330070040) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 679955) (lf 9372080988917983051816) (lf 679955) (lf 679955)) (node (lf 1974385) (lf 792721504474628104) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 3441023) (lf 107764890763326) (lf 12013707411)) (node (lf 16711622809) (lf 9298239960631389061144) (lf 16711622809) (lf 16711622809)) (node (lf 1007709) (lf 9371810782835944980538) (lf 1007709) (lf 1007709)) (node (lf 8121147507) (lf 6789194529629104635916) (lf 8121147507) (lf 8121147507))) (node (node (lf 10478164980977407000588) (lf 837761900606865448) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557171377) (lf 138546787221532) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 1135017065582264392) (lf 1876163) (lf 1876163)) (node (lf 1139544861982818492) (lf 765702107344224292) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 15973220462) (lf 4630618117)) (node (lf 101716168319113) (lf 113262784528460) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551661581) (lf 9298239963929923944478) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 127558315409512) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167489035) (lf 3514795) (lf 8560118009296671146032) (lf 5167489035)) (node (lf 1974449) (lf 131951596797976) (lf 1974449) (lf 1974449)) (node (lf 729159) (lf 131954281152576) (lf 729159) (lf 729159)) (node (lf 132507192107241) (lf 8560036922513145774088) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108257235077) (lf 878307490654584856) (lf 130857722298476) (lf 117108257235077)) (node (lf 105016045559979) (lf 864783491727163420) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728715) (lf 9150512904345811009594) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164312) (lf 8707718963693170966540) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191210140077751713934) (lf 622627) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 1144037459110920220) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 9372062992111659581512) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 1044926383753330726) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 8707655926492527198244) (lf 2617319431)) (node (lf 3288686605) (lf 1144030866671910996) (lf 3288686605) (lf 3288686605)) (node (lf 100949364644900102929432590) (lf 9371783751342576058408) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389533805) (lf 1004407181917274154) (lf 8389533805) (lf 8389533805))) (node (node (lf 1302671) (lf 3375473) (lf 9003056039848619868208) (lf 1302671)) (node (lf 12685041829) (lf 7600923333064909127704) (lf 12685041829) (lf 12685041829)) (node (lf 1728711) (lf 16643981388) (lf 1728711) (lf 1728711)) (node (lf 16577896691) (lf 720657313635139596) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 286748) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 16912449564) (lf 139101174472891) (lf 139101174472891)) (node (lf 6241755165) (lf 9150485886046581620800) (lf 6241755165) (lf 6241755165)) (node (lf 8523849851) (lf 10738581518) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351843) (lf 16643981347) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 105563719991326) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 9298113889528636407886) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 103365905481776) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152083657170950) (lf 3490125) (lf 129753378816036) (lf 9740205152083657170950)) (node (lf 11879637135) (lf 900803493189877784) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192777) (lf 9371846801737359360040) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291535) (lf 14966833214) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026907785) (lf 3449251) (lf 1044942878306795588) (lf 14026907785)) (node (lf 1098981675520901268) (lf 1008889885857775640) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6510288921) (lf 138553498501216) (lf 6510288921) (lf 6510288921)) (node (lf 139104933028083) (lf 6272631652368769122316) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7969822190145161576584) (lf 139651063988252) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325087) (lf 1116998268757737500) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457348696) (lf 8265096213702441074752) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2072701) (lf 936836693356052500) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 107214866579514) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 8855274911780210950174) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 9372081032898448162936) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375389) (lf 855785095008075832) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 1044949473497514064) (lf 1204363)) (node (lf 57728185999369) (lf 1135014321366990912) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 1134993975838081054) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 122608164126734) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2885804043) (lf 3539287) (lf 846777896424374314) (lf 2885804043)) (node (lf 1071961176328683662) (lf 9371657641756916432920) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728659) (lf 113262180548666) (lf 1728659) (lf 1728659)) (node (lf 62129856913489) (lf 1044923083607834632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190509587) (lf 1597475) (lf 8707800059272789360708) (lf 46731190509587)) (node (lf 136901614182553) (lf 10603446300) (lf 136901614182553) (lf 136901614182553)) (node (lf 679963) (lf 8855337977568157040698) (lf 679963) (lf 679963)) (node (lf 8523800679) (lf 846774595876175884) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279072873654419468) (lf 954855490918711336) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7121298999747529801888) (lf 1080977167783411740) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892547) (lf 8855365006862502707272) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529118) (lf 103365100175396) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 846768000416923684) (lf 9463472261)) (node (lf 8560118009301034123428) (lf 131954482479180) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947084) (lf 105564391079976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7181262891) (lf 1004396186398179364) (lf 7181262891) (lf 7181262891))) (node (node (lf 9463480452) (lf 3228003) (lf 936852088397889584) (lf 9463480452)) (node (lf 16174817457) (lf 7084387477402337886232) (lf 16174817457) (lf 16174817457)) (node (lf 974931) (lf 13422395464) (lf 974931) (lf 974931)) (node (lf 132507057856721) (lf 96766150443016) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 1008895936929988632) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1008898681950502940) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 9371954898024021098554) (lf 1663131) (lf 1663131)) (node (lf 13872496543862660726840) (lf 114358605185036) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12953329823) (lf 14227767331) (lf 12953329823) (lf 12953329823)) (node (lf 46734412128261) (lf 1135043453861691420) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 1135020364117164108) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 792727003643379754) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 8560118002699601379364) (lf 11208351879)) (node (lf 7315218445) (lf 1135030262339436640) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092566125265038) (lf 7822284270745919422504) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 122608164405296) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722761) (lf 3506545) (lf 12617924658) (lf 9597722761)) (node (lf 12685090981) (lf 9150449835259330035736) (lf 12685090981) (lf 12685090981)) (node (lf 1826967) (lf 123159127523406) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 765699906978791436) (lf 2007157) (lf 2007157))) (node (node (lf 10330428896601853558792) (lf 105564055535644) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 102259682131996) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 954868679756578880) (lf 16980353237) (lf 16980353237)) (node (lf 8523833451) (lf 846773496498749454) (lf 8523833451) (lf 8523833451))) (node (node (lf 1351717) (lf 16912449571) (lf 1351717) (lf 1351717)) (node (lf 5302181895) (lf 116558836432926) (lf 5302181895) (lf 5302181895)) (node (lf 7449927719) (lf 9372081009808703979598) (lf 7449927719) (lf 7449927719)) (node (lf 3293455) (lf 1062946279820984368) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13490004103) (lf 3440975) (lf 8560081975002093977638) (lf 13490004103)) (node (lf 16040468623) (lf 1008889885857382424) (lf 16040468623) (lf 16040468623)) (node (lf 132505178595529) (lf 7822347321140702724136) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194347) (lf 13959323728) (lf 16175194347) (lf 16175194347))) (node (node (lf 11879587977) (lf 3187075) (lf 1062963873886077008) (lf 11879587977)) (node (lf 1515577) (lf 1143997876692156440) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 139654083887216) (lf 15101272277) (lf 15101272277)) (node (lf 16443662549) (lf 7010501415318493364236) (lf 16443662549) (lf 16443662549))) (node (node (lf 1946378259) (lf 900827138461597726) (lf 1946378259) (lf 1946378259)) (node (lf 1144019871287689374) (lf 927851479636181020) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1013431976714764496) (lf 9371900858127027437632) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1711436586065690716) (lf 10738630676) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 57727112241189) (lf 1080966176089964602) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527523827993837576) (lf 7379562407478526738462) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751488355205487820872) (lf 1004403881100640264) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490077) (lf 1098979474886524984) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155655) (lf 3473695) (lf 127555966599272) (lf 155655)) (node (lf 57728185999399) (lf 1144016570873266234) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 9150449838557864919070) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205353373736) (lf 1004384090159480844) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 92919001325701) (lf 3342673) (lf 936852087726800934) (lf 92919001325701)) (node (lf 16040583339) (lf 6198817661073102192664) (lf 16040583339) (lf 16040583339)) (node (lf 132506252353737) (lf 9371900844932887904296) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 720652915320127496) (lf 16175194319) (lf 16175194319))) (node (node (lf 936836692953890952) (lf 3441021) (lf 1099005865044639848) (lf 936836692953890952)) (node (lf 1405158271937216536) (lf 8265096191712208519192) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 16711950553) (lf 864793388137316410) (lf 16711950553) (lf 16711950553)) (node (lf 16712114389) (lf 6494019602851450667020) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671579275) (lf 1116979577059827742) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028272) (lf 1135017065582231580) (lf 175926223028272) (lf 175926223028272)) (node (lf 843877) (lf 9372026958916594040896) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 1044938477575929876) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 1071984265401319528) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 1008916280780783688) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053955576127045770) (lf 9371873817837565493278) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579048063176) (lf 122606553661476) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3539291) (lf 1071960076816597034) (lf 11476787339)) (node (lf 62126769446953) (lf 102264782405656) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632852) (lf 138550948364346) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722499121) (lf 6493992579054663139336) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10182728842672787832836) (lf 10939990040) (lf 8707908152260916215888) (lf 10182728842672787832836)) (node (lf 11584834533905444192282) (lf 954849988058529820) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827037) (lf 1080966172667117626) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 936852085981970444) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777367054) (lf 12483584058) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 869298094524989600) (lf 1080980466318344220) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1990851) (lf 8855392028460266979400) (lf 1990851) (lf 1990851)) (node (lf 1148555360443678942) (lf 1098968479770247204) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 846770199440212004) (lf 11074117765)) (node (lf 1400875) (lf 1135020366734786638) (lf 1400875) (lf 1400875)) (node (lf 61028331806791) (lf 131952670539816) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943819) (lf 1004407181514620964) (lf 16040943819) (lf 16040943819))) (node (node (lf 1216014781350232070) (lf 3228009) (lf 7674701315354766327856) (lf 1216014781350232070)) (node (lf 12550824083) (lf 8264979098121896673304) (lf 12550824083) (lf 12550824083)) (node (lf 974871) (lf 136352864600136) (lf 974871) (lf 974871)) (node (lf 8892402629997261095088) (lf 936852085713534984) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080563207) (lf 1116999920173121560) (lf 2080563207) (lf 2080563207)) (node (lf 7010609527555859234970) (lf 13422362652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321741) (lf 9372062984415078187066) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933528) (lf 720657313769357326) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 123708011454617) (lf 15033720928) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377215173) (lf 7084306415907579953182) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 1135039055815114828) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 936842191719497770) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209159) (lf 3457353) (lf 1062952877159186468) (lf 40133852209159)) (node (lf 1351106279309082636) (lf 1135039060579942512) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 62127843434573) (lf 9371810772940340330536) (lf 62127843434573) (lf 62127843434573)) (node (lf 138554371817700) (lf 14966784056) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11879440521) (lf 3309941) (lf 127555697705016) (lf 11879440521)) (node (lf 16443187349) (lf 8265042148516679974936) (lf 16443187349) (lf 16443187349)) (node (lf 1777753) (lf 123159530176596) (lf 1777753) (lf 1777753)) (node (lf 68727597867093) (lf 855771899526365196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101715631349909) (lf 116561319460892) (lf 101715631349909) (lf 101715631349909)) (node (lf 1432213955031851066) (lf 1135009369000722460) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1843423) (lf 1144019866924712000) (lf 1843423) (lf 1843423)) (node (lf 16980599019) (lf 747685509006147604) (lf 16980599019) (lf 16980599019))) (node (node (lf 1324114368224616482) (lf 17046683715) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8486430125394151096454) (lf 139648580960286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 9372026969911710318676) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 103366039699506) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1540256) (lf 1204357)) (node (lf 57727649128485) (lf 105564055633984) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906121) (lf 7822320294045380313118) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 1004399483322499084) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 110512261243017) (lf 3473749) (lf 127554489745446) (lf 110512261243017)) (node (lf 16040386703) (lf 7379409281792660979736) (lf 16040386703) (lf 16040386703)) (node (lf 1080987069898670280) (lf 9150666016837537234984) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718439) (lf 738678308946083848) (lf 17114718439) (lf 17114718439))) (node (node (lf 936845490254872712) (lf 3359103) (lf 15839232108) (lf 936845490254872712)) (node (lf 16711688377) (lf 9298167903037351002136) (lf 16711688377) (lf 16711688377)) (node (lf 16711884953) (lf 8855301948771138011194) (lf 16711884953) (lf 16711884953)) (node (lf 16443547861) (lf 7010528436916257636364) (lf 16443547861) (lf 16443547861))) (node (node (lf 837756402512576650) (lf 1144021518340046878) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691421857) (lf 123151745384476) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892581) (lf 927851479636213832) (lf 1892581) (lf 1892581)) (node (lf 1139548161054572732) (lf 129752305074196) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 1099008062188847212) (lf 4630585349)) (node (lf 101716705222821) (lf 1135017070347386952) (lf 101716705222821) (lf 101716705222821)) (node (lf 59928820162629) (lf 9150593953745941037086) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579047833768) (lf 14966816928) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1155085) (lf 3440993) (lf 127554758180906) (lf 1155085)) (node (lf 16174686377) (lf 113259898847256) (lf 16174686377) (lf 16174686377)) (node (lf 9002984002601856041108) (lf 113262583201856) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510795824) (lf 90169080578056) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117108257235091) (lf 837759151089598488) (lf 129757942218856) (lf 117108257235091)) (node (lf 11585104749883086422042) (lf 1134993975837704220) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810587) (lf 7822347331036307374138) (lf 1810587) (lf 1810587)) (node (lf 66528440393833) (lf 1098981672567603212) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8191210140627843104918) (lf 13422362659) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1614019) (lf 1080987063388209180) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 9150666034429723279432) (lf 7852597349) (lf 7852597349)) (node (lf 9408965512754617893054) (lf 801732003874881574) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 6789194542823244169252) (lf 13221798021)) (node (lf 15771984011) (lf 1135023667417153620) (lf 15771984011) (lf 15771984011)) (node (lf 100949364644900102929465414) (lf 837761894768394280) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 14966636582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 3244399) (lf 8560226095687728234544) (lf 13892706443)) (node (lf 12416606373) (lf 9371783742546483036184) (lf 12416606373) (lf 12416606373)) (node (lf 1777863) (lf 14227767372) (lf 1777863) (lf 1777863)) (node (lf 1990771) (lf 114358336749576) (lf 1990771) (lf 1990771))) (node (node (lf 10671546515) (lf 1143997876692082712) (lf 10671546515) (lf 10671546515)) (node (lf 9224218816401005428890) (lf 15033171996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369941) (lf 7822320312737077985344) (lf 8389369941) (lf 8389369941)) (node (lf 1121531562716496056) (lf 792721504877281294) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 319523) (lf 16107462768) (lf 319523) (lf 319523)) (node (lf 954873085387358340) (lf 9297915704756752678942) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547813) (lf 1144052852273938508) (lf 16443547813) (lf 16443547813)) (node (lf 3293449) (lf 11409817642) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205143286557491204) (lf 3391821) (lf 114360215797796) (lf 9740205143286557491204)) (node (lf 11879669903) (lf 10200776728) (lf 11879669903) (lf 11879669903)) (node (lf 53331750395977) (lf 8265042157312772997160) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856897103) (lf 1827004) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14027202703) (lf 3375481) (lf 1044939579771912254) (lf 14027202703)) (node (lf 16443023509) (lf 9371846792941266337816) (lf 16443023509) (lf 16443023509)) (node (lf 5973385241) (lf 139652204838996) (lf 5973385241) (lf 5973385241)) (node (lf 13724918087124272316500) (lf 1062937482385784844) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7969714099905612644488) (lf 136352529055772) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953575583) (lf 927847081589604380) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 9150512907644345892928) (lf 1843297) (lf 1843297)) (node (lf 17114816699) (lf 828750302298963988) (lf 17114816699) (lf 17114816699))) (node (node (lf 15503532199) (lf 900827140340645946) (lf 15503532199) (lf 15503532199)) (node (lf 57729259986953) (lf 7600896314765679738910) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 9298276037806919712880) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473689) (lf 1098976176351641650) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1062957274937262148) (lf 1204359)) (node (lf 31339370061833) (lf 1080969474624847936) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262138234951729288) (lf 9371846796239801221150) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 1004392886386851854) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885787659) (lf 3408215) (lf 96768432144426) (lf 2885787659)) (node (lf 1071953479747289230) (lf 8855148807692109463576) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1745107) (lf 105565599039546) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 828750301493657608) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 129755123646526) (lf 7748434236364146507923)) (node (lf 106115288604825) (lf 9298275989428408090648) (lf 106115288604825) (lf 106115288604825)) (node (lf 761883) (lf 7600959380553625829434) (lf 761883) (lf 761883)) (node (lf 8523817079) (lf 846773496364531724) (lf 8523817079) (lf 8523817079))) (node (node (lf 1279072873654468628) (lf 864783498371137576) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115557171361) (lf 139646433067036) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876131) (lf 1144024264971223112) (lf 1876131) (lf 1876131)) (node (lf 2089087) (lf 792723705108496420) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 16375873652) (lf 2483200005)) (node (lf 128105521160357) (lf 116559171977292) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947140) (lf 9298275992726942973982) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742795) (lf 1310803) (lf 7315742795) (lf 7315742795))) (node (node (lf 1946263557) (lf 3539297) (lf 8707691961886615994416) (lf 1946263557)) (node (lf 12953460905) (lf 136349643374616) (lf 12953460905) (lf 12953460905)) (node (lf 974937) (lf 136352327729216) (lf 974937) (lf 974937)) (node (lf 132507192107217) (lf 91268592222216) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295441557) (lf 900827138058944536) (lf 134156257230956) (lf 14295441557)) (node (lf 103916399648939) (lf 900812289282998300) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056403) (lf 8855392020763685584954) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164280) (lf 104463000387596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805829785) (lf 622659) (lf 10805829785) (lf 10805829785)) (node (lf 46734412161093) (lf 1117024657037197340) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 9372081006510169096264) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 1062940782262845478) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 96768029491236) (lf 1543626759)) (node (lf 7315267627) (lf 1080987068958376032) (lf 7315267627) (lf 7315267627)) (node (lf 8781650092566125297862) (lf 7379562412976084877352) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194637) (lf 14161362986) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892837519) (lf 3441009) (lf 127555160834096) (lf 13892837519)) (node (lf 16443220147) (lf 7822284261949826400280) (lf 16443220147) (lf 16443220147)) (node (lf 2023635) (lf 16912449612) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 846758103201513484) (lf 16443662515) (lf 16443662515))) (node (node (lf 13745439023113) (lf 1335324) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091067) (lf 17046683676) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 9298059838636526469184) (lf 8389369885) (lf 8389369885)) (node (lf 8389615723) (lf 846766899428884494) (lf 8389615723) (lf 8389615723))) (node (node (lf 1368227) (lf 16644333688) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 109961766567966) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 8855446074954330406990) (lf 7047274567) (lf 7047274567)) (node (lf 3162383) (lf 855780696961564720) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205152083657170948) (lf 3539277) (lf 846770199574429734) (lf 9740205152083657170948)) (node (lf 16040468647) (lf 83567984214040) (lf 16040468647) (lf 16040468647)) (node (lf 12396644407632502292552) (lf 1008898681950797864) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 13503584177088541573222) (lf 1099000917779185732) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11879587981) (lf 3473785) (lf 1062957276816310340) (lf 11879587981)) (node (lf 1098979476094877844) (lf 1080947480969445400) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8120901705) (lf 139653010145376) (lf 8120901705) (lf 8120901705)) (node (lf 16712114419) (lf 6493992581253686394892) (lf 16712114419) (lf 16712114419))) (node (node (lf 7969822190145161560200) (lf 10940039198) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325179) (lf 1135012667535654940) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457348688) (lf 8855392024062220468288) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347548) (lf 1044923084413141012) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 26940786663461) (lf 927843788759089210) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 9150422816960100646942) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 1826899) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 936849888300892216) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335435) (lf 3326247) (lf 1062963872007028816) (lf 1335435)) (node (lf 97318121824421) (lf 1144021520621748288) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302231115) (lf 7822347315643144585246) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 1004407180038225934) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722763) (lf 3359067) (lf 882808892466692138) (lf 9597722763)) (node (lf 1450033) (lf 92369177608216) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 116560715481146) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 1062937482117349384) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944596496389) (lf 107212584484888) (lf 114362363281476) (lf 15944596496389)) (node (lf 1116998273120665752) (lf 837756396002066460) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1007691) (lf 9150485882748046737466) (lf 1007691) (lf 1007691)) (node (lf 13798732086666477846630) (lf 8707664920497642422284) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 1302559) (lf 954870334661230632) (lf 1302559) (lf 1302559)) (node (lf 869299194305118384) (lf 1117005965339246620) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 9150512912042392404040) (lf 1892515) (lf 1892515)) (node (lf 14093884496544902398014) (lf 855774099891798052) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 136352529055820) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939107644646129676) (lf 109962437656616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 1004399484933111844) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3260771) (lf 1044938479454978096) (lf 1171471)) (node (lf 1466419) (lf 7379535382582227583000) (lf 1466419) (lf 1466419)) (node (lf 679959) (lf 113263120072776) (lf 679959) (lf 679959)) (node (lf 132507057856689) (lf 8560117987306438590472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1677910035) (lf 1008913529116033048) (lf 1677910035) (lf 1677910035)) (node (lf 105015911276699) (lf 1080956277062172700) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056347) (lf 9150666026733141884986) (lf 2056347) (lf 2056347)) (node (lf 13872496542763149099064) (lf 127552744914956) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15100813471) (lf 14228414548) (lf 15100813471) (lf 15100813471)) (node (lf 97926090784102505085681668) (lf 1144050653250650140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 1144030862041055308) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 801734202898137130) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 101166076067876) (lf 11208417415)) (node (lf 3288637453) (lf 1135030259721961539) (lf 3288637453) (lf 3288637453)) (node (lf 8781650092016033906830) (lf 8265006128515753967656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399416036) (lf 1004407182319927344) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10805698701) (lf 3178869) (lf 1044938479991849016) (lf 10805698701)) (node (lf 12685090965) (lf 9298023787849274884120) (lf 12685090965) (lf 12685090965)) (node (lf 2023623) (lf 131955220676686) (lf 2023623) (lf 2023623)) (node (lf 68727597867123) (lf 792721504743063564) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10330573011789929414664) (lf 107215269134364) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244511) (lf 927843783054671900) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 1008911876090331200) (lf 794719) (lf 794719)) (node (lf 8523833403) (lf 882808890587643918) (lf 8523833403) (lf 8523833403))) (node (node (lf 10773348921001831055364) (lf 16912769148) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893181639) (lf 123155906297886) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 8855446078252865290324) (lf 16040927463) (lf 16040927463)) (node (lf 3326223) (lf 1071953479075741744) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92919001325703) (lf 3457359) (lf 96768163708966) (lf 92919001325703)) (node (lf 12819194023) (lf 1080947480969052184) (lf 12819194023) (lf 12819194023)) (node (lf 14027448521) (lf 8855364989270316662824) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735783) (lf 15570108499) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14027071625) (lf 3219847) (lf 1071971073140834384) (lf 14027071625)) (node (lf 35737953443865) (lf 8265069170114444247064) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 138555109113976) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028069) (lf 7231862344203410636812) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946378251) (lf 107212987531294) (lf 1946378251) (lf 1946378251)) (node (lf 1581121) (lf 954873077803057180) (lf 1581121) (lf 1581121)) (node (lf 8302034753247350751392) (lf 8855446067257749012544) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14020088513050675347548) (lf 846773496901402644) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31339370061863) (lf 1080971125435793466) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485877768) (lf 864777994974527518) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820840) (lf 1004407179635572744) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522845) (lf 12349341752) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 129754989854828) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1144021520219095098) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 9298023791147809767454) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 122606285062156) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11342651529) (lf 3375445) (lf 1044938478783889446) (lf 11342651529)) (node (lf 16040419471) (lf 86871619387416) (lf 16040419471) (lf 16040419471)) (node (lf 15101206729) (lf 8855446054063609479208) (lf 15101206729) (lf 15101206729)) (node (lf 140203773485263) (lf 7231754255613330292744) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 936845489046913160) (lf 3473789) (lf 15570796648) (lf 936845489046913160)) (node (lf 1405189058262794264) (lf 9150539907251877609496) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101272217) (lf 7600923351756606799930) (lf 15101272217) (lf 15101272217)) (node (lf 139104664461525) (lf 6567806579146423091212) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12550660251) (lf 1116979577060089886) (lf 12550660251) (lf 12550660251)) (node (lf 1441187619047669808) (lf 1144024264971190300) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 9298276011418640646208) (lf 876645) (lf 876645)) (node (lf 139104664527037) (lf 1062952876085444628) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 872488965) (lf 3178801) (lf 1099005863165591656) (lf 872488965)) (node (lf 128104984289447) (lf 1080973874818842696) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388921925) (lf 8855392005370522796062) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579048063144) (lf 122606687879206) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476885643) (lf 3318163) (lf 12617859114) (lf 11476885643)) (node (lf 1369155863667154984) (lf 105563317338136) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 9003002018649834406084) (lf 139650460008506) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129454063665) (lf 846766899026231304) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981044251920580612) (lf 10201096216) (lf 127557308317776) (lf 10182981044251920580612)) (node (lf 11585104751532957909034) (lf 1008893184392282140) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810643) (lf 1116994970222952506) (lf 1810643) (lf 1810643)) (node (lf 17114783975) (lf 1044938477039058956) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282395) (lf 13087752250) (lf 105014166282395) (lf 105014166282395)) (node (lf 1597507) (lf 1117009263874179100) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 9298113886230101524552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148555360443547838) (lf 11007164452) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 7010528450110397169700) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 1008922877850550356) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 61028331806735) (lf 136350717116456) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 14966620196) (lf 16040943787) (lf 16040943787))) (node (node (lf 1216014782356905990) (lf 3309929) (lf 104465416306736) (lf 1216014782356905990)) (node (lf 16308986035) (lf 8855274908481676066840) (lf 16308986035) (lf 16308986035)) (node (lf 103367511432038938879508502) (lf 138551887888456) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919390896) (lf 1044938476770623496) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268893331) (lf 1134996726496591896) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 622620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402717) (lf 9372080998813587701818) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 738678309348737038) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15101075617) (lf 15033172035) (lf 15101075617) (lf 15101075617)) (node (lf 117111478853765) (lf 7822176178857304195102) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 1144046255204073548) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 1044928582776586282) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852209157) (lf 3490121) (lf 1071960076413943844) (lf 40133852209157)) (node (lf 1351139265060569100) (lf 1144046259834699888) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 53331750412361) (lf 900812289551695912) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554573168868) (lf 122608298721342) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 14026924169) (lf 3342709) (lf 129754720993336) (lf 14026924169)) (node (lf 12684927125) (lf 8855337958876459368472) (lf 12684927125) (lf 12684927125)) (node (lf 6510288981) (lf 131955623329876) (lf 6510288981) (lf 6510288981)) (node (lf 66528306045013) (lf 882793497290637324) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 101715094446217) (lf 123156241842204) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575611) (lf 1144016568389681180) (lf 12953575611) (lf 12953575611)) (node (lf 1827023) (lf 7822347334334842257472) (lf 1827023) (lf 1827023)) (node (lf 16980598971) (lf 765699907515662356) (lf 16980598971) (lf 16980598971))) (node (node (lf 10847144904496058220550) (lf 17047249022) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 7084387480700872769566) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 9372081013107238862932) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 936846589766008882) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 12751994942) (lf 1335429)) (node (lf 31338833158153) (lf 107215269232704) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769540) (lf 8855337962174994251806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 116011094343692) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454317793297612932) (lf 3490133) (lf 6789194546121779052586) (lf 7379454317793297612932)) (node (lf 16040583311) (lf 711652309108768792) (lf 16040583311) (lf 16040583311)) (node (lf 696403) (lf 9298239969427482083368) (lf 696403) (lf 696403)) (node (lf 17114718415) (lf 747685508200841224) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 3383707) (lf 15973449838) (lf 1543675923)) (node (lf 12416524441) (lf 9371954879332323426328) (lf 12416524441) (lf 12416524441)) (node (lf 9150593986187708924056) (lf 9150449853951027707962) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9298276040563618513108) (lf 8707628891700623392780) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15944730714125) (lf 11275624488) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 131948912148508) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925349) (lf 1008916274136842312) (lf 1925349) (lf 1925349)) (node (lf 1139548160517701820) (lf 130851816718356) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1409392645) (lf 3162419) (lf 15839002732) (lf 1409392645)) (node (lf 97318121808009) (lf 1144024267454660680) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388872717) (lf 9371954882630858309662) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052578913616040) (lf 122608298491966) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1946263563) (lf 3473761) (lf 129753781469226) (lf 1946263563)) (node (lf 1581233) (lf 116558433779736) (lf 1581233) (lf 1581233)) (node (lf 9003002017000365523092) (lf 116561118134336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488242360368) (lf 6494001586253917896712) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14295408787) (lf 837753098071392280) (lf 130857453863016) (lf 14295408787)) (node (lf 94905178124557991190806554) (lf 1144001175226662940) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056415) (lf 8265069188806141919290) (lf 2056415) (lf 2056415)) (node (lf 66528440393785) (lf 12617613324) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8191210140627843104910) (lf 13422362691) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 1117015860944044060) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 9298239987019668127816) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 828753601639153702) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3506497) (lf 846773497975144484) (lf 7231862348606289805445)) (node (lf 1053944578863022218) (lf 1144030862041055267) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100948774286038799349235726) (lf 7822257249148155150376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 792726998475997226) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 3285391) (lf 114361021104176) (lf 10671480967)) (node (lf 12416606357) (lf 7379562404179991855128) (lf 12416606357) (lf 12416606357)) (node (lf 2023641) (lf 15033172044) (lf 2023641) (lf 2023641)) (node (lf 8255348851) (lf 8707908112678497615880) (lf 8255348851) (lf 8255348851))) (node (node (lf 10671546503) (lf 1144021517937393688) (lf 10671546503) (lf 10671546503)) (node (lf 9224227823600260169882) (lf 16107044892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 8265042170506912530496) (lf 6241820701) (lf 6241820701)) (node (lf 1121530463204868280) (lf 828750301896310798) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 352291) (lf 16107044931) (lf 352291) (lf 352291)) (node (lf 1026930679425286276) (lf 9371702681051725103134) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 8855392031758801862734) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 801737501433020464) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205152082650513412) (lf 3440973) (lf 8707908128071660404772) (lf 9740205152082650513412)) (node (lf 16040468651) (lf 837753097467166744) (lf 16040468651) (lf 16040468651)) (node (lf 62127843418185) (lf 8855337967672552390696) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574799) (lf 1062972120357503038) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805682313) (lf 3408249) (lf 12752224318) (lf 10805682313)) (node (lf 846777896962130068) (lf 927825091357147160) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 6510288969) (lf 131956428636256) (lf 6510288969) (lf 6510288969)) (node (lf 13724936101522781798484) (lf 1098966279404814348) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7969822190145161576596) (lf 138549404860444) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114341567) (lf 954868679756480540) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 9298086860234290741312) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16846315707) (lf 103364831641620) (lf 16846315707) (lf 16846315707))) (node (node (lf 15503515783) (lf 102259682132003) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874309) (lf 7822257243650597011486) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273269289) (lf 9372063014101892137072) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490073) (lf 11946688562) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1098986071956291652) (lf 1335431)) (node (lf 57728186064937) (lf 1080971125838446656) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443769480) (lf 1080950779504328734) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 1004396184921784334) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5033271307) (lf 3424599) (lf 846774597889441834) (lf 5033271307)) (node (lf 1071961176731369614) (lf 9150296712871999160344) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728707) (lf 109963645616186) (lf 1728707) (lf 1728707)) (node (lf 62129856946257) (lf 103364831543304) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 3506559) (lf 134153170223166) (lf 1220629)) (node (lf 136902151184553) (lf 9372062965723380514840) (lf 136902151184553) (lf 136902151184553)) (node (lf 680011) (lf 7822320309438543102010) (lf 680011) (lf 680011)) (node (lf 8121147495) (lf 8707655913298387664908) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279072873654468620) (lf 878307491728326696) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115557105825) (lf 954876376337989660) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925351) (lf 7822347338732888768584) (lf 1925351) (lf 1925351)) (node (lf 69827243729007) (lf 801730904363253796) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 6494001601647080685604) (lf 4630683653)) (node (lf 128104447385737) (lf 116561319460940) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 9372080983420424912926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255299691) (lf 1826976) (lf 8255299691) (lf 8255299691))) (node (node (lf 5167620109) (lf 3162467) (lf 101166881374256) (lf 5167620109)) (node (lf 132504104607913) (lf 138548666662936) (lf 132504104607913) (lf 132504104607913)) (node (lf 729111) (lf 138551351017536) (lf 729111) (lf 729111)) (node (lf 132507192107185) (lf 846773496096096264) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295408773) (lf 107212584878104) (lf 14295408773) (lf 14295408773)) (node (lf 103916399583387) (lf 92364077334556) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728667) (lf 8855446063959214129210) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466033208) (lf 7674728317161321299980) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 106113677910169) (lf 1597516) (lf 106113677910169) (lf 106113677910169)) (node (lf 46734143692805) (lf 1135039055815114780) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852564549) (lf 1008919572671742028) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 1098969579281874982) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 846774597486788644) (lf 2617368583)) (node (lf 2885984269) (lf 1117015865977405536) (lf 2885984269) (lf 2885984269)) (node (lf 8191291231262545068174) (lf 864783492532666408) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501005) (lf 14966669354) (lf 8389501005) (lf 8389501005))) (node (node (lf 1695887) (lf 3457393) (lf 129754184122416) (lf 1695887)) (node (lf 12013838485) (lf 8265006119719660945432) (lf 12013838485) (lf 12013838485)) (node (lf 1728663) (lf 17046683724) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 738678309214519308) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301653) (lf 1597468) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980123837) (lf 864793387331960860) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 9371846814931498893376) (lf 15101305045) (lf 15101305045)) (node (lf 8389615675) (lf 846767998940528654) (lf 8389615675) (lf 8389615675))) (node (node (lf 1400995) (lf 16643981379) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 10603823134) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 9298167932724164952142) (lf 7047274535) (lf 7047274535)) (node (lf 3211535) (lf 936845490254381104) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10268778631) (lf 3359055) (lf 6789194543922755797030) (lf 10268778631)) (node (lf 12819243151) (lf 927825091356753944) (lf 12819243151) (lf 12819243151)) (node (lf 12396716465226540220488) (lf 1080956277062467624) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13503521126143666995278) (lf 13154017348) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14027071629) (lf 3506553) (lf 13154877508) (lf 14027071629)) (node (lf 1098981675118133396) (lf 1116976278525280280) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 5973286937) (lf 136355548954736) (lf 5973286937) (lf 5973286937)) (node (lf 139104664576213) (lf 6567779557548658819084) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269787) (lf 13087522846) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 1144019866924613660) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457315920) (lf 9150539929242110165056) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1711436586065756268) (lf 1062937482922655764) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 31338833174565) (lf 954870335869190202) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877828) (lf 9297996769550045495326) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 1004392885984198664) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440925) (lf 1044936279357980728) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597579) (lf 3162411) (lf 1098992669026058320) (lf 1597579)) (node (lf 101716168335525) (lf 109964249628744) (lf 101716168335525) (lf 101716168335525)) (node (lf 7181295691) (lf 8855364983772758523934) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803241) (lf 9530138638) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403029131) (lf 3391835) (lf 936852087995236394) (lf 10403029131)) (node (lf 4362477609) (lf 7379454317788934766616) (lf 4362477609) (lf 4362477609)) (node (lf 64327135043605) (lf 123157785346106) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 1098966279136378888) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190542357) (lf 734173610880778264) (lf 127556503011396) (lf 46731190542357)) (node (lf 1531963) (lf 864777994168942620) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 9298059835337991585850) (lf 614427) (lf 614427)) (node (lf 16712130803) (lf 8707691942095406694412) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960965571011592206) (lf 1008898686447255592) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 869299194305118368) (lf 1135020364117164060) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990891) (lf 9298086864632337252424) (lf 1990891) (lf 1990891)) (node (lf 14093884496544365527102) (lf 1044925284241702948) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 91270471270436) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 138551552344140) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114897932) (lf 11274911784) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 1004403882979688484) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794827) (lf 3309923) (lf 1062952877964492848) (lf 43432789794827)) (node (lf 1378133375235407890) (lf 837753098675372056) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 778263) (lf 116561655005256) (lf 778263) (lf 778263)) (node (lf 132507057660081) (lf 101164197019656) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080579607) (lf 1080947480969109528) (lf 2080579607) (lf 2080579607)) (node (lf 105015911211163) (lf 1144006672784883740) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956932425629850) (lf 9298239979323086733370) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775456441) (lf 129751768203276) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 123708011454623) (lf 14227767363) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 1144052852273938460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1080987063388209228) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 828755800662409258) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 882808892064038948) (lf 13356032135)) (node (lf 7315267621) (lf 1135030264486920288) (lf 7315267621) (lf 7315267621)) (node (lf 1712209) (lf 8855301938875533361192) (lf 1712209) (lf 1712209)) (node (lf 1135039063399416036) (lf 14966718512) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11879440525) (lf 3195253) (lf 12617973816) (lf 11879440525)) (node (lf 16443220153) (lf 9371810764144247308312) (lf 16443220153) (lf 16443220153)) (node (lf 1630359) (lf 136353267253326) (lf 1630359) (lf 1630359)) (node (lf 66528306159701) (lf 801728703997820940) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10330573028832560988180) (lf 109964249595932) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956091) (lf 1008908577555300380) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 1080969471202000960) (lf 778319) (lf 778319)) (node (lf 8255332411) (lf 1044938477173276686) (lf 8255332411) (lf 8255332411))) (node (node (lf 11342749829) (lf 16912449603) (lf 11342749829) (lf 11342749829)) (node (lf 15503794375) (lf 131951999451166) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 9150593983432754987092) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 1098975076840013872) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110512261111943) (lf 3490127) (lf 8560118003799113007142) (lf 110512261111943)) (node (lf 11476983951) (lf 1116976278524887064) (lf 11476983951) (lf 11476983951)) (node (lf 132506252353743) (lf 8265096200508301541416) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 15571083368) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027202697) (lf 3375485) (lf 13960183888) (lf 14027202697)) (node (lf 66524816023593) (lf 9150512885654113337368) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 139654620758136) (lf 16711885013) (lf 16711885013)) (node (lf 139104933028053) (lf 8707601870102859120652) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3959660571) (lf 954870333990141982) (lf 3959660571) (lf 3959660571)) (node (lf 35738356228145) (lf 1008916274136809500) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976714764448) (lf 9371954901322555981888) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1711436585663037532) (lf 8560081965106489327636) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 26940786663433) (lf 1116994973108994106) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485861384) (lf 7822284265248361283614) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807456308923179341512744) (lf 14966390792) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359007) (lf 104466222415934) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p38520 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a862b284850a0615ea428c85310a14a7e48a887d91b221f294ec11f0dca47c294dc7610f4d4a66385855b0f194a5e08f815ea52b0c2c0b5529386ae0c2c1d2529189e215242b9528f8f3a48442b9528d8916160289dc56b06ee44ea255c13509554a2e27a92898be61cea2b7c4ef08e615ba943c48308b54a1626083fca507184494085a6a4cb0d4c93252818cb21d943c451eb82f21d4c1b191c3832a470c8f5527f8ad60da489d527d8ab612aa93dc549241548b6423884f121e22cc3ff88b1245a06828d3c495234d49e6905813f116a0684404c853101149de29e878ca4eb1524279920b02be49ce456927191e61faa937c651226949b6391871f0b4d49ae48791eaa4d3240c480877aa4cf1564932c7670f19498e423884f121e22cc3ff88b1034214542b95261a39a06828e4d1c91219238647488e0a4bf15ac1b9913aa48715842a49242a4bb0dcc8e0525b8ad20dc40d6853d0f4d487e90f87fea4b31dac3b485a6a4af006c05d525589321da436c5179892a45e2929c5690eda0ddc3d6525181aa115a927c495095549360568196a497065c0568102a49312542535247916622c2922c63d0d6646c2921c4f3242a15ca920c17f032948fe0ca87e9a3aa1fa291ec179027e47140d0523ba28a057a91cc13f23fd48de2b483790d061eaa1f0c14f07c2138a91ac56906f21e9a919c5590f19476630891d8a4631ffc487922f908e0e12473c5dd0b7a239a916c4b70ae548ae344868d0b4d48a637a87030b4d489e34187a4a44b047c8f1c48f23c5488e3ab87788cfb19e433e85a6a44314340b7521d8ac2487290fc90f115147ae2b091eaa43b15cc454890f23d71ffc48691eaa40b158490251ed8aaa47b290dc90911661fec0ca5219830a03240d551f189da123c8f85217a26e48561c188b11166213a909c5090c3a1d32908c8a9241f243c486520d915244da8f6c36123d9482e2798572a4131e74486890f240f211c1c152058a8e471c8f98901096a240c4558572a3cb15948f2520387ba105a900c903120147fe2b1835d030206828fec8ab226d47ee1ff8889911247e64818860a3ef1de48a89136a3bf143418c91de911723cc44551f58a9e123c27384a50c0a44da8f9c5610ea6471c3ce8901120624428f8c4a502be47be44489030fd147b62b08753238e24044818801122247ae0d084c50f3947a61ba87a6a3cf1db4390856906d61e9a8f2c50523a5478e25291e1911623cc3fb8194a3bf06dc0a4816ea3bb17743d251db8ef215cc8a8d1511201476639085690c0e169c3b586790f49475e37986fd0b4d201e4598806a3ab240c3fa51d38ab215fa8e8c737239f22c445988f6a39b0e0c8e5c7ff2393243c42351c78ea61de28e2c1950ffe470e48787f2a383052489d46678aca199a8dfc721237b1c1427f8748a3770c0427c8160902b01bc2f3c81511f61f1a02fc1d50bce017a8dcc043017546de47b88b30fdd46d63f8880aa36716f431351b18b7a19828d6c1d7235946be32191ad8142093a8d5c0a70a7d46a635e85bd0bc6089c3134579899a133c2bc480f8fc6233c40751a78aae12aa8d2c5090c461d2a8d1c5e1082146861d484330785467e75480ba90bb229c42e519d8752127c1e0519b893e049a473c6b30c51017e02f81f08f831bac3a7c7c111cd1d1e3a384cf0e9d231647488c4a33318f432f51978316062401247d191fa1f423d7c7af000d46560c483488f671ecc00348df91be23f44615185a30a0a9a8c9c3a90b6e127c1e148e589fa12aa417c7df0fe323ec41747c582c21ef63e287f082531bbc09487938f7a23923c5c78b0a561e4a1e9c3ad07a546462ee8628a31f0ea41e186ef231b216c471c8cf11c5462e08886d10f63074442a87b1105e0b028c4c8fb1029461e31f86410a7d461640a88fb104d460e08882bea3031e1c32f517f905e23ec41b517d875a01342e783cea2f70eb402685cf07a145e627f84ac83cb175c0e681e48fcb049c3dec7bd0fc9207e47d881e8833190c330400583a2081420c800505811f4e3e9885991d221628bbc1d3009a173c0f148bb8c9602a412747b78f6e22ec2c546678aae13ec2be46638cc6163c33341e7839e015c0f35175921e1ffa8b9c5c10c4945c62e38788a2df0bfc1808a9ca2db0c0c553512588de17cc892516b80a610628b4c7150e760e1c47888f3109515e62b285790f4a14e422a516791ea459646c8864a2c7159428184870af918be5468a950be62a5a316c62f0b1a18b2755c20103ea3aaa8a5c5650a0a15fa204c56722950cf6204840109c502ae36b81d905920cec19e80aa8ee31dc43b785a6a2c3061401244198bae07a2209c419099a104a8afc50b02e1457628581728c0b22ac301c9031111161630285850c05456e0c280aaa2b3153c251819322af222c47987f6a2ab15240c9857122a71fd48a8c903115521fe20e84368f871f0c43f514f861e04d40b844bf898a12fc3ce514d8aca11e48a5c3dd08b545261ee856508f2115a8a3c76d0f5145163ff890f0fcd450e3ce9141900e22cc48b417582fe0ca20b5c17509a205aa440c337014e093a1a3c85711fa22021a2c3470a7a0d1289fc5d10c7219da89ec5bf0c4944ee0c381aca2731a6c34b9100a26f157427385430ae53bf6279856e9d53027c051853e9d0f3aa4018802b1d0d3aa677e80271d51) (ReplayFast.packedGroup 6 0x226e44e85229133227c29144c79136131a44bc897098d225644c84c68f7f225426340078f7e001a3dcc7b9000d1ed63da8006a75f1c5496dc75d03024b6a9d6c5d703d307340f4456f8aba15ba0d0c56303414eae27985718aba15c23d0c5610f4147762b491dca6d7142c9b553a98ec24bfa8e9c1c7256d464e2b491d2a28f00dc8c948818ad2451a1e5c3ad07950f461d683d08db3126436c449b83ae220208ac49b0229078e0e981e283e307540f845818aca16022bfc5650afd15f62b2857c8af715942bd44af892a12ba254c495095112b624a84ac884b0ec421243cd875a0f321e7c3ad079d115e2b384568b0715942c143e5875e0f92127c1d7049d11662b3845888ab159c22a445b8ace116a22ec56708b91eb62b487ac8f4b15a43d247a98ad21ea2164c1d9059106c62b581b0835715ac0d541ad8ad606b20d7c56b035d1e9e2b487a68f5715a43d552f18ec24bc292ac72524a946be0eb91ae9177075c45d52838e921d1c97b871f25054e9e284861d0e9506ce2b581b2a74b198c328902ea747107421a4efd89e615740b092731df94e86284939f8c3a1d128eec72723b9129e2fc84a6a73b1964952539b8ace0f742715399907e200290cc56b24314e5e2aa936ea72b15549205393921221ce4598872a723223c48451f9a3f221b29b7c179032949ee33486a8a4171c8443251e98ea615543bc51db8aba476a47ac721062622c63a4874d0dea4762432c5690eda47a23f7c88907ed1fae2ae920b116222b445988f311ee1fac9b747ed8aba49ea253c49500d213e418188f5098a13040b087ed0fde2364459886511ee0fec39e83b30db6129a067d2b50e71032606480cf00494b2627c855525914dbe27c830300d217e49b7513b829244ea2b9c55d0ae546de3ab92ac91eb125427c83030bf246dc39d84c311ea23dc46c88b310ca1fbc1fd815b0766045c25451b789f20c0c03485f902c246dc39d538f863a3ff29c6c1b902dd47062b281b923814e2e38a87530aaa240627586e50e6e23bc48189010ef14e264778732a70f158c09f81a0a70b153c08f924091af15a4425884d11e6236447888d70e761abc38886690f494e0e2fc938188ce4cb29bfc7010e914df608b924ea6f7045c0b7537986ba498425b87fea6ef47241c053758eca1d8c2d3486391e6218a251c48f023e49048ab84a2a62b4c543a3536d8cb64db2429c8b524821ff642987fca6e7153c08f815b0fd249029b8c55925194dbe99b8160a6db19642d3536b829206d4044816ca6d3156495053138ec24c4a9b3c761244d4d963b09346a6c70b7c175816ea58b15843ae92c4a6c31cec476890d921e1584486879ca6bf15948e953478ad21a0c9a352278ad2489a418c8e910614d768e7873aa6b71d849acc5690e42489a9abc5490eba4d560bf8363243b48749a9c4b7096a450a9a8c701269f0c4c3a3534d829215ac29680d303554a362b281bd25194d2e2b486810f4a137406b9286a69313c43ae8363243949462b583dd08fa4942255c50109554d1e1bc87a8a68b15ac296837903594d0e24784a2a68315ac2ac8507037215fa99fc56b06b6034c0d843c5894e0f14330533da6060e22979c16125e61faa99dc565091615ea99cc54f023e47c2961c56325851ffe2b18387108e212c48788f30ffe23c40d09337898a1cea99ad1d510914cce31e92a4a6630ed488f532f8a9e4b9a996c3d707f94cae0e19162a653045c93ec4ff24f9478e2a791e2a64f074c17853258e421d22991c3b507ed4c46178931105e51eee00388a70f754c5e3b39316a64315240bc92798ac649e2255c70b09554c7e2de85a6a63b04fc0af531985664c6298dc08926331224085531786ea4bfa98ac6b30f151fd645589030fea065a989c35b25fd4c4602481e2a61f0d54806530d8a160224086810b013a02ec023804308224c2e26f816ca61323c4979c8f325e5452606b9148a5fb1cec33792fd11e9223e459888ea60f18b48144877921e21da0b1c76706aa1c043c6415b82c612dc0ad525d8aca06e492e52ff8ad24bfa982c5210a260652981c15f24e2212a93ec49524f94c064288388a5ff1a0c3d452fd8d5e4bee46c88d6a5f313442708748a5ef1c8c3038744a5eb138c3a2861d07c94bce4258388a5e315a439087a691cb12542ad870b11c94bbe08b8177032949f637f927ca52f13b494b44ab892a156c25552ed829215ac0da81ab02e605bc064812b25654bae45888b3109e0e22974c13f24c14b9e08f8194a4c3158c93052e5892a12aa971d1c725c31cdc96ad2d51201472e1ae813f0706472c8ff52dfa402212296ec75d25b70d8c8a1c56122854b6695a8736a413158490452c9891e047c96452d785620e72947c55d0a8e1d4c94750098cde402296ac90311dd4b4e3fd88b312114b462a7811f027e47c2942d2850e65450e8a181a0a59f14040b7529b8ad24a6a966c52b0a5a0d22965c48f25931b9425252c78aaa13e43729224a58b1c541af9208a58706848e58386a58317cc3289022a57f47241c252bd822e065295dc9030fea065295cc08922b94ade2b2928ca56b180c47752b3810201dc01252b185760e92957c71523e54ab62ae84f10a8e476a41fc903107d4aae24783b509414aa64778736a54f1a249524893921e224c26352a58e4a1c9c2d352a38f1a1e3c31e85c50cc1)) (q (ReplayFast.packedGroup 6 0x14faa71c6e5255953861848240a9bf1a0c3d554dd914e001aa6dc6831101536615894d786ce0e72a6ac5430ae1534e3408454a5471d841c7839525461ea2a68c5eb0d5d533e13a839ca99b0ed487854cb86de1a3c3d554c98f4e1eac992874d0ed61da42ee85bf0b4d531e0c083630eba4872a62c78f0b8a4a6c99987a8a987171431e85a6a983228c42e83bea97f0c0c2fa873ca97b188c3a654bb85520e72a25c181289552e60f185e3001207c2a5bc20b216d204e42f88129f03432c24f8f808d17187c3a346878d161a1c2d354b58b8e0f3aa59c5f309ea1c542b0841d07ae19bc226887b10fa524c48a851908a552c60bc81a0a95f23fc3ba53e989424fa421f54ad8a9621fc9f484a0a95721cc48b54a9a4021efaa53c89b10d552963ab889aa84b21ec4899424a92722e443188970e760ff409d82fb2925225644a88f6a947225c48954a18b960f2aa4fc4eb0dca478aa4ed1530ae5526e47b9499a48e15caa4bc65b079d52563b687aca927018c0b9549187ba1152a47c51d0875523645c8863277550fe328943f0869522e48492470ae94e7632d939ca913107444d5487899e13840b65485808e0f32a41c4e102dd520630f9350a8ff0f5c9d9547d8a1a187c18d874ca7cf150c273846d076a4f9a9f6d3ed094951ee3b383550f2118d631a889aa8f31c843a65477918217f2458c721116151d634288d0a8e7487c2b85471810e05aaa37c76128db1c843d2546b899a137c0b854698c32169aa33c13b033d51962e783d2a8c713840b9546190fa22baa2fc14902e5517623193b2a8b70d6c3d354598cd21eb2a2bc68d0d12475aa2ac63d0cc1514e1d986db249149ce93993b0a8a3137422e51fb876a152c8fd9342a89f4b64252544d8cd2114aa25c363270d512602383cea88f4e443ba54458d0a115294fc44d253e114aa21c4e103594f0e9e184a4a883218c1fc543f8a3a1dd2a09c4f70db612bc1d983ff28260fe2a1ec8710ff148d63b09234a877188c30c83cea8731d4ca15c715285550de38283110e9150d61bc94338eda1e9aa18c87d100950be3a98452a85b131439b542b8cde114aa14c5eb0829509e8f7815aa84b1134a11c51d08a55086290879ca83f09241a5516b89f645aaa0ec51f0879506e3a994198e2a114aa0bc187036550562df913d0b321c3a444c8890941504e261873102c1504624f8732a81f1d74a06c7150f394df636d937ca8170f7422b5409a5ee4dd43c654078e2a4a3aa02c5fd11432284461540380820f32a00c2b901161884086810b0826011c04ec09d01754ffe2828582a7fb14142bd53fb81ae11629fcc0d702154fde09f8179033d4fd63428458a7e71d4c3ba46058c0a12829f8c5490ae605e44549175033d4fbe9088572a7db180c4558572a7d70ed49a1843527d321c444653e7a686180c9f2c8ab0ae11fbe2a583b50fde4d0a3e1c44d0d521f0c46d51f987ee47e421a53e38e2a4f863a9879ca7bf0de497853498a12188c9a48414a7bb24143bc53db8bd61d2a9ecc70b095d4f5e2e583cea56b4ad425052a989da1b942a684a523e2180c26292a8a7ab15c430284a4a7a7053408a53d1895e45f417c523d8aa6047c94b83b524794f3e3dd88a2898f1cbc26353cd8b820f3a9e5c69508994f2693888b909f24cdc94b53c78aaa488a9e2c31f06b14f0e8f7815ca783028405d53bba7761cca9dbc8b9276e4ee41d986db095d1f7e3d787dea77f191c12753bda39e15da9ddc4c107ed4ee62f9873ca76f218c45c85f307ee130439d53b58ec21e929d9c41d08994ec62a493aaa69313743a5529190ee1132943d249249e04dc1e75275886a14743bd526380960f3a91ed1ef268548b628f8194a44b19bc22651f78b820f2a38ec1e103be0f4a2c5c71d0b1547ae1ee840ea34349cc3f6403d807a0104254518f85663f5a8c1c117095945b62e285c70e8a1374207516b8aae15ea8acc4650ca2455621a844d10ee21aa1e2c495078923d628688f4a29f151c8fb4eab8aaa47aa487c55d24e9240e2ae926291fb158c91e48fb8a9e4892479c55d245923c62db918e91d7123c8ac48e98aba455246cc181269102ae00d80aa91a3159c94348cf8aba4a421f0c56b07c1232e2da91a091930bfc8b648bf83fe3aaa45ec1d1230522ce103916a8f3f14048a741a38ac6068a2bbc55d0aed0b060e882c08587074416142bf83a20afa123c1cf048d0efe1d483be87830ea41e043bd87520ef21e1c3a90785113e2af844e894b123c25244a1891e12822bac55d0ae91e762b0879c833f158c0cf41a58ac606923cdc5610f3d114e2b0879a88a3157c229444d8abe11320eec55f08a1072e0e581dc913b22cc44e4895916622523fdc8b30ff5219e45988668f6b23a43da47cb91d21f2a41cc8e91071228647e88a08f6723f43d9485791fa215a3f0c8fd0fc1203647e880c90e32364438482591b2209244bc8f3112d22e647988f09133240c44c486d920621b2411c9031045226e487889a907b243c41e4845908a2342453c84511912216422888490bf211442f47db914e1f6a3e6c8a70f991c76467871c9087233c421483b919e20ea3f1c8cf0fc5229647d88a48f5f23ec3d748b791f6232a3eac8fb0fa91c76475871c8b1722f42c548a5916e162a451c8bf0b15228645c858a8a472294291489f9142148a44ec8a30a45) (q (ReplayFast.packedGroup 6 0x1d843d486790c7a0adc1ab9299057a4a6c39387090b920bdc1788309061600540f88991049e002c00d8138802b002400a81388cf30d5c3b0878f25e24a6c3d49299056e1e2c2ac82bd259a1c2433c46878612533a33cd5dd0db61c9c39284dd099e57b44c7899121121a1c33c82bb2ba223a4aa295eb0176007433e46878c4e1a1c32a8c4d1a4e17d484646879a4a34d45b089fd13f634f469b84eb016e1a1c698846327ca52b468d83b3082a103c07f80fd0741420e27884712a4d26468419074931f1c9c0f886892bc90ade3b08357057a4a6c3d495db056e1e3c3c592cd0e12577434495d9064523a617194bb03c50c8e4d289a725490ade1ab929b0e4e1d843d492f1056e57b4af742b78ec21ea431e8357057a0c8c18482b72bd21982191c7610f5218f415e83572536578c191839d05e21adc384866086474a6c3b087a92bb60af41ab92f1064609bc1a291072bb223a2191d29b25e257c4a62832311d357d461c4323a5361d843d495db0c7a578c1ab83a1298a264494c830b25e20c8cafb898f1882311c54e95f3273a13ac61f8b312546311405b811f0ab21a9c4748c42abef07ec100904e9323164c4c889a72bba07ec10083212081531618582fb0ec20d5c94c82bd06920d14966818703ae5312afac9a5134e328c9ce85f5194157ce1ab90c2abe30d5caf890bca98b1e34a6289770db6270449492d112ad57c61ab876107424a6c3d4863d2bc60af4831835704a209748508f272b6a4b348d755ef8d6646caaf6c309297557ae00f8011017557760eb86472bba093aaf4c1e10e120bc2af3ca570be62892af2c01700324a92af1c5c92ba2078aaf0c5c903c5033e17d830b132227444e089d9136e24a42fa854b019e047c4ab50838642420a521ca432bc2289c2388a1eabc311cc2368a3a9487295451284691485577e4c889d11e0e2762aeec01f25494f5627393d4856f0d5c15b83090739576e1ab90eeabb30c8485355d79e5e575612b90a6aba717cc883535d838a4d7a8e7d4f30c4d45c613190448e0f156c38391712491426682a8f0104c241ca82ccef1205e096c7e65043a39e1cea78ec207206d3c1e27885f526ba15ca77bcf071dee096412b8f1c9def416412d8ef69e0f426482182631e0d574600780112549066e2a980b7033106460c885150335177e2ef8728ab9f13c42b955cd8ab6196c3838788ab9715142b855c98a8a11c42b855c78092013425455c58cd22202ae1c0b7032d4ef61ad9320a51313c423993bd251154cea9988aaab83182c33f86c8ab7f151c2b855bd89f2057aaddc4fb0aae15faadcc51d089956de48a887d244952ae20e866f087652ac22955b5a7524a8aad9c52b0a5a0d2aad8c4890c42105aad7c423004956b622d845909be14ec0d955ab89fa105a409c813039556a62cb8624ab2b010c02384a88193565406451618b7a08f2064c0c92b2a06c40d7814f22c1569e06580d1004901e60418079004949ce9399296ab4b4964ad1c7a7254f4a9c3d455a189e615caacfc08b021555d60dd9574a9bb53742ff559d83760da41d053e5876a150c43f886d27c9566e0c381aeab33134426f8414ab2f1d6c3388452aa9f022caa75399a7320ca2acac183029a06b29f6c54327d9564e244810ca7a7060c9e955918e6e4b543bf558f827e243aac6c5ff00de562e3e688c6ab1322ac3f6558788c6561620e81dcab071d9c1a455818a721ea29f5c66f0f414896237841d07ae48929e5c46f083a4f2c9f5557f81a606baabec4810b012b8e27584f515c555ee1b383a0aaf304fc58d55778e2a2d52abac36d2ae7034c0d85443a88615fc26784d124b5225644a873aaae3140c2438416a88714b42958371288655be1b887a6aadb0db40d855138c9e544a96cc6e525b155ae34186c2aad3140c2438582819f13ac06784a4aacf047c7bd55658be640a2ab1c179270d558645c873aaabf19443ab877aaabb140c2428582aab719443bd5559876a406296cd2d90941555e1b787aaa7d3152c1da93e8aaab227448455538ed61eb2aa8c6570ef5553e31084890825553638a8d00aa9713442bf5545aa8a5534aa59090aa9b094412e8f0aaa97095c78a5545a09e5514822554984a2097c851554784b242faaa2c2531df154f6278953ca47704fc91d9386aa87012c1e955418a2615caa9fc7a1242215c2a9ec4eb09f22c12a9dc5e10bbe138aa9cc691052954de2a184a4aa6b377c58384f109f213d45724ddf89ce13b42748ae4960f2c1c2798ddeaa6721b421d54f38b7e53caa98d5110ae154be1da9342aa5b4e448e3552b8e2a33b2a94d2470ae1549e39b91cfa39e15c2a92c71519e9548e27c88b924e21cec262815eaa4304fc5f0551f88fe1602a8ec17f0aaa065aa8dc54909e252729b7c54926dd53b62a494ed119d546630e830d2426539e3a384dd0e06105ca73840eaa2f1c243c5551582fe065aa89c6690d854b7638a813f02f24b72a88c90d1151543e3038746aa1b1fec420550ba3aa47f2a84c11f121d541e3728736aa0b142430e840eaa071ff49ca5501a3b21d1aa7fc6e50ef153163b0835306d6531493254fda78e53ee9008800a9f31cc479e54f791361fcaa7ac4e927d5001e1df885f000d53ce2de878aa9e3454c3f654ef823e153c3f694ed915647549b754eb88fe53a634286c8a9cf01041e954e58762) (ReplayFast.packedGroup 6 0x38e45e78e6d1cc30b6c16e82cb05be391c7118e611d061b4408885b9058638fe8da81ca9c730df473995f91cda03ec6ff85310a5e0b6c1658e47069e07e41348e4c9343384c0188e6d05b6097472340319c6e0df42b4856b1c7e00c473689a106660dea6fbc2eb0e91268672f8e1304a6395a018ce3701f60df471b8e3f1cda37dc4d0856509b615ac26581c902a605c41758e131d06391c6ff85b90062204640881ca9bef14c42978df701f6531416b94ce934339b471f837d134237dc1388e651c8e07dc7264df78aca136c2b584cb05ce46024d0c37d0aca15ac4d081c92c1238e41158df6ac13136c26582e72bb605c24d0d6091cbd267e4d0899f2565582e0c09386a2e313d48b855db8b86576aafbc56b0ad20df41bd54c58aca136c2b584cb2989576e11b95d9807e078a115c22b2bed533eaed826b069946060e480fb02e138fe7098e3f1d0339cc72cce5f06fe3992408c0511cb2204271fc0fb1cda38fc732803106fa37fc1078051299e01ac3e4880d0396098c12b85a90b6216e47408e571cfe3a0c32186bd2301533e2b2856b2bb139663e6806a9c7f391c1be856509b615ac26594ce9c6718a4713c5970cc137ee2f281f09bf307cc71281f5041a389cafb8e329bef37ec6fb8e3d041e37e26fbc215041237da6fdce591c7e082c6fd56099cca085c73f56079cc60824722560586f638bab01c0ef02e158062cd81ef004957fe2f181f082d3397c71b8e4702d2082c6ff55fd82fe4b1aafdcbff076a2feaafcd5e30ad215ac5e98e4b997239261b18c949c7338e472c8e3d03ee392271cd5f91c72082472555f983fa07d471f55f78bc6016602c81f0abeb03ec717513f888e44faaf9c5650ad60722af8c05100d557be18781c8abd313bc6a655e38ad6578caf2c36106be2f42af1c5690ad6329c1ae8be4979f15a42b58bcf178a0d8c6324bcf8ad215ac1ae835f179d57760718170abb715a42b5837aa6ab15543ab9354abb3054c0e4552780a6549aaebc05303d156fe34e85d10bfd56d60e48e2caaff015ca93553580ae07a2a93c5db03d14eb602b93aca9ab05e42a48192a99f0b9ca62c171039152ee3a687490c0e48a2a46c4e729a94fa662e8c5908c6315a9f2c5ff254f229c40e457f8a0e15fa951c50d0e991f4e01983bf0fa602e28e7d17d079e0104121510580de217e42f87cea19b0db486650d387ae119c2274a35946e28d401250cd837655fa6dcc4e10f4a0a2c3d34d9b9b3636442338db89b1b11c46c64d8f88ca11a46c74d8d88d611cc6c64d9b88c611b46cd50c989fe156c37f9248a12f13a49f4508d8b7a17143a2508989de119c2b8505789de56fa815c4ef0aed3f7625984c30ae2487c0d04f8589ea17cca464f7f88d619bc78d8453096a13042b8946108993c6e48a891710fa491c22684b30ae104ce2808081026605b277bc549242a15ca757c4ef08e654c269acf15209e098c85f46198c321d2a205c0410b82102c1e74c818c862cf62e486608d0f40ac7ee86a3204919e602280ba819f25ac2f9895e802b1d843d4868325361c94978835719021e2c59e86790ec21e3c2ad86db002a1c443d48687019e0e740088023003e164c05d81e304de56cc1648ef68d6f1adc3304c81a7522cf433c89d1167a19e42d085930d261982635d2fb115d2cf60eb835703b2074c00a8d35131f003c00e80ba8cf3263c384876106ae263c3d48683055e0e741d095b50ab21a3c94d92f10e4a1c9c78d8309212e3a94640848d167a423433c8711073a0c2417d83a12112415c07780a10176010c757907b20a243248698f7f1d72433424f81f907e231aa757d08721e644147c288bf093e3abc6234c8189ba133c6404ea58b8e172c3c54b3d86ae0abc1ce83a10ec21ea4978929b0e4a1c9c184909709ba133c59e8c81882a03f42074b3d86ae0abc1ce83a12b6a15643b087a90d1e1a0c78d830925e23a940e09535167a30f42fa8cc298fb2e042fa8b34967b17cc2fc8b3d190e31f46408c77016e45c623693e4a0f32cf42f98b349d5f31fc635928919013a963b083570f520abc1ce92f125360c248468679188e3a9482a81fb20f13a96106820120753a8e752820d040208647514ea59d4a084c0fd8eae9e3b45c48614ea59e3a3a928b8d06904ba3cba84bd4f30cfa473a846c2e30f1618f4af15089a142418c12890bca0af418c793825d21793c6e1ab8761253134d682b909704ae3c6a500d5d720d127fe83082571e49264617c811382260b224c7d29b0ec24a9a474c8e9131e3c2c12c8ef8931f096c8b848e99e52419412b90a28cf31d843d4868925364a943b087a904ea1d8494d83570e4e1ea41ce8309050207c400480130176551417182b78b921e2a00ac35725361c9c3b087a90cf218f434395e3002a0a040f88009002609d405d9544802b00541ab87610f5209bc1ce94c506ae1d843d482bd0cf218f4137839d06164a6c34395e32532093caee800b00361c2409c82f6802b4bc43b087a925361c9c33c86872bde18f4af18015056e0af41ab84dd099e0d1434190871322263c4ff8d3d14024a942fb85c711d234724c8c687002a30e24c7c6830c7a137426785f90bea346c4fe89fb254a171c474c415081e03cc15795448d0f0d5caf640158ec21ea433c863d056e0d5c94d8727063e0054af295dd13221a1c0f84015863e)))) (q (q (ReplayFast.packedGroup 6 0x46cc2de8e26822b0b140a38114a617133ca4150e9ab6a07c2030c14b00c1438e159848327f1430685c90c1093e3df27c1c4cd26153ae68748f83093e438a729c0891d72394aaeec35d2bb9585620b84112c2717041e95611853e310a97ec48f0a9622624b1c96312ca0092948c95712aa0092444c66f11121abc259929111a5222638a92fc80eb22241fb4073826a5832000c073000201d239ac735096a1cf2b07c54b09d617cc1da92b5a56a1cf2a52c1812949583618794708dab0be417786d5059125de4ba8977004926264c4898b00495826046830f02d5566e1b9959aac0f4d7cb02c4cf2469552e0d781b10a5a552ab01c71506c247cab00c0d7281711f4a0555f98e2a1d74337929eabef0a8c1c055f58ca217cc237841d07ae1f0aaf9c1b1035e1344296857cabdf0d7c5aa55e78aa21b941da92232722128222dc0d70d1e116a8b3d24f064e1b6c1d9873d22ce0fdaacfc4892b3d578e240857d099a134422b853b035557862a5952eabbb0d7c5f255bd8aa2557aa5fc4f9297d47ee27491fa8fdf13a43f7516d8b7a45b29dcc4ef277156d60ea96009b3736346cd4d8f88d6363a9eac54327a9551e1289546960f54f4583543789fe50da8f6c17923d9420e2b490829e270d5c7894679814219e2571c4f915c556be2829324919700cc46554ab829252aa193c4fb064d4d76283935ca88706fca2153fd8ab24ff2a99c75d06be5032a94c76706aa4a6292ac2c724a94a762aa929caa0b1d4c1b0921c9ca30ca4420883f100e244472854d3a462068a1f1c45b08b20f8cad754cf8ade11cc45792fb0d6153160e295baa95706dc93f54698e4e1c9492c867d0f514f2e23383d708994b8e8ba85630eae47fc0c084bd1135487e38a92e2a2ab10748aa5159883a15448ac51eb830e06aa8dac1b5029205cc90c92b2a30310748695083892e0ebc286872109c53c7e1b780149e271c043c54f0986ce0e6a741ce83147e19545324eb98b36164c3158e290c4d3ace04386289d4754a44844e838cae194c51d4e8188ca52aa73fc4fb0aae492273ac3b1075e120406b84569ce70eb41d7859b0b26140c243840f0822022c3134e6f8dca44c2733c36f074539961d68501026a12a2731d3910eed398627484f51495397e11781e29cbb14f43c74e5b928a17cc49a4e598a8a420a72bd5e714a938a62448e3a917f3a8c71488bf207a082c7594e53875a0ebc285841493ff27fc84f4e51830239361b1879d1c8b13140d0433f867e14fa721c7670a7d28ce22f8e25144328cc231846d144128ce5198467143d38f62a28463083a54cca464e3b875a0ebc044850b082138e62418e2c9c6f1184a664e2f9e263c7c12a8f089c5b0ec41d794d29c533a8c75c905103f241ea712c3ad075e54123fac5430fea5232711c2311c2538860bf877e9c3b0c649104e1b82720bca70cc7010a1a0c4c9924e17941e0ed45084e15860256f2211c0cd0846115a706d1990cba18fc3d248fb87ae154c27b83b5023e4d0c3f7888710ee4f2a23dc47b23d50c9e2ab84a8864b0c9c29083248c1f183ca34477f89da23ea3bbc7770a261dfa704c6530d59381e28391929bff15d490f81a29bf3144c290927891670d9c8d74349858a0d22408c0470cf7171c1e945318cfe19ec2d34031806239b226dc28b048105a60ec81d7069900c6018853102d23964408803106fa38dc72f8e732be60ccc26d8e5705ce094472341699bf215940b4837d061e15acada41cd839a22ca094c6d1025137e60b481f310220c7c704416982d200c4298c0f51c6d14be165834e82d338340b4831306fa3854703852f0062391c1058dff01de37e20b4ce070a5e38341be8169063914be40885310a5e0b6c166834904fa0d3270ad5f31c513836408831f1c19381e408831f1c0e38367368e099cc20b6c16e8e47006a388a703ce4d1cbe07d40ff82011c8e37fcaed8e7e90230df42b4856b06f620426fec1d7049e16840124bcf808a5782408cbcf0062381caf18e0902a6136c17382eb026a57dc7318e451c1a385471780ef01ba37f470e802b102138562d485bb0b7239d402383d29c1b581c7064e0986fa15942b581c91c11384e2e18e11808a078a704d5e306fa3822706ce451cba083cafa8dfc9c1315a42b5960489b7136c265960302dd381e1be95f905b600c4afb8e451c0e397407a8e2e9c0f097c1288e6f235e394a700ce5704ae384a018c0311c42383471b8e0100620df474085310a5e382470880e31c0e5312708c56509b615ac26582e72bba0722706ce3701d200c47104e0785ae3832700c0311c42380470880e91c8e384c12e8e5e9c0338541658e111c020df4298852f1c0e389471795f904ba0d3c1368e289c2b384471680e913412f3e1be8bce9c2338041be85310a5e0b6c1668349179d38060188e0105b6386c70082cd05b60df4298852f1c1b15a42b5837b05060d32700c0311c12380413b8e149c0300c47048e0d1c02095c1358e169c1b00c413b8e089c171b441614e099c12382c70a8e3d04a60a0c71d4e0b84ba095c70c82831ca138267008e0d1c1209441418e0a934338444d08e42979f57e473349a184ba396a018c0311c6e0df42b2856b2bde384c0188e3706fa268472f80fb1bfe009c5e78e6d05b6391c2b4856b06f609c418f8e4d03f239825e7ce1306fa03ec6ff80271ce6) (q (ReplayFast.packedGroup 6 0x133c29587a50d022aa42308aacac531fe43fe8871121658a2aafc55502f20d74b18955f053a23fc48491750ff6068cb92c197017a02b408456dbae4a1944b9083012b7615540bc8aaf0dca1ddc48487fb111e065cb6d83b5085e2aa42438d96ae4b5c84b91c30115655c861be872b2e4213e48e5971d023a40347fe82cb05be0b6c7f790351f4e22f437187f11016072c0f9831c8d631ac424391631b2e14a4232901da2923362358c6b10902365c2378cbe9b2f198c80e46b18d6211bc2328d968d6332fc2f982a30d6151fe230947eae4340347fe82cb05ba0b7c16d8fef1ef640d47d381110dca1b7401a8127105e0b029ccd39923fd5c7e3f888bcae3b4c743f49396ae37003c915571989e20d8438a813f2c4a37e4b85c8a92e16450ab8bc4f12e115c562a69668a5ab32ec2f986530e6a4b543bb4d918a9a488a63bd7151b2217e463b57158bea17cc6335713860248eab17c7572c5e1de2b88c17903420654b87c13b26f55c362438666a8835104456570b8a2a15ca8e8c711193e13c48e897098a8e15caa16c4b728595c1e1518e08ad8b5b14930570586024c72b81c551113610ac3bd5561898a5582b80c35d19495bfe436920124ea5aa43bb52758aa249d2b7ec51d08695bee9698196adf3194427a85f310ce1ddab7bc4890d955b1642584b72d89514e2f984f51172514c260928aadeb045c0b656f3854a0e22b78c48b0b055bbe237864aac1f2d14b078b4eaddb48fc70a56eb8e2a0d843a99208add319445d656e78ea21e9ab72c301156d5b8e1ae8382adc3194427a85f32dc1222620e82a511115b86433955eadbf0bec9305687ad0e5b6ab6ec3b52db5192e2a583b50be6192ab6dc4eb0a961282b6cccf3262e33bab6bc4c303415b5617f8c42ada70a942fa82ff26f15b4688c96cf8b8e0f2a325c4f50c955b3614f8380ad970d741c055f78e2221929bbc29f26ed4726a9991c92bed5b262a895508e131c2437c85a6ad8313d42a583b509421cc41fb54a58546585a8a6c715241e58848a687a0a7775b0456a466b8caa4482325c4a1111a180c8b288ef277517c62fa873489730d7491192df0705124e325842489231194328841d0aa2158c0c087572446529447f8909120a12c425c84bb0922124c43b968510e622e4399844f0cda19ac21a843b0be202fc06088a300661eeab63c36127c55b1645c942cac630d74b1856c387660fdab60c3b52a3d5afe1eb91f8ad7b13148ff56bba72610f2483d6a90879219e1eb841d08de23fc484890710ee21cc43392fb089e10ec99686b1017a02b4031829d0205536e1ba94daad7313ec8d344798a060f7423c8410ad6f0fb444b56b58ece0d2c1258660ad671c54b1554539172218c39e945307ed264618084f90e2a0d844c8514d817a19a48a6551fa02247dc80d45798d0211fca8f85790af55ac625c88988cfb19f43d256af91de21b421a56ad91322002b55c41d29495aa61d996a78db639fab52c4810ccd5a8e1289068ad4316f4312569f883a4bf2b27c5512c9d5a761b08cf4ad3733bc1528c42ad335a0464f5697839a014c40a569586ba327ab49c29f07115a461c192612d1f21242909268ac4745d49079622ad1b11f4204568b8116105ab44c6a90f8623542609560ad0f21f44465685883a21dc44d84b927655a0eb418d0b06c234eab41c35d06c635fab40c301239559962c69664acff166c2d287292c3154e60ea9538acfb164c2cd8624acf7105435d8410acf316542ce81d503a6189411d544f89d6513aac9c0892b2559de90787a0a8cb0134a3256759d4a0f2ab39c6550d61264639b88ed22ea483ca109386865f11f49fc41d1839e074419742f193220bc22d1c5950b4619829ebc4fb234e4f5c1935671880e00f41e7566f8c86093a21fc655205d10e621c8511087d59b664f836319e959ae12182390bc644f29e6c405279959a627592caaccf22e439e528589ea17cc2379284accb165c32e566396120ed457654afa95e3fe2b2dc5cd1c2152be7bb81591d3916462c8965aa94b1d5ca5294aeacc3132c29f459f8b8a171c25745918b22167c32e54a58ac652926d1c4eb09ea368ab2fc4632b95597615d83a2acb7171438756598e2a4b6ab2bc4830d0a4feab2ac0a50531594e8a89222aca30bec39b564f8eae5542b26c36f29bd0e7e1b5839ea81f0d8ca0753f38dca195c9f94efd80c63bf2450c7551141592e2318d6aac931c5467d5647939a274401256458b8e550aaa9c3b52239181623683b50c0a15c28ccd1992aa61972b21d20f27c5590632b8776ac7f195c81653d1a49e13f49e8563d88da54c2b1dc5eb082d0f1627e83c4ac731514ad05637a5aa1cd2b1ad2fb1099583e372960ea5b704fc96d56338be6524aaf2c35d194d5776af295dd17f158c62a8955f2c5f4b7c1c2562d8ea21eb28b4c361258612dc8b4537983024de2903c361240e58968ba920f2c4958ae1b092610a424822b14c77b291f144ca4752078602481a961c71506c20e1c96188470a422432b13c6510eed58961b09623a81a14849c3514586ba04fcb059145237558868ba920f03461484a06561f89f20c0439d561d883a0f5cafc561b8e2a32e2a9cc59d03ae168ca9c5619875e125c27156178caa1ab283cd5b508c62dea63ecc7d0bf241e238ec71d048556d6230846d17314ad627592b4a907) (ReplayFast.packedGroup 6 0x4940879399024a38fc3588f97021e05e41688ce52bee1b94275855525b21cdcac888ef23aa065c2198cce85a3049471f86b11f2e043c4e489c50a020f2438682d089735b141c142d190ca0dd498592a505a20b7c12583448793493c296876d10ca0dd498583c90a5e56ca087c1532d2a327c08782fb05fe05ac0438c42821f05e43ab880f272e043c2aa8197005e3fe425c88330dca1f927cbc6b1024a2d32358ce3f09e25c2445a88510d622d54a7681172c1a312c17f96928d6340748f194ed022e4e642a391e302f213c4b8488ab23aa065c05694ed022e407435888b510a222b445c83891f2e219414e871126161cdc39d830f0dca310415285f919ce564c65f4f97805e045c2788153093a22f428088650e224c2c39b830f0db612b48bb825d1f2e0b2c7cd48bd917a2bc60888af0a3c713c4b8488ab0c06151c8f18117026a59a45a551e3a03a478c9ccc2fb25ab4c2c43251e3a03a13c4b8488b510a20e24432930b061e474614f8b30a03b1ac40928b4129da045c80e8c9d0dca474417f960d187147462789709115648042a387790ea222d4428838323a2516a80ec6b1203a0bfc0398c38a03b1ac45a094ed022e151c2789709115622d442888ad11724804092838306b6407436d91d12dce1de280ec501249e14ac3d38711290e021c39d8089187217e464b4e3f824a40748f18ab10602472c71f43c9899e27244e2824904964a9438684ad199e0f242e380bb1b79478e80e855502f213c4b8488ab23aa065c8f192b5816e2aaa8f1c6b11c7d40760928b4d14da3fac3408b5509e25c24456813f24e20c040b0931d022e13c4b8488b510a222b445c88ab240221b443284cf0e221cdc39d86db0dca2d2c25683b3071208645988b470cae49d422f846d28022d127f5cfeb14d91ac62789709116a21444559201115220f42a381810d613fe60bc8757101e4e5c08785552dc612e442386dd107a0b04194410f821e04449cc4feb8602472c5a04e3fa01a0df4395830109f23ff4b8e831d05be0b2c16d811d023207cc81a8fef1f4e0afc3718e3e9fcb0b7c80649af822e548a4d6caab0602472c5ad46818cc623548174491915222ac9009702824b158c3408507024a1c54b6389111226245c8ea86031172201c24889af135a123c275854d0dca59a425087330e6e045c17d82ff02de04ec44b8b3107d258245a249ad8a0e1c54b63891123aa245c40389af091626b24d7c75306c21554b8882fb2411124609286810a0e56ec2bf85412c06124417d96ea89235b1c48b8807122248048ea875306c25c445d2955b1715049624881250d02141c4d78b410dca153491184b911fe242417d9175111e47fcb879668935f12444d68681092226bc0c0835d1696141c2ab8135064e493c2e5967102da05ac09d96de935f04942488b40935b199c5a548678aa23332248c12509221a04417c5072de1203e3fe890b23aa21243f9883d0aaa05e4358c35d0eae0cac1c2864b84aa1dea248c1790d021ac427586e523c6045c248960d0c96203c328955f0eee30e448282ff0bea599a407c555105d192e2aa8ca10c963112248c6810d62117c27586e502f2478c08b85552c1a121c240880f092220be64c8c3f0c970bfc25c44918dca192c64b89ad135e124465e480f89d6330c65095e719a11ac634085550d62199c64e8ccd2abe339a358c72b090e12043588c9d199a339c65f96e119b11ac628381530aae04d403993d7249e18b4006803d2b8e1bec164816b05be203a092c867024a536c5aa41258d62219c34081530dca049216ac5292291049618f8663168e2d3c3289007205a0bac16a82e91eee3fac7d0803502220afc417812490cf1a0428386b102f25bc44334d9787664ad2433c6e509d6478c08b8d97093a198cb06886702d6022404083cd0dca3f946688c3f05fe4b527f2c6571ff2405417f83b51879219eb0686e50a9a127428382fb10ce02247c184112ae20ecc2f592b49b2f1274372866309d6478c08b8d9702d6121cb0680f30e5618b46de8c7719a2194c8114dbd8cae02dc7764d97861e121c43348d58cae194c66848678e5618b4433902718ee198cb1f48678e5618b42c882df200e401432b8c768d6356ec5a58fe50d62536c67646b19fca1ac49d28dbc8d631a042838ccd19ce1944358857d1b2e14a42378465203a32fa358c681199a339c32885550a0e158c22f8487090232fc66c84f50be610741eb88670f861dec33483750a325254388963311aa1ac27f2c68102a60c7c09a86670aae141c193924f0b9659c40b582df05a2583a407cfe51d2e3dbc7cd9005022200a42d88213024e203c0e5560f9fca3a5c7b788bd022200a4578c7e510651a063408af106025baa578c6812c1e5b1c48892010ea656ec578560f8a9a580e372960295e35b24578529d86ba58ba340c6812b762ae45aa8301027e4a7467653a5a74a3792340d60f0d022d1ab07c6812c620c048e5960f29b62d02b07c6812c625aa45a786512c1e121c8b185292292365c2328b48ac1f0c04b078b4aad0f0ed4b43947ead535bfc3334775886a5aa43ba56ff88be0c045a786512dfe5c8642496db85460e22b18ca6d0d0305e4add86812c624b1c66656318d022aaa918d23103411a06b9083012c625b6a2bcc5790d0211fc294852b08aa13743d25631aaba122cb7890210b02))) (q (ReplayFast.packedGroup 6 0xf48b39719060204fc5a29321121e0d6c08b91a72a5236a28d3ccbf0ece1c2c2ad84af28f6493c2e384cf0f5a0eb492a971b079d459e18091cb192d3e0e395938e9b7b035ca3a4d978a561e9a01ec10f007a32da698c11702d51f9608b939488470bec39d403d821e32ac211810f28ce1f9401e86e51a6236f4b778cb29a631b942838551090e022465986511a623e0cb1d8d969a6313ac3728d309b2f3e0c0b5841105f6365a6dec10f195134c608b8e63259500f601e810f195d1f96211882f28cd0d961eb846107f100f60878cab0846043c01e84f50cce121c654407387665aba01ec10f06ca108c6de866708be121c24584811a62199c240848b090e117c2ab84fb00e604d419393d7076600f40b582fb1952459c7c2886f120a1f928b3c55709f635ac62f83d70bf2459a6dec66708be121c24584811a62154456c8acf2df22b4a698c4fb0db6469c73f83b3026a154456c8acf15a6194427a8ad78be6164620e96be8847043c658810f1956108c56b872b021e34c481a8591205e19446594d31821e1b946574ad78846043ca338cab09e22d0cb848ad71156180c2a384f10a16493408b92cb195d2b5e2788547195e1b943028ca880b7016c0f84423a5aa1cac2118365021e34c456b8d5d00e6194462e902f0bea59948d94d3186ca108c0878dbd05f62a9c039813502d602246988ca8a803171c2e292489b7b13c4b8488ad1172500421192d50aaa043c7fe8dbd061e50fcb0d928b1e0e3154a838c56a87f043c6558c3b0ca217d4783902f20521c442de8e0ca5ab108ca1f473d822e4dba248c20d1fa5108ea008365021e158c39e82fb196213c4b84849125aa22b4b0d8e35154e140409a811502de05ac926813b09be32a444b83d7135226ac65692b30906108a96ad4010e7a0bec2489467026a4b52a33c365293d1cf6a00810f0e7a32c26dec365021e36f456b473d89e25c24456886311720d940878aa719561404039813518764934654846d0bf21cf439d86db09825b0c256524d9156475445491750aaa05e4044924d02da02f4a335011876a11bc8084365821e32dca008179258e0d92a97c15907f90d960878caf2b760d92a1fc10f196550f6b788581099e346e295922686cb0d940878cb090871a047fc943d291d1a062aa86809057137426786212d151a0632b8ff925a61dea1b2c681021e0d946554681821e32da1b2d43f063e5004340817909e25c244549175027e067c05e9321115a49c445591d50a8e043c2b18d1b060630ec15c83652b3e32a21b2cc3b05721a4c27897091152151c2368e351fc240841b284830ea652246564365854e0d94421882aaa0f13c4b8488a9241e317c63284712872408423e8c58a93f043c553524d89124934082543fa80212460878cab09e25c240878e35092232528d9d1b32051124645591d502f2158c3ab84912a39346e0bc924d1a3550060878b429b7b043c5a18cab09e25c2445591d502f2151c92680b71de134c6395862d205217cc2fc8c5e9a3705e409f8161033e018c05e810502061afc6de4d159a2a11cc2338d309a2b34542358d1aa74b11b46a653999212491cb8b508fab4e040a717c64f1c5e096c130908ea6f31b948db471d81161884aa782b90e3949e62a39278a5b311b421a51cd827e34149d78d64a31f13aca83480f8dca5bba3f2c551287d06262f98a72821f043c3f283610312203c8e6918f19aa2d4c0bc855325b14cd61c29335032d4b6666a8507061e56ecb06808719d6045c0b984eb0276137c0d088010c0654bc9a18cc70766121c208518fadca463a8e6c80f03121f941b0810f053a47345a992d902f2141cb0680870916045c085810d0afa02f405685412c421fcc0c951cd8fca1c5408796e5229a58aa8c7d2c3229b04fc55b4e3fa57e54ca5d4cba9170a0ed45c94189821e4e640878c4903121f941b08715021e0a7c1c39169108e17e42fa920f2c4233e466387a1090a45346708447231d06260878c4905fe043c3f28c4906c20a7c1c392c3108e213c25b920f248e33ccaa0940c822b062408a47e58fca203c0878e3f0a0e47349bc830f06ba06041c28847109245d48ea91ff027605bc5a98117026a06542a78ceaa6f3043c9bc939985fe31229bcd1cd0fca203c0879379189217d42fc8cf92aba331a8e6c80f1c7e043c8e682fb05fe312404293a525b1473671f91cd26370c3c7fe51cd9c7e0a743f2835d0302043c1c19261108e212c25b84c522ea22e439d8c4903460a942fc80bd19f24c6c6634e3f8fca0d7408796e5239a38fa9cbc195266a0e123f2c10f0fca0bfc6248d01194a4e5c9cc53a5aaba56ec66a8cc719d60f34aac5399a9b64e62042c085026205aa9ccccf90556335433191e38caa3f6a3f2c10f0fca34048f18179021e0e2442491d51ff233528f1d1e3021e4e5ea6d92d9854633e28f1c10f1949407699a8ff891bb229446e4ff98aa6570a7cbc2a3053e323a407c80f1ca3043c6794e3f86ba582c55b480f821e1f940bc8549119e22ac8ea95c319a91f960878b528ebf1d7c16046b1857a0ca2092c35d1ded043e092810f2d8e245c9239717169a5b1c48c8851122248048ea875306c205e42aa8197070a09843bd452f830239421e4c54d0dca488a087c1250d6233d43588e3f024a3e5c0bc810f022e04d4168d49f19c9043e7cb86b11c7e) (q (ReplayFast.packedGroup 6 0x45d4454857708e62d3a627c4730aed2ece8e582a316c104a601e92b7169a0494094803d176612ac44482fb28e2045c5a593e7168d1ae6750876107ce12ac04282e7048608e46dc83cd02e6406426783f10f4a1ae48104bb3825223de1808a6c8253049498d803d256e222427a8563025223dc5d9969d14f6549409f962518d223b43f3851b0a42587c626d1bb281a0fb4a5148f782522d54b8c8a6c879f211440e4129807a4c3c01e8ffd0ec2049415c8fe1256e22241f3934b26ce23dc2f581292d2a403c3d186c90d86196432d95d1079e40641f98ea1046603cc7d3825d1de104a609485a9242923de9b3871109ea1cec47b88f9248e21440949695070504a627a83e70aee41e42338b88824b04940948889189a17cc6224c4d91120f9c3958125260d245608b9240824b04940948915111200f41f384ab06aa3104b3a9559187d049601e92b70252310c6378129122a222401e88cf115222ac45691750c06218c0928c73189a4d5c8ff84c30956321463e8c78989b31cc01e8889025231bc09288cf115a218c4558603115245d40bc891518a612ac1b08c4f0342130c6268c7d88da5b02639c03d111204a4637812505f6233c45591d50a92245461c93672482045c985412589ea049461c4c6f82522cc23ffc3d7205622a443b945c82531cac09488890bf20f9c9834129911213d42fc87ff02f20bfc09488bc987b22a4456917511724cdc0d04129807a4adc44484f50bf21ffc0bc812905fe5a742a488cf187a0acc45488ab115a45d48ea88b90e761314b92819e987b117c3ff817905fe22242fc84f50a92233c45488ab115a22d48ba91d51172218c428873b098a13040cf8c3d07f922f645e83828fff22243ff812905fe17e45aa9169054a2d3a3ffc03d111204a495b962f169a0bfc2fc84f50ffe2d52633d499109d22f6930956110951ffe38a87ff0e76144ca4d47ff8e2a4d82094c03d025222241f3872b122a054c45e862d0bf21d847038c6709ea17e40bc82ff18de1ffcb4d81252c0531be17f835b06ba5a546378ca0917b1d8417f85f909ea0f9c39590291ffa477431594f30b82170c2df90191f4e40d401c93670e220b74165873b1ef63fbc47c849f117a0a7cafb4c6fa51231bc3889458825300f417f88890bf20f9c395812898df11ccaad902a8b530d745a041298ec21dcc8148ffd23ba18ac2d494f30b82170c2df90191f4e40d401c82dd05963dec7f78111093e04a2634c301027e13d42b187152c4a0d848a188ed0fce4e1c28c873b23765adc4014c6786aa401261ec063236524568b78f8291e313d448a902b115a22e4431873b09821c4c1fb83fd005a23c248ac47308ce2e6a444c03d22ce30f42838e070ab2458c4448087122a05e4187960d02e6045c09d8cc90e2a0d840d091431002144c95d4915987a00f42ac91631689222661e803d0ab2459c283857d0902117c8b192b71c0e22240bc891505fe381c95b855922c6141c2be845f090222240bc89150ab2458c95b8e0718f924566398c6918ce31bc38a83610cde1e8448a891710fa201cb6b93b298fb3324af38cc291132e1c59a8b8118fa2de45bd82ff1111032e01280cb1d52040a08ac12b022950fe1aa8375055650fc1aa9608a63305e4285808926320accac980bd015a067ca6a813b2de958be1b08b54ac130c3c7f852cbac1222d28e2d2bd249d30f69658c3c9a630a8c8614c3da2ce30f46988c9f0302022401e8b4d2c5e0bec95c816b095604ec08b8ce523fe153c8e2562f86ba06042859261070604ec424816d23aa045c9208553199d4f5e42491d5260934c68b38c3d011200f427893d72c5e58ec09282fb1a6253b2b1dd63b0a8612ac5a5563ba98e2d52b17c19d06f6329c1b0900ea7af459c01e93d709e212acb1782fb257204ec8ff91751152233cb18d137169558be092835d03022d2c2a195c6a7af4f5c64c560f82f21524ae3560990a25b6a9ebd1670a1602249eb811729da2d02b01cc39054a32829ebc4f10a8a15cc4549175007a1d84b06948702da4d9c09d93d7034205e45a053d789e215142b988af25f60d6c3d68ca1187219a423893d6abef2144b6555e586c25792af3c2a50bea45a2aadd55b115d30f661e9166ab8f23cc1c14c3dab8e30f4b068117168a53b46604c3d85fe30f2ae3ccc109e2325c0928b44aab74bec9eb52b78ab24ada8b3d55b22ce00f42ac959fa2c62aa2aadc301027e459c01e855922c6556c5a2817924c1564638596b8aabf0dd4a4f555b807a15648b1835b06c23324a4fd193099e4a6a925c6db2d71459e9258ab122ce492c01e813f09f20c04a4f969d19ea2d34b1281790fce48ec94b811711ca3392a83c1ff2a4d527e180924b293e00f439583552a0e0aac7e99317054633baa83c355063a3fc2a4fd24b2d322ac2a3ac54f252e047c91f524ba596492aa33d1752c42068c0bc8a82a87f3ffc926c37f1fa5492e926916728ce22ac8ea88a922ea50fc552818106ba068c05e916f14da022c15585492495519e27888cf0ae6151453a543f916a2144b718aa4a7af17d415286aea71f0f7422d52d583b2075c1a2524da2ce4934965d30f0079493618091cb249a58e44678b5aa49b0c0427888ad24e24c7408b803d11ca0c0409f8b412a1232728d9c0bd0712469e14e924aa2cf3304554813f0602459ca848b44a2cf) (ReplayFast.packedGroup 6 0x458c263894d195213e409f8563196611bc2f98a390e2a31f465684812a3e0ed46574a3988de35ec1da88fb2a3e12046b8494d8f72167c263813f007a15648b180cb09f625346b293af176634124a6c94d0b3e13ec3dc803d0ab2458c51c8bb38e1639fca3d85c7250d28e63338481098e13e409f803d256e032c2b18a391766586c63e8cb8976735c49d78d06929b167c01e855922c6248e0658ca8898f13e409f803d0ab2458c0bc80cb0ac61d848c9949f2b76160471a84cf06b612043d293870cd2200440188051012180c938887d124635246ad8d590a9e047c94b83d7098e1292491c4f9195251fc6b3811f2bc1167e0658aa70f72167c491894d019644f24a6c13f019600f4685803d2a5200f43858179027e1fb44549175033e02f4456927110c622ac8ea894d07ce156c06591cd26de11b45d98117095e0ecc8be8d0d057235cc03180832826525c7ef8fa504be40b2686cd8526ae34326b9c46d0fda22ac436854901960ae4081810b015a120c43f8c9526ae35c24a6c13f019600f44a68d0b9afe4ebca948d0a929b00f4a94813f0fda22ac8ea80cb007a37744a6492389f21ee40bc80cb1f06459c7ea8d5d1ae6047c49151678196459c6584bb388da49c443188b90ab6045c5d9815928264a12626c7612b9a31328b3c7ed1156475401e936f26420d6c385855b0ec2045c92784cf0f4d3e0e7c187b8a27b32c43dc8fd581963f527c1c0cb1f0632c47eac7ed115647549b7811f195d3e0e0658cb1019600f43f688ab23aa32a46eec54902f24af4472459f81961cac18e859f1ff931f623792250cde10741eb887b253e146444b4c79a49e12bc27e917c989b51a43d34a399b0a4ebc686494d9aae4ebc681494b88e611c46a4492f88ce35aa495cca9264632ba444c76126951ee60658b428d730a84b39459f919230ea094d209024b4f5c1c140cb91121ee42f986b9025204942cf960d022e00f439594ed05561a4cb06812b061e0214018808707ce59e449585590a0e05cc26b814b125e1d9c1aa90052cfa032a497c19d2bca0dec1518fd492570674b4e8c78924f0ed451c47b9911204a4092859f2c1a045c01e84ab02f213d43dc92b719a2339c491c55323c257823dcd4ed02f213d4672854f032a1fdc44595e1199d1ae635c859f007a381c09481252c1a045c255817929da33942a7819523aa2124703943f2d2a314a35cc59f007a381c092960d022e12ac043812911121dcca7687b912460a7435c8cee924705e41c294d3109202f48ea8191032a02b42a781030572377235cc30f0d7240323dcd6d92d29167e01e930f0b3e00f409281290f72248c49383011f060a8c0bc8715070a534c4238849017a483c8ea9533281a1e84289866f0556065c56080ad090204222cfc59f12460c0455c492786024adc5594923807a1ee42cf812902f2049444484f51246249c2f988bc924f248c95b8ab302f213d4626923b022e047cac88de492474adc4918c732bc9248e1b08cfa83d346240f447b992460c04094859f15720d843c8803d11124c3c3dc49238b3e04a4444803d1246249cb078ab0924f4c846268cf492470d84af2969d157204fca84952919d91ee64938179119e22a48ba81a102860514261830128ce22b443188ab0c0647542a493572482252c4a68197005e024c3dc892315f5249e18088cf1152519c180892f125605e446788a922ea06840a18145098622b443188ab0c0647542a494ed032e00bc04987b9157e248e3f18c7d024d16a60bc92e88b3f22241f3803d0e561d842cf86930be616a42ac90290fc34774b50913d0f1116a6444859f0be604a40bc812503e613d401e85a906021e4449189270a92233c23988a9115622b48ba91d51172218c7c18fdd0342068c1fe83f7098a05140a1802d0e6601ac3e387c90f5e1f84049919b29a93e0e1ae8aa505560d5492645a99112167c2f9812902f213d445e8889025200f43b0859f0b520494b4a8c7385560d5461ec2a31fa516a694487110be605e427a8549119e11cc94488a9115622b44578c3d098a13048ba91d510c64bec1ad819f07fa1eb405e80630cd2469c357459f807a167c95b9723007a167c95b85a92abe32822d4d1cb1565167e2cf87910b5200f23c8c301156116a62d4930f193d16a68e58ab08b3f00f43b0812902f2049444484f507ce233c45488ad22ea49c42d48ab3027e0c048e59509263a46ec0cf8ca119ce045c03180bd06aa156c38582ab0f2212bc081859f289116a609488cf115647542a48179007a16a418088f1a56a065a2d4c8cf116a21449898382825300f4444812911e216a45a78c731f061564283857d08be12045aa8b4729662d227c1c5a9169931ce7038b4c8b5323c40928889007a067463985a92c5e31e6807930f06f516a6a1f84f5189e22d442885a918a531ce0948b4e91e323dc536888911e22d54626c13f09ea158c38a83612c4a31a447687e70a361484626873a98df548c4254c5385460e125d9c47309ea156c9db48f1824a0aac01e8129111223dc4788bb306aa314a5d9cbb314d9314e1f38b4d2b7659d480c8b4b076a2d1a5d9cbb31fc123c66298a6d09ea1dcc09f88f112060e1c1518b4e91e313d41ad8b4f0be64a242398711098240aca4a88ad0cd21a3c45c88632a462d249dc83f70ffe127c4784c538b522d0453684f52c16))))) (q (q (q (ReplayFast.packedGroup 6 0x5b5e76987931dbd1b5e36986d705ed0b0636882c0839716e401a81ca904303143ed8820ad97002c0f156c7a01a403c1c58fe0ad8b14f40d956c386c223f2b60c1bd2ad14c3615d81c126195afe24385030af55ade0e1857ead5f0dc400a56a9829205cc8da969b81ce060c0d552698ca215543a9922524d221e2b4cc1c50afd509ea13949aa9671204a5947938222127c36881270f261bba3f1c1270fc60f0ab4ac1f9041641f2b45cecb07e643da2e5c5cb289159e673989c89717150c2a28549171559de2a985551b85410e2789042ace714843bd567189e24fc26ffc1791bfd4a560e080892529575e0de91629fe746243f895d70b120b0242fc85f077d0c867f98fbf06423f8a92dc1b702921c8492d5669a8e2021c1738238accf0db41d15665a1aa1cc486c556d829206dcab65663829255d2b2ac149243206ac08581832565594e0289651804e01bab26c5ab0bae0fd435085fe9df316bc0e683bf10ae205a406c5bb101a072a69acd351df1592eb2a824ea5cb140497246498c92093ab1fd63b242254ca99bc75306c205e49188385098a4cdab1dc4f10aed508e43b920f284545061b087530f3645049c356338a9a556ab17c55523aa48049ca924b244558963f988ff272a4f1c925c1172495585689b9151278d583e2868748a0b73e54b078fa0a09b413482d8201207134d6b0a8d3504ba3ca2b0ac26304be3c5277cd0651df234d2b07c2611dad58263b0923291b714c4361451191a6236c43b92470aea15dc28884b30899580e2af8545291157de2ad87610f11578eb318afaabc30df401e542388a207742609422abbb1fb445a885111564754454883d0a921d741af817f06560e14ae8c253032d52ce06a94b3037a14a4296845709be06aaaccc0270b5610cc1f983beab27122c9ff556b86264bb69768183236951f6390947caac3047c91d555f8a9215caa09c11702b2504aaadc11f11f955060c0835d034506961b081a4aa6f185c3069258a6a706043ae93530aed069690791750349547e2a38574aa3322ac90095058a8e3f52a72d5e52bb952ce0de95e2a2db14248b652ff86de4bfaa51c4e72a6d40b6273902c905712244154da389e2368aa4dc4e92bc1524e27a9492a5eb4bdc97a549788ca52caa43c5092a3151a62a39504933f021c4cf523d89da48f29e1c4ed278523ee23288faa8cf1c84b265451a8a21eaaa31d6532e1151361ea84c1289a1172a20c547211d39360c0920f22ea1d74726543f86c219bc991542586ea4bc2a0fc36119d949ae1b0926a834b068c0d28521097d4f6e9788ce8a7af19a49ddc37529294ee62359706a76f11ac2ba538f85f64f6a9b0c2a319ed4d2e30f874ca66f24344235323a2ea483c3cd87a10a423912481c361108e213c481920f248e550425f4ef984c23be298dc60f04854c663a9877aa5d3097c83448dd91ba1baa495c2b325d1032e065892b1aa1032e23980caa5d3569c08352bd89e65c2295dc30d07394a1642596daa34f02348d3527b9bf204fc27887152c465c2a8e6c47d271d3c1e1878f06a36702fc33993cea33717ac93d46138c26466a8d3c50b2b3205c28cdc6090b4d45a624b94e48be30bfc2f85167acee22a289ed04b20e6096c780510586022a92847d1510ef51f8e3f1885aa05b150c2504fd58eae3e96329877a9f07194c886406183d60182783c08d22bd3776310840e9aff22e4b28839c935f13c42f98c4f08e622b44d793b69ae744141df48c390ae230a6b8c3752b45356ea6c82fb2639343607b80f50d95342e159956a9a0f0f746de492f88ce5104844492b88e624ba491c2ab211d0ffe2a4949d29a9032e2358d4a810b0c3c042403d898e032c01e85631246341c49584f507fe35746ad85590a0e381c95b857d091e35946af845f09021c546ac83d70cde58cca1243ff898e0ffc283892b007a381c2ac857d08be12040658d0b1a1a32e2685c3ff007a032c95b8cb29257032c01e83ff0ab224aa683c0cb1956341c01e80cb098e342c1ff86670902199c22f8e070a0232e46598d0da96632b2685c923007a032c95b8cb09a0f00f4065855b07fe24ae8b18ca8924715b41ff47b988e2592a1ffc0cb07fe32c2211c4cf28c50ffe3dc8549124613d42b988ad10c622e41f384c7007a12ac0658caf19564f9c1da846d022e583461d85f907fe24ac03184c1084605aa491c0cb124632c251cc5eb0d51248e3dc854909e215cc454920f007a032c2638a391246342c1aa87672c3632ac65c89ab135234346598471204211f4656866f0f420d6c68382fb061e3c1c61d4d0d898e152427885731156475445491752631342e6588cb926ae325251cc7b91472248a683c0890a16341c95c816b029604c45d9d197283e009251ccbb3019628e46584d07828e04ac0b64a39898e032c27885490ae622ac8ea8cb31472032c6558c3b08e213c42b988af25f617d435c4bb3898e022401e84ab09124d9c28584dd290e04c4b0a4a398e7a58324a6c66f16d91f0e08f84a48b3f047c9b744c7819600f42cf8559256e458c2638ad115b22b3c23785f3129a2b7c3e18ad30902199c9dd47c38be611bc20e83d70cde19543e1494d8ab2458c56792b715b217cc2378761232656ec2c084cf15aa12043d296ef15a619a436d841d07ae1e2432787c2898f032c65580cb0f7200f42cf92b70ab2) (ReplayFast.packedGroup 6 0x483ca5884c527c124363f9871112191cf63a3960f0bd647ea0cfd2d30331051e0a38cef19a2033467d8cb326ba33e43a9819f0d022d3a0a3c1470e7a32ca419c35b0fbf0abc1d1473d8e7a47540cf87de8e7b07044558b4f0a9215cc2ba84ef08be330c04482af0215067e5a7817902fe2f7ca558ca0828f32cc05e8b4f0a9203340a3819f19ee13c4b2488330ae2330c45688b901a62f7c6ff835b0e7a0bec18a873b0bf2311239ec2af03820e8a0cfc147017a0c945a785490aea2d3c0bc850d0632070445488ab22ea47540cf813b0e7a05ba0a3c45f028e330c23380d719b9051e0e089cd13a2142c044883319ee0c6495c816b09be051c208804b2b4d20ce044850b038202f40668cfb169e13c44198ca129562f7cb38955f027622acba4816c90672d3c9ab832581a62f7a066c0cd02920c9465981b729560dc4b57944324b606b46508cf919de33dc2969399106544ee46782ff25d50c965a7938319de15240668149227632840bf9457022e06548ea88ab119e33dc390850d27be0c9467c5457829206d490c89cd13a2515c9598183294f034c0d55457a6d6330c27781b502922d3c0b582fb267f4cfc77b539b829206d490c969b25650c96b84951f226e13bc6738cc3092a4e6c1928cdc90672d3c41993c6a7074d1406647bb8eae123c372889d12123642066cb4f17be033467787bb1966070c6688e070aa633e40878cf727fe452cadd956908be12042958ce719863374a3683d7076a19a432b91548f77033467781c519a25314673848f231a117c5a7935d19f215545ef81790ac60c2c0b28ca10eae55a42408cc319ba02dc1da841d294e21fa1cfc68f0f5105961a8839e819b2f7cba980cd169e0dbc00a8cf913a227340b28cf72e2e22ac90085490f761eb429587510ef220ce36d86e525ca339a3ddc30b06de005467c87bb2e2e22b443184f10d1e33740e092952c1a05ac6618c4500c64e0a3ddcb4f2e965c5a0b2c36f06321434a6440cdaea62d3c5ef854902f232cc066811702ca0d6c89c94950d1e33740ca91d5115615d4192c46319a1059ea8d8cf682cb045c5a7854902f227344e894ed032a33dc3f991d50a1a45d445594b1034612dc05e97090ae233e422f832525e2515c13c932502ca059c08540cd97be033467c97511c3233da3afd1d510925b32192c761169e15240bc89cf139651b43d68cf706ea233c4798ca1115222ac8ba883d23aa12aca768385032e52c40d18ce70246046c04981450f7620cc129832b0ebe0c923efd74d169d0336659975317be03343ef835b286644e23efc9cb169e15246598179226e22ac8ea81950246065c45491750346024c4e7811b296205143d78837116a21441c292170fbe33dc43286e52c2a32823efc1530e56052e14f8306819b32ccba98bdf169e05e4066835b227252543478cdd19a2118cbaa951e819b339c2808b4f0a9205e44798383070a0bec14e87df100245d48ea88a9032e557ca8f80ad09de117c661808919a251ac0b8810708c610440a5814719ba0f1c06696468fbf2d3c2a4817902a6273c4e594b1034612dc0a181452e1222ac8ea8195032e049e01780930fbe049abaad6ff11555d4e5ef872119ee5d465a78179119e5d3e45591d52e9b3fe4668574b91565d268ea873ca587021c0b84645827e0c0496144258c8a1092acdc0d32b355d1e9a48c44ae8b0abc1d057438b821d12ba0c54f2272556ab9fc4dd08215cf65a785490ae6061c6508853169d49fe8ea81bb24fe490465054d5a9aa064c5ef817f037649fc650573b8a12105a6cbc7211b2e452a3d0c7150f413a1e0168e86ae730ddc978573786f203643d685390a7a117426f81b2ae6b153437292aeae6711b4a46515d811a4572b98c147025650828fdd30b0846045c03191faa84f0bf408f8069284d46ae45d86432356093ab97c7012e5b0c443455215a42a1fb2aa4c1172d71499e1aa9266aa8f0d74651434f83b2075c1a7513986ba3282884d1091f29410612d9040a2133eec12b8edca2070d840bc8753241241962629260a09f413c89c90f90d2a43ea827d0fd22061a848845045a08a5524aa39090a08b413c832825520895cae37293c727225c52b94c00d05915c9e8888731220d0dae1b58014aa2f196ca8b513b836a44ea928d2510a664e6a8bfc1b92319230e183917f05810f0601485ad07e6127c1e088c30c015c9643b920f276613042294fa58aaa3e92b39d6731ff11df69c9877cae4748047ea571da7323f52ae5d1512b9505d63ab8174a80f13c4a034c6798ce0e12a4cc4b529315c6e9e38117057a1b6c17a5333ac1215643b3878f0b8a4a6c9998880abcf0bfcaf35345837205249a2857ea3b347643b4946ca8430c4c910427784ee0a3c36453ef89e24fbca994903908e240c479920f096a5082b88c71506024822b87d10d20d209648535353a6a65c2e72688a8ae070c0496256ffa3aa3fe2917c361264648ba497c4ef07ae24bab7cc4632b96580c45454c181a606ca926c3a929813fc67ff924d1fe15bd61b3824eadd71c843d546f18b6e1bc2b73c42d07e20efa8c6c5070b051bc624f919d231a1bc2376c49f233a463437656e58d2e111c23b56e389a20172b70cfa71f9a095c778405f9dc6401c12d8fc080bb017c0f8805d09c55b7e12c8fccadb33f3412c8fa6a0b73f84778825d20b5)) (q (ReplayFast.packedGroup 6 0x330c2728ce708be1204668854f19ba526c1da841d07ae221c44687ef10ee459443885f9089e0d9443f8c45017a018c05682b5020518de0b2800719de156402a8ab3169e18dc67d96bf19861b7c5ef81bd293e56ec1bb8ce719a23284a4d915727091b7e0038cef02ca18dc67d89cd13a21b7c1ad91390f470d5499946df969e05e402a8ab3000e33bc0b285590c6e33ecb5f8cc309ee48ecb8982fb19ee1c04ad74637969e0154559863717be3344367c5532d8518de02a8ab302ca001c67781bd23ca33dc18092c525a5172e1ad94c087b70d84990400782ca0f6c65080072a52339a1edc05515662d3c2a48193a9e249020b3c549248104f60dd959a800f01545598b4f234201545598b4f000e22b43f6400780aa2acc2798b4f0a92222c9a183b3000e337409e929702ba018c0b38cc307ba11f420884d10a1233dc70a83030fda32cc62288ab056a4754a6a80ad24fe041c5ef80bd27e104f609e8cc302cf526c668413d80aa2acc09f8bdf01aa131409d84f3169e11f4204973d0cd206cc1ad803319f61e8c1bb9251194214240b393848067459c3f6400780aa2acc0038cb30c6e001c6598cf919f6064c44594a3169e152402a8ab309e64d0c2db848f0aba273c4e5929702ba00b40198cf70dbe1cbcae78303112e22a41ec83db241e01bc3e39597114900ce5a781651e26334432780b71c79001e0c98cc3169e152402a8ab309e6222c9a183b329461b6c003929702ba385417d82fd00c65d1c67b400780aa2acc5a787ed115647542a484f311164d0c00380330321001e02a8ab3028204f4455888b29462d3c2a484f326861b3c2db89cf1396172c00383bf10aa02bc3d74cf98326330c44594a30db62d3c2a48055156613cc9a1951b0d9e16dc66884630776172c93982fb19f232cc18082fd19ee4e0c6224cf99e3e05922e5c46311564754454887700aa2acc5a784c3027a0504a2e844f0132172a367c41d19a1064e5a7854900aa2acc23393b11156475491681928c6f04ec09f83b7aaea2f7a0c9c05515662d3c23393b111564754454887707ae1524279888b26860edca5185b72796434cb4d809923f6172a04cc0930132064a2e5c48f169e15242ae80551566273c4e587b50fb2172c31b93cf0d9e33e231bc5490aba18dc67cc89b02f2030a2e5c4f30aba1764061813f112d059602a8ab3169e33e42aa85cb19ce047c276816519de5c2445591d50c064804982819126861dec2198cd0ae831ed43ec80c2ad3701440a0815ca82f1b949f64165969e015455985cb19ce047c67c969b19ee1b9496488910c061ef4477942d1966071cb4d8cf7282e33e42e58ce7169e015455992c911221ff4372811f28862f7c968939505f60594650541799f2172c6738b4f00aa2acc964888b120a1b94a0b569b99a22d3c02a8ab30b96339c08f8cf90aaa5a6cab493ff1986117c2408cdd083a195ca7a56cd910e21dca3f569b969e015455985cb19ce047c67c8555038e06f46598bdf2c665d04b618cfb06b659ce3909432ac93071c8a5563f827e05e41b091428b97334467c8b4f2c7e155432b80b70cc6241c2e55393a7261dea483c7f90ffa21c4485877b0eee147448345cb969e02dc2ab8ff9032205e408b8bdf064e5ae40de95d70b963bb2b1fcb4f19f2155402a8ab319de13cc66897091156475490086572ce556067fc85212d9155ae0bc8ff8aa37015455987ed169d532627f8705061a4c92a34c54f0f8550b6180942d1c294f76445852127b9515e2ac8162a8a31a3cac09450a82f47a467d41938a9e047c0c940078a9e47543018193268605ec0be85b7000d4e0e39091a4835b0db40d651fb82f606527eec1bf26bd233639094348f6f15842a7848f02fe4e143ae94f68bdf047c2a484f310a615c21ffc55b0a7d0ff60bc9468864b070cadd41478fe6475490788ab0f3a12d42b940cd83864792048c187029206d40d64055828e033467d8561169e47ec02a8cef012232840bf875d038612046688cdd083a0c9425591e519ce33dc97e89112a650c9667c80cd19f633445a7809119421d740bf868081232d3c0a3809117be05e402a8cef019a33ec0e18cd12bc233dc8f28cf9022b1d4c340409180aa49746774055819a33ec8fd845f028e2d3c2a485751152015405e81a5064901565a78147019a33ec0488ca125d62f7c1b0817900aa51a467c4091819a33ec0a38b4f0a9247ec22f8575115227344e88e4d2c7e2f7c92d8cf680ab12ac67384e7019a33ec0a38b4f0a9247ec22f8575115a22e4455860310da22a48ba89cf139604541aa92eb17be05e47ee81a524d6068499180550a3a1d6c3ac813b098a050c04880fd07fa045c091817119ee0ffc399902d0ba216bc3db91b3119a19da1ffc6db093e1e2c327843519a105c6286831302e10ff6273854923ea0ffc9a18033012616dc8d987b50fb20312048c0cd19f62d3c0bc81470a9247ec22f8575115249ac3ac875b09ce22b443189cd139e27444e595e119ee143418981732572488403180872566330c08b8c4501220fe41fe91f50b6e0edc2f793cea5d705241b99416a3f72d3c0a3918d19de15240668cfb139a27448fd8bdf036a496c67b93ef25a7566c650525b8a1a55aa8fdc0cd19f6051c8c68cef169e05e4a348cf90956339cba79136a31b070c8c64dff82f20d840cb87f322ea) (q (ReplayFast.packedGroup 6 0x403400282552dbe00dc7ca82e905ce0b6c7ef8f690b123f4201bc07101e25b64806822f00e20b6c16982e72cb609cc74a80371d3d09ceb6c900d045e01c416d82e72cb609cc1e085fc84e708bcb6c80712cb6403417382d305b609cc7bc80371ed909ce11796d900e2596c80682e705b609cc2fd8051000a026c13a8271005a0b4c2da83a9039e0c847f68ffb2062044410d86950ba25372190d6d9201a0b6c16982e70b6a00dc54f83211fc65c7c42a4071800a4034b6c825b05ce0ba416d8ed31dde162477040378e6200dc7458f6b0da201c22fecfaf1eca16247db45fb9ea23d147a785898e6200da1e0c2070bf508be806800504b65b7c1e0802d0b1208bc76b80f11d1908be2c482250bae07cc2da825b04aa08b411782e91d2a17f474f81e70e6244e22c4c1f30b6a096c12a8f951d260ba411086ed04663f7c7d58fd10e62175c89c81e68783403400282552dbe0f042c485d70de23e547d5821f04420ba47e88e9300e23f7a378c3c10bae162480696df044a1bc4116821d1f5e0ba40388fb68de35b7c1e085d70ba2237a1e0c1f3201a001412d82552dbe207437888e31f2a1bb47d585fd043e0ba47e88fdf0e620f041738f6891c72074378800504b6238c10e8ed901be3d22471d6df103a1bc47a382731f2120760f9881d201a001412a96df03ce238c46387cd19ee0894744c05100dd33de00282551fc1238e0f985b50c0217fc34a88e31f2a3eac10f82e91fa21cc47ef48e390b6237e7c882751f45216e116821d1f5e1cc41748fb6844b0894747821d1d190896112822f1f2120762da881723f62072378c1f30bf6001412d82552dbe17f4376822f01e23b5a376cedd01b63d322fece931d0a037c74445fb8bae0fcc01685b51df2073432a93e4806f00dc2da8a9f0de21bb442e86530b12231c2fd40718e6216d4016821b00e20efc32b86550dd6237c2c2407190b6217447188c70dd6194c2c240059f8200147e185b50bfa0f9cb6f80711f252a7e01b919c80e333dc17380371ecd00162fe83e72dbe3e4c2e7917703e62a7c7df80711d22576c72f82211f8e3eec7d485ab0d46175c2ff8fc111820ba416991890fe23f2c7de86d1000901c654f8fbf2dbe3e4c0388fcb05d23f0254fd6df1f260b6c7e04071adbe3e4c8bb81f30bfa0f9c0388fa9043a088c7dd8fc70d461cc47e0858505ce231c7b387cd02b20002038d6df1f2645dc0f985fd07ce014c54f8f670052056403887c719f23ef41698fc099f304447f94a9fadbe33e47c945fdadbe3e4c2fe8fc49197044446145fd91965b7c7c98a9f04623f1c2fe85ab1f823a441f9802d19ef0b9c1748f671f9633dc8ce4a9fadbe3e4c32791771f862a7c7e385c31c26078c02f8edb00920ba42198f671f9633dc8a34a9fadbe3e4c54f8cf985ce3f0254fc5fd1d225b7c7c991771f860fcc016864f1ece2a7c02f8edb2b3233de1748f4b1f952a7e8bb8fc30b6a596c7e5919d1e963f02465c5fd1d225b7c7c9864f19f23eec67b8fc11196384c8bb8fc71f860b9c16d83f304323d9c7df816b02b22a7a465d6df1f263f0417396df1f2617f47488f6711963f168be8fc291975b7c7c98fc105d23f2c4658f4ba3160b4c7de48cb80525b7c7c98fc105d23f2c2d9919d228e0fcc32b8fc7046a3efc16981590f263ef22fed6df1f26193caed8fc70b56232c67c8fbb19ee1a8c7e082e91f963f140f9822104663ea47df85d70e6217f446091892a6a036c7a54fc585d23f2c67c8cf72bb63f1c8bb8fc305a60b9c16d8fbd1ece3efc36880370e621bb41f780f31f89232eb6f8f930c9e397c2e685cf1f963f0c078805f1db60b4c17388ca9c17044470551fb90ae229c1df86550bfd468635e91b091973d9c7de849f2316232a72fc03f1cbd459e02094b4a2cb3f3412b8fa6a2873f0412b8f9aa2734a9c30050d38f8e3bde8c481cc9c7b38f476d82511dad38f612e82531f2533ee7788fe104a63f3267cccf904c2096c7dd4cf99f92094c7ed4cf79dba3bb412a8eda8637021c18d4cef838600f2673c11f255133768bb84ac99a313fc9274cc3922a493a650c3612645311625e84bb228512fe48888010eba12fc8ff4bdfad9a526a5a7c54f023e0d7447e4ab3830248c218dc50d0635273e15a808702050c6e18d8172939b1c848ec874493970d6c90b48d98a864fba36fc17924620e1426288471092483c8ea93050f3918de2aa955088a3047c9a14007969e01545598165000e045c08f8ce7092a156c93e870b2b2223942578cf7249e33bc66183b30996152446788ab10da113c04b8ca10ece061ca3d853f0c9e106c96c8cd0812f113c0ce8b4f000e045c02a8ab3023e339c0b2959119de49f467b83651966233c45591d5115221dc18085490ab61c2c92784cf09f212bc1d988e51986047408c89cf139605fcaee8ef719f6065c1ad87610f5a19a43478cdd07ae119c49793cb08a2019404b9740898f113c003811702ca2d3c02a8ab3023e339c93e8cf72b2233bc1b28cb30602156c385924f09a213e499f444f800e045c0b28b4f00aa2acc08f8ce724fa33dcac8836517be0ede0e484c686cb01545598b4f000e05941ab8117023e339cac88cef0a92156c385924f09a249f467b9529253232843b08cfb11b20eda003c165169e001c67785590c6e32cc0e396492d7e4d7cadd858119ee) (ReplayFast.packedGroup 6 0x47547f68196a0ff0eb452990c914d53fb645a8851115220f40bf835f0656094c1c24a5f875a297a20fc72b074e279c3ae855f270a1fcc2a7848f02fe226c20f87f71116483c41e84ed06be1e6c0e8879d0ce61c6446e41939fda409c0088023003e006494883ad0aaa064c4e089c913ce045c1af907f2409409e81289c09fdb0044011801f00324a443ab854d091e157c0bf93850fe6226c4c5c41d136d260638889e706be1e72465c37d063e1c84813913312a205fc8b4898b227222ac3f689811fda409409d88cb12fd44e61d691d524024e149ca93c7227225fa8b4c9510ad2054c1d6801100461d8486485fd12fe04e42ac811f03923dea899c3ad06ba45a48bc913323164c8452fca5f2192291a8c5c3ad0022008c00f801912c643244b85133a47245d44548b4f226545e6390856902a6141442d5169a472200490091cb05f645a481295af0db636449e38964a2d306041ae92792472200490091d5075a25a49c29395278e291c89cc11720ff1b6c8bc5027a04e41fc818811f0a9e064a75ec0691d7944ce89b8968a1671c8491b507f8e423fb409d90270022008c00f8019252205fc465c77f119641f636d82fb2b5d409e81389c0a0ef0bf4b7941938022008c00f80191392064c94850318022008c00f80192521409e39084ff0ad258641d684ff0e421c148df9249095a0b74295900d03521e9a812c3ad0e0a39fa80fc179247e4c7280dc7671fe9403e0e4810e9ff713fc38284ac9ecb1c147b24ff58ad6061c8b44ff389e2505a732c5571cc93d962808f649fdb1594282961886d306ec1b44fe788be38ec5104fe38a4a149ca9d4fdf89de4e027ebc6e51d1d39762968e5c9fa31d9c966878e9f9f156c9409249075a169a319c0b70fe915ee2ac857a845f18cc1174fcb8a0a1d127e2cfc716d23f145674fc787ae0ed48ac4fc5891e154420e855f023e23ec5fd8d0302f253dc9ca4fc38abe107477bc89b1ded3f0648892010a9a3f527dfd2472a3d3ef609a92ce9f771d74a0692112b9d3ede1ad94068bcb17941d690c89f5b5c2425a93e08f2719bc81945e589fe1e4a15bc2e3056e078a29bd327262106161b681bb0ad6034cacd90cd2aea0abc7d68537030a1344270805d0b2e17947d9c24f052d3eb60dd80d32b3643341578291053206149df4fab841241f218dc14906350da60c3876706d20d4c0d7834b04da56727d4c1bd2c0d3e8e0de959a9f2b58d43564ed79dae3f727c9c5591ee73dcc99d4f9186f653948074f73899e4d9a3f0c7610fc13db61eb84690cde56e4a0c4f6b86021c540944f6983ee42ca7b3c5f320492376a3484510b6e237276fc75d1dbd3d9609a84ac9ea332849064f4f829206d492f4f4d91a2045ca354f4b8ae612dc8ff4f498a0a4d2a7a3c4650ca21d4c98c8f458cde5c9447f4ef790d610ea777c66f1dc25062775d5552b793ba60a494a69dc357e4b5889109c7f0d7c71f4edfa57e1e6a021c04324ae04e276ec30119cd3b6e1b087e29db319bc32891329daf1344aba4ed3837a564a74fc6db29593a3674687469d37141495084850c3a484c2ab94e690432084a01816a9d3304fc91e4e978dca5a1a74ac481231908ee0ea81d304753a4e18087e280eb13a41da846107ae01d2748c1c506de365a747c1790efd3a368b596b91cfe012c9e64e8b9f6608447c84e858e46181c3a64e378d96530c36447e98fd2057267cc2b12ccd33de15d88e383760e8a46fc55b09fe1bfc94148cba70a1fa494b48c18e1657da42dc01900460544b0c48558e421424a9b874c908b41fc10690769043012c1e6481d8386564a3f1c17909da55823c9d0c90dfe156c75294088de30d4c32f46ed89124c3235bc48327e9197e158957a8bfb007c011818d22d117ee0e3957c8b9f153caad458982f248ea1e0d1d527090c86245916a85a712148b5422d87ce5b3c71b42258b7a1acc32f41e98c7a1ada0f2c047233d01c62e0944880bf026c22380379042091a002d6df1f4e00dc80c805f03ca001412a96df1fc2173c169917703e60ba4173825b1cbe08c4038822501f23a147708eeb1dde3b4c0f48ede844b406c7fa8fe7203e3b347b981e98e6207a2038d177043a08c42e78e5f05a607cc17380711eea3fa474d8ff71f6605640148cf900a61f1c0354071a2ee08742e78e5f05a607cc17482e700e2089442d8f651f6e3eb47d781e982b2232a038c6a10b5607cc2eb81e91d2a3a7c398807128ed07a6190964c80bf00dc00282550c9e017c8008fd30b9e45dc72f81f30462087474b90051f62175c02980f9200659340f488c083cb00dc00282552dbe07947cd90011fa608b48bb43219dee2302139c5d7040e17fc95381e6845f1a5c2ed8447018a19dc42287dc806f5b7c806803703cb0b6c7d34037adbe3e9c0f28037201a08bc17382e9204e3fdc0168f7502b209cc1698fe884e7127c2da8272845f0794016900d0b6a001412d825505ce0c847708ed302b20ba41698eef1dbe127cb6b8111045d0c86173802d0b6a384c174823105a63f447b48fdf1f9e056424f827382221e4c117c6570fc5079601b800504b60954b6c81e51d263a147118e9a83cb576c7ec80f11dd501c68c481f303ca089201bc03707de0fcc002825b00e208bc74280ff1dd108be07880f91d3101c601b83ef07e6001412d82551dba3a4c0798fd6806f)))) (q (q (ReplayFast.packedGroup 6 0x164c3878945129224e4372835922211eee8b58e61231a05fc2af841d08c2154c5258fc512921eec49c4fc5a2d63eccb409021037a25fa7d9c5531f65292e2a98e61128a292c7d9c3b509453e3651e8cd72e0624da79bc9b1137227244db903109de597c76cc8ab1d23475470ec17f1ff1377685390c304aa4432559c37901a60a5a535c14914bf141cb3f4a338ada07224b9c77924024e22402c5690ab21d849a085fc8fcb0eb48b58e171e6d0c661d683af0a0612146ee41998a120c5ca5e41938cde443a0b2c19902ca26e418c88050326253c530897302fe1f949d888ab23aa06541d68117023e3fec52947e588ce11ac518913914cd064e0088023003e006494881932992066449487e5023e27023f2c165139205fc0b2819903261c842b4880506de1e9c29e90cd10b614240ca91d5115628849d845ef949244e451141938632064c50e8199032624cc0b28a13063e26e44ae85ef141614243f688ab23aa48043f28a1b25e20d6c990837922d11f961d69395278e045c08f86db095a28422f7c3ad08ce17bc9d890c909fe22ac50d91d50e0a1f9218cc193063226aa4c4c8a92cbd17be2f78a10863326243ca85a10b3628cc348831f0b42007c18c9211055e034c7d943198022008c00f8019063128ce0088023003e006418c80110046007c00c8977061a33da4c4ca3313111f963f284ac946705944e48363030213cc93c938722ea202445489191372107c89b8577146645e24c4c199125112c63909556836f06dc67c431986da25da0ccc165032626e44d581c1033220142588989098e0d6c0088023003e006471489b1252213bc2338319027605244bb898ba8e652c218cc31903820aec1d28e1d1c5226c41d68f6505d6270439e89b69313070418c965d098d201640289690aaa153c52f41999372066445484b108d6262ca4689889317066445493b7137126262a3922c913b0eb451190c9145906660b28199139112c60b289c8833326e40c989ab08d612c40cc48058a8e4832258d20f083e19bc1b19423017a0044011801f003255b44bb41998d2626e40c989ab063207040cc84b10a470abc73344b188d6290453591f312e605fcb0195bd0962572a0ccc5a10b2619847894165832626ac4db81992d3215049ae89b90abe1074402848f1d2220748f9852302fe227448489e12b7a0592402d4c5138106660c98805135640940cc897f037e25468a5852d219906660c989ab038e26dc2a5848f13722014494841d0a0a157c0088023003e00649af93ff033225444c4817f023e1d5c44f888b2936121c4bd41999372064c4d589b71252004481280230272007c00c81992521148e4b98971137216842cd85930d22197476c896a833314149af944323e6152c247841d0abe16842c9817f023e148c44f87fd1116526c4c5865d023e152c276845102fe06642198f8c931738949ca8a2c900b064c4dc83ad13162014864855927fa28d44998a112d7e122c4ae8a0b11f6285a51ac1c723c920165599025033a071cac99569146a3f148f9880512913f163ab88051272250c49a894f1f8319bc7e34805900a21f251ac5050aca28d243ec97314a6299c47d8a30900b10740c0855f2896200440292fd10fa29249128a229567286c2af8181083a24cc3ab8ab31002067418f944b270e28741ad87210f4e1eaca6f852b0cd2285c81296bf1f8a2842559c75725fa4094508498b8326262a51ac72110b5262e0088023003e006449b89812b7604e44b09567146926060e38a0e8327064c494898b130203344f0498b832624a44c08ab3242226e40c0835d0022008c00f8019252215544c59083027652c4930880105f64804ad786db278d262e3ab81810abe279c4c58c44930326044e44ab39302064c7e08ab3211247ec4e45205897a22728fdced300a947ce3ae875714d5422649e8ed312853f061af908913cd2ace4c081931372157c559893d204a247449c817f091e153c0de91e5126e252420e87571dd52ace4c08ab313910c6e0da831a956746740dc91e50a1a15ac0a496190e220eb40088023003e00644f389e125224f842aa91f30db639fc7e089c0930326040088023003e00645598976a04f0d7c20f4ab3937226048fd8ab3075a48744f38721210604ec8ff9175115244dc91692050aea43249b39026a45b15248c5521d86ba26e44c091fb15664d4ca63846b1466150c8bc4ab38eae151c559921106ba060490e89e6a4230044011801f003225da559d08302760044011801f003225dc2a3875706ba06048ff8ab3100220fc900864b8c960caa8fdc193125126060c98981211346744944e3b88c6580c454951e9303064c4dc91fb12521d5c2b5850d0292586471d8981115138ee286856b029258643ab91371c761fcc4c0d20f130138ee28690310a8e42242b581492c321c441d692410aea045c22f8e3b06be47cc36d84ad138138ee71d8a30a3f747ec4f0520d8a92150c8c5520593724224516857508be38ea8fdc193125214342b581492c321c441d690c913ce27043ae835f2a2244da8cec149210545e61d68a4921922992712c4851c49232e2ac85052675064e4658193137131161af84bf188a226289cc4891c4944ce1eb84671fbe05841fc85af05fa5012813c46b1491107e3ae866f0f35064e818819302fe107c83f875d204e297c3f685491156) (q (ReplayFast.packedGroup 6 0x4f1c2aa921a819f26e4247872f0fd6033c13b891d02fe398449b4277893a16940b28593019e1dcc38786e5002a57f43b985a10b26258432e926e819f1cbc00a81651372033c13b89491ce628b447d8a3e84ef05fc008849d00461cbc09c80150072059418f89b90b42166c4a2869104ee20142818fdd126e235c4be4805acfa21f408f894f1cb6201243ecf8b1f1e17cc3378a3084ef0c7c4a2849d0fd6107423282771ce621f44a749458ab21594a218944819f258473983ad2cfa257c06793308fd7152c2a789608e5f00e4397935d13c11cbe24e85a502ca164c01c935d0e1e17f637281c5206909de2af875d1ddd005613b8a43007226e427890310e5e17f43f5801506b6298cb0591751152597c4db47eb93ce26dc3ae817f09e25be471a81bb14ad17f627889371e3e253c3ae965f115610740bf831f0abe5be497e8e351bea24e40dd855b124217f49ab8761129d1cbe397894909e20eb4b8b88ab14d224da397c7ed057636442a488ab23aa480445484f1063e157c1d685a1003e28fc3ab91b726f254749ca86db0ef628dc0568117095a13f450f83d70fd62664184824f04c238bc12d8e4f0e5e055c4494d918a9222ac8ea817f2b8529a690091d50a9205fc3ab951d2df21dec2198e7694c70044011801f00325abc4bb4a4b89fa025e2ad83ad012d290e81882770072290c52589e714af0044011801f00324d5c4bb4a4bacc600e2521c2bb03820c2c7334277939200e413b8a2b838a20ba13bc039038e09da46bc96125ba290213bc039057609da409c11f1ee109deaf580392aba56ec00880230272059418f85a50b26006424592b702120434387808f06120e8c13b82c9046e0bd23ddca490dca2992169c6e5145900e61e18039135605943dd88d705a640c40bf88cf0a9222ac8ea8195022e25b4714881292db0eb425484ad0ab61b6c8db89e085a70044011801f00320b4c94843198a9a28aa169c9c912da0b4c7148318945713ac3ab89a38dca25ca18cc49d0b4a164c9b4870f06320eb4008802322de0c7409c8eb885a727244d182d31271268e73289c092db25b44e082d3139125b60bf92c713c24da44e448d78a16140c27e89c910270044011801f00324a4446788ab23aa24a49c289c08f770f0c01c89ab02ca0044011801f00321eec94880110046007c00c817f119e152445488ab22ea47540ca811710264e144948e5326d63c1c4bb813b23fd204e2a4817f119e22ac8ea8195022e48041d68007138213f425489b70ab656f44f047bb82ca59e401c4731836a052446b472d836a18160a492b882cf53c49c241558aaa4e543fe890b2445025e3859248807305944dc83ad0f7600e404b81550ab61cb40b38a57145613bc62788ab23aa18144b64167812e055425589b902ca26ac3dd8039012e0554396855b2cfa0c7c1d681671cae204c2b487610bfa1cc4b0284a88e6324f418081172a464a120b3c9b902ca1cb4278846b0aee26e40b2872d1156475439881171346059c48e49a38ab60c044d7816712bd1cc62ad83ad27b11cb62ad83ad144e298c52a84f508ce15dc45591d512d618162a49241022e4f620aac0390f76290c24683c31b460594b3e89b90abe0eb45258a2714aa292451d83d7091e52342a193e7076a181445488ad22321cb439888630bf2224c87083f9134605541878942949700e43dd8a43091a0f0c0b2967d13620eb42f99119136e0ed44e04927924e291a46bc3792ae5204e2d0859b14aa26e45308691100b19bc89747b1836a55ca1e1c16513b1025e3dd8039012e05944dc83c314ae28ac534846b2a32415a1e1c3c302fe0594b3e89b9091a290c73d91271cae17cc5168a1f0eae38ea1e1c1652cfa26e44b4895f019e119c2469126807305943dd967d135626e41d68a4b000e20144ec88d70f6212741938e7f05da0b941758039019e247418090dc807300e418090de807305fc1d68e5b1292418c86e90f31cd2155401c85bb05fe398440983c28f63235c00389d92cfa00442d280230b2604e43878d910f62396c49c8e6f12911ec63d885f3145a3b7451147b186021ec4526938527921fda3d8d681060216942c9870f075a3b744bf91310dc61b740de855502fe40147fb8f75202638c4165811d023239847f487b107853646067891d12e2259418086e52c6e364246bc00713b259f4008802314d604e457187611dd63cdc18089b108d217cc15188d72db53cde1d68e5b127244c47c5849f223d3bae4948301136217cc87282df220d29ae1d6870b1cfd201618f85a50b262014732870f14d62762730c7570abe10747754a6b936217cc5358e6f138129ae18f880513c1292e0b287bb1356292c5318a672e06250c5358cef130529ae5338a632e0629ac4a14a4b82ca292c4ec4a6b8aca29aa525c5a10f76166c34881652cfa26ac4dc8a4b1cc219bc79b97031cb644ba79bc1c319de3d9c4bd4e61931a5a04677894e94971eec2d0859b0d2226e452581652cfa28c42f981bd2051311608f8f8a949719bc0de9032947b41cc79f8257215d1eee4d5816513723cdc4d89031147a122c0bf8565063e157c8c6916b0f7639849b885590bfa1d447c6841d0aa6292c7d9894f188a24827d9d7031f66294a51ec565063e1eec9b88559128b1d842fe47bb891645ac8c6831f0f76251451b817f147e4b1c51e49458b4a) (ReplayFast.packedGroup 6 0x553c069844a889311244d844538ab6406a224c9b90066119c81588a9115a22ac8ea83d709e2483c38a81870abe0044011801f00320dcc06994c10276224c28c8e1f08a64a4422489b68bdf17bc26887ff830e0dcca6045ef834600cc4ab89c1119e22b4938856b0e5659fc09d81490bde24a2169c2d314451f0e1bb818710ca1384a6047998dca1dda2f7c11f1c2a26aa0d1c76d1fea15041bb8187006613c44dc94350f52138433481b3017a15cc45488772b0e26da0c7c71525c247a2033c1c72ab90196a3f887910da154c20e855f076a2f7c97e818f086d00ce032921103461fac01985ef00ce28723cbc1c72b2517be01987eb13b2479c4f3444b83e20a62019c797006627642f7844b0aae15643ca89b90b42166c0e395930d2240cc2c985a10cba0eb43378a491476289c1da8e8320291e5e01985ef0e33071cab445ef8066068c4ec89b9141e17bc2328461142e389450545ef834600cc22585571422123c2a0895d02f226e42af855914361d4c507841d113e222c97e891110f227642f78a171c4a282c40e8e1709d2114449945ef8cde4ecc260942e8897112c0d189aa88972764b248032882b13b42a788011006180c93887c320fa4a5a1d3c5650762125c2ac8e4283472764019850500ca00544dc80110b42008c00f859b0032269c0d1964700ce279c34883610aca0e9c494885b027e1c449f58917100e250a1d3c66f038640ca0d1c9b71c4a26c42308e25136226dc24583ad204a554c4e0417d82f2068a0b0c3791b2d00ce01989c880cb276400a89b900ca26dc0be816123ca3b4cacd89fd140607762a88f4682c305f400a803302c105f601981bd13910586acd89f880cb019452089d9002a1c8443289f280cb00cc4ec8015137201948ce806713f224c476981bd204a27f4ab4895913ee23ec4f64067a4162762032c033002a29847d18a06806727640b080330fd623344f34033802a269c4ec8161136e26e42258463030e15140ce83a712363d3c1b990cd298224a44d58957027613cc2ba88a9115622b443b91d510c649c40ee80330cde19cc3388449000e12ec38c87972272580c4d8817b02fa44cc03280672e8100ce20a80328897112c3cc841488970d6c0c384630a8a0eb47a780d3125206cc4ab84f3275604ec45488ab115a21dc8ea81dd0892235c29087530e5e278486489c08893157c22588970a363fe20eec463083a46040ee89b10cde44e4003441588c6151425a84c10ae251849d94161936e00544d389d90892113c2f787211372118c1d683af23ce50949dd866913c219440b0850d0ffe144444e8a0b0d520224a1441618ca2118c2a283ad075e15d43ff8511115222b435686a910ee49c42f5945d098612cc44e89331416142420a80630116058410b8996913b118c01c45ef8bde001a402c08922bd17be2d0859b0d22279c4dc866f0ada26e423183ad075e14448199123225603f407b848d1e8214242198a39082911260088023003e00644bb89b9002a276489c8a210bde227440289a7128a26ac4f389d9227226c41b089b9227228841d6902b115222ac90781a510da11244db85450566257c26293e113c243244e083b5219610dc130843492bf40ac454917512870044011801f003252c49484805900a269a44ed13912c225144b188051286287c5188a0b0a8a22742ba49438ffe250c4af8a0e92c744e44b145efa272288400a89b90cd225842f7896392fa1ffc4bd45efa27217bc50f8669144200544a1895f100a283a4afd02b113b328445445efa27228844dc85ef100b0aec1b388048bdf19a43ff91390bde12744af889d14160ff43418a3092bf1ffc4af45ef8cd244e4349896312ca21dc454965f291a13bc2f749658cd244e4349947f0bde1a0c7a88a3092c7282c508947f28c252324b0c9f313da13bca3f88771311251639093ba928727cc9058a4091af151420e8f1b2e4a114c45484b50ae120161a892ba8fd700544d343c386b652c213bc5f72659059645592011f49033e288844f13c25c1c4d540398a225c1a00ac3c3206226e401c80cf09e205fc2a4827708d615c445488ab241e47541b2801502ca1fac2a483ad0e5e06544e081170ab64f623f5cf1f129d1cbe2a492e682cb26e406782770a9213c42358571115648047ea87ea802b005413b89b9019e1cbc0678549137213c413b846b0ae222ac8ea81648e5f1524278846b0ae222ac1d687eb14d21cba3f5c54909e211ac2b888ab23aa05fc7fc8a3e8e5f4de451b41658a0215240bf8195022e25b200ac9b90072033c13b854909e211ac2b888a9241e0d940b281c1002a142c0448e532bd60c548ae89cf28be04ec05e96711e3e263200ac72f002a033c2b6848c8e5f00e44dc80cf04ee11ac0e0902086cb1d74a154277802a0d9401c40cf9392005401c80cf04ee07142634277802a033c4b58039063e250c13b8a65128a299c96e8983037e131a13bc96b075a57f43f58a48819f00e40088023003e0064067827710fa258a13bc9b90072033c00a872f04ee16842cd88d70d22201452987150cde4b6c81981bf12fd20164028a6b13c1235e4028039019e0c7c4a28a4d10fb071cadd4805819e0eb44e087eb864e39fc08b86db02a91cbe9ae8e6512ca29340bf855526ba29340e28e351cc228da13bc3ad127224741938e7f14d605fc08b86db1292))) (q (ReplayFast.packedGroup 6 0x20ec40c406180c20092020c0410cf525962e08410901b0fcc4064963899259821a3c3bf068e11da4a7c42d129d25862ed957f079e19da4afd0bf1e2a096c848495d92ba09741308253209125764ae8eff04a23c3a4aec25504be3bca4acc2ff1781142e4e393ce868313a4955408d8a160234901433f86820cfa117c057045d253e2da83f110b2220cb72422f812608ba2bbd4410aed252671e9108928b0f2ca50974292871b94b6e490386c2240a49cc4e12dc524de3b68d70901b00b477c4035806a203249ac0272be117be27385ee9267155498c407d833a28ca03ac54b00e9018603e806088a313b422845b58b6a5b9a498c7211f95089631e8224924f018c743491b89da51a2489c5b7153d23ae2a49676821f1dcc08748d79cea0052249c0a90925227e716801490f738e400a46718ce246ca43ac01525e921162b08c7c905f157cb4248138aa24fca3fac4652c391fae2b690788fcb152ca7a47bb89de313a3d8c08b2b611e4e1b08e488e533ff47f082150e5208ac75047299fc23ff40fe8fb88e1f15244c5468785d233722fec047102256aca5a45a59f024362263c2631e31084610884c7209a07f41029050842316944228209042241ea2d2d039206e085c81e44c783ea07ec7b4444f8b1e002c127439b8d0e0e6c34c869d20450e6e7ed86951fb10c8e8678f3b04c244a20c7cf3b2252098c8364033806605fc2a487ed115222ac8ba91d52472065c0c78bda824f1a3cb9b4033955e0e6c676817f0a9226ec4df844f17b600cc45488ab22ea47548ff95412482065c0a18145024d00ce2a488cf0aea33a41918033000d113e1cd873119d90e6e2a489bd13824fbc9ab8ce90327496c5ed418f832633b41cd800706f21fb445a8851031e0e9ea8c87ec87371fb42a488ab032633b445a885124024d948598ceb19d21d5c3bd830104c20e22191c4711999064e3ae8fec831f5b6c675830127b5019e557932117b500e6235803880ab070c4174033937a270447a4015831e27840199031137200540c7806703261fac4d583fd13ce1db41ba805485a70a7c89d405580aa1ea2067c30f25850156169819d0cd21a0c02a846b019d0b4e0ce8a330079064e0c789e100ce26ac019903103260b4c44f892919ce2702169c033002a40c42aa818f00ce064c1698179075a0c9c73f81170db606543fb88b924e250b449442d3833a403c5094193939200cc00a8cef00cf00cc00a903100ce272446788ab23aa064a0d4c3672e89019e0c787eb00661cac1d685a50b26019c0e38367055e06a2033c03305a61cac0338e7285a70eb473f89c1031e2784019818f206226e42fe83ad1cfe00440118139064624d41698a23023e071c7bc4323875a39fc19187b106fa0e6c00883ad1cfe008c09c8937023e26047bc439b875a39fc51b4323875a39fc19189c1075a0ed40e39016864700440118139075a0c8c37283b51292071c409432388c21cac2d08593149a071c191865d0f7659f49604323838e122c81041a98e1e0c9c1a882e50735063e19181a9031e1fac00a8033137240c44db8179016e0e9c7148a4b2a7a166c0088023027257ac5098a47127a0d4c08f8ed4874f0e9c231846114490e9e05b95eb02f20eb41d3844f0ab6368c263859b148e249c4758ee7023e070449e459baeaa597a263c0b7144a1fd4511444f86a602dc2a9841d0ece1e3c327843b10ea1ff47fc43a79426282c8b8952914210c8e0d4818f137215649b495eb23a6122c4ae8a0f141602dc23087e4835326e401980150fd6063c19190310ab20e9c0bb936909165adc8b581a9089e0d8426389350602166a263cc69098e24da2cdca230fc624d2263c3ad08c231a488e83b51271113e66b8a31129e294c09f830124790c8e00a80330352272427889e70e2a0d84b8c83230a2a14840bc95311fce2472191c033002a06a44e489e72e32255c49489b71fce12ac05b87f5138106a63f59317031f1fac0d4836b002a063c01e80328353063c00a80332bc2063c26385a10b361a440c789b903521e4c50e41a993721fac0c785a10b361a441a9900913cd068e26793b4831f0054019818f034627244ab89d10e5600440118e7319de59f44d88a6b125204e42f98c451381068e00a819d089e005401989b909e211ac2bb88ab23aa255c0c9c1791ff226da0c7c7eb002a00cc4dc85a10b360dac348818f03460d4c0d4819312d506a60e082af0a921c541a9872b125249ec1ad839d05f60c24aef41a38fd60dac4f3418f8b42166c3f5836b0d22068c0c781c714c1068e0e38a54831f1fac4dc866f06a6443a00ac015134e068c019921106461ca4acd84e1030e0e9c0d4887b286624a44f089e7060213e41d680110046007c00c92911dba063cb5389c0913f0c04494487b837e26aa394d211037a497c9084323a42215ac019872b02920c8c52f81a383462722191d2110646068c1bb91c113910c8e9088149034615ac00a85a10b2627e42839619064600cc0a4856b0a0e586439585a50b361ca2401c87b12263db20d1d2111006068a44ec2fb26f512a692482ed0951200e09e87ea8f6328dc3728a3e8bdf047c9f641a383464842224c1490f61068e3f581a30892279a225c4d1298111262f78453006626e4224844b11525c5c46789708897483c1d6859b00322784a0394392836001c1ad86690566) (q (ReplayFast.packedGroup 6 0xe84201849b050a1b1a24dc78b05760e841d2848909360284b7a858f0b2e191c39c86c289371e2c15d88ef0749100e15d83a1074a196445996f5014a042424483091c090da61ab849b0cb60aec1b491af2cde002c20183090819125e8d78f1c8807126c1b4966f001646bc32d82bb073a0e9413e84030d7603f4120840d83c63c72201c49b06d2132c15d839d050a59bc00d8013014e43340a880a5003e002c8d788bb1e3e15b408393f50d92576c20185df0dee1b4c09c82f88807576c32c81d70806023c24b860b26da0f9437b850f0db1100eaed8613081a100c24c86d99342138a265d66f014a007c0058013235e196432d81d7057649b490984cb0d76187c047810689971d343a384c909961e043c291aa86d3126c32d86590db2122435a86bb09060054a9484f30a92117c2b888ab0c0622a41b4876703ae0aec70183091c0a0e8417282491c5a391402786d7069207bc2d34e458ece39121a4d0e9232e0d22702d6f511660e3c009800b014a023c0814e03a2ea0e741ad96f50676558c005801b02720bcc36d891b17b51b66a94849b0cb20aec36c8e4f1c925bd4005801b02725bd40528109071e02a419d836905e61e145eb80b71c06047c5ed4e039c0a380c19f4e498ece3922172c76705ca0b3c7214e4f8db20da424d86590cb6075c15d95eb1166028433c80bb0cbe5364004803b01ba0c24729859903e20a6435988bf17811b6624d86590cb6075c15d8e4f2bd622cc05086790cbe46e406e8e530daf1d9c16386f90dae1b62729c5a71c5e0a642f186c89c9f1d9c15d93bd1c930e7478e8e4585c60b34721d2cd0f1939063638647050e38c4720449b86ae1e2c24d82bb2a2e1be471e86c70d86117c2448a6906b60e741d08cf91c721ce267cc39d11df0b8c69a449b89360d5c385878a8937126c1ab878a8937152427982bb0db6126c2c785970c8e1b1c361845f091215c4455860312361ce45ed81bb19f11ce618487410c55126e39c849b1cba23ba24dc49b11df43345ed473986ae0aec36d811f27aa117c36585eb03ae1b1c143891b0c0623bc2a484f31c86131472282fb1c821d0439c89d89c8b0aec142839c9c87047c99c93c305f6018c1ce810701425bd21e1c13f25a2246c17d8887073a45d41e14e419c761c2271ec1d71c5d38ee36385dd0d9538e607b8d0d0bba1b1a37bc55b0ec61bdc3c6405f8c72017a718c3af1c2a0052027c0f701fa12240274e2f8d0a00542984e2d8d9203ac14c40d18cb20aec359829901c6037406b80d1002a0094309804facea013a714c55f2d3d389e236870e9c4b1c04a874e1f820e0a1c3634e1784a63cba4afc95f1c2e387c1298f289c3f428c70bc26104aa3c2a66ec01b19b90ffe24a83fe9c2b120c22b4df5a2ae066a21cc46f076a10e2128c0051bea09447ed4df5800a3f22128c2511f41368e069954a949325745244d918ab612ba6b8c3630b9d1bce34587870de5339e128825d1e21323e64790549493292467382632081339e77a82591e09337600680ba991f425412b8f1898fb131c86b4c71814246e246dcf0120aa094c82547838f0646aa37ec60723ad1bce37986fd0c3e236a627c91b1561311601d80ba97670c241214b0b853a426412f825d1e7d2c1e348839a95e340bc1cb90d6953f1a3439393ba840b08147458fae840b08147fb81f71f3d08160fd82051f31068e0d1935e94d304fc279870e94cf323c2f98c7081030704040816a94cb1d9c1aa8bb294c70b1c36c496d8aaa4cdc4b68dff10024804130893292db05e44b64a61a3be045ca85939494a7294c5e04a5f8a8e56f4238948a94af16bc9e74a539662294c61c4a5584a60caa529c75702f21a0461f42b583820ad4b344a4d837a479231ac7550c6a1dea525c5552dd929264ae90532126095c78b49018a9a1d4c18087151201291e1c28847109e290e90792471f592906aa38be090a733c45a88ce90a92214c89b4a3f99e244dc6744a3ba6de53b48ea91fd19d128e651c8a3b208e096c77d4a3b84c609647864a399e6641ac12b90a8946f2cc417f8b50944328848b78a3385fa2ad2518c18106ba571a516c5090e424e7a18bc3170c1e1d1a513ce7f24c65ae2512d1572935288e286831326fd0e561ca8fe0944330ec8b78c46943f484c28482df0e89179e03585e72a4d287612b8e40942716347134a11840e0f42312c6f30db10f460139696867b170419e84e30c4a13fc1e84a0f800a3bb47e482571f41282e2e182310c51189e2e182310c4d280e284841093f30054ad28690902b014c0e683f5005220524fbc51f0a424e4c21d49f38e1a493a4f6c48127f52786583953d09ce13b458549818ed21dac9528980935f11cca0989ae93a305fc2aa96fb278d25964b2862c852707540eb8292939f11c4ae595bc92fb25f47584983930656224dcc6692be926c6a0086c30b7f17042df92488aff06e42bf499984de429a160c111005e2bc41604997839240324c6c7210a0a56bc2df874c93174e54a86817492fb25f48434989a56605b24c1c5550ea214ac8ea9201032a4df43bc4981a4561eaa4bfc5c922c125f6109903a92f70a8c003497782fe39824b6c3611c8a4f824b5c1c328e120ee34c8932889f1d741af83832412526442743cd879a113c1e546198622186224bc60b03ae126424b8643263d206610093ac8cf7) (ReplayFast.packedGroup 6 0xce0198cae842307f41084193938226f40c94af38b8617343a54ae599da0ff46754ac3a83e2af60bc854911e6299e62980069343117400a492b9f7e2422477c2fd2d2522fe3298932913b138426883110c3e1d2a18bc7212dd61e9c34686890ed20c5a422cfa5000d1dd6b1d846b239a2e5a18bd229062d19360de928d091614b42c184d1294d146628c864c858305d49e39395058254723b2d41b06024c0448c46f1870622749ca46d982fe1b563ab86808da70c2c976449394ce324219fc493067d1ade27a8844895345f4254464d8a2e4a7a323c5f521a23b3c105906e8c1719bc3a985510ca21074b92886b11fe1dd219cc363083d09de27b806904ed0cde19c8337092614fa2f2c365083a3b822ccc507037205240b6459784fa02aa2c3cecb20d2084c88345279e5e4434292c25b214d143e085803b0211138e5c5857289b7475c94144cb86e61a14ad6449b874222cc0554369892a56548cf4315801a0aec0e0929281a3070418a9470801b0d5c15d800d06d20344022951703c60c241d280f701de0aec3648309092f136caf6445586122f3a009c009002602ea206c0530bae5632201d18527590f0eb3290b6869b1d9c1a64209876238c2027c3f31421003615d804f01a20824a79800d06d2384c02280dd2bd6182c11180bb01460f0c3c586b305290f0e0e993750e121be432c8e2f0c990da615d800d0693430c172ce17214d0826aed83a500ea043202dc5e300b507f60fe820904560b9485b81f521010b960fb8faa83fb417482a821503fa3ab4115903e858b082482e9055042a3ab2104c2c51d7e082475d42c5841e52da11bc5870ced034615d800d0157429cb5190c2814f0ebc1d884550029013e00682bb0d76013c07b83a5208a01d611a8e12809f1aec00682bb12bd003615d804f06ae1e2c00680751a6a0b641b38fd0801b126c1ab804f0576003468686c30c8e34d2006c00d00eb013c24d83570f160aec07b8e390b2e1b1a006c49b06ae17ac055804f0f161b6c0dd81c7001a0aec69a95db1c3e122424180d1160a2bcc57e807515c9013e02783570805013e02786590cb609040eb82bb06ae0e7445996f50016006c16280ab02720a1413e86d503c6029c35d823712550b1615d804f06ae535a068cb4d19ca0f0c5ee404f85f6196432d824103ae0aec1ab830908060e3c20687672a5209241728e450dae38bc0278e530d9209fc06881ef858a4652027c1d704820d5c36b936d049254a43b384030376071c00682bb091203f435d804f06d222fc0f78348881b0aec1ab91af0cb659bc005840c86d331fc5e48b3b154231d474c8c6c84830ebc1d8801509065112055c0ab06ae3c7c43e800d0e164a643c5853d080643341c790ef2cda2f72055c55b06ae1bdc0eb88bb05760e741d28283050a09f471895170e164a649e882f126ea04dc0f1860b014f1b2407e8240801b0d5c006878b014e14a40eb82bb1c8202ac006878b05760da407b836719f10da637880ab8ada029c2ad800d1e2627843c586f92a2e1b6c2f28369057638f4363845f091215242b888ab23aa180c055834182fe0b267fc8aaa81572afc561834115790036053855b0a52149c292856d0576196c2018785037600348d7966f0026002c00d80a502a204e424b81e32bda0c2438e84cb05e6143c16480ab09c6166435b83e4801b003405387850cb2156c15d86d3073a5bd419d801b1c351b4e369840305760e3c7228f1c801b100c0dd86590cb6029c2ad856d03ae0aec004800b001a0044b7a8151073a4b3416392bb059a0b949b68e2f009e19fc364850f1fc51b4e20180a70cb2196c0eb82bb2bd603dc45980dd259a0b1c72940a78da61e3c05380a1235e02ec3c784030f1a004400694d906ce092432c865b03ae0aec37c952905ca0b8c717804f1ca61b2413f80d0814f029ca6c86d30f1a0b8c24cc2bb1e39029e369878f0806196c3c681d7057659bc005801f014e1aec07e86d9081a07b411e82e30481029e45d878f2cde029c009801b003e002c3c681d7057624ac24c95c10db3196438444998f1e196c0f1808f0cfe4db424c89a10a7d19fe33f86090d911b4e0eb87670ec61d9432480130016006c00f80a10da64db436c86bb0c26182c047892a8db31b4c20181d70ece19243b1865b1c7a007c9b6878100360b24050800b0eca0aec36480fd0db20e3c13e82410a6d1b66b2581ed08191b4e3b386490142007c3b2876305761e2c36986c3050a33e2369c6d31a6917961b48a6c849f1bc412745df814231121b4c36906ae126c0dd85df0bca1b6239cd26d2741179627981d7168e2c6c2a288ef2b9e1ce45a885e5169523be78f8b55168e1b6c32788a9115622b48ba886d24e2512c5a092650ab62d2c4778b490906341c5a296cf08da5332477c54509e6118c20e8435093e356a36ccf1f093606ec1ab836909e6075c15d8b471636151436c8b510bca2d2c39c88ab0c060d045a28489290d1ce6b99965f168a341c5a446d996aa13ccabb927b2b9e0d6c6bf88ac8bbf126c1ab836905761e2c36d85df0912120c07b80151a6a191c36185eb0df21b4c3b2878f0ab62d1c5a28b4900ea2d2a369c78b0b9a075c2d3860b03c6002cb7a8cf88c8f1e2c37c878b0b9a38f22efc78b05761b1c3658e3b050e165c08395db1a69165e32381d72bd61c2224dc3570576)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a5432883810bc902662a78451023e4a5c1dd815d05fa01bc3e387d50132030a208c49d09ce138c45591d50b3e2adc24e84e709c622ac8ea936f000e0e06900886d0ca20e021eac3d508e2001a1c0c3812c4d0f5624e84e709c622ac8ea93bb0d1e0f5460f8a910daa308a1eac49d09ce138c45591d50b3e2ab2058c49d09ce138c45591d51152153c0588463083a10449c283d525c62ada208c49d09ce138c45591d508222fcc5448bf70dab047c32885e5a60a15da208c49d09ce138c45591d502f21cbc24e84e709c622ac900886d23aa2b2c56386512c4e4dbc1c0c49f24e902c624e84e709c622d442888ab23aa22a48ba854f07024e1492095150236048c05883d506ba550451891ff070a051406287d90fae20e418382a5128224fc3d943d59532297c54a4381893a139c27188ab23aa0e04560859f17d90e0624e84e709c622ac30191cd06d7153c5528c97076a11420d8c1752e364e5205fcce900e60e0405f94db07aa06c42f28aae83634d1c295928c817f33a455780bf036233b41ea838100e64da41b592670db626445ed436bae062fbc1b58c691a2d06c61ea80bf060206c467540bf99d20e047d183d5017e2aba1c0cce9155e0f541c0841119ca33344f080730daa0dcc0c394c109a204ec26f88cf115a22e4a95961f24e246ec45591d5115215747fc82d30a36310444983ed0f6232fa28bd41b2a2624ca208c381001a1f0c0194381882233a2039c00719d201cc28b83810f4249745ed47a1801a33ba376c3750f450e0628b83d500e6003467786ed193a33342a981c30a0e05fc3d08bdb02921cc4069844911ae54ac0d5835b0a5a060c995838105f626f48da43818702211c425920f117254cc9458da88f4333340e1829d054a2f1c4ce899b0e6252cc0699655190a31ec22f839e8ddb00346778bdb0c8b021c0e18507061e517a2f6c17906ba4cd228bc0730a2e00340198f4f17b5145e666817919ca5d544674073800e2abc67485170bda3e8c2f684f907aa0c0428b807317b604fc376952b19da507c32296232ac623b4404961f12321a743d046ed97b6158c2ac8375110250cc34787112d7e336465f87e107ae17cc73e88948cbf4074b6d45ed87aa145c03985ed0ab2575c0de80bf19f232fa2f6c3d50bcb0c0464e91cb17b5145e0038aaf19d20f541808ce525961fb2208c00d0392003401e8bda873f1d742b085e480e733a4557800719d60f542f6830100e606c40de8516836333b48818bda817f3274b818cec80e706c437183751f46155418084f9137e26ec5ed8179199a194466c80bf08ca107432f8c41197e140c243808b073e17acb448669292a1374388841100e6587a371c37509021a3c22d84dd2929197e66681b106ea5714afa41b1993a5a045ed81bd29660de40698cd9036257cc0d78ccd09c2121c29e87ad137232fa2f6c3d50dda155418084f92a56339466687ed08e2396494490430ca222ac37186dd0bda15dc8ea886d24021d4c3aa930524ea293c528865e8ddb003436a87c30392145a36ac00d0065197e451885d122500ce64e803319c90f560068cae873f105c20984dd07aa0ecc9dd866922b10cbe8ea8277907e2bf205fc13f1496047408c85630aaa0c0415285f50712211c424884b22ea480445c93f7297e587c05f80c10dc61b7425d87170c6a4f3a0e2d2df2db504c613b80690f8a21a2006cb4b02620c54666800d038a04c43768cbf08da40ac6bf88aa8263003409894ab17b6071400681c102f233342a982af065e15d445591d5032e02dc666432f88c611c419781a91b9d0cbe238846d1b490716006830b001a04c415783511e1207146724131801a598c197408182620202197c32f062a0e7cb31800c873f32745ed865f073e00349ab935d19c9197e0038c9d17b60e7c00681c1199a197cab486d527fe12046758cbf24d2336236acccd19d2503c48892012b7a33aa32fd35719c90e7e45d832e86a714ac1b7839e865f33ac1b58c91199906a6044832e801b00345a5413d82f20452006c1a9001a04f40e383510cbd06a600686d5027a0d4c0e381a88dab04f400681c706ce0abc1d183090a2e3f846f182a11905003636a800d1dae04f2006c6d506d632740068aaf027a33342ac81c72c9255a42fd88bb181a3744b2c8c1c981b1d742b08553083a3034a258e352d5930366138c290fea303267cc7e12ac922ee78f8cec8dab1b5445d813d037e4a34245852d035b160c26881ac8dab2abc36a88bb0f2e04f263ac721211a383236ac6d518ea327236ac13d11760dac66681c7091655a48108ced0af21b546e984611b4d1b562bc86d51a2e118469648bb827a071c6758517999a10ee3318657205d0dae0bc817f17dd0a5e06b88bb052d04f65a58aaf19f204f4701800d19ca33e47018ccd06d6001c157836706a64aec23887ed115621b4454920f115a13cc2ae8ced17b633a409f93f12a5602f42a980b70caa10eca47841b0a2e107444b944d19b1385e3f68e059a1a22aa701caaf19ca1fb44558ccd1aff34346754d5b822e243a686d20123aa560267ccc9d16962abc6728ccd1db21fb2648c6d5193931fe4e7800692cb259420b4c7597b604fc9d78ce898db5c8c4884bc981aa00525cbc8cf1aed2e2e3f991d522ea22ac7a546b181123aca179c6b105e52c1645488ab107a475457ed2010581) (ReplayFast.packedGroup 6 0x22ac6808d0d19ad1e861fe8ab68ed71daca778ab88ed75a742e78b0e8e1f1c3c0038bdd17c62f9489b87698ea60592387cf4f000e1c3c3a4c54f0e921dac48485210ed11c3e36d870f0ffd1dae2a7877f0e922adc55c8909238d1da63bc8cf30bde2ada3a4d247111e44dc627470f82764be417d82a30712212c4279271248e4a5c89b8ab08c531884b7b40b18eae05e42a7883f24020cac12d877a80af02c431480570386381a0d8d1d5107e06c236ac2a5188d015e31480b100ae153c67e86d50dd7015400346d5a68a0a8c36a8a4107b2328a36ac653268a2f840bc86e319a6337c05b8ff908ca58a2366c3b518211aa626784e1019d18a631480570a9e33c4273857311564754336cbe102f23fe4669463399fa343466946298e6202c2271d5d1065511e608f854f270a06540bc8bf48163015c55a862908f2536c058447980ae29042e78be0816318a402b84e317c205e42b189d913aa274c4eb80072a42047c276854f091e1bb467e81951d1e1fcc3fb87fd0dc21ba48ba92711116242c9fb931d02ba114431a969b1466018c01683b319a60ed4662847919be02c4037866d114a1f1a314c62908231a0c1bc80d3082118a61bc84e300ae18a467e81bd293d18a63148057000e328c9c287570ffa242c7d246299f46138a300c11f093a214c65144e380ae138c55a8cf129de2f822f2c54f252e17568f7845089c7015c3e1849d19462ad427193848ba73dbc800849f2015138e8ea88ab147d10463d587a909c25b1202bc0570822015402b84e3082116760eb81d3131e2922271ce190e420c4cb0786db241621ec47a89c5134a58544ee441180ae10a4208449197822f54a138bd6885314143908d1b2675104602b841106fa06740e4872109c61b6c747842905f60c4416f82e30e823e6c80294df06b6485c55082b3092110a627187212426377c36d8e8f2416489c3a8870102f2158c2a7848f29be0d6c558859d0e1e52c4400917523aa2264454819708525c2457c459da29a585455244e38e421274913887b0ed2138c17d872129be0d6c2e792171561138e0ec95008823104402b41d983b2003c01081d302720bd2259c4e709da2a4a208d0b329b62f740f089210e42537c1ad90b317ba536c9b3921705f6139c4ba92270ed61d4434191d9082213343a389750db648a42f482710d861b24327845f17a205fc3bf8a930aee2a62208d0b312ea0df40e4868311623f944e6405780ae05cc208444d8d1e005491541738e421434189874d131a56bc0e196b72ad214ac8ee86b10c5205ac0b982ed1b720aac11c41b1a40206c2208c411000d08160da831b0292143418992ed2842517c2ca859d03aa074c08b86b1040a49044c944158a5a06aa208c0570a9e0a8c20884e70ae622ac45a88af2402214497d850d0e420c4c51187490e9a1b6c38185eb070a0d6c3d587a70cd21a3c34686890ea21abc4fc877908d62912208c7310e42288c905854f17ba33cc64f835d07b30e14b91884887ab3f7c062438194a62f321bbd63319e507863f694ef115647541ea41139a2a34dc68a8d191a2a11a4697405780ae044c0b0c1bd02c1044e02b811307b2001c0f0872106f24f7c0938ab709ce153c2b988af25f622ac90087211faa3e94560875128b24ee20f0c72124a619a41bb876d030e0d3cb9c84e70a9e15cc45792fb116a21440938a9f29821a2400a84d103c22c042359229082107860f08721024e139c2a7857311562ab4235838115550786b9c81e1156d104615196db271e1aba0f0c4e70a9e15cc0f088aa87b3015c0898ab081633f1c20e84650ca2157c24787f30ff21ff443b887125f6242c22684350d5a1aa4b13877b09660f642d782a501621b844504113919a044c3f688ab23aa4e1400383bb27be32921ddc7ed1156047c0f0d1d524020782089c00702264f7c67941138a9e327c9c287fd12163f5202bc05702264bc41ad8bd70b9e2aaa089c05702262aaa0bac7f323aa1ff441e8849121605d41c183850776488a0aac35d02f206540aa898b0fe647548ba884923fe0e0c1c2814307770a94461411382262f5a0f0d3051f49044e09f8b4f29de044c20a956306b659cc64c4113969e04fc0bc811f09da1c842a78c9f19e627144e496331d1e06541ad86db0fee5254344925524e248ac94b815d05f60bf40318c430556078498d409988361a3c4f640578132509402b811315122a540bf83bb152611c4319411382260eee9fe848707731564a3787610e0256bc49887890622239a089d46f0d1e05e45588aad09ce166a02bc099284a4bc41ad85cf00ae4ff42438481000e2f6447d8bd480af047c1be81c90e0240d47bd946f25e21dcc24e828b050a0a3c13c8fb91f9a3d4c7f0809b00ae030c3ec88e104aa40bcb22901907721bac36686d102263fba04cd20b013102c630085d30baa224a04cc0990a9e123c058841115122a6454a8a9302fe39841dd8a9088230f543fe890b17c62f44ade800687ab4e145e840b1816255ac3fe890b156e001cade8aa487771a3c4f6853928d902c60bc854f09da047c5a781950efe1fdc36d927111164c74a4d82fb05fa56bc62893831a31026639080b1093a139c27188ad24e222ac30191d5115221dc1ea846308220eec9eb854f08a20ed408f846309ce5614a2e969b098602621ddc49d09ce138c45591d51532)) (q (ReplayFast.packedGroup 6 0xdcc3ff856b01a60acc104815d0523138426b84d1113a4bdc3a289390c220a4414c81d70a621dc4531445785fa312a1d5c6db212d0afe15f86d10f8220d2102c17f0eba0d7c1029240860f4bac5e4925a816302c400342f399ae0ed46644205822e0bca0edc66f1dbd033631d8b0e816302c40ed80cd03b60c1c02b83ab08fa153c2739137115647541029137116a2144a728c52840b00c42868149040a112406983af07620054b0c835b08ae1174388845f0cd254fa23ec3ab226e22ac8ea88a922ea139c2a7847d26de045c28695e518ce52c4152813b019e312a23ec3ab226e22ac8ea854f17ca052410281b52842245450343ab86fa153c1d5968319ea20e464f43ab97ba0524189850d089206d4069921906b6517ca1097310356267c08b8177054a4e5a183c0b103b63d3c02b847d0756153c3d584e7226e22d4457885125f60c1c1b082a318cd0c1e1aa82a32db60c1c5e086b90cd22f5c23896168d73035cb468bd717aa11c42fb86b88c4b1d9c38f82c70c490c1e06b844102a607cc04382ab060e3adc7ad883700a21f5406347ab97ba05e4b4e82a3266a02dc66743ab875644dc45a88af10a24bec3d5836118a51eae5ec846b0cde52945eb43ab97ba0a8c1d5922e88fb33d489b88ab23aa2f940f0c1791ff2335a0edc0b100ae076c0f093fd23ca2934080847c80cb19bc032447d86fa0deca7282a3218d07860ed805708fa1eac058877303c118ee6178b4f1a7507860f0863a88fb076c058805708fa1eae5589137116a21445528ab906be314a23ec0d300ae047c3b9854f02ce18ec89b88ab115e475430192fb270a4c140ca819108a2147c1d98f7f19363264238836b0866142423e968d07ba466c207463b80ae059c64f89c7138609960bf93850f6e0d7c3ae877f0fe61fdc41e920f11160cac31d832882cf33d40b38ca683b702c402b94570f560a8c0ed82650a9e2a1c1b08ab112060e12411c3610dbd09962a7811f2d860df40e48bdd226e22d4428838905fa31cc5e041db830e0dcc4128ab1226e22ac45a91d5104621441c482fb1076045c3b383550e020d2c12282f903b64ad4132483ba56a0642412c7ff029a138409d84d106e6061c08f84ed267a0bf424e8825188644dc45591d5032202dc61f482586aa0aac3b58f7d002204e23b5c767069e0d543808a6306221daa3d5c175030e0dcc3ff84d1027613843d58ab88ed70d2c3b5874a8f571d9c1a78cf513ce54241aa870114c60bec17e834b0e96312c3b5c24b0c1d14be1af852e8de3244448c91d510a21bc2297d1ed220614bc755470f8ea61fcc3fe870e8e93153c3bf93dd12351ac606c92ea875719bc66d426784da429a0bac76b17c9057636d87488163015c133815d016205540e1837d06f653941ac8ffe8163057413380b102ea055418dcca503a32f8c9ab8cf282eb02c40ae826702aa001c0ba854f06be0a8c1ec417597a20ff464f41558a1a06d40a4900d28420b74175945f2c1e1d1c39186b10b26165492d40b180ae057428682670a9e02c46a38deb1be244dc0e888a9115622d461b917523aa21441ae91ff24820e1409d8117054a033c64940b180ae05741338ca703a2001c0a980570a9e2f941ae8155023605d4a8a8cf5226e02c445541d18a1a153c0da831b02924034a1082dd022e0b9c175945f1ffa49047d3874700ee4754aff88ab1f7244dc0fb8c8a82cb2b1c4128a8882bb05740b282670f5607445898acb02fe0d7c1d58a99107339344238c5287571d74a598b01204e20ec57c41d184ce05940ae87ab107205fc9c2835f0eba1edc3bf87f30fee0eac41e920f11160cac19481d10c7718ec368871b89da153c3ce871b11b920e6133816502ba32943d5c7ab154a20e4003483b9c52244241cc35f0a9e0f64152883b10722a1a41dc35f0ea6153c8f6910302aa14be297811b118520e6a598aab1e8e2ab2412d4b315823d1c55f47ab8ea61eac404c17f270a0d7c3f991d50ffa20f4424890b06560e1412a89328f57001c2a7811f2d861b865e894b319363d1c64c415d80ae34041338165000e015c55c80570a9e123c0ae8be52966335c653897719c5059613386e102ca0eee67991371156475455b938519490596003875307762ac40b2913687771d4c2a783bb193e4e141af87f30ffa0f64387d20f121620ec3cd46e180ae001c6808ab9077633d231ac1d503a608e22ecd1e12935162ea9684a484cf099c02b870f1a02162c7d18be319aa001c0e183130bb23124152836102f21b7c9188117027648822ecc1c30556198c15191e28b17015c38782671a022adc08f854f1f465b0c5f142678e1e099c2ec80070b16070c7d1854f093a0c4c5eb8f4717b212042c0852922922f5441090108b17162c2ecc97b266d162e0038fa3150e047c3a98fa512121fec0c880b717ad07160e28fa484cf1c3c02b858b000e17640bc81c319ae194433182a3016e3fe432f8fdb1dda1fe415580f1104a312c74e820f04cd17667d18be48b173e8c02b8be5000e015c55c815d82f2158c02b854f091e047c2768e8f0b9e04fc0ca86db0dc21ba44f289e30fe61fdc3fc87fd24e2222c97d890b263a0574228863505f60dfc17e80630766312c9a48cc907d60fc41f988930d5e17642c5470f80ae001c387854f0f460d843d587c59206314a3d5ccf305464cda3d1ccf5226e) (q (ReplayFast.packedGroup 6 0x70c28380570002153c194848b0afa14b47748be08653070c194934d2d6d0ca660c8c311e8e3a54610417582ea015c1b085cf00022ad20bac00106362ad402b80010a9e0ddc0ba8985130e2fd40a584790eba1dfc3f987f723aa1ff441e920f11162124485832b06521e6c1c286390da21c6c12a931886ef033402b80012966328c66f87b7083a334a18dc0cd00023e8c5f042bf8abe522211dc52d24ed074636a8006834b0d845f0417586be0d845fa414b82f205fc5fa40cd82ea033402b913711564754454917509ce00042a7849d17c2275c4e98a3b02f20d841ed81a52962048c08d819718ce485c04981450f5e20dc0a54175819a015c89b88ab23aa22a441e85610002153c24781750c0207440bf875d06be113c920951506560ca444d82fb13b2275455a8117015a091415e841b036a05ac9e980d322b64aca0e8c001194505d600080cd226e22ac8ea8f4f156a047c0c880b719a50576438887e819b0004678405780ae000467f40b181121224b9d40018162033440e8175019a08ec0ae80b100ae153c24e837d06f6539400081d1057e0c6c38093510c3a18441e58377053e445c889849f0dbd0dde61c94c718850afe1bb823a83a300040ae8175019a08ec05881f329020c6c11d80cd02a60ff43a9852f193d00060ae805702ea5394066823b0162153c00081d114464d44388861d17a22f745ea8bd70eba139cb1e41d183a22fda000c23b0ee6057402b817529ca0df41bd80cd01621274000838117ba0a7c52340018626054c34981f30c3e0ae4043824306b243b4760800107ce0fcc8bd90ea82eb0334058881d047602c40ae80cd057e0d840bc81630626153c1bb83bb09ce44dc90b8c6713b6277c45488ab115a45d40d291d510c652c49b78197027605140a181170246024c0ba8171100a1ed46248063198e1f6410b83d48777058c67943778a9e4cdc6ff896d122248041309318857f2f7489b88ab240247540b1826597c656045eb423b80ae02c40ae80cd0a1a0c4c11d870126a2389430e826527fa156423f86bb0d824a0400a859d09b509965f2817919ae3fe48ea88ab19ea5ccc664423b819a02c440e80570162057406682650476539467a81790a9e44dc4798385115222ac6538d01107a48043ab864a84cb057402b8be4847708ec0b1c7670e020c4c511935106aa058c30893150f1614b432c86bb02d2029c936423b903a1e8a0bdd26d297505d628680ce819b05740588057019a05d411d817b04ca0afa0bdc05701620574066817504760bec1be8edb02f6232c0e4849084772ae42428be482eb02c40ae817506fa08ea0bac0cd02ba015c0ba8ab9057f2a1c17d9103156d05d606682fb02ba015c0ba8edb02f702c415f80cd02ba0ddc36d817b06220eea1bbc74917c50afe066815d17ba0c4423e417589da047c17d854f203e2f92066c0b102ba015c1bb8175019a0996465845d156103361e088cb019a0f6c13240cd91960afc06643c186fa232c0e4854f09662f941e08921123e2a24549835f18ce403414e86f3053e2a121e0c37d11960724b9782651ffa44dc17e88ab07822f0a248c37d1f2112165a78ca686ef02c40ae837d02ea08ee46581c9261d05d6058815d00ae08ec0ba837708fb44dc45a8851115648048ea854f08fa2f8c5438bc12632047c17e848507110dde02b80b102ba08ec0ba83771d360eec1b08491156e153c95a8dfe892358cc3f182fd18910eee2488a8682eb05d45f283bb1d362ae46258cd7284e332223ec3fd07b62ada11dc23b00ae05740ba91371156480423e84d70f422a1a26bd137115648048ea854f023e0f6c5f18a4726321216130819088fb0d845f187532d922f5a0bac56d02e908ee02b80b1047611f223dc11f06d508ee058861f02ba0ab411d847b06ef12145ee8377156112161b08bdc88fb187c156823b19ea11ee282868b1e9253ac2458e850e3e005471b43bbad3a30bc6f59633161d08261af8c9e82bb02c4769815d0162082489b88ab23aa0eea102c83f0409082618981490a1a06d406992192e62517c10489c525650eee2a78149036a034c0d592ef284100062c2958b000105760588ed302b90dae512819082f7047c282854f1d36121430e82fb0e8a1374b9d840f00c60ecc2ea815a82bb02c402b815d02f60dac1dd845da26e22ac8ea854f154a4ad4a8a43bb95620dae2a7811f077647d489b86db11564754301924108a20ecc64c836b0c3a14249d084dd0912103a15fc4ed0a9e329c0bf84a319ae0ecc1da859b19920afc67143bb84ca33d215fc61d0a1211ea132c7012e5a327c621835f270a0bf43af417b816205740bd8ab1226e22ac8ea81870ece127438083552a2e05a43c58659222220ec24f90f7075a1ce41e5417b82ba047c0c38767063e02c43b9854f093a1c041aa86250f16545c0b4865904ca47d47c491372a8622ac87b91d50b6e06540c8817b016e0afc4db90db26da0b3c7124265823e333c05b81910fee222ca4d89c90e7233020b3c0b719ad057602b815d02ce099422e83bb226e22ac90089330ea64754454883d154a05fc1af832b04b6547222ec05702ba059c13283bb0a9e44dc455860308a247549c2811f240224cc0c884331931099602b815d02ce11745868d3914ba2964132445d95621d4c4048c9e82cf059c55c420586b208120aec0570162) (ReplayFast.packedGroup 6 0x4754436920117ae113c00341b189fe1c84382874b27761a3c3448a9f10b6495424a86192706183c1028017001e0084924815107ca0cf20aac12f0e0a05540d8829186260452102c52d0a560dd41a78192836306c4b4e8179000e2ac409f82a3246106c61028cf30e0a13fc2aa8ab1193e0d7491c91cb11fa20041ea8117095a0bec0d8938322f90816390870509fe27149dd81930cd21a3c30c83c1199d045697c8114832749540b4c44d277505560548bdc825f02a4000837d0066482c672812b95ca2f6a08ac705026a3d94189817108161d1a054c001025602a42828ed3149a3e8c0978115037a199cb86879511ae52cc0ce800702d21554370835f2c5e034c1ec884912220a741c1841f2a720becb548aac822b000409580a9296629347698114825f3e8c0de94b3149a3b4c0ce812f2e1a199c22f800702aa05a66528ce119aa331c1af95b7083d05562aa87530dc20d7cb1783d910922184488870f07061e743cd841f248212d4260869d2a5e32f2097d4b3022b33342a9800719d63d1c66c40a982560004097811502aa49f408b80a909562ac4552814786be15243ae81472481055609780a908f22ac45528ab70ea615241af8b05028e3eb413b8910815302a423c87ff02c2138438281550a922adc54e875315564ad46868681053e195c42489f7071211b423882fb15524e9c00341559e9e2ac208ac00102560454097815502d21fb445591d50a9249f408b9241260a43241d984ff0dfe057c04b855b0326172c4d287ed115a218c454920f09e615249218c670f361e7417d82fd0e221304941874b1872001c2f586230d3e0fdc64b4193a4fa4324025811709fe1bfc09d84e1121e0bec17e874b287630e20b4c12f09fe05542a487ed11564754382815f116a2144454920f09e605a4aee88ef187105a60b0943729821c441ad879d251e1d74652415f8a5a05dc8e24155825e055493e90c90096045c27f86ff0412049417d83d5193e1d74667943b0aa61d2c486924082ab04bc67982090ac215543a98c9f02fe05541ea83832412211c42484bb113647549009515126610ac66741558aaa1c141be8311286e1c449f0891123aa081208ac001022a05a2054c453015104563f688b510a222b493884f3025e1ffc27081150ffe04ec38284ff02be0e2408b84ad075a0a8c0aa800682c31384a1b4125824a05820b4c001025604bc4e4870509fe333c05480b719e61d4c34096c90cae147c48487fb10e6064408b84ad11d60ecc21e412f86fa04bc0194161a4120e0c26284b5260504be0978ce50ece061c1aa8169060e2abc3f688b510a22abc4e0818706e61ffc26884e10ed623bc620412f999a06740c98ceb19ca385c557412d836a3ba2095c12b02c229340968fa31da606f466b85572e1a52cc00a85050e0a4a1cb5c858d0b1e16542df9401026e1a44064835b0aa634040de8ca7000e0f6414e839a825b04ac000816119d904ae00083bb02561dcc83f8cf519da13fc93e8117025e04b40da85491dd211240bb835b032a475442488ab070615cc17d84ef0c0a0dda097c0a924fa045c18d8ab881531d9c0c3835502d215ac2ad8187092a1d9c29f927d2192012c37f84ff06aa1894a3d812f296a461ca00926d0b4e0f8430680250e9602a4167834c82ab15ac069837305660a443ff412b877600040aa841b025611f4475847919ae1c141948ab909fe0c6c08b924f095a14a429683b3070253041ad845724290e06069813b09be38541c08ce318961874244846305fa3bf420b432988f21c1427f88eb06fa187c188874b10560ca445591d50922045c2424491863649045664485895a45f41ac82f888373d3c67a8cd71a02385c55c404d809a104a0aac8eb0776000420d8cf511d6335c27f815508fd1176238845d0ae911fe55c8d01000e1fb4238845d91564754436920108b911f61dd8cf48837379c6668de11bca11c4702857487774f7c85988cd08360eea23cc149036a04d4a10441b8e621c1423c8ab1000e23ac55584ff08e215d445591d510da480420d8ab688f31c84093837908f2001c23e87ed1156480443691d509e61c1427f844f1c3a329223eccd5000e1fb445592012a0a326223ccccf000e33cc38284ff11d61c843288479109241dc64f8cdb188605fc2328e61062218648d29199091a39e223cd1d510da480420d95bd08ca34ba22ed6270db6106e328841b0ef5113e23886510aee106e93a93050766460a1e0cab107aa0f046f48dd719123e5c23290770caa3e521eac2fd18850f061ea8c87053e0f021eac2a307830e246868848877723340ba4381957233246718c4b00d224ba1bbca2f23690c6e2a487ed1156475418d43298a921fb42b984ef15d90c6e9208ca682eb0004095c37d0065045617d91bc819b153c2ec40658cde2f7a000c1750002019202bd60d02560ca2000c0cd03860c6c95b817900ae000467e811519a50ca6159830f010e021431a90e302160054ad3431b8636015c1b081790002153c0e88cd3016e4cd218dc0cd0386015c000960d022e4d8441141db861e021ca2f406582ea0c6c06685070002070c194806509164adc2be934d1869019619480cd0386141c02b800103b62fd460c8c31186a1d742ac932b0afa304422f848100ca30820edc0cd00ae000432294b308920d6c0038ca303a2076c66f4329819a)))) (q (q (ReplayFast.packedGroup 6 0x3c55a8cd30d9e33fa0bac2a5000e049c0bc8021001e334c3288174848b0b7416f96b883d715540bc836123da1d4c36d96b9022e470a0bac555016e241c7fc4151837a56ea092c70b1cfe564409b855911825afca5a4021801e33c40108175095605d40108151024e07ac092800f14821524010815300022e2c67e8b050ae612dc8ff8277100107ae0078125194505d60928174836345d415f84bd23fd058e0078cd2824b0494007802102e612ac0d8816319e104960078cff29b604920d8cf4f004106ae0a481b5243226220b9c00f000233a2010c00f156a003c0b981ab00420f6c5f041ab82e600840078c2d02f204fc1b094b1100247547fc8dc082e705cc0af4021801e008455a41478ab606c2010c1730356008400781472bba33fa0d5c1ab0002003c05f84530ece061c2ad87ff06e613440a7814d069e06c63858a65026e493a0d5c00f19fa00843f688ab24024754007958119a505ce092802102e606ac43d8001001e02fc1ad8ab50fda22ac4ea8c4d0c6505ce09281730566049401081b126ca0a940f5824505210a960078cfc83d705fc3ab81eb06550a463418ab283d71d5c2a4800f108220f492387fb11fe1fb42ba95150ef610c457b41b182fe0c7c01085490002003c05f812506b629043419365156a33f43f688ab23aa480491186db01521eb429e844b130506ae0078ab5001e4c845f041738f86051a0b1c00f17c20ff467e4161875e0ec44d041518292034c0da81ab1f7a403429682df25c90496003800f000201cc09284ab02a105564c095a282a300040078073024a1404010800f19fa06c46694127801e2f82092c00f156a008409287ed11564754007866c824b003c55a8021024e003c0a8800100e654a40aa870b0ab6003c0af816106be04920b0d5291945057e0078cfe82ab37bcaee8d3c82a3003c010812719fe001c55a8cfd025f1da43f64127804204bc007800100e61f0c0a3870b06f215240038ab509e61fb445588ad116a47544318851248202a408b812711ca364466f8cc5076611ac1eb83f902b25b6a0a3c00f194504be00787c31946001c67e8a5f19a504962a48c530546212463391d509ca330a054c4cf09c2057ca60402199e2003e00080a9001e008440e8321119604945ed812f0db647b4675412f99d6440c557972d05fa3102092c505267614ac9ac832119d9025e1ad8124811f070cb5240218042003c38296b9026e39fc2ab85052b7645acb5f80f702024f3425494b50e8e0b7469a407f9cfe12042438a27296a4f342c6858f160d00cea18947e80430004054800f00422f6c1be91e5199a4ff407b85592d7e515c1dc941f06f602dc79a4021801e02a4000802117b605cca0f817919d6001c676855522064cdc387819505f60a9408b896b188100860078001004200cca0f817919d6001c5578ced270e4cdc8a088010d3248044994033806605e4905807f0db633ac5578c9d29fa4e1a03fd20b2b5e0bec55791cb1939019e2a98ccc80670d6c1ae967319390086054800117b5003e054800f004200cc255837d03920df4a94935b1f2100ce0078021015200041be8ccd26b62f6ca0f81791ff21fcc8ba93870066058c55740218152003c000802100ce023c03f809724fa045c255812f000e0d842a487c4825f312c55c82fd2b1d025e2558007150e2f043f682fd259501fe1be84ab039201fc55e831106b657941aa82ab1fe101fe27f809700fe2f94003927d022e051c18890c9076604dc25584ff0ab615243808a8717a213cc3f6947b28762f5c455864f0e9611c443687112dfa54c203fc31124fa04dc864855b09fe1c041ad94e50ece0d54a3d92d528024a1ca1d8419068a0d2c16b919700fe07ac11f408f8042019c5618bda80cf1c843b0806724fa46f416e929880cf3864978835b00ce00860108ce517ba5a7493e8117000e33d415186de80431d84672927d2532005e16e91be801f04bc0548155001e005c09a83131eca23ac1d98021011e02c40a881611a023124663836109de0a7c633416187fa332466b84ef1c0a5c220a8cbe317ca2f5c3a981148163022430e946b0161045632b80b70d0218dc28f96ba811f003c0478bdc819f0c4c3828114811f23ac679969d02f2158c67a8ccf0ea625b46ff8911122e48044038933296210ac9024021826a13fc0b080ce802f04bc0548155001e005c010830707fa2ae470b8cd680430df40e487052e5a2f04159829f1fc1005e054812f02aa003c5ee8021011e5a740bc9065002d023e1ea8ab0804350dc388801799e633d455887532c7d003e1be887b0e4215a427f84950e0a46fca1b8745145a4bdc189861103920a4400b800f0042023c0a890e310e90a4692c9226840b0deca7290ee8363152422e4155825e1c141488155025e02a40d882cf040a0c1e55b83db1a0108161fe854909fe11fc66b41b18152055409782cf03621c8427f82052e024c8455b4205840a001c5558a5f154908160bc87ed2642260c457835b06ba001c97d87ad0d1e19a49dc8c9a8363081455b820500621fb445a8851000e06c483b8c48840b001c102872100624eec347866903622ab454e846b0a220a943568651155506c618881b0840b1c8438284ff09e61fb400388ab116a4754436920110a24dbc2279077022e493c61f861904090b3e5f18a870e0a13fc27987ed1156) (q (ReplayFast.packedGroup 6 0x2d40b78a8f024b499c36d81a4816b05bc9a0807f001e02fc0108125034a1b9c180811f07f21054275812705465b6c99e8849109605048ea860324e20644195815b016a02dc6b94125882a05bc2ac8124811f11a40474415a966008403f800f017e105418083371f460fe42f993c91006326a20ad4b31f460fe40108415220a106e1518376882b008438a834d25162b0445c880287f30fe4003408f8be6023a1fcd37102dd0f868ea883f09c50e1e88e94851e750a96152816f06331564b5b42a5804210541fc807f001e0e1c03982a506024e148ea9720854b10541f0816f0ab25afc00783870fc20a9418c862f0546435407a8f3d016e2a3a20ac387000d0fe60108387054a0f84003816f0ab25afc00787e100fe01cc1fc811f0602069436d9609082a3e2c16e90e4882b17cc9338be887f32484544891f0dd90f865f282a5870e05bc1f08fa902de1564aeb807f001e01cc0108ab9023e0c049c282a526e633243fb83f32a450f860de816f2c0e3e8c653438782de122c2bd84cf26ce0e1a1d7c11f01990e1e0b7937117c90c663179028834b153c1f0802082df06940b78361059e008403f800f06fa33bc05f83fb156d05be0b78be307f205bc5f1816f1f46069455b8337194905be18c81a502de1d4c2aa80210e2a01fc1c382fb12b22f6c27586e507fa47a44b98117121217ac44784a10766469c5ea894317ad0e1e1d78bda82df141c0d2807f029206e492e855500420e1c17d816f022e0ff464e953306be1bc21fec4eb0dca162a1c3c3af069a327218cc1a500fe008400780bf075e0cf4b9a835f038a3e8c55241b18042047c7b541a580420df40d28cef063106960d881a50a9e0c640bc838682c713ac2f9941102c50fee7498020863306c45f1831907cb06f41bcc3791b450e1e55b8325823e48fc01084eb023e5c1218ccd01036300841be838719de0c941c381a503620084372833d0a9e2a9400382a3253906c6010833d09160acc0d88683154a1b241e485eb11fe0c648ba96bc836300840bc86e5033a0cf42a78acd03621d5c1e4929d07c7274447f883d14a90c960108387064a0df46774325870e05e40d2832529b60084372833d0a9e001c329877712121fec4784387834a0e1c1f281c300aa1cc41f143e5870e069419e8021150e1b941bc81bd01a60f94af98007090e2aa4b778aaa87f304b429696b687cb06f4a5986e52de255a494684cf0a561e943348aad15565a1c55443e380421b945eb80072c4e2424482888f11725c542f881172c1a2f021f0c11f060247c4262944e870f0e1c0d280210dca2f942838149037240d49b1900c878b4c2439b4387834a3404192c33d1571069603f800f00e6015405f4125837a567a04cc4150afd025ea4b8bec811f19bc35788d310ee483c7b6407f864a00841e2830100fe0cdc0d283e317a2155caeb83c500fe008418080992b2204dc08b870b14d6289c2ca809680ff00841e28301013201fc092808f23962f92047c099078a0f8c03f8125004213e41809591022e2fe4af2858880ff0f8c01083e1078a0c0404c9591026e045c385832114d613ec2ab808f19ae154caeb81bd250e199c2ca845f00fe032414e835b070e212442591d528a6490469043e3aa52026204bc1bd012e03221e2c3c507c60f84151837715490f161e283e307c20264ac881170546208c54343e38132049455c43c581320c842ab84fb0e164924ac88137092a15940c3947b230e0f14a5a43e18642001a1edc5db0ced0f6605383e283b706d40ed43d5857218a21e0c7030c310e561aa86d681b30364265439387260e521ddc37d14410ec6016894e875f4e2c010439b85ce1a1a1c0c69b227d0a962a782a486ef38fc010434da58a0082040c30b01010d2e3b78a62867b3b740104337ae060082195c54f08a10ca601685b4863700345b74307919e0082007c72b001d0b3e3a9855500420d849f1891124021dec1678261266d0306060867085af1544b1442b785b60ada167c5551bfd00063cc8000854b13b4251429186c612fa13bd4ed004107ae6778be283a317d42494099813256ea0e2c301150d06c6566835d1535069601084f902f226441b086db2a9248ea0b2c44712c1026619081c30131058e2f984f507f5026604c8163034a2adc01081652c4a483ca998ab882cb155456681eb02c9069604c816300420694b819681037a2f920d2c1bd00420c04a7285a917a1026600381bd034a2adc0d28555038a05fc3ab9625150e2aac0d892e301322ab20e2c163154906960de802102c60714010830102c615540e8817f0eae5a04b12962f10920e245eb95bd120a06942f986a70d3a2f5441791cd17b1074601083010aae13ec5e88179027e498452589a5134e0d6c08b89f302a90716652968117c5069645c952324961cd20bac0210e2a155418083890eca2124425920111724c6434a961e82e71d4c0e24163a2d6155c27d8565092a5afc240810101ee12a43318a49066e34d20afc6571616435a093c3010bea31bc83b4021804205ca047d5bb0aae13ec24a85650ec22304383866128aa461c0d387a88043023c0a88020811f023c1908020811f008427d800f02ea09dc0b18553024e023c0e1919302be06940bc8021001e001c66f943f0cde211c3f9922f070606540e882fb022e25aa13bc175004256440928117024e) (ReplayFast.packedGroup 6 0x5bc13b8117024a1aa44324125805e0c1c45591d5000205bc1b092011a02560466b4123a402475413240af805e0c1c05781791156475401082d3025902be0178061024a0082000c001005e0c1c45a885114cd000604b802f060e22ac8ea88a922ea00842a48163061e00042559317025605e40d0817d098a050c0a280bd010e3fe413b819719ae26d44d98ccd022e048c057926b194251ac3ad87590cd22344665867301821b9c094412b80024c5c017830711564754454920f004201845f2940d0a423fe45eb400182c600bc18388b510a222ac90091d5115245d42a48061012e0e140b78179034209dc0cb813b022e021c354879f10ca04ac7fc8261000233520b7c02f060e22ac90091d500c209920b1c02f060e22d442888ab23aa008403082d3070625640bc812d9ff230fa094c307115a22e44558603004213c48fa8733205a048c52b412585a62f02017c09702c604b401782cf00fe060c255814119ca153c092402f812e058c096802f03620d540bc82ab025205766988006825312ac03f8ce5010e0c3c667871d025202dc6608cdb06d6035c3428f4c825301fc672854f199e1c7405b8ff919821fe41da846102b900be010802f00fe5b52017c163025a00841b081790e2a01fc90483832c5604a425c85130eb61d644238849096e050c0a28ca12c42475445e81970b5a1744017809302dd06c6167818380fe33ca0b7c9c30a15058e0b1809700fe04b40bc81270956060c0f9830f19ca0aac0d88007038a327c151835d0042153c03f89c7138605e404b85ed24620e14a69813b098613140a181451092212c04991d51172218c0ca8117024605ba0e2c00706aa34c20d8c4ab19ca4d9c354882b199e045c0668cc08307025c255817900fe00840c189c9138a310c64f8ce52da613ac00382b30d064d9c444939d199e336c68586c70bd6117c2448cc107ae0ed41fb96ff10c1060e03f80212daa05e4007931700e613ac2a78c432c22001c2fa83891092212c42691d511724bec0cb873b0e224eec33486af0d5610c4667416f900a1ebc66087c70389058e03f812d02c6049c679802100fe05e404b816f193e0d743ab818307065b5404381b119ca1b941f183c883630d7404b849d0f3e04ec8ff832f100105be03f802110ca13840b7961082c701fc0968179012e33d46798163193e0d741c28183908e212441e91d52402056a0b1c07f19e6008443284e102c605be04386a90f3e045c168416380fe008467996d5071221248ea920100fe5604667415b80420f24160412d80fe01845ee40859ca22f72030c097004204b4042854927de3d3c0ad89a7134a01820adc15b09563d3c010854927de30e464e844905fe272a0adcf4f004215249f78ca51f6e1122081c51700410216096809700fe008404296d5010a11241ad8f4f004201fc64f8c4326ee54ca042c0d3036a052490c80870556021405d8102825b025c0ad8731060e22ac8ea802105a6152462581b5025a4bbcb06415b812e1cc40934061825a060c06981b5029248640ed8085099a01820a0c07f193d049e03f8cf482370b2c9e9409780420df403f80970392049a04bc021012e046c0a0807f02362b1404b80210f220d3208dc021012e1c542b087ff09a204ec26f811b09e20c1c16988ab115a47549008a9d0556056c00382a321860d5445f8ab682b71ec455480d9155a0f5c44b851b0591036624180d8812f025c08d8307115647541a08aa4828315249f78aa4824f00f4543411b80fe2ac204bc7c3157101fe0938021028201fc007837d012e33bc05f854f02f2056c1b0811b0546049499a80b7157d046e04b807f001e00841be8cef017e056c1b081410a9e05e4151811b245e4cd4240866f016e2bba08dc31f0282008404b815b2bce0d8438a95e100fe003c1be8cef017e153c0bc856d0546314c917882329a648c499a8847109619bc091811b0986051405780b7241e22e443180c5281a1f643ee875910621f2c44282c300d6058c23a8ecd01f6430c85883312189056e01081410d26003c1be809702de156467782a303625afc0ad87e1154a2aa4b6985f3153a0aac86a41c580d6058a0d8c37d02de008404b855919de0504349800f06aa056cb5f8aa9034b1f84ae9415b80420df404b8cef1571050603f800f00420df404b8cef017e056c1b083fb0282153c0928aa482b7049c003809702de00841be8cef1f262ae20a0c07f001e00841be809702de33bc05f814106c20fec003835506fa33bc9b4967521ee2aa41da8aaa8283049c0b7876700420df404b855919de01fc1aa800726d2122c99d951724ce59d426786f921ee578c44f89250cf9049e03f800f00420df404b8cef017e153c0bc8324824b0d840bc875d05220f841bb40678a9e019a05ac1d32a89025e1528021016a04940938507028205bc2ac932b038615f4240841b17d2025c5f54141824e141c09282a5016a05bc2ac81c30afa0d545eb8c3d016e03e4771412782de0a9405a81270ab25afc5ea41258dd60a9405a816f024e04940a0936902b50506546833717d10496093800700fe003c05f82a5016a05bc9b481251519049e093814082b72a5419b8bf282830a9405a8021028207141a64141854a02d403f800f017e1e5454494e50361049e1f3807f001e02fc0b78127076a0d54b3a90f6824f01fc00780bf054a))) (q (ReplayFast.packedGroup 6 0x8161028429040a15e4341805506422d0c1bf82ad09161b2436386211fd62e445ce8ba7045a2e0a102c20507922f4a1bfc3bb063a437a1bbd00d038e2d320d2cbcf0b0d06261a0837f06ee265c0d2818904090f865b38b6316b25c442908c68831306942ac96bf0ec258243c785c503125154a3741898ab21f8488383e103122d8453e9681176906260c483e316c617cc5ac43e3ad022d420c4c18914fd0f865948b2b0be62c820d2c5592d7e2c7c1e4855907722da45b881a516e50f261bd8e4b21dd0e7e60c86cd18510dde1a08b4d146a0ddc1bf8b1b073e29b21dbcb95076a2e1a1cfc13f16aa2d049d78b50870709d4845437f86820c645a643779e3e0d021b9cb63173a0604730434d96e61b9418d41a18cc6068488643418cc60bfc886433d96c656f4a7d9238866f2dac5ba8b7106362da432883b506634434b6790f6865f154498c432597fa19446034307838e403217fc2ff171e195c5db42ff8ca619545c941a1834237a432a8dc285a72ec4b748b8c85a334a46e48af92cb2306a167c2e905ce31e2165c7150ea6268a152c001192a05fc15242c98002154c2aa8d62858700046b08d811aa623ec6b642a580023254152891123aa066c65542c19b0e00f460342a58eba32d4003942b19590a460008ad10aa600045688adb15b22aec05b86550e2a1d747408ad329662a2ca078e91122109deafd8bfc84cb4f8c65a41e18a0e0782104cd091a1e1b9468841e182924e320e5c0f5201907167e98ee304ba3e6a0d8c7670c91068632986571b7d061e0ff903e8307000461d417d855e3c720bac4811e72521488d417382e62c4c32b8af482e7194c32a8af882df204c0b3d3911285058e3308641292105760ae86530caa358a0aecd830cae357a0adc17f0281053e6a883b51abd05368338f2b04ae42920a3ccfd2cb232920a2c0011969050e9348cac828311941cf413b87324032096c7530eae3512095c001195d04a6232860a824f00049348caa8247000465541038e2a19bc08183d70a31040e38a85610be6200c1eb9492815f000465940a9800232da04bc00117a502160008aa680ff36043288d6080431554957400f8ca22b42000c021001e01fc000815306fa01860ce83b6801f003c0308021010a0004180921506b64ea4095402f8ec24d9cae684cf0e4e1c947e7400f805e0c1c455800f024500be03f800f0002054c017802080c30214010800106024854030807f02a60df400781c9261e5392042c07f001e2f72030c07f0002054c1be800f039200841808ffd201a0b7c16e835905960b6c81a8f7b063e3fbc7d386d1023e382c2dc88350fe21d3c40586ef03960b4c14f8c2f1fc205d41598c2a801f00040108301001e021418388b510a201849b2812880c3021418388ab23aa15240308001012e0cdc0b39514812f0c1c45a8851115a49c445c88ab23aa1574000802109f20c04653871505a65b6cb0f92151872001c1ad812d02ee146ca6084d10276137c8dd88970f620fb464b4085801e01840008021060201fc0939365193e001c0bf865f199d003e030800100420c041be8359012e0c1c90a88ab116a0d6c8ea885107120a74054815d0d060a4c00781431949003e18388ad117200040108301242a0d6c27c8153001e0cf405f80af010902a600080210602018404b8307116a21441c4829d115647541be835902ba02a419b8e1d19ad02a665381031949025e000802102a601fc054809719e605fc3ab81258d02333a054c00100fe00840928d3b04120502030c02100020c040a9800f0ffe04ec0a281472a1202a405f855b00c1051e1b98145030e1ffc0a6814f09be04ec26887c30ece0d3c000802109f20c040a9807f001e549467a89c90ac2051c05f848f023e4a5c2f2933d0fce1ef4151829f112623e40038c432c3e1ec41f48cc0828b00040108301028a0c1c45a88512db6001c0008021060e0b4c3ff813b115a49c48dd88b9115621b42a484e110ca137c268815b2a9a3124b0f80d90f62338466a8cc7083a118c05b83f3086d056e18388ab1a1a040c66b414580fe00043ff84e110ca0084180814519ea001c0b98cf2828b008403f80010ffe13844329525027613e467a8cf30ac21d4c2aa80d9199e336c32b8d0d016e1a04488851b13ee506c22287be82830c041c1884719ea590c6794127800201fc0a0833719e9040e010800106020c1c45a885107120a7445688b911564804454920f0e2a040c2f5961e824b000419b8126815300040a9800f0db61c2c2f780be810b00040108301242a0d6c18388ab23aa152404280a90f4d02be36d86fb0e1a1cdc956844d0e2258b204bcc9f0f8600ba042c52b0a7a5304030c02100020c04268813b1ab6493a017c37d03920212000c02f060e22ac8ea85490002490408b8125116a214404b80af0d5205149b3800700c20d746294061805e000418388ab23aa018470e8bd6828b00bc18388ab23aa000490088a9107a05bc1ae815b0287387466a4001800200bc18388ab23aa15240a18179032e02dc64c414380c200045e84125805e04941838143115647549ab81e0828700bc183812502f2000445591d5025b3fe464c412580420004017854900c204949f78bd0824b01845f24001800204941aa8097015e0c3c86f837f0556430a095c307116a2144094c97b0711049604b80af005e) (q (ReplayFast.packedGroup 6 0x43fc8619069041609cc01485bd0156263c66e80132bd6028432180250cc2011caa78d07166e118c59c42d387ce09cc78e90c320d2082c01580e11ec63a243e387cf2312229c16991070b622064adf830701550cc678e833121fe3b2c1008b44866309cc78e824b01c23d8c1698331220d09ce1f690ff04e63cbc8868431168d0fee074900c87db101c1f643f99e5e0fe488643ed84e60fa6797910d04c2430a1d8c0eb201909ce88683e901f2037c07890ff1ec63b2c1d886791c46429c88385ab0d420fd4139908b043a45dc87b8413085a2de21d8cecb20d2096485380a104de02ec8878047076243da1f4c3db0cf237721edd0c325d244321ecc6a708050f4e31e86c8879f3b2c87b968b06810f2e35a9454868300b42d78e892b1656fa198d0690b623b2c861820b00565a2c74487c70f9e02ac8c488a7103256fc183d08b0502443a169c5bd0d760a2e33086430155099ea8383cf07b5083613a910e834b41a4765825703d2429c887864304da10648d08f630d26441c2c385b10ba2594cac585fe8343172472f4189806a0ecc1f390ff0826062435e82310b6e198ca4187012221062621787d2812b03f4806407b8432094c853802707e616bcadf840d118e422c3e6965304fe3d8a01bc3ef085e16bc3e94035812a024c133402980522e3401a80372186068403d818901162cec0d28bcf20d208340fa91070456422a0d2c48921fe4434b7b842d081643da0c4c1a100f6122401b90c3006a00a44b389691d9606240d286212a9e1b2440885c70bfa18f41ef82158b4e1bdc33241a596762f3c105906883133b2c0d0807b091200dc8618035005206241ea86c71676082c0ff821520d2422c86f867905160b341a2407b834200dc01a802912ce2e345bf807b01e6036c01d90ff2b6a0694a5a90f707de441c3598cdd07b1069687f910d0d9610b40d2424b8b8e512203dcecb006a00a45bf807b04030fd41f89107034b01c487b41a1806a105487f8029175a00dc86186a50d4e1a7c8869107221e062e2de945482c70374806407b882a43fa01bc035005203c401b82b9167601ec35e81a480f700a401a80f921fe2e340c4910d0cae10b45d890f70ece1e3c0238ea50ab60f4a01bc03501f243fc07880df00522e347358e6d175a11bc2328b7f1732502c2948539084200dc8d081e5082500de014910d0f1e0b4a01ac029171a3cbc01a8037011601ec59d81632186062c5d6848921fe10bc87b840b220e1b241008dfb2115062e1508b3a82c700dc059c0fb201900de01a8f2f00522e340c480b3006e122487f8107085e43dc1a48f1d049651943b39298806f02cc0148b8d006e2eb2059c4071e5e00a45c690ff086210bc88690f701660ae435e8b3b22ee161a059c029171a3cbc87f8431221a10bc87b85c7006a2eb42328b9903d2058a01acf2f00522e340c48b7f006a017c87f80ff21860d2478e826122fa443487b86430b920ed433295291745017e218842f221a459c87b40378caa0d2478e8c81221900d60148b7f1e5e3b2c01a803721863c74130917d221a43dcb4583f1220e1aec87f40379d9600a45bf8b8d05722cec01b90ff0d82441c2c3917d2d1500de21883f5221a1af488340359d9600a45bf8f2f171a062418f8bad08de43fc2468441034202cc32a910d006a198431880370c860d2201bc0ed1ec6014420c8037214d00d675285bd06ed00a60c4831f0316122c02a916b21fe0cc4b5f9569060e03d407780dd21863b2c7b1805100863e2401490a72b66017c887828b211607fc40a8255220e1acc8864029866255a418380ef1d96062c245916b00aa010c7c4802901ba3d8c07a90c307ce028433c80bb20d2011c105803521ed0c1e1989569038e062c24590ff22d63cbc18380fb01160fb48618b6b053e2cda183c33103164da42458189060e430c08382e504970a1c36386c9049616f4332433186623b2c19b818b091645ac1988ecb280643dc18390ff1e5e0fa45bc83ef220e576c78e4331860e430c0c5848b21fe45ac02a83311e5e521487b802d07e229cc5be80431f12056424f900d21be44440e380dd05c62da47b19069053e00d601a87c91d110cc60c5848b21fe45ac1fd83e916f20fd41f8910721ee18541e543078566062e1988307218606247358e6d068215643b3878d0f1e171433091870c86062c62282e4866f03bc806433188363b2c1988f2f060e430c19b841581ee403219bd16b21fe521487b83f117021a9c34f86a5220e443c88685bd0bba5a8431e93fd0cb90cc61838189015a0d042ac87670f1a1e3c2e2841906910c1e0c4841501f603fc07280f12b7655a42c193ff21fe160479784d1066215648f58b2317220c1caf08336882b105420dd6bf0ab20d0220ac189068215643b3878d2d6e1e3c2e28419214e105483482571e5e03d407c8580882b284c76582e322fa0bb450590df1f12441c0ac968b14e5101e080900c87f746341f48b7914ea01a459b43ed87da10bc886804121ed099e1338f6287f3098c83443ed886210cc87f840721ed017639f805c87d345ac87f8331886210bc19843e380b23b2a0c4c189169a06f480643c9929a2dda1bfcb432bde2d021bbd68b220d02660a48098840b363c6cc846f1b6d06260c48377163608145a642adacae035c34288d10a52133499d422d96ae2dcc538965916ed) (ReplayFast.packedGroup 6 0x2968458ecb00be430c052910703fe1a4c0098001004a100c1698f62814b07fc0098001004a1acc35d910f07c643fa02fd08b1d9608d40c5805f220e0734887827b1ec609b485380a501be3cba052c01304ae41a405b9177014909ee10380532afe101c40d90ff0f9a0fd420641cd84f63b2c10380531ec600d487f83f521a6103201ac0f91e5e00d4765820700a607341e8881b07ce1f6c101c0c50882123202fc18b046a3b2c8458053004a16f41ec826d214e09ec887830521fe037c7978035004e095c83481e322ee012487b8f89085e017c80688170732549c10190de860b009413690a70b7a004c00080f91e5e095c83481e300923e24806839921be080c0ac95270cf60c121ecc0250b7a062c11a908b1d963d8c20d910f080e43fc1ec844700a60094a93881b0fb6031404d8419214d0f661ec9482883700942de81e903150f66101830d21bd062e11a908b1d96004c00090c303fe0f640c5910f07c643fc0708415804a0d246408f1c8317422c11a83d9218600940c582d3850e02ac16982e4881b0094b28806f1e5e00ac5e7906887b33b2c86181ff002600040128f6307b2441c2de818b221e541c1f1881b21fe1f341e58e3287b3430c76581ff00260004012881907b2206c87f87cd08162f3c07b849a88173b2c7978f1d2ca645dcb45418b831600921f6d245004908d615481f31d96422c0098001004a430c4bf823521fe0eb61f1910f28aa009211ac02521860eb40f9908b1d96004c0008235220e08f416983ed221e541c34e918487db0a1c1a4423581c203ac1d282351e390eb615480130002422c0f990c31d960eb487f83e3221e00944bf945487c71a7c16343cb87ce1014744802d21ed0eb622f8ecb004a25fc0f994551ec6422c861805300260004012910f052a0a64a8388b306b60dbc40d91891e5e1f343ed8827012624d406180c5054e29a43378cf487533204172430785120e82139c273060d0e0626789b086833d6412b8f548397072c23684631a95069e0d381c8866f36040008bb48663366c6d58dbf08c23752183d0f91d8a0fcc87842059b1a081216cc5bd0c86075c30f860724da078c2d3922900160d2cb3742d3a9c22f3a10dced51e46127c796420d88c2336a0e5cd4f08c235a20b2c1650bd1069672a8a1d1c1d04ee8a18ee2815f56cc3c640958b7a5a347194025812a02bc1408025012a04ec1119107221a02bc13486c321861a8c003413b812a02bc140910d012a02bc13490c3221e1a64003910d04d2430c0e586c2804b41a48868025015e09a404a40af9bba5c3c05790a7221a02541068695220e388c12d8f2e815f02541698ddd012a02bcb87910d214e0ac412d8f2f1c460114b2d8e11034a163409d91072e4e323410d83e285a75c3c10e8ddc815f377415980af00250b1e8c29506857313bc7134095812a430c88683db1bba098433c8f2e8397098412f8f2f1c2641a204ad10d2116072c797900d020203a487f8f63045e0254887413b8276437a138c27504e25baa141c5c3232109ce13990f307ea3b0a139c3ef07e23b1a110c2212201085610a90fa83f707ec4be42679ec23b441318f548443418c12c90a083f708840fd82071d4d08868318ec703f2421a10ad09f04b24182100c221043e125a0e7cb6916e62dac18d968716d9069670981e3061a1c0c3a3418989aa14d43d24099837202620b2c4cd0e8901762f1874300b9044612f91008007000c06240b387e60d02052c80d21ed0256137852480bf073c1d488570f66451c088911105b2436a014c0510189009612f90c2802700940598012804b004c13980250b9200fc01480378116078a014c0291e5e025487f8037220e0094009917d00be43dc1f78b788053025401b8025002609cc5e7808b0051025604a8012806f0094aed8012804b009478e4029a18643fc88386a7002609cc014916721ee0fbc5bc8b8129d21faa012c337002709cc7658013006e01ec797802521fe099c1f3818921ee45dc118821d220e2844845407b8b9207a48878679179e388c07c90a701be07cc10e910721fe18e47b1908b0d36059201bc01304e641a403d8f2f006e029488340379d96009487f807b1e5e004c139803507ea00dc87b85c70349029635e85bd0832575203dc02521fe3b2c834802b002609cc06f8f6300a201ec1f380a5220e161c209806f008e171c3e380bb03d222dc050910f0702429a052cf6321fe09cc01486bd248a443c2048447171211c45cd407b84e6004c01290ff1d9600a41008b7908e22e0435e82b90b0e2cd2012c40700273b2c13990c300260094797807b21fe099c0528413075a519427e841707be085432182e4814b3b2c00980251e5e01ec87f826704e617240e990c3020e491405382e50c86320405286650c12184cb37937505060b1c3848e4284cf45f487b842f07e22de203dc025002609cc03d848904cd01ee76590c3004a3cbc13980130b9245f487b82d3220e0f2c887869d00f50b4e13986bb04cf32041a440258026430c76582730cf201145e790a72bd602747b18025082a43fc13384130bfa51941ef82150c7a18fc36492990cc508562e481d30429099e9228223221e422c34f8639088e099a012c013008a02ec0518ecb0052105487f820116f211c43f596571701004e78e8ecb06620b4c0098413008e4f04055401385a6))))) (q (q (q (ReplayFast.packedGroup 6 0x120432988bf11fe242443b88730402393410f8c188707117c5dd8bbf170a040c5cf432f8aa2526c3f2888b0a3a24143bd412995be2b745688ad302520cba032cd8b1af235546b780651ac50cbe56f8add15a22b3c56a8fc115a50c1e5fd8c05101e2ffa182cbfd2cb23412169d3190a9a3332163c0431dd90b060a988c919690a9e545803d15b50a9658a8af915962c640ad8b00851b2c5c06a8afa85170fdc1eb8ad28513163cad4400f801e2b7213dc79317a509d6a59831f0e560a9466b425d9cc64b22123ce7f048608e420285e322e508de09f817928e908d608f8ccc841700041be823504160c045368cef1635082e3b9800105fe0df40758cef14da00d600095790dc62d1c27c800112a62d24151803508ca082c5a542358ee60df41ac422780022d12111c6530546314c111923080f7000403d42238a2a5a3a0eed4b3000207745a4420ba67a0e2408b884904160c9a10fcc21073e4e8a105c3b310da480493a42078ca20cba101c03d16a108066998d27244a34720f9c001168d079e180800119ae4b145ad41cd80022a0c53e8a6f06be54cc48c885118a5023e151800103722d640478b5c83730d7c8e4413d827a35820c5c4a718ad02360dc808c82df05e43a986811955059e65b80c5023e2d0a090c03d05822fec5ff816f17f903ae0008b1a81ab2b345768b09018f059cb2740c589d61b942a6858a818700045aa40a78002029404d80a716a900d618092a90242153437284f9071200d41e2884910961c5c3898603240222e4250805f2c821cd42d783f30eaa4932053c0010ea601ecb88409b860200045df809b165902960008a6c813704fcb59409580022d42046c5070b320b74a2f407d80022d4a03dc361163501be6868caa80d702fc18d405f8a9a53fa01ac4f9060204fc979402b8dca1d22012c0011661004e2a686e509d6487a001c05f07f6017c02d8ecb002600047b1807d21fe000c88383f5004a443c223869b00d5009613a826f2116429c103802a800701f487f8f6307da443c22380250006016c0098001012a32b2001c00307f6017a001c05f00b63b2c00980011ec6000c8458227220e00d4887807d21fe1a6c1fa844700d735442048d6a806b017c1c180039d963d8c02881f300be01ac8838035221e55fc203881b21fe1f343ed83f5088e000c03740359ec6017c765803521fe2664015c3f50bae014401281e707a2206c797807b0f9a41a4015806e806b3d8c01a805e80d73b2c7b1805103e6017c02d823120d200ac03e90ff011a443c223957f10361f343ed806b018e054c806819d0391023602f80250b7a07a203ec40700bf01f4861805b1d96004c000805f0136422c146910f011a441c10c869d18bd026e02d8013000201f476590c303fe317462f805f076243fc23580d718b1017e03e90c300b63b2c0098001004a017c04691070432317c34e910f050209ea046c07d218600940528bcf0751017e7658f6300a201f4861805b00260004012908b03fe317c02f910710321a7440d910f0f9a102c5e7945520d2171c015968b00dd017e76590c3211607fc01285bd28aa017a03ec0c3014e43fc86191070d4e016c00980011d9635f404d807d1ad6118c6af407da1fe430c88386a7002600041fa8d5101aa0234601807d2019030e04d80c3044609fc05540c3804a16f405390ff03e6430c765801300020eb484540a78762026e053910721863b2c7b1805103e6016c0098001004a0314887869d079e17446be82a70b8e209c40f87d5116e0a2c85386390136091c33a9357018503160628281004a18f410040c5814e441c8618f6303e6004c0008025211625fc201869d28aa443a053c1f307da017c11180a5804a02ac32191b080bf430c7b1910f004a16f4765805100260004845957f07c6206c87f87cd0fb60f2c20c90a70136080a02dc2af00be3b2c00980252186062c052805b041608648349107179e178c35986bb1e5e443c87f80a71ec609fc17240a78d661aec0538bcf0b921a4c0288093088e03143ee888505ca02dc16c847707ce18aa02dc0a50316017c0e68f63060e0a3402d80eb0d910736052818b0d26430c7658013000200940e6910f054e20a441387cb0faa087c88383cf22ee41a40158e89046e102a10fc051004a16f435d90ff088e103406283e707e2024c87b94491e5d073602886930026000401286b50d6643fc88383f5081a1f3441682a6814b017c10f81f303161a4c861805f1d96004c00080251ec6029488381cd221e1b241e782a710521f2c11a9069005609747448f2f046f0f9c1254235891245f20e6c0a50399062e861805f1d96004c0c59107043208d411b80bd051a0c1c887869d190e06ec0e08bcb154604fc27993f0846f08d48618ecb0316441c10c805f004a3d8c11b910f079e171c144828b88320092144d0c3004a09ee85380ab04a62f3c7974237850202ac0128bcf082908d602f8235043f09fc144839d043e02aa11ad0c31d96062c883821900be004c0008f63046a443c2e8869d079e0a9c4148827118a22dc13d90ff07ea111c11b95be84f700942e38419218602ac10f82e501ee0e9211ac18b039a017a100c025167a02aa0e6c281040202aa0c5c05f004a16f40528415179e0a2a052c2230452165c1ce405f80be0ac402f869321163b2c0098001218607fc05282c7221d) (q (ReplayFast.packedGroup 6 0x33443e8067001a1c6400983510279050605b8657283a066a09ec0b7023e04f41da83af2936147c0bf888d1a8621c432b843c827b047c2478db11b6634743a9817f1ae2066c60887f32966107a09bc0cd23a614a45158103011e21f4006848f00ce1c640098351026e2c5c58a8ac915d21d4c0bf83b5016e0084b2b8afe826f21f4006811f026e047ca4d888b120a0ebc290817f0c6e350a09bcdb11a3a593c05b817f033d040e0098cd281ab05fc05340cd8026023c0008d611b1203542ac96bf1aa603346bb916b2b76122c24081bd066e35b4602922502f25bfc43c40cd80025afc6a996b715b6358408f80cd027a55f416140d58026023c0008d891ac2361c06a8d7722d6121c2458481020503560478001002635846c48d87026e035456d40cd823e000432680cc827b00040de80cd819a05e460241378002070c02a8e952ad2040e19b8d6d24d2354a06ac08f002600046c4813d180a52ccb60864d058502fe0bc80cc811b05fc1d74085816e008623082bf10d621fa009c08f0002004c1ab855906aa008466b80851a265adcb5f8d7b02fe2b7c1d78d568043023c00983550ab20d5cb5b8021016e023405f916b2b7603dc09b408d816e1564b5f96b7000212740468acf05220ed42458387055a1184569408d816e047c046836b0aa600046a88d0302fe59640a082f32966352a046c11f00024dc41b582f31ae2340a010c5592d6e00045688d05060a4dc40de82752b7608d2009c08f002602341a88719038e21f4006810302ae008402a843a8043008406a415790fa00340e387191a5657f4b95828d022e0c2c02a816b05aa371a081c87d001a071c38c8db51b9a351c1da817f014e2c6418580551042198c3358df0814f047c6fa832a811b004c047800119ae362c0428d7b00422b7c0e180552ad236144078d56810b023c000916b2b76155c1678245090e122c07e8101058a048463240218cae0972009c08f010a071c43e800d011a004c37282fb10660082046c08f010a21f4033800d038e1c641a8808d0a0e0c2c02a918d1d2a208422f81032ab2029a081cd931b8a040c6dd408d90fa019c0068719011a198c66a80b702b652cc240815716262bac0b9846f2251056e053847b054a2c4a053cd1f1b5e056c6cf408d90fa003438c848b23a614a4296808d016e029c0ab8aeb076a0e1c23096571601055e05b811f06d6087a053c1c70359023632682d0810b023c0468085014e070c02a95bb00e5029e05f916b2b76155c16784870916120407b8101018a029a090d66b048d0316331815e814f00046ac8d49024e357a042c75300021274062811f010a070c0f095690241023638a808f0002358c0468d7922d656ec243848b090206f40e18d551b0604a420280a707f5023604780011432286c24e815703864634ab48121273602320abc00102ce2b72063c3d722a901960328d82814f04fc35b40998f0e435a047cb51011e02641ab8351014e1c640e3887d018d039e3ab94471285031e1be831b01ce2e540638b6681cf0df418d86e507a21d4c8e3801311fe0bec90788332819029e5968bbf16ca1c640e396591502141c02a918d1d2a0e0c5db40998132023c073916b0aae1204243848b014e2dac1e48b7116da57d45b440a7ad6e029a073c099011e039c8c6805519de121c1d88b2881cf02643b9808f014e29c45bb81670635029e3b980a68133023c04c831903d50266047809906aa039c1168b1e81cf0f3c2ac96bf14da0c049628b1d06c20f8204dc9ad1645026604d8b74811f054404783d101ce0df41a8831b01321c64a5986e502ae06e45b38b8724464e44b6e41b98dca1d4c00991c705f623fc484920f111e50344a1835b16b22dec67b83651701055e37284eb091e2e5453a8b791712158438a83fd0026055c8e340e78132023c3b980e72d823e8c5a181b916ce2eac063c0c7170d06e605281dd120219345d240e7881a2daa047c099011e0d5c1a881bf177e2e4c5b2956929662e145cf87f50c9a2eda04cd17f0132039c046408f83723e8c1ec85592d8206f4a59937115c6160422f808f17562ee45c38ba10a960edc32a8ad6811f5b04a598429011e0732214cb5716d22db43fa8b70811f0c04047800687b33e8c1ec8b748373335c2148b930ab22dac53a8b5b060206e49468b8e88530d545c944219b962bdc60c944b1a4d107e15f8d9c88370d5c5dd4305860a335a09bd16b2b221c2c12281371cfe3d0c79093cd29f110563838a26881b00045c98b9114ea2e544808ccc88172eec0008d86880f5a045b24405973e00046b744039b0600045db43fb980e000459642df8e42141449882df0e990fde12291be87db233464a43e382f204fc1e243c987922dc21ecc00117762d945df970315010f462a6886682af0f5c0ab94a88137026c54043cf95062cbcb408b6683c3017c4848905111e22e4b8a811703c20becb0d918e84bb1b9412e4223827e0d8411143cb8e560d3418d8777101e24145b488b9011652fc59943c589da4cbc08f87e887630bcc1cf880f16450c1e1838bfc875b025465a42d38ea65b2416943a980022d021cfcbff00022c92179cbfb00022c82163c11f058e3dda16ac4eb0a9e123c43e86e50ca61ddc484888f09420bcc9648acd15f60a340bf8e6122c60b5458142f381120bca10fcc132cb2347a100c54f08be) (ReplayFast.packedGroup 6 0xd41ac41158026474c29592fe819b4b2408f8e8f1122540c5f5409987ca004a047c307180500d62ac8f73002500ce5a38013019a00ccadd80350ab247941ab8e070346458c2c08f930cd2117c240808f0caa026408a80c7174e5784035411596da57845ce40c7876a152c063409996d257845c1408f807a2ed201ac033002600d46cb836f002604a401ac035006655a4add80cd168e004c04c8351001a0bfc08a808f06a617ea047c54b091e023c1b98bb4811f152c24786e5011e203c5ac96ab16f5023e5c08b9b16c20ed420e84610eae023a08acb47006656ec04c800d0a9600d417f86632ad2004c20d8bb7170a2ea4275846f0be604542c88b9e822b11bc2fd84810a56010488d91dd22e502660198203019900d60198013091650f2019cb47002600d42ac876106ae070cb5f83b900423e4c3f0803316e229c45b9831b16d2195427c854b08de17cc1da8041090216445b640418be611bcb6891248067004c01a85592d7e0ee4066835706aa070c7c987e10ec200845a38565025a117c07b81010902001c32a82a3006619a40c493b50e22026486b87872356010204cc563174e29fc5ce8b83091e152c276813f076a0452020c2a307860b6c647403380660264020403394fe2d8c5ce8b83006648e2020d665008104b62ac96bf0ec206742b2857b0992133426793b525360a3c13c845b025a3374754818d084a258a096c10700c6500c09682a3219e432c2178f18825b0cdc53e914516c100d60e383590026482c0a181c7038600d45a180cd025a06745a38013026e082c0034137866e0cf453f412d97762dd42038a80806b070c0e381430cc60bfc01a916b0aae0b3c122810101fa121c090862d02e62dc45b98647166500d60a18013019a2d1c17f86630386071c3718375110219a45a9815b025a04dc0b383010069059e5d3833717063f1c5ce4035833a00d4003415b8dc600541ba88650eda070c0e396bf090e14b41a7893702b60c740b3817316e229c41e58b7282e70eec873416789ba133c4b2415b89ba133c045861b082d050e0e3814282af536c1ac4143827a0d620a0c1fd166104f6a6d8012819b033458d8379002504de1a681ce825b29fc5408a7914ee3a5c5394129a4160d62066c1bd1635021616f946f0e0249143c440419f2a0e22010c4fb0e161052009c14307ce0104009813d2b760034247813700ce4ffc22f802102ae04a41868351019a564c240866302820ed4042815f02ce0ed42748ddb163202dc0964085986e2fe4612875702fe02120a1c041002604f4add800d091e04dc03393ff08be00840ab812906a21c642408d951b6a30546908da1016e195c0bc87571f8505060108cd6826f00845aa412d9d3e1cf2010c137028604b40ab801300820c341a88021019a0034247813d028255640ad415f82f20eba0adc17927fe117c2a980b70f2e12040ad87530cae3f0c65e415b8ac236bc6cf8d1f0caa10743ae8ef68283004c09e93ff08be0104010800d091e04b418680cd06a204dc0a181570252056c1da81412b26198c0af81678cae44820afca9918661cf432a80b7075505061da8553023e0cac443888d112221dc43887fd2b2612040a08c33244a308a0adc55317d2304c0bf95930902303c7308c0a826f050c0ad813702ae004c02083510042019c0e393ff19aa12046658007193231b419c415b82522f5a0abc3570081050e0098041025a04dc09e93ff23ca2d1c0a195bb001a0ed418680cd0cc60bfc890414388be2e145c084810ea6081c7a28b7a827b071c020413780261e5c020412d8e320102081c757020504a602081bf12a2004a081c17f11350336a5091f70e8d010608180011972004c02093fd23ca03dc2ac96b7025a04a4081800128ae00841bd827b019a048c05b8f3104ee05e47fc87f322ea4e1c553412d80821564b5f4129802629340204127890e4632020c1030002010465c4065a3ee5b3c3654041820600040098041103a070c74a95691956000465b80011952050c0034041820600045538013020600040208065195e1c1409e406580025afc2ab8cae8083004c08180650082048c05b8136817f047c05f404180020c840208aa7000232bc08f8123017f00045e980bf195101960818001002604b4a5996c1037a4ffcadd845f00ca04a456c40658002049c0328d671a9a35e49348d7480cb049c000811f00ca001c328832f1951049e0008d5f1a92358c0938d58827b14142ab8245250e16fc3a34137823e00040c887fd121632dc1038006825b3b4c00941038026040c8f293fd020203dc526945706f60dfc2ac85651ce23cd4863826104a644543c190aa82072d540818b42822b10741eb8461112621ac21a40418a0a0c8424595930c3a287c26e840f2ae2010407d96f68207040c0e180550cc60bfc817410394da04540818b531636088c003411594da004c282810326761504190807b168e55e45a9865705a62c6cb4888ff05f60bf49078b3127c21c447a4410380263b4c5a38b5303ba001a066d6cf28ca0f3451c408f8aa21df421a4021848a1c147464013819a0d5c09e81370206023c066887d00ce003438c801306a200840968157001a019c1da811482af235c43e800d0e3236cc5148ae91b5a141c8c686d3040100862478df3162a36c46a18e95076a05fc3ae80b70042376209ec103011e))) (q (ReplayFast.packedGroup 6 0x5520a2c751229d050e0938013027b0c248df81d9025504deaaf8131915604b69009505000d04ae39094cb06de005418b412982fe1cba093c359241600d2090d36b05ba1cb208dc1b50292140409a8fbd023606aa073c72b00690316000802c806b00d4062807c806b031401a8cb6818b039c0628b50821f32ec2338cca81cf043c07380c5006a0d6409088648247195c5b54121ae2e22d44288b4302422d2c09a86a9146e47441c441218e225c5c45688b91fe6463c08b86a9146d043e062802c81cf00d41ac87c3006a039c062800f0392043c58d41158a8e54142358ea281cf031401a8b42818b000401a80c51969035632b80b70aaa15c4455886d2402523c31b40c5818a13c4aaf88ab1a1a000401a8caa819b000405f40c5800200d405fc00f196102667fe96c70e52085c8144085822e04d49b7950b001901fe0bf87570d02334a01ac01300570c2c0e08522802700ac1a8800f006a29ec53f8a8114de004c53e8757123a4ab437282b1010900d6015803516a501060078bb12c722e4a01ac02b06a22d04015803516a20aec43d8757005a4ab43728084806b003c01a8bb5175e54142a391512b4100d63ab802d0a8e025a016c00f169900ae0158ab7005600d40168351057621ec97f80410ea2003405f94e3159100d61a8809906de0abc03f8523002a00d205fd379156902662aa802b06a2003c0dd8099152e2a4c544971d1529029e329808e813305e41c6802b06a201fc016809915922b04278859b157d0266015802d071a01fc04c8b1115fe5414235892a81331d5c2aa809791aa023e8479716805b003c558402b805600cc01682bb10f61044020800d29de2f8a046c005205d019e0bb817f219a2fda016c2af06de0d4403f8015005a148c01ac2db0cc6094482d81d7235a163c0aa402d86de01fc01984f306a206ec0168bf7184605fc2cd8c1a805b0dbc03f803302f213cc670859b19a900ae1a8803500ce00ac15d887b0d2613cc2ae855508224bfc1b794df0082052ca9087510e220034247877f265e1ba41e287f30fee4754449889b111622ac19593ab005a0fac2138443068d00ae15d887b0056021600680418d060dbc149804080cf019c279855506a20dbc03f80851a6634f42358571115634346934085874e001a03fc0d728a1019e0339717115634341a88c9880cf5c5c455920123aa22a441e855502fe46dc3ab951d272a1b6c3bd825b022e09841968393057a0bd41578393216e59940ac95db1d75010634192ff06de537c0aa852b070100d601a804080c7003c64f40358db200d2020c00f06a2327a01ac00f199d00ce0078cf280274e64a82400f8066003c009830d038e148a019c00f00263c7c007803310fa003438c81c70026510c01a835100c601fc0428041016e198c03382c71621019e0a58067016e0b1c2478ae9022a0ed4237817480ff018c00783510066071c0098035010a198c43e800d00ce1c64a21807f011a2c4c619815f1b5d02363728657011e3a3c5f9808d181d023e3728ac701ce2b9a03fc1c7087d018e007803310fa00340e380132886018c60c807f15ee0216185852280ff173c11b835b05f61f7a031c035000e3354007887d001a1b943298063006a003c331871910fa071c89a82eb282a583463b912c80c7003c019887d001a004ca21803500c6305c57a8fd71b89018e0078351006621f400687190026510c01a8cd50dca03343318ae10be6194c89694152269010632b86551bd900860038ca90be632d2007c021001e004c3b085590109003e00781450065008600780350066004c01081c32d6e3a54093918d2b7614ac22f804105be0c4ca3695af131a4644175960c80830b240008d811ac2102c03f8d6d1aa601cc20e83d7076a13a47e387e523f219a408b85f70f4a1aa463040218066004c010804100c60fdc09540638066003c01a80011b022b6c039813f22d656ec2ab82cf048a117c2438481020203f46a98d6d024213dc63082c1026101060198021001e00040098041154e08dc83e8e8e808305e40008d6115b6173c0af83e3265e0d6c6a980630fee140cb5f8487111614ac19587a707665cfa010c00f006a00cc009802100820fdc04c839e80830004602815100e50086007803500660004009849d004214143908c750082251404c8c0304ee0c948904041ad82025c019402187ca3012007c0350066004c395800f00e6155c02087612d7e0082020c03500661cac00780732b7645ac22f82450aae0b3c27d808f0002070cb5f8481020203dc07e8121008203142018add1aaa101463184f9027e0c0c098404195a2062c6a4400f801e33bc047400f89d61274019808f02f21cac01a80010026003c2ac96bf0fc2048c05b80a70caa02fc567846f076a17cc21c804110de1204431828a817f067405f400f8066023c0bc8035000204a405486e51d1e2b64007877712121fec7fc408f8e5600d40198001011e01cc2ab82cf048a0544b5b8c030aae56ec8b5872b15165afc07e810105e604842f98bc50c5a0c0c75e408f8e5600d401980010026127404c80d5024e070c703808f07f50356019800101322ff401a8c03093a2a2c096855906aa5afc5f3827701a904b600083fb064a0972053c00115b2053c053412982f200046b192c715a104565648aff162a2ba43ab865708c23f0a01ac115027a) (q (ReplayFast.packedGroup 6 0x1045b28bf715961524ad08179115647547fc8d288083019c5408b2d2e160102033d35715321fb445591d51c3a306a01ccbbf1632351c2a484f3293a38746e64035833a0c340108351006a2d9456587ed1156475401c80670e5d00d618680350073003438292f92ae900d689b88ab23aa2d4c0948ab68043008401a80070a8e00e432982a326322424923809700f6291a04bc00112ae255492d92bd14d900e63a980010a8e029c5a840358026030c010c013004200d401c8351012e02fc003835116821d4c1a880c5019e044c00640c5825e2a9205fcb671a822fe40bc811f1a55025e1a88097017e27ec4fe8b61018a496c56340c58fda22ac6868d24817f0d445a08351134e269445f8909248e496c3f68aa4812f28145038b6724b62b343f6807f915634346954039800e2d0c0098021006a00e43a9807f019e044c657407f8026008401a807f007300e46c28c0916ee05e408f8d64807300e404b8a15142e496c04b8b7115b21fb44558d0d1abd025e5a1807f135226ac92d407f825e2a9a01cc03916ee01ce3f68063915634346b24035804200d4039800700c601fc067800d09ce273c5a3935717ad01fe2a395051212491c03f8083a98e2c6a03fd3570fda2a1a031c00700fe033c031895512ae496a03fc07f14da13cc4e78b4680ff151c45f83a712122494494836d248e06ec0648185055e15bc04181df1552188c5d9407d8db61c14710800c80e7004c0038073019e0034273807c80e72d541d38ab880c729840064035802600d465c8bd326ae2d0a01ac021000e26a44d5803524b62a9a01ac4f3139e32aa010c5470026008401a835100c61d4c04b8ca280430084009807300fe001c27889cf2a0a23fc907940f17ad01fe5f0935716a101ce03984f100fb04dc5aa407380fe2ef2010c013004200d400383510a8e01cc6538753014e598c564407386a2151c0318753014e04bc5b1406386a2329a01ccadf1e9e344a01ac5470026001c65c8cb50ea6029a010c0350026008400ac015030900862a38b43154e32e465a89a9135613c4090811b00420b2c039403589e604c4b84401585560c241b688e2802700540628012805700045a64015806a004c0008015005621ec4aa88f4805700d4009800106fa0d645a980070e424eec3478669000200e45a4401580260df40ab801300fa004c1be8359006a1c8400380a5277619a4347800109e65c2445792fb27722d22009c0150056004a00ac0e700260054a3e850d06261c84b07887b11ea26541749479056607f200ac0bf01960d646c1806318c60a8450c80e700260c4c286872127760054334868f0e0610143a5846b0a225342065c143019628544bc895b02f2047c50640cb86b2039c031872100260c4c286814327760054334868f0e062bcc3a582250c2e17040658f6500d2040c06a8b3316e204b418d40d58a8e15d445792fb115647540bc80d5032e0654056811705ea0cd44ae8e091abd040e6018bc5025a2ffa034c4e72bd1018e05f8013061e00d403181d503a6286450a85470ca6021c31a823f053a17ac31194cf1411018e01a8721002614341e08359002b1c840b486f50325004e081801328ce01a40818013061a46fc0068351024e054400a80628227150c329908f226d005625886690e420dbc3d394cb001e005408a8acb027e2b1a00ac015022621544fd846b13e904562a184e70ae222ac8ea8115027e2d942cf8bf6827f294c096c2a1029504565b0859f17e501a60348103024e0544009800f15621c84a65801509621a34344830d237e00341a8800f022a33cc52980070ca60a840964115801e0452096c4b1264a1d1c2848225050604b41cb82711ffa3ed40fb8fa0825b003c85a9053041e2d341f18bdc822b1b6c9148e2112cd01a60818013061a46fc0348ab70e42532c00684e7000e04dc08a8a7680d3040c009872106de1e9ca658015061a46fc006812702a204b45f18c4900d2277442a406996a6060409f8cc700d20f12096c12d23f9054608181270309053e2a391da828b4e946664103801e32c40818aa6823f194c05b84711085040e65b800f02860724073811f1c6a2d0c2799709115245d40818c952ce60d6cab18bd2820713ccb8488ab2402475445485470aba1c843ab951d272a488c08192270ef6045c36d842b0a56334409e411f9686003c0a184f32e1222ac90091d50a8e07240738127028a325408f84ff0736053c0ae877a829f1c842908197015a198c82d8a0f04de4eea0a5d48d18d638220a2c4f318fe32aa0a1d3c507da039a08fc7ed115647549008d0d199a047c982884481cf039c65a413d82523332095c38d07160942093c00f024e050c009813d14b604aa09ec309237e00341a8800f027a1b6c0a5814516be2b147478bf0828b04f436d8309237e00342a6800f244624244478145127604aa0a2c309237e003448d8144829704f438186db061246fc006854d0e4206640078ddf2ade1d443bc8909111e12941b88309237e00340a2811f127a24ec0aa414592ce04aa0a1c0bf024f049c1a88309002646fc00681430db605140a58ab70bde2d4a0a5c309237e00342a184e70296518c496812a8297150c39085ef2b4222ac90092230ef22c743a8945b1bf10516093801302861c0c36d8309237e0034390956f06e205140a585ef128e04aa0a5c97112de) (ReplayFast.packedGroup 6 0xb600a801306ae003c0e4802d00c238748ea88ab0fda0a9a016caa70fda454c01640158066004c1ab80150956048403485490ae622ac8ea8e1d00260d5c655402d82fe152470e8195265204f200ac01306ae0d5464a8015006a00b43f688ab23aa3874009835726ca3592016c035002a004c1ab936515bd0056019817f0a92004c1ab8aa70fda22ac8ea8e1d032a04f46af8015005a1fb408b805700261c2c6c883b30ab622b41ab80411969015e009855b0e16493c26788e506ae48d46ab404188e649c443189af1f0900b60098355005a00d600983570a9200d427785731156475470e8caa806b05fc00a854900260d5c01a87ed1156475470e8195027a045c4728d48806b152456d80831f75005600a803380260d54016c357192900560098357002a05fc2a487ed115647540948195265232ba010c2b30ace36f4241965701ae134c29485390212143c8cf401580260d5c5534013802600b40194013802600540168d00802b00d40168cb7005a2d4c00a802d06a200849ab8ca4804300b45f14015805a32dc00a80570041005600a8035800200b45a94015805a32dc0168351194a00b401a8041002a2f8cb2c8cfc808300b45a9802d06a2329400a8021061a00d4016807d0e8e18745f18cc7229a0d8c15c8cd4806b2adc016c02d0026003c01a8cf4805b00d401680350081015e18581b680830d440078c9f001e2d343a9800f02fe0492015c02b196100d60098041006a030a020c013006a01ac5bb80411b12018cb8b40418026010402b803500be01ac5bb805900420c4c0bc806f1af604d40588d651aae195c05b8ff908da0b5a037c063226d01ae0098041006a0d445b3806b1a8a01fcb8b406b80b20d440e0807680bf2fe41a8805e80b300d400980c3002601641a8803516ee01cc56f405f965e0004604405980d600d63a98059006a0d8403d96c903e500d601a805906a205bc5a1405980ae03ac01a805706a22f4a01ac041075200d402b80410042017c1ac87530a8e016404c875302f21a0464c405986161d4c28680cf010e3a1400684e7029e1b6cb96805914a5017e3a98be70616017c5fa850d019e021c742800d09ce053c36d972d17860166158805880bf151c047865717d500d602b803500be003c1be81c90a8e03ac1b08a4700f64c6412f8261000a0ccc77286791f39017e02083a9006b015c2a3800f00be00d41a881c9054e13ccb8488ab24024c6432b806197fa01846b04035808200d402f87530a8e026201ac04100ae017c3a985470042004c1ac82bb154a13cc3f6814f115222ac8ba920f23aa480468693190b662fac21089f113de4c849fb936f0dba506c1ad8119023a030401a8d2280bf017c1a88b4300ae017c1a88aa70fda22ac686816f17f9017e0208b4100ae0104010835905760c3402f800d09fe1c14b96874714a60e6c0fe405fa26e22ac8ea8d0d157e167c5f5405780be004c061806f06a2017c02b406f80be01ae0208013194d017e0358f4f00be00043a9854700de02540478657168d01be035805f00021d4c01087ff014a13ccb84814f116a1b6c428889d11de2cc2035c0410752017e02f806b00de04d4280814903b606d404892eb24320e6c099816d066602ec072808481332d8c047865716b501be03583510a8e01bc53884f32e1222ac9008123263101be03583510042026403787ec81330d443a9854701b22b4c56880b70cae1a0423189f680d7010400a8c9480bf02643a98547014e0d44035812101221ac4034835b04ca244448b9201248e15c40a2805f1aa6119c6b6406b8ea6003c03589e1226e053c455834d0dca34346b040a781321d4c02080151a1e0824956409980820264b318f4f13d227ac92d4099802a2d0c00a809915aa385c6664099a26e01be03788aa80af004c65c4041863e0d6402081c100ad016610880590589021e17482e7269e4be4aed817081032524b37905a80af0104185802105760e8c040960d056a021c02b82e704fa090c35d812a81030c7c02080c50616008415d8a5307460d6c04c40778616008415d80810a1a5cc405380a900ee184411580cb03ae09040648dfc8197576c4a4825101b6089414a40c9849a05ea062d663008102fe84c8b0b098e2bc2054d2a3269e0bac98540a78a1a108c6fb816a812f2c2c63e9098810b323c67388da80830104009808509e65c2445592012c9e335a042c0131572010618f804106b1020e1af8aa680f723fc521890880cf3c44131904a8083151c00a80830eae4d540bf868117ad00d634282972cad0086007802119e600d40098021001e33d2016c0cd005900d6010802d004200d40664039980200045934035800e0d4401a8021001e327c0078b4d001e22fc47f8e4d17b900d6010802d004200540664021804200d40548b52806b00840098035007201040338bbf1be637c403d8c3680cf00e41a8802100ce2edc69f93571865019e0208039006a00841a8806716ca350c5fb807b810a0704068929503a24c1a033c30b16a61d742a49357186a070438a84f1055e0e8c1ad8eaf2a62304c23581a91845010601080131a0200d401c802106a23294067800d0a860104a638b2c80834d5c5f14039acc600d601080131a02008400a803506a200e45fb8147159500e60108015006a019c20d8a812cb22cb201ac02106a2004c01a803906a2)))) (q (q (ReplayFast.packedGroup 6 0x3e0a090c013220d047e0099004823b004c6ee40c38026030a08dc01307f1046600985268007004c001411780260fa208ac1010119036e077808c801f003c2ac80da8227072c00087ea82230d2c05241098d4642b2081c2332bb100e601c8471011d03ae0098f2e80c70984030c01322190156000916b00aa0ab40318bab170e2e540308ba0809b31740008b3a807f00fc02640db83621e3a06cc04501b103460008b92819f004c73540cdabb6103a00cc0eb019a034407580cf01b60e5c00c40eb819e036c073c0130691036e32180db0cc20c5433240db81b60d5c2e480cf02f9036e06786630576172406ac0131e39034600980d10c86035433285c9019e071406680d581a2035400980cf19025d141358f1c81ab0344321824f01aa004c005865b01b2033c24c40d580264ac2068c01301aa033c06886bf0691034606d80d106121724aec80d5019e0aec08640db80260e9415880d481a3004c06840d98612078a06ac013019e0d240098663019e006600c8a0081a304ec067c0cf01de177c0788013074a115405540cf8026020402d40cd8562198a002c005295d02561a08ed08093172402481e280cb1c8c0b24063ad9e5194a428d3480ab122c8b582ad056601540008b4b00ca00040f98b45169201861da806280ab015424593fd0566187403086c922da18f4332405580aa1934075405fad9e5194a42805e80ab025490383610002122c8b5805514f229d400780cd26d259d453983b5223a11841568a76819b000453c97351501032614286c481633b2475b825f1d4d02be778902f04c23f82031c46122390166349847108d601f43dc806280670c44058874680475004332401985520abc0118013003217340f1800b1c2200ccb3783488067008c00980190b9a078c0058e112bb2257c324878f0ab2016a011c0c90026535a00cc0c922ee004c06585c9179e078c019800b0092364400c839d001a016419d966e8033032c2e480af0192008c3b180188047004c06585c92bb2008c02d40afa2ee032c2e481e3009236440098767001a03342e98391015d033606585c9019200cc009834304d64b5cb5a40cb80261e2a064c2e301920b340098367259a4992064c2e122ee0b8c6c88013056e002c022878b2cde003402c83990ba5031e860821b04c23e1c87a849f2215031687d906104be42ea061d0071f36097c7e9401180220b62060c0110df902fe008926c80f3004403c40b780221c2205ac0110c2502ce00889228163004430740a980224dd2053c0112451029600885a680cf28f489e825900cd02060e380808137004c8064099a0c6044485e409191d209bc69a408f97fa0004591408783062cc2042cf3d010741c412b90ac806b001c32a865319a9008e0079232803f075c05a4019806a00ccb9481e2802309042d0859300321984af580830046006400f82410b42164c33095eb010601dc00896f50056078a041c2af0031008e05f802280ef004c4af402391d201dc69a40198022008c00f8019135600049484081801e403203fcd5d00022e3203ec001171101ee7008e4680ef09bc136816080e73e9c81782631de101be039806f2d2a061a039c06f1d5a07d475a406f9d765a5482a406b802607ba034c013055e535a031c46b1ab1018630e96f680bf0acc69a405d8c861724332405985ca169202bd72721bd0106114805c806b004c1784033802614da018c461018d00be1028330805b0864059402b802657b2012c01305ed007600982f8802f004c17740159cda004e0098357001e00ac00a801306aa0ea400b8013004a1d8400a8001003a12ac70c9313012a13c49a393670d062d2c39387250a8644dc90b8c67115228dc14e917512ae255458d936d1a160f5435491ff0d8e2d1c2f58b45022e130c22f87ee803b005c00980250ec20054018835506ae003c0168095262600cc14e934726ce072426780350e16156c0178369003a074c040403580022d2c0528301242d00ce0098355002a000400b8025262600b404a84f10ec2319c2a29347013500b600980250ec24d6400b4025802a000400983551682009400a8001002600b42558b5116aa23645a5402d802a00040128095005a22a4907953316a900b6278801500260d542b9854503ce13c42b98545002a000453a4025802a000400983551682004c1ab8355002a00041bf80172e5e0094255831326a200d40438385053a0502012c02d053e0092016c0010ee600b401a849d24fa462c16e895511bd005e009801500020d545a080330026005c255805700b2001c00a804118a5016602b8017002a00041ae87311635010600a8001109e491c89b87bb174e1dd45be4033802e001c00983571c320d5400a800106fe12ac01a8c52802f005c00a8001006625ec1c4884f248e2d4400384f1008100ce00088f716a1005e02c801500260d5497893df002e0d6c1d4803314cd016600a800100260d545a08057802a0004009835506ae0dfc5338847109e483c92380c3002a00043ae879d000e12d4020d5c9168d00d642792472c6100ce0008847109e45d49239137164a48e453c402d80020e141af8a8311de2cfa00bc013002e49f200ac013002a0d5c5a1401580260d541ab8c95002a004c1ab802d095600d49ab80331c3232ac70e91d5115644dc5cb40339af600cc6b2403597fa0e7c019d50b1c39) (q (ReplayFast.packedGroup 6 0x4c4144813f0be60212029c02f0142017c02994b48153005c051c2ab22ed02860178662813f00bc2e3841881330aac03440758252095c0b84071805e008c2e394650832010a017c2b3002d008e00b824b004600bc35f86bd0bf900be331805f00a5008e40884950496011c2e3801709b20f7c15986630b46017c054919e802f005c0388075008e092c2e3881109fa263c05d809f014602c404c80a109b20f7c200802307fe00ba058c663142602a409540a1802e01c403a824b102213f404c87b10bfa384c00e4099802e01c409e807580ea0264001405980b201fc232817500022e6204cc07500e2198c03a8071142602649fe807100ea017c09796bf2d41026603a8071002e03dc243866323ca284c09896a10301021e2bd866280eb01c400b80c10262122404c80c680e301d400380a102620014030801700e202c48be86a5010d028603a800501420182058c06102a2031412a86790259028600185030af600d204cc12f2a9e384a038c131002e02c406280d307ea01c404c4005800a01d600b80c70cf20472002c0050006121c0844005802e043407b8061000e194c32a813719ba0344002816d027100160b980bb0142055c03a8004826f005c02280c2821b04dc03041098262018400b8007021a19e48be8109028904de00196b70ab200d2086c06101321a8c09b40d3816201840cb8086802f005c08b40d181a20572040c4870005017e2ac8002805f0f4c33240238a5618fc0548022802f039c00b8c8101a9005e00b8027091204c4063917d0181009e08382870d91005e09d8643002e04c4013810704fe00ba029d6bf000500be2de86430cc2188409b813503fe01a2013c5bd0329005e2de8643002e06540834017826e00bc1f3819b021a034c14380d704fe014c013917d002d014e1f385bd0c861984190805e805f066c0404027831a00bc0a9814f02c2052c0138052833716f432181958d761982084c255021105160a2819502a903a6074809a8333133c26e967a811f00f40474197818a097c1f88158832b0fcc0b140c1818206020c9c66728c905ce53a800102e50296362828700ed003600680a4822700340894039801a00e20c8c00d034d023e006808e80b3003402c407f801a01fa0aec00d02b9063600681c8831700346ac4175801a35a20b9c00d15a105360a6813082db1c2c065412f825e104c09841678b92078c005966f01cd0536814902107de406209fc00d075900f6006803c8263089c0068ca881b3003465b40c18d760202043c151028a0fc40b1408182ce04ec1f8812680d30034043405b81ea026a015c00d129611c42398130803305d43a0860d015205b2006c00d0102062a006c2af00560064040817300d2053402d80d901820b8c00640698102016c1b381730cf204fc166806882e70abc00c80aa818f0074055400da2ee0e3c1708173018e12bc006418b86ce016a0a6c2cd00d2016a009c0130299062600981c4830f004c133405f8026017a058c0130161061600982208307004c10a418180260dda062c0130189031e00980c682ff004cac140918026024204cc0130131007e009801e80af004c02b417d802608ea0bdc013209d05e60098ea482ef004c4ff4175802653ca0b9c013259905c60098f0282df004c793416d80261e320b5c0131e4505a60098f5c82cf004c87b4165802642720b1c0132171058600990fc82bf004c795415b8026419a0acc01320bd055e009904482ab004c85e4151802642ea0a7c0132109052e0098f248293004c7ab414780263ec20a2c0131d6d050e0098f5e8283004c7aa413f80260d12096c013213d04a600990748217004c84d40e180263d8a06cc01307410306009839c80b70abc00c805b0157004c1ed405b802600641578ddd07d246b42c780d9074a03bc02d40a583925b8204ac013012901be00981fa80ab004c801404d80260692021c013140100c6009910e805b0acc0034025802638aa00ec0130032193c78e80ab014246bca6d8043005a005c05d91b90bbe011c037801d09160c9c15686c9082619a402a8c5518ae316c0188c58803b004c0168f1d0156177c03780170086006401280f701c20072012c013009a3c7405580a10176011c2ef86c9024e104c3428024803b004c78e80ab0bbe028405d80470252042a00bc013002e1aec05586430b7a1994359802d00863c748d781d7014200648dc801d018202948c6831c814b004c05586430b7a006478e91af008600b435d81270142177c03781d7009a029433f85e11b7a00969f4811300022cda00ec013004a0cec0b18298802f004c0558f1d0142005c8dc801c802f004c78e80ab235e00b4359812d002e0cec14c80dd013500b60098f1d015646bc32181d7014200b42de85e3014900b600980ab04fe0a0478e86c901e600b409ec4890495010e0098f1d015646bc32181d70142010c13f828103da02942e385bd02521b22052c665014a46e41ca4043a35e190c0eb813d2b82177c11c897f061e1994052952900860e5209ec6bb01e608f209dc0131d9504de00990c2826b004c8454029888e00a2099c3f1085e217cb29405383fe014c2f3413180022de2097c01304e504b600982ed1e3a31c400982ed015504ae00a83fe8253004c35a86bb01e600b687b90c31ec6441c887802d1d95049e00990fe824b004c05541238026) (ReplayFast.packedGroup 5 0x1c9fc8058807300bc22f85590a5200e4159800700b200aca48940b03d249140728179082500e601785590a5200d622f82b3000e016401594912816037c048402b826200ac237807e805f049c017803181fe000a017c02f006202b408b4031824e00bc0568785000600c40d085c92bb6039caec810319021a2c014403181fe0352017c0eb000603cc093402980ae04fa002c32301fa0012000cb530002036200bc0c700ba045a008c7010196196c15980c70052039c00887470206009c35a972f0032032c32c865b03a600443a3817d002e0b34032827d02fd00a6b978bce804708cc5e74019ad9659ba00bc0a7017e0442009c007007a00e2007c3e702260832004c4df09a245dc06640038006016c00b4003804604ec00189270012003c0758019006205640a08035005e04bc0bb85bd28aa004c21783f10126014422380290fb21f5c3ee88590f961f4444283bf077a01b405c84750b6e17ba017c003006a03ac0178016806b000c00b800f0c860aac134804100d100c6018800f006a190c001801704d201068d0806e806b03ac12b800f000604ec00b804d00f600d4109820f03f2020c0858075008246a201ac0eb02760064001809504ae008c0b285bb124e005c0998177005f04048b240198006005c1368042801f04ec0118003002e0184007802f031e018403380190652216444183f1085a5b94025402f8006014c00b401984da061a007c16b04c60562004c0030236008c00480168007008c00b800f0006002635f86bd025d000e075800f001204ec00c8035005e005c011813b0012003c00c80350092011c28480870005011e0238002809308c42e48e32806b008c00b812f01da05a40a1804f0291006609d80090046005c00c812f020200d40a38a11023d00660078019005f005c2e48231010238ca00cc017001e00541188049005e02f42e48009019e074c0118105248a468433194831c660a6c02f93fd140600648c3946b032100be640800f805e000c011800f025e01cc243813080e7003c01ac023030100c604c8016801f04640308009002e09bc00786c101d604d40188127045e03a4070400f8b86005c11881e3001604640308003001e00d2023c2310c5a189c24385032345002600b82690012045402340718bea04fa023c017043a008c09785c32971002600b821d0b92078c00482b3142607c2011c0170566008c00b800700e2011c07c80f50006199c0c9961300c205ec13781830d420612025c26f009501c600b80a3000e008c03080170122012c34b818f00a70404039404b82be098c0ad40238152171c01786610142027c0388023000e014c02583c724fa))) (q (ReplayFast.packedGroup 4 0x1d8c3c0800b003602cc01995db020600a2007c189001b000c006803101f60152006c2b3001a04c422f800708de11a4015800f27fa000ca59813f01f6023a007c07d031500360068009001e458a006c009001a003e07d8002801b0acc003805908be003ca0584090a7609bc13c81af002604fc00e80f1011200340d09058803b502c29c853307ba159c08281e51405003e159800701ae0162004c5290ab200bc00482b3000e0164b00802a8013003c2ad801d28ca00bc01a8039001204c402083ef008705ac031816280830554031816e801300bc00e800f006a000c2948559007202bc071807708be14b4045808900120634a0581b300b203240034039801e0074001867901b500d600e8027abb6000a007c0270262156400e80350a5200bc2e4803901ce3204b2b800f021e01fa013c01d006a1564294802f0b9200e40738c810c861e142ad946503a6117caa781672bb2009c0cc834b016900e622f82b303d2001c02c9491005500d600e85c90f0a00bc2ac8529008a2f3c04e8035002204fc00195db0466015a01ac45f000e515422c8058803b00bc2ac8529007200d402180f501ba007402040438086035413682b30083001c02c940b005500d601785590a5200d4055403d81de000a01cc039018600e4017845f0ab2007406a81250bbe) (q (ReplayFast.packedGroup 3 0x2407381210c863204008813f0bf201a400180fd0206570405b8056800b0034007809701961734002801500261224052803f006e041a009c00d001e005402080050196001c00980690e0201c200ac00d001e009c04b4005801a003c04b8009026245f40218005004e0102002c3ef0009004e0458002801f00f4004c00f011a003c004800d0cf2030a007c009000603cc01d93c1001e17245e7808b001a576c01191cf0299003e00681248013003400480ae8017022caec4009801a00540128cfb0016003c00680090ece000c12485c9003e576403c806b1902008419f400b8c86003c2e4800d003e00248d5966f0032) (ReplayFast.packedGroup 2 0xa000400180090245000e04d8003005a03bc005800d000d002e005800680131a4c004400d800a005a005c2b301cd00263318005800a009c007800a800b002401e80048017003406a4005801a035400285c90022002c0014011826200142e4800d003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38520 : (runProg 6 (evenMask 217) (s38520,get4 s38520 0) p38520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h64 h72 h78 h87 h90 h91 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38520 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R (R Z7363 u16 16) u30 30),(R u1 Z3 1)⟩,⟨Z996,Z4544,Z996,Z996⟩,⟨Z1866,Z5272,Z1866,Z1866⟩,⟨Z2652,Z6032,Z2652,Z2652⟩⟩,⟨⟨(R u72 Z178 72),Z3690,(R (R Z7530 u64 64) u128 128),(R u72 Z178 72)⟩,⟨(R u87 Z1187 87),(R Z4919 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u72 Z2084 72),Z5404,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2821,(R (R Z6700 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u72 Z399 72),Z3874,(R Z7787 u30 30),(R u72 Z399 72)⟩,⟨Z1432,Z5040,Z1432,Z1432⟩,⟨(R u107 Z2272 107),(R (R Z5707 u27 27) u91 91),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2985 90),(R (R Z6945 u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u45 Z634 45),Z4236,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5161 u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2485 u128 128),Z5783,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3189,(R (R Z7237 u64 64) u128 128),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1018,Z4596,Z1018,Z1018⟩,⟨(R u109 Z1930 109),Z5295,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,(R (R Z6168 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z226 65),Z3737,(R Z7600 u30 30),(R u65 Z226 65)⟩,⟨(R u22 Z1214 22),Z4947,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2176,(R (R Z5659 u27 27) u91 91),Z2176,Z2176⟩,⟨Z2852,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z474,Z4056,(R (R Z7829 u64 64) u128 128),Z474⟩,⟨Z1477,(R Z5064 u78 78),Z1477,Z1477⟩,⟨(R u45 Z2311 45),Z5724,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3031 107),(R (R Z7000 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4296,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1675 u128 128),(R Z5177 u78 78),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2516 113),Z5801,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3236 u64 64),(R Z7303 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,Z7411,(R u65 Z65 65)⟩,⟨Z1040,(R Z4648 u102 102),Z1040,Z1040⟩,⟨Z1996,(R (R Z5357 u27 27) u91 91),Z1996,Z1996⟩,⟨(R u113 Z2713 113),(R Z6314 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z318,Z3793,(R Z7658 u30 30),Z318⟩,⟨(R (R Z1278 u26 26) u27 27),Z5005,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u43 Z2222 43),(R (R Z5675 u27 27) u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2885,(R Z6848 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z521 43),Z4107,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1507,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1507,Z1507⟩,⟨Z2329,Z5749,Z2329,Z2329⟩,⟨Z3093,(R (R Z7035 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u72 Z820 72),(R (R Z4492 u27 27) u91 91),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1755,(R (R Z5196 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z5829 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3328,(R (R Z7323 u16 16) u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z139,Z3653,(R Z7455 u30 30),Z139⟩,⟨(R u22 Z1111 22),Z4708,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2050,Z5379,Z2050,Z2050⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R Z6532 u64 64) u128 128),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u72 Z383 72),Z3845,Z7748,(R u72 Z383 72)⟩,⟨(R u90 Z1347 90),(R Z5021 u102 102),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2240 107),(R (R Z5691 u27 27) u91 91),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2952,(R Z6922 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4160 u78 78) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1582,(R Z5144 u78 78),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5765 u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3134 109),(R Z7141 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u90 Z924 90),(R (R Z4508 u27 27) u91 91),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u107 Z1819 107),(R (R Z5255 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),Z5856,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3413,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R (R Z7367 u16 16) u30 30),(R u65 Z19 65)⟩,⟨Z1000,Z4554,Z1000,Z1000⟩,⟨Z1877,Z5276,Z1877,Z1877⟩,⟨Z2660,Z6044,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z185 72),Z3708,(R Z7535 u30 30),(R u72 Z185 72)⟩,⟨(R u87 Z1191 87),Z4926,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u72 Z2094 72),Z5410,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R u87 Z2828 87),(R Z6732 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u72 Z403 72),Z3878,(R Z7791 u30 30),(R u72 Z403 72)⟩,⟨(R u90 Z1450 90),Z5046,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2276 107),Z5711,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2990 90),Z6961,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u109 Z663 109),Z4246,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5165 u78 78) u102 102),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),Z5787,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3205 u128 128),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1024,Z4610,Z1024,Z1024⟩,⟨Z1947,Z5300,Z1947,Z1947⟩,⟨Z2677,(R Z6248 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z239 65),Z3758,Z7608,(R u65 Z239 65)⟩,⟨(R u87 Z1232 87),(R (R Z4993 u27 27) u91 91),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2203,(R (R Z5663 u27 27) u91 91),Z2203,Z2203⟩,⟨(R Z2861 u64 64),Z6786,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4076 u27 27) u91 91),(R (R Z7839 u64 64) u128 128),(R Z484 u26 26)⟩,⟨(R Z1489 u30 30),(R Z5069 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2315 109),(R Z5730 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3047 u91 91),(R Z7005 u30 30),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z756,(R (R Z4474 u27 27) u91 91),Z756,Z756⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5181 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,Z5806,Z2522,Z2522⟩,⟨(R Z3261 u128 128),(R Z7307 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z7419,(R u65 Z69 65)⟩,⟨(R u87 Z1082 87),Z4680,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2012,(R (R Z5361 u27 27) u91 91),Z2012,Z2012⟩,⟨(R u113 Z2725 113),Z6356,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3800,Z7668,(R u72 Z328 72)⟩,⟨(R Z1306 u91 91),Z5009,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2226 107),(R (R Z5679 u27 27) u91 91),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2891 u128 128),(R Z6852 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4116,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1515,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1515,Z1515⟩,⟨(R u45 Z2333 45),(R Z5753 u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3101 u128 128),(R Z7054 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4496 u27 27) u91 91),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1777,Z5203,Z1777,Z1777⟩,⟨(R u113 Z2555 113),(R Z5835 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3352,(R Z7328 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z161,Z3660,(R (R (R Z7460 u30 30) u64 64) u128 128),Z161⟩,⟨(R u87 Z1175 87),Z4724,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2055,Z5383,Z2055,Z2055⟩,⟨Z2787,(R Z6581 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z387 72),Z3854,(R (R Z7768 u64 64) u128 128),(R u72 Z387 72)⟩,⟨(R u90 Z1351 90),Z5026,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u43 Z2244 43),(R (R Z5695 u27 27) u91 91),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2963,(R Z6926 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z608,(R Z4172 u78 78),Z608,Z608⟩,⟨Z1601,(R Z5148 u78 78),Z1601,Z1601⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5769,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7176 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z960 u27 27),Z4514,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1840,Z5259,Z1840,Z1840⟩,⟨Z2626,Z5864,Z2626,Z2626⟩,⟨Z3433,(R Z7348 u16 16),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R Z7377 u16 16),(R u65 Z23 65)⟩,⟨Z1004,Z4568,Z1004,Z1004⟩,⟨Z1885,Z5282,Z1885,Z1885⟩,⟨Z2665,(R Z6068 u30 30),Z2665,Z2665⟩⟩,⟨⟨Z194,Z3715,(R Z7569 u30 30),Z194⟩,⟨(R u87 Z1195 87),Z4930,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5415,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2834,(R Z6766 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R u90 Z1454 90),Z5051,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2299 45),Z5715,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,(R (R Z6970 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4268 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1659,(R (R Z5169 u78 78) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2508 113),(R Z5792 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3209,(R Z7293 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3557,(R Z7395 u16 16),(R u1 Z41 1)⟩,⟨Z1028,Z4620,Z1028,Z1028⟩,⟨Z1959,Z5307,Z1959,Z1959⟩,⟨Z2681,(R Z6273 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z256,Z3762,Z7637,Z256⟩,⟨(R u87 Z1236 87),(R (R Z4997 u27 27) u91 91),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2210 43),(R (R Z5667 u27 27) u91 91),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2866 u64 64),(R Z6797 u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 Z499 90),Z4080,(R (R Z7848 u64 64) u128 128),(R u90 Z499 90)⟩,⟨Z1493,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1493,Z1493⟩,⟨(R u109 Z2321 109),Z5734,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,Z7009,Z3067,Z3067⟩⟩,⟨⟨Z775,(R (R Z4480 u27 27) u91 91),Z775,Z775⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5185 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),Z5814,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,(R (R Z7311 u16 16) u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,Z7429,(R u1 Z89 1)⟩,⟨(R u22 Z1096 22),Z4691,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2020,Z5368,Z2020,Z2020⟩,⟨Z2748,Z6404,Z2748,Z2748⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z3825,Z7678,(R u87 (R u72 Z332 72) 87)⟩,⟨(R u90 Z1337 90),(R Z5013 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2230 107),(R (R (R Z5683 u27 27) u91 91) u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),(R Z6892 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4124 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u90 Z1546 90),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2337 45),Z5757,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,(R Z7066 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4500 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,(R (R Z5247 u27 27) u91 91),Z1781,Z1781⟩,⟨(R u49 Z2576 49),Z5840,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3373,(R Z7333 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z165,Z3675,(R (R Z7482 u64 64) u128 128),Z165⟩,⟨(R u87 Z1179 87),(R Z4911 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2063,Z5388,Z2063,Z2063⟩,⟨Z2801,(R (R Z6626 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u72 Z391 72),Z3860,(R Z7776 u30 30),(R u72 Z391 72)⟩,⟨(R u90 Z1355 90),(R Z5030 u102 102),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u43 Z2248 43),(R (R Z5699 u27 27) u91 91),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2972 u26 26),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z615,(R Z4184 u78 78),Z615,Z615⟩,⟨Z1608,(R Z5153 u78 78),Z1608,Z1608⟩,⟨(R Z2457 u16 16),Z5773,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3151 109),(R Z7181 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z986 u91 91),(R Z4523 u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1850,Z5263,Z1850,Z1850⟩,⟨Z2639,Z5871,Z2639,Z2639⟩,⟨Z3439,(R (R Z7353 u16 16) u30 30),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1008,Z4582,Z1008,Z1008⟩,⟨Z1889,(R Z5289 u102 102),Z1889,Z1889⟩,⟨Z2669,Z6124,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z205 1),Z3722,Z7584,(R u1 Z205 1)⟩,⟨(R u87 Z1199 87),Z4935,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5655 u27 27) u91 91) u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2844,(R Z6773 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z460,Z3886,Z7818,Z460⟩,⟨Z1458,Z5056,Z1458,Z1458⟩,⟨(R u45 Z2307 45),Z5720,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3011 43),(R (R Z6981 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4284 u102 102),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1668,(R Z5173 u78 78),Z1668,Z1668⟩,⟨(R u113 Z2512 113),Z5797,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3229,(R Z7297 u16 16),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3583,Z7401,(R u1 Z45 1)⟩,⟨Z1036,(R Z4632 u102 102),Z1036,Z1036⟩,⟨Z1966,(R (R Z5352 u27 27) u91 91),Z1966,Z1966⟩,⟨(R u49 Z2694 49),Z6296,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3767,(R Z7653 u30 30),(R Z269 u8 8)⟩,⟨(R u72 Z1246 72),(R (R Z5001 u27 27) u91 91),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u43 Z2216 43),(R (R Z5671 u27 27) u91 91),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2872,Z6824,Z2872,Z2872⟩⟩,⟨⟨(R Z507 u78 78),Z4100,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1501,(R Z5081 u78 78),Z1501,Z1501⟩,⟨(R u109 Z2325 109),Z5745,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3076,Z7023,Z3076,Z3076⟩⟩,⟨⟨Z810,(R (R Z4488 u27 27) u91 91),Z810,Z810⟩,⟨Z1748,(R Z5189 u78 78),Z1748,Z1748⟩,⟨(R u49 Z2531 49),(R Z5819 u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3323,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,Z7440,(R u65 Z117 65)⟩,⟨(R u22 Z1102 22),Z4701,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2046,Z5375,Z2046,Z2046⟩,⟨Z2762,Z6456,Z2762,Z2762⟩⟩,⟨⟨(R u87 Z346 87),Z3830,(R (R Z7687 u64 64) u128 128),(R u87 Z346 87)⟩,⟨(R u90 Z1342 90),Z5017,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2235 107),(R (R Z5687 u27 27) u91 91),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2942,(R Z6918 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z579,(R Z4148 u78 78),Z579,Z579⟩,⟨(R (R Z1569 u78 78) u86 86),(R Z5139 u78 78),(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨(R u109 Z2358 109),(R Z5761 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3117 45),(R Z7098 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4504 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1801 43),(R (R Z5251 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2586 49),Z5850,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3385,(R Z7338 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3682,(R Z7503 u30 30),(R u72 Z173 72)⟩,⟨(R u87 Z1183 87),(R Z4915 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2080,(R Z5396 u102 102),Z2080,Z2080⟩,⟨Z2815,Z6657,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z395 72),Z3864,(R Z7782 u30 30),(R u72 Z395 72)⟩,⟨(R u90 Z1359 90),(R Z5034 u102 102),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u43 Z2252 43),(R (R Z5703 u27 27) u91 91),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2979 90),(R Z6937 u30 30),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u45 Z622 45),Z4214,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u87 Z1618 87),(R (R Z5157 u78 78) u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2479,Z5777,Z2479,Z2479⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7186 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z992,Z4536,Z992,Z992⟩,⟨Z1859,Z5267,Z1859,Z1859⟩,⟨Z2648,Z5984,Z2648,Z2648⟩,⟨Z3455,(R Z7358 u16 16),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,(R (R Z7364 u16 16) u30 30),(R u1 Z4 1)⟩,⟨Z997,Z4548,Z997,Z997⟩,⟨Z1873,Z5273,Z1873,Z1873⟩,⟨Z2653,Z6034,Z2653,Z2653⟩⟩,⟨⟨(R u72 Z179 72),Z3691,(R Z7531 u30 30),(R u72 Z179 72)⟩,⟨(R u87 Z1188 87),(R Z4920 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u72 Z2085 72),Z5406,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u87 Z2822 87),(R (R Z6712 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u72 Z400 72),Z3875,(R Z7788 u30 30),(R u72 Z400 72)⟩,⟨Z1433,Z5041,Z1433,Z1433⟩,⟨(R u107 Z2273 107),Z5708,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2987 90),(R Z6950 u30 30),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 Z657 109),Z4240,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5162 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2486 u128 128),Z5784,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3193,(R (R Z7256 u64 64) u128 128),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,(R Z7388 u16 16),(R u65 Z32 65)⟩,⟨Z1019,Z4600,Z1019,Z1019⟩,⟨(R u109 Z1931 109),Z5296,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,(R (R Z6232 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z227 65),Z3739,(R Z7601 u30 30),(R u65 Z227 65)⟩,⟨(R u22 Z1216 22),Z4948,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2177,(R (R Z5660 u27 27) u91 91),Z2177,Z2177⟩,⟨Z2853,Z6779,Z2853,Z2853⟩⟩,⟨⟨Z477,(R (R Z4073 u27 27) u91 91),(R (R Z7831 u64 64) u128 128),Z477⟩,⟨Z1478,(R (R Z5065 u78 78) u102 102),Z1478,Z1478⟩,⟨(R u45 Z2312 45),(R Z5725 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3033 107),(R Z7002 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4300,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1676 u128 128),(R Z5178 u78 78),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2517 113),Z5802,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3255,(R Z7304 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3610,Z7412,(R u65 Z66 65)⟩,⟨Z1041,Z4656,Z1041,Z1041⟩,⟨Z1997,(R (R Z5358 u27 27) u91 91),Z1997,Z1997⟩,⟨(R u113 Z2714 113),(R Z6316 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3794,(R (R (R Z7659 u30 30) u64 64) u128 128),(R (R Z321 u8 8) u23 23)⟩,⟨(R Z1279 u26 26),Z5006,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2223 43),(R (R Z5676 u27 27) u91 91),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2888 u128 128),(R Z6849 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4108,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1509,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1509,Z1509⟩,⟨(R u45 Z2330 45),Z5750,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3098,(R (R Z7036 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u72 Z821 72),(R (R Z4493 u27 27) u91 91),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1756,Z5197,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z5830 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3337,(R Z7325 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3654,(R Z7456 u30 30),Z141⟩,⟨(R u22 Z1114 22),Z4712,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2051,Z5380,Z2051,Z2051⟩,⟨(R (R Z2784 u86 86) u102 102),Z6540,(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩⟩,⟨⟨(R u72 Z384 72),Z3847,(R (R Z7753 u64 64) u128 128),(R u72 Z384 72)⟩,⟨(R u90 Z1348 90),Z5023,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2241 107),(R (R Z5692 u27 27) u91 91),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2957,(R (R Z6923 u16 16) u30 30),Z2957,Z2957⟩⟩,⟨⟨(R Z591 u16 16),(R Z4166 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1588,(R Z5145 u78 78),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5766 u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3137 109),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4509 u27 27) u91 91),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u107 Z1828 107),(R (R Z5256 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),Z5858,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3417,(R Z7343 u16 16),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R (R Z7368 u16 16) u30 30),(R u65 Z20 65)⟩,⟨Z1001,Z4556,Z1001,Z1001⟩,⟨Z1879,Z5278,Z1879,Z1879⟩,⟨Z2661,Z6052,Z2661,Z2661⟩⟩,⟨⟨(R u72 Z186 72),Z3710,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u72 Z186 72)⟩,⟨(R u87 Z1192 87),Z4927,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u72 Z2095 72),Z5411,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2830,(R Z6748 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z404 72),Z3879,(R Z7792 u30 30),(R u72 Z404 72)⟩,⟨(R u90 Z1451 90),Z5048,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2277 107),Z5712,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2991 90),(R Z6962 u30 30),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u109 Z664 109),Z4248,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1653,(R (R Z5166 u78 78) u102 102),Z1653,Z1653⟩,⟨(R u49 Z2505 49),Z5788,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3206 u128 128),(R (R Z7286 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3548,(R Z7392 u16 16),(R u1 Z38 1)⟩,⟨Z1025,Z4612,Z1025,Z1025⟩,⟨Z1953,Z5303,Z1953,Z1953⟩,⟨Z2678,(R (R Z6258 u16 16) u30 30),Z2678,Z2678⟩⟩,⟨⟨Z244,Z3759,(R (R Z7611 u64 64) u128 128),Z244⟩,⟨(R u87 (R u72 Z1233 72) 87),(R (R (R Z4994 u27 27) u91 91) u102 102),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨Z2204,(R (R (R Z5664 u27 27) u91 91) u102 102),Z2204,Z2204⟩,⟨(R Z2862 u64 64),Z6788,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u90 Z488 90),Z4077,(R (R Z7841 u64 64) u128 128),(R u90 Z488 90)⟩,⟨(R Z1490 u30 30),(R Z5070 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2316 109),(R Z5731 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,(R Z7006 u30 30),Z3052,Z3052⟩⟩,⟨⟨Z772,(R (R Z4476 u27 27) u91 91),Z772,Z772⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),Z5807,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3262 u128 128),(R Z7308 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R (R Z7422 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u87 Z1083 87),Z4684,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2015,(R (R Z5362 u27 27) u91 91),Z2015,Z2015⟩,⟨(R u113 Z2726 113),Z6364,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3818,(R (R Z7672 u64 64) u128 128),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u90 Z1334 90),Z5010,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u107 Z2227 107),(R (R (R Z5680 u27 27) u91 91) u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2892 u128 128),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4117,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1516,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1516,Z1516⟩,⟨(R u45 Z2334 45),Z5754,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3102,(R Z7055 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4497 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1778 u102 102),Z5204,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2556 113),(R Z5836 u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3353,(R Z7330 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3671,Z7464,(R Z162 u8 8)⟩,⟨(R u87 Z1176 87),Z4732,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2057,Z5384,Z2057,Z2057⟩,⟨Z2790,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z388 72),Z3855,(R Z7769 u30 30),(R u72 Z388 72)⟩,⟨(R u90 Z1352 90),Z5027,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2245 43),(R (R Z5696 u27 27) u91 91),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2968 u26 26),(R Z6927 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z612,(R Z4176 u78 78),Z612,Z612⟩,⟨Z1602,(R (R Z5149 u78 78) u102 102),Z1602,Z1602⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5770,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7177 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u87 Z968 87),Z4516,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1841,(R Z5260 u102 102),Z1841,Z1841⟩,⟨Z2628,Z5868,Z2628,Z2628⟩,⟨Z3434,(R Z7349 u16 16),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7378 u16 16),(R u65 Z24 65)⟩,⟨Z1005,Z4572,Z1005,Z1005⟩,⟨Z1886,Z5283,Z1886,Z1886⟩,⟨Z2666,(R (R Z6100 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z195 1),Z3716,Z7574,(R u1 Z195 1)⟩,⟨(R u87 Z1196 87),Z4932,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5417,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2840,(R Z6767 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R (R Z7802 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u90 Z1455 90),Z5052,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2300 45),Z5716,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3002 43),Z6972,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z693 u16 16),Z4270,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1662,(R (R Z5170 u78 78) u102 102),Z1662,Z1662⟩,⟨(R u113 Z2509 113),(R Z5794 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3210 u128 128),(R Z7294 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1029,(R Z4624 u102 102),Z1029,Z1029⟩,⟨Z1962,Z5308,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z6276 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u22 Z257 22),Z3763,Z7647,(R u22 Z257 22)⟩,⟨(R u87 (R u72 Z1237 72) 87),(R (R Z4998 u27 27) u91 91),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u43 Z2212 43),(R (R Z5668 u27 27) u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2867,Z6801,Z2867,Z2867⟩⟩,⟨⟨Z500,Z4084,(R (R Z7850 u64 64) u128 128),Z500⟩,⟨Z1494,(R Z5078 u78 78),Z1494,Z1494⟩,⟨(R u109 Z2322 109),Z5735,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3073 u64 64),Z7012,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z776,(R (R (R Z4481 u27 27) u91 91) u102 102),Z776,Z776⟩,⟨Z1731,(R Z5186 u78 78),Z1731,Z1731⟩,⟨(R u49 Z2527 49),Z5815,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3319,(R Z7315 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7430,(R u1 Z91 1)⟩,⟨(R u22 Z1098 22),Z4692,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2021,Z5372,Z2021,Z2021⟩,⟨(R u22 Z2749 22),Z6420,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z3826,Z7680,(R u87 (R u72 Z334 72) 87)⟩,⟨(R u90 Z1338 90),Z5014,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2232 107),(R (R (R Z5684 u27 27) u91 91) u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2921 113),(R Z6901 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,(R (R (R Z4141 u27 27) u78 78) u91 91),Z565,Z565⟩,⟨Z1549,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1549,Z1549⟩,⟨(R u45 Z2338 45),Z5758,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 Z3108 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4501 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1782 u102 102),(R (R Z5248 u27 27) u91 91),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2577 49),Z5841,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3375,(R (R Z7334 u16 16) u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3677,(R (R Z7485 u64 64) u128 128),(R Z166 u8 8)⟩,⟨(R u87 Z1180 87),(R Z4912 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2066,Z5389,Z2066,Z2066⟩,⟨Z2804,(R (R Z6628 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u72 Z392 72),Z3861,(R Z7777 u30 30),(R u72 Z392 72)⟩,⟨(R u90 Z1356 90),(R Z5031 u102 102),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u43 Z2249 43),(R (R Z5700 u27 27) u91 91),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2973,Z6933,Z2973,Z2973⟩⟩,⟨⟨Z616,(R Z4188 u78 78),Z616,Z616⟩,⟨(R u87 Z1612 87),(R Z5154 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5774,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3158,(R Z7182 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z989,(R Z4524 u102 102),Z989,Z989⟩,⟨Z1853,Z5264,Z1853,Z1853⟩,⟨Z2645,Z5872,Z2645,Z2645⟩,⟨Z3451,(R Z7354 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,(R Z7383 u16 16),(R u65 Z28 65)⟩,⟨Z1009,Z4584,Z1009,Z1009⟩,⟨Z1890,(R Z5290 u102 102),Z1890,Z1890⟩,⟨Z2670,(R Z6136 u30 30),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z206 1),Z3724,(R Z7588 u30 30),(R u1 Z206 1)⟩,⟨(R u87 Z1200 87),Z4936,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5656 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2846,(R Z6774 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z466,(R (R Z3926 u27 27) u91 91),Z7819,Z466⟩,⟨Z1459,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1459,Z1459⟩,⟨(R u45 Z2308 45),Z5721,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3016 43),(R Z6983 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4290,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1672,(R Z5174 u78 78),Z1672,Z1672⟩,⟨(R u113 Z2513 113),Z5798,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3232 u64 64),(R (R Z7298 u16 16) u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,(R Z7402 u30 30),(R u65 Z62 65)⟩,⟨Z1037,(R Z4636 u102 102),Z1037,Z1037⟩,⟨Z1967,(R (R Z5353 u27 27) u91 91),Z1967,Z1967⟩,⟨(R u49 Z2700 49),Z6300,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3769,(R Z7654 u30 30),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u72 Z1247 72),Z5002,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u43 Z2217 43),(R (R (R Z5672 u27 27) u91 91) u102 102),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2878,(R (R Z6828 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,⟨Z1503,(R Z5083 u78 78),Z1503,Z1503⟩,⟨(R u109 Z2326 109),Z5746,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3077 u64 64),(R (R Z7026 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u72 Z811 72),(R (R Z4489 u27 27) u91 91),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1749,(R Z5190 u78 78),Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R Z5821 u102 102),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3325,(R Z7320 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,Z7448,(R u65 Z126 65)⟩,⟨(R u22 Z1105 22),Z4702,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2047,Z5376,Z2047,Z2047⟩,⟨Z2771,(R Z6460 u30 30),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z380 72),Z3831,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u72 Z380 72)⟩,⟨(R u90 Z1344 90),Z5018,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2237 107),(R (R Z5688 u27 27) u91 91),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,(R Z6919 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z586 u16 16),(R Z4150 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1572,(R (R Z5140 u78 78) u102 102),Z1572,Z1572⟩,⟨(R u109 Z2361 109),(R Z5762 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3119 45),(R Z7109 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z883,(R (R Z4505 u27 27) u91 91),Z883,Z883⟩,⟨(R u43 Z1802 43),(R (R Z5252 u27 27) u91 91),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2588 49),Z5852,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3388,(R Z7339 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3683,Z7507,(R u72 Z174 72)⟩,⟨(R u87 Z1184 87),(R Z4916 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2081,Z5397,Z2081,Z2081⟩,⟨(R u87 Z2817 87),(R (R Z6669 u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u72 Z396 72),Z3866,(R Z7783 u30 30),(R u72 Z396 72)⟩,⟨Z1413,(R Z5035 u102 102),Z1413,Z1413⟩,⟨(R u107 Z2269 107),(R (R Z5704 u27 27) u91 91),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2982 90),Z6938,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u45 Z625 45),Z4220,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1621 u91 91),(R Z5158 u78 78),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R Z2482 u128 128),Z5778,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z993,Z4538,Z993,Z993⟩,⟨Z1861,Z5268,Z1861,Z1861⟩,⟨Z2649,Z5992,Z2649,Z2649⟩,⟨Z3456,(R Z7360 u16 16),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3464,(R (R Z7365 u16 16) u30 30),(R u1 Z9 1)⟩,⟨Z998,Z4550,Z998,Z998⟩,⟨Z1875,Z5274,Z1875,Z1875⟩,⟨Z2654,Z6036,Z2654,Z2654⟩⟩,⟨⟨Z181,Z3696,(R Z7533 u30 30),Z181⟩,⟨(R u87 Z1189 87),Z4921,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2092,Z5407,Z2092,Z2092⟩,⟨(R u87 Z2823 87),(R Z6715 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u72 Z401 72),Z3876,(R Z7789 u30 30),(R u72 Z401 72)⟩,⟨(R (R Z1434 u26 26) u27 27),Z5042,(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u107 Z2274 107),(R Z5709 u102 102),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2988 90),Z6959,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 Z659 109),Z4241,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5163 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),Z5785,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3201,(R Z7260 u30 30),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,(R Z7389 u16 16),(R u65 Z34 65)⟩,⟨Z1021,Z4604,Z1021,Z1021⟩,⟨(R Z1939 u102 102),Z5297,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2675,(R Z6236 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z232 65),Z3741,(R Z7602 u30 30),(R u65 Z232 65)⟩,⟨Z1219,(R (R Z4991 u27 27) u91 91),Z1219,Z1219⟩,⟨Z2178,(R (R Z5661 u27 27) u91 91),Z2178,Z2178⟩,⟨Z2856,Z6781,Z2856,Z2856⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4074 u27 27) u91 91),Z7833,(R Z480 u26 26)⟩,⟨(R Z1487 u30 30),(R Z5067 u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2313 109),(R Z5728 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3037 107),(R Z7003 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4470 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1677 u128 128),(R Z5179 u78 78),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2518 113),Z5803,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3258 u128 128),(R Z7305 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R Z7414 u30 30),(R u65 Z67 65)⟩,⟨Z1042,Z4666,Z1042,Z1042⟩,⟨Z2002,(R (R Z5359 u27 27) u91 91),Z2002,Z2002⟩,⟨(R u113 Z2719 113),Z6320,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3795,Z7661,(R (R Z323 u8 8) u23 23)⟩,⟨(R u90 Z1286 90),Z5007,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2224 43),(R (R Z5677 u27 27) u91 91),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2889,(R Z6850 u30 30),Z2889,Z2889⟩⟩,⟨⟨(R u43 Z530 43),Z4112,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1513,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1513,Z1513⟩,⟨(R u45 Z2331 45),Z5751,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3099 u128 128),(R Z7037 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z822,(R (R Z4494 u27 27) u91 91),Z822,Z822⟩,⟨Z1771,Z5198,Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R Z5833 u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3339,(R Z7326 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z150,Z3656,(R Z7457 u30 30),Z150⟩,⟨(R (R u22 Z1116 22) u30 30),Z4716,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z2052,Z5381,Z2052,Z2052⟩,⟨(R (R Z2785 u86 86) u102 102),(R (R Z6568 u64 64) u128 128),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨(R u72 Z385 72),Z3848,(R (R Z7762 u64 64) u128 128),(R u72 Z385 72)⟩,⟨(R u90 Z1349 90),Z5024,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2242,(R (R Z5693 u27 27) u91 91),Z2242,Z2242⟩,⟨Z2958,(R Z6924 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z603,(R Z4168 u78 78),Z603,Z603⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5146 u78 78),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5767 u102 102),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3139 109),(R Z7174 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z4511 u27 27) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1833,(R (R Z5257 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z5859,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3418,(R (R Z7344 u16 16) u30 30),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1002,(R Z4558 u102 102),Z1002,Z1002⟩,⟨Z1883,Z5279,Z1883,Z1883⟩,⟨Z2662,Z6056,Z2662,Z2662⟩⟩,⟨⟨Z187,Z3712,(R (R Z7560 u64 64) u128 128),Z187⟩,⟨(R u87 Z1193 87),Z4928,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2096 u102 102),Z5412,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u87 Z2831 87),(R Z6764 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u72 Z405 72),Z3880,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u72 Z405 72)⟩,⟨(R u90 Z1452 90),Z5049,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2278 107),Z5713,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2992 90),Z6963,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z665 u78 78),Z4252,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1654,(R (R Z5167 u78 78) u102 102),Z1654,Z1654⟩,⟨(R u113 Z2506 113),(R Z5789 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3207 u128 128),(R (R Z7289 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R Z7393 u16 16),(R u1 Z39 1)⟩,⟨Z1026,Z4616,Z1026,Z1026⟩,⟨Z1955,Z5304,Z1955,Z1955⟩,⟨Z2679,(R (R Z6260 u16 16) u30 30),Z2679,Z2679⟩⟩,⟨⟨Z247,Z3760,(R (R Z7626 u64 64) u128 128),Z247⟩,⟨(R u87 Z1234 87),(R (R Z4995 u27 27) u91 91),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2205,(R (R Z5665 u27 27) u91 91),Z2205,Z2205⟩,⟨(R Z2864 u64 64),(R (R Z6792 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z489,Z4078,(R (R Z7845 u64 64) u128 128),Z489⟩,⟨(R Z1491 u30 30),(R Z5071 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2317 109),Z5732,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3054,(R Z7007 u30 30),Z3054,Z3054⟩⟩,⟨⟨Z773,(R (R Z4477 u27 27) u91 91),Z773,Z773⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5183 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),Z5811,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3263,(R Z7309 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,Z7424,(R u65 Z71 65)⟩,⟨(R u87 Z1084 87),Z4688,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2017,(R Z5365 u102 102),Z2017,Z2017⟩,⟨Z2731,(R (R Z6400 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z330 72),Z3821,Z7673,(R u72 Z330 72)⟩,⟨(R u90 Z1335 90),Z5011,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2228 107),(R (R (R Z5681 u27 27) u91 91) u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2893,(R (R Z6873 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z551 107),Z4119,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1517,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1517,Z1517⟩,⟨(R u45 Z2335 45),Z5755,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3103 u128 128),(R Z7056 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4498 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1779 u102 102),Z5206,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2557 113),(R Z5837 u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3357,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3672,(R (R Z7478 u64 64) u128 128),(R Z163 u8 8)⟩,⟨(R u87 Z1177 87),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2060,Z5385,Z2060,Z2060⟩,⟨Z2793,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R u72 Z389 72),Z3858,(R Z7771 u30 30),(R u72 Z389 72)⟩,⟨(R u90 Z1353 90),Z5028,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2246 43),(R (R Z5697 u27 27) u91 91),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2970 u26 26),(R Z6928 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z613,(R Z4180 u78 78),Z613,Z613⟩,⟨(R u87 Z1606 87),(R Z5150 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2435,Z5771,Z2435,Z2435⟩,⟨(R u109 Z3147 109),(R Z7178 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u87 Z969 87),Z4520,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1847,Z5261,Z1847,Z1847⟩,⟨Z2633,Z5869,Z2633,Z2633⟩,⟨Z3436,(R Z7351 u16 16),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7379 u16 16),(R u65 Z25 65)⟩,⟨Z1006,Z4574,Z1006,Z1006⟩,⟨Z1887,Z5284,Z1887,Z1887⟩,⟨Z2667,Z6112,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z200 1),Z3718,(R (R Z7577 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u87 Z1197 87),Z4933,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5653 u27 27) u91 91),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,(R Z6769 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z455,Z3884,(R (R Z7814 u64 64) u128 128),Z455⟩,⟨Z1456,Z5054,Z1456,Z1456⟩,⟨(R u45 Z2301 45),Z5718,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3005 43),(R Z6973 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4274,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1663,(R (R Z5171 u78 78) u102 102),Z1663,Z1663⟩,⟨(R u113 Z2510 113),(R Z5795 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3211,(R Z7295 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1030,(R Z4626 u102 102),Z1030,Z1030⟩,⟨Z1964,Z5310,Z1964,Z1964⟩,⟨(R u49 Z2687 49),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u22 Z264 22),Z3764,Z7648,(R u22 Z264 22)⟩,⟨(R u72 Z1244 72),(R (R Z4999 u27 27) u91 91),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u43 Z2213 43),(R (R Z5669 u27 27) u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2869,(R (R Z6805 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u90 Z501 90),Z4088,(R (R Z7851 u64 64) u128 128),(R u90 Z501 90)⟩,⟨Z1497,(R Z5079 u78 78),Z1497,Z1497⟩,⟨(R u109 Z2323 109),Z5739,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3074 u64 64),(R (R Z7015 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u72 Z808 72),(R (R (R Z4483 u27 27) u91 91) u102 102),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1742,(R Z5187 u78 78),Z1742,Z1742⟩,⟨(R u49 Z2528 49),Z5816,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3321,(R Z7316 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R (R Z7433 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u22 Z1099 22),Z4696,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2043,Z5373,Z2043,Z2043⟩,⟨(R u22 Z2750 22),(R (R Z6446 u64 64) u128 128),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u72 Z335 72),Z3828,(R (R Z7681 u64 64) u128 128),(R u72 Z335 72)⟩,⟨(R u90 Z1340 90),Z5015,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u107 Z2233 107),(R (R (R Z5685 u27 27) u91 91) u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R Z6908 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z567,(R (R (R Z4142 u27 27) u78 78) u91 91),Z567,Z567⟩,⟨(R u90 Z1552 90),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u45 Z2339 45),Z5759,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3113 45),(R Z7073 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4502 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,(R (R Z5249 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u49 Z2578 49),Z5843,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3382,(R Z7335 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3679,(R Z7492 u30 30),(R Z167 u8 8)⟩,⟨(R u87 Z1181 87),(R (R Z4913 u78 78) u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2071 u8 8),(R Z5392 u102 102),(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨(R Z2809 u23 23),Z6648,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u72 Z393 72),Z3862,(R Z7778 u30 30),(R u72 Z393 72)⟩,⟨(R u90 Z1357 90),(R Z5032 u102 102),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 Z2250 43),(R (R Z5701 u27 27) u91 91),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2976 90),Z6934,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z617,(R (R Z4206 u27 27) u91 91),Z617,Z617⟩,⟨(R u87 Z1613 87),(R Z5155 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5775,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R Z7183 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z990,Z4526,Z990,Z990⟩,⟨Z1856,Z5265,Z1856,Z1856⟩,⟨Z2646,(R (R Z5950 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3452,(R Z7356 u16 16),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3506,(R Z7384 u16 16),(R u65 Z29 65)⟩,⟨Z1016,Z4588,Z1016,Z1016⟩,⟨(R u45 Z1892 45),Z5292,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,Z6140,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R Z7598 u30 30),(R u65 Z221 65)⟩,⟨Z1201,(R (R Z4940 u27 27) u91 91),Z1201,Z1201⟩,⟨Z2155,(R (R Z5657 u27 27) u91 91),Z2155,Z2155⟩,⟨Z2847,(R Z6775 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z470,(R Z4052 u78 78),(R (R Z7822 u64 64) u128 128),Z470⟩,⟨(R Z1464 u91 91),(R Z5062 u78 78),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u45 Z2309 45),Z5722,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3021 u27 27),Z6988,(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨Z724,Z4292,Z724,Z724⟩,⟨(R Z1673 u128 128),(R Z5175 u78 78),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2514 113),Z5799,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3234 u64 64),(R Z7299 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7406,(R u65 Z63 65)⟩,⟨Z1038,(R Z4640 u102 102),Z1038,Z1038⟩,⟨Z1968,(R (R Z5354 u27 27) u91 91),Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z6304,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z3771,(R Z7655 u30 30),Z300⟩,⟨Z1254,Z5003,Z1254,Z1254⟩,⟨(R u43 Z2218 43),(R (R Z5673 u27 27) u91 91),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2879,Z6843,Z2879,Z2879⟩⟩,⟨⟨(R u43 Z516 43),Z4104,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1504,(R Z5084 u78 78),Z1504,Z1504⟩,⟨(R u109 Z2327 109),Z5747,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3078 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u72 Z812 72),(R (R Z4490 u27 27) u91 91),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1753,(R Z5191 u78 78),Z1753,Z1753⟩,⟨(R u113 Z2549 113),(R Z5827 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3326,(R Z7321 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R (R Z7452 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u22 Z1107 22),Z4703,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2048,Z5377,Z2048,Z2048⟩,⟨(R Z2781 u102 102),Z6464,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u72 Z381 72),Z3842,(R Z7736 u30 30),(R u72 Z381 72)⟩,⟨(R u90 Z1345 90),Z5019,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2238 107),(R (R Z5689 u27 27) u91 91),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2947,(R Z6920 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R Z587 u16 16),(R Z4152 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1575,(R Z5141 u78 78),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5763 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3121 45),(R Z7138 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4506 u27 27) u91 91),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1815 107),(R (R Z5253 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),Z5853,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3390,(R Z7340 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z175,Z3684,(R (R Z7511 u64 64) u128 128),Z175⟩,⟨(R u87 Z1185 87),(R Z4917 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u72 Z2082 72),Z5399,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2818,(R (R Z6685 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z397 72),Z3868,(R Z7784 u30 30),(R u72 Z397 72)⟩,⟨Z1430,Z5037,Z1430,Z1430⟩,⟨(R u107 Z2270 107),(R (R Z5705 u27 27) u91 91),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2983,Z6939,Z2983,Z2983⟩⟩,⟨⟨(R u45 Z627 45),(R Z4224 u102 102),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1625,(R Z5159 u78 78),Z1625,Z1625⟩,⟨Z2483,Z5779,Z2483,Z2483⟩,⟨(R Z3183 u30 30),(R Z7229 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z994,Z4540,Z994,Z994⟩,⟨Z1862,(R Z5269 u102 102),Z1862,Z1862⟩,⟨Z2650,Z6000,Z2650,Z2650⟩,⟨Z3458,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R (R Z7366 u16 16) u30 30),(R u1 Z18 1)⟩,⟨Z999,Z4552,Z999,Z999⟩,⟨Z1876,Z5275,Z1876,Z1876⟩,⟨Z2659,(R Z6040 u16 16),Z2659,Z2659⟩⟩,⟨⟨(R u72 Z184 72),Z3707,(R Z7534 u30 30),(R u72 Z184 72)⟩,⟨(R u87 Z1190 87),(R (R Z4925 u27 27) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u72 Z2093 72),Z5408,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2827,Z6724,Z2827,Z2827⟩⟩,⟨⟨(R u72 Z402 72),Z3877,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u72 Z402 72)⟩,⟨(R (R Z1437 u26 26) u27 27),Z5044,(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u107 Z2275 107),Z5710,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2989,Z6960,Z2989,Z2989⟩⟩,⟨⟨(R u109 Z660 109),Z4243,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5164 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),Z5786,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3202,(R Z7261 u30 30),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R Z7390 u16 16),(R u1 Z36 1)⟩,⟨Z1022,Z4608,Z1022,Z1022⟩,⟨Z1944,Z5299,Z1944,Z1944⟩,⟨Z2676,(R Z6240 u16 16),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z237 65),Z3756,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R Z4992 u27 27) u91 91),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2202,(R (R Z5662 u27 27) u91 91),Z2202,Z2202⟩,⟨Z2859,(R Z6784 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4075 u27 27) u91 91),(R (R Z7836 u64 64) u128 128),(R Z483 u26 26)⟩,⟨(R Z1488 u30 30),(R Z5068 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2314 109),(R Z5729 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3042 107),(R Z7004 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z753,(R (R Z4472 u27 27) u91 91),Z753,Z753⟩,⟨Z1678,(R Z5180 u78 78),Z1678,Z1678⟩,⟨(R u113 Z2521 113),Z5805,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3260 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z7415,(R u65 Z68 65)⟩,⟨(R Z1068 u23 23),Z4676,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2006,(R (R Z5360 u27 27) u91 91),Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3799,(R (R Z7666 u64 64) u128 128),(R (R Z325 u8 8) u23 23)⟩,⟨(R u90 Z1287 90),Z5008,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2225 43),(R (R Z5678 u27 27) u91 91),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2890 u128 128),(R Z6851 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4114,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1514,(R (R (R (R Z5130 u27 27) u78 78) u91 91) u102 102),Z1514,Z1514⟩,⟨(R u45 Z2332 45),Z5752,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3100 u128 128),(R Z7053 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u72 Z823 72),(R (R Z4495 u27 27) u91 91),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1772,Z5202,Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R Z5834 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3351,(R Z7327 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z156,Z3658,(R Z7458 u30 30),Z156⟩,⟨(R (R u22 Z1121 22) u30 30),Z4720,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z2054,(R Z5382 u102 102),Z2054,Z2054⟩,⟨(R (R Z2786 u86 86) u102 102),(R Z6572 u30 30),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩⟩,⟨⟨(R u72 Z386 72),Z3849,(R (R Z7765 u64 64) u128 128),(R u72 Z386 72)⟩,⟨(R u90 Z1350 90),Z5025,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u43 Z2243 43),(R (R Z5694 u27 27) u91 91),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2960,(R Z6925 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z605,(R Z4170 u78 78),Z605,Z605⟩,⟨(R u87 Z1600 87),(R Z5147 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5768,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3141 109),(R Z7175 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4512 u27 27) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1837,Z5258,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z5862,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3432,(R Z7347 u16 16),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1003,(R Z4560 u102 102),Z1003,Z1003⟩,⟨Z1884,Z5281,Z1884,Z1884⟩,⟨Z2663,(R Z6066 u30 30),Z2663,Z2663⟩⟩,⟨⟨Z191,Z3713,Z7568,Z191⟩,⟨(R u87 Z1194 87),(R Z4929 u102 102),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5413,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2833 87),(R Z6765 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z408 1),Z3881,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u1 Z408 1)⟩,⟨(R u90 Z1453 90),Z5050,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2294,Z5714,Z2294,Z2294⟩,⟨Z2993,Z6967,Z2993,Z2993⟩⟩,⟨⟨Z676,(R (R Z4266 u27 27) u91 91),Z676,Z676⟩,⟨Z1657,(R (R Z5168 u78 78) u102 102),Z1657,Z1657⟩,⟨(R u113 Z2507 113),(R Z5791 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3208 u128 128),(R (R Z7291 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1027,Z4618,Z1027,Z1027⟩,⟨Z1956,Z5306,Z1956,Z1956⟩,⟨Z2680,(R Z6264 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R u22 Z255 22),Z3761,(R (R Z7629 u64 64) u128 128),(R u22 Z255 22)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R (R Z4996 u27 27) u91 91),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨Z2206,(R (R Z5666 u27 27) u91 91),Z2206,Z2206⟩,⟨(R Z2865 u64 64),Z6794,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 Z495 90),Z4079,(R (R Z7847 u64 64) u128 128),(R u90 Z495 90)⟩,⟨Z1492,(R Z5072 u78 78),Z1492,Z1492⟩,⟨(R u109 Z2320 109),Z5733,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3056,(R (R (R Z7008 u30 30) u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨Z774,(R (R Z4479 u27 27) u91 91),Z774,Z774⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5184 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),Z5812,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3317,(R Z7310 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3618,(R Z7425 u30 30),Z87⟩,⟨(R Z1093 u86 86),Z4689,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2018,Z5367,Z2018,Z2018⟩,⟨Z2734,Z6401,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z331 72),Z3823,(R (R Z7677 u64 64) u128 128),(R u72 Z331 72)⟩,⟨(R u90 Z1336 90),Z5012,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2229 107),(R (R (R Z5682 u27 27) u91 91) u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2898 49),Z6874,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u107 Z556 107),Z4120,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1518,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1518,Z1518⟩,⟨(R u45 Z2336 45),Z5756,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3104 u128 128),(R Z7058 u16 16),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4499 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1780 u102 102),Z5207,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2558 113),Z5839,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3359,(R Z7332 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3674,Z7479,(R Z164 u8 8)⟩,⟨(R u87 Z1178 87),(R Z4910 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2061,Z5386,Z2061,Z2061⟩,⟨Z2795,Z6616,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z390 72),Z3859,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u72 Z390 72)⟩,⟨(R u90 Z1354 90),(R Z5029 u102 102),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u43 Z2247 43),(R (R Z5698 u27 27) u91 91),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2971 u26 26),(R Z6930 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z614,(R Z4182 u78 78),Z614,Z614⟩,⟨(R u87 Z1607 87),(R Z5151 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2456 u64 64),Z5772,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3150 109),(R (R Z7179 u16 16) u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u87 Z981 87),(R Z4521 u102 102),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1849,Z5262,Z1849,Z1849⟩,⟨Z2638,Z5870,Z2638,Z2638⟩,⟨Z3437,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R Z7381 u16 16),(R u65 Z26 65)⟩,⟨Z1007,Z4576,Z1007,Z1007⟩,⟨Z1888,(R Z5288 u102 102),Z1888,Z1888⟩,⟨Z2668,Z6120,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z201 1),Z3719,(R Z7579 u30 30),(R u1 Z201 1)⟩,⟨(R u87 Z1198 87),Z4934,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5654 u27 27) u91 91),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2843,(R (R Z6770 u16 16) u30 30),Z2843,Z2843⟩⟩,⟨⟨Z459,Z3885,(R (R Z7817 u64 64) u128 128),Z459⟩,⟨Z1457,Z5055,Z1457,Z1457⟩,⟨(R u45 Z2306 45),Z5719,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3007 43),Z6978,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4276,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1665,(R Z5172 u78 78),Z1665,Z1665⟩,⟨(R u113 Z2511 113),Z5796,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3222,(R Z7296 u16 16),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,Z7399,(R u1 Z44 1)⟩,⟨Z1031,(R Z4628 u102 102),Z1031,Z1031⟩,⟨Z1965,Z5312,Z1965,Z1965⟩,⟨(R u49 Z2692 49),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3765,(R (R Z7651 u64 64) u128 128),(R u22 Z267 22)⟩,⟨Z1245,(R (R Z5000 u27 27) u91 91),Z1245,Z1245⟩,⟨(R u43 Z2214 43),(R (R Z5670 u27 27) u91 91),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2870,(R Z6820 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u90 Z505 90),(R Z4092 u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1500,(R (R Z5080 u78 78) u102 102),Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z5743,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3075 u64 64),Z7016,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z809,(R (R (R Z4484 u27 27) u91 91) u102 102),Z809,Z809⟩,⟨Z1746,(R Z5188 u78 78),Z1746,Z1746⟩,⟨(R u49 Z2530 49),(R Z5818 u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3322,(R Z7318 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R Z7435 u30 30),(R u1 Z100 1)⟩,⟨(R u22 Z1101 22),Z4700,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2044,(R Z5374 u102 102),Z2044,Z2044⟩,⟨(R u22 Z2754 22),(R (R Z6448 u64 64) u128 128),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z3829,(R (R Z7684 u64 64) u128 128),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u90 Z1341 90),Z5016,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2234 107),(R (R (R Z5686 u27 27) u91 91) u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),(R Z6917 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z568,(R (R (R Z4144 u27 27) u78 78) u91 91),Z568,Z568⟩,⟨(R u90 Z1558 90),(R Z5138 u78 78),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2356 109),Z5760,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3115 45),(R Z7086 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4503 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R (R (R Z5250 u27 27) u91 91) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z5845,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3384,(R Z7337 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3680,Z7502,(R u72 Z172 72)⟩,⟨(R u87 Z1182 87),(R Z4914 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2072 u8 8),(R Z5393 u102 102),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2810 u23 23),(R (R Z6649 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u72 Z394 72),Z3863,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u72 Z394 72)⟩,⟨(R u90 Z1358 90),(R Z5033 u102 102),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2251 43),(R (R Z5702 u27 27) u91 91),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2978,Z6935,Z2978,Z2978⟩⟩,⟨⟨Z618,(R (R Z4208 u27 27) u91 91),Z618,Z618⟩,⟨Z1614,(R Z5156 u78 78),Z1614,Z1614⟩,⟨(R (R Z2460 u16 16) u64 64),Z5776,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7184 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z991,Z4532,Z991,Z991⟩,⟨Z1858,Z5266,Z1858,Z1858⟩,⟨Z2647,Z5972,Z2647,Z2647⟩,⟨Z3454,(R Z7357 u16 16),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3517,(R Z7386 u16 16),(R u65 Z30 65)⟩,⟨Z1017,(R Z4592 u102 102),Z1017,Z1017⟩,⟨(R u45 Z1904 45),Z5294,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2672,(R (R Z6165 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z225 65),Z3735,(R Z7599 u30 30),(R u65 Z225 65)⟩,⟨(R u22 Z1212 22),Z4943,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2175,(R (R Z5658 u27 27) u91 91),Z2175,Z2175⟩,⟨Z2850,(R Z6777 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z472,Z4054,(R (R Z7826 u64 64) u128 128),Z472⟩,⟨Z1466,(R Z5063 u78 78),Z1466,Z1466⟩,⟨(R u45 Z2310 45),Z5723,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3028 107),Z6997,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4294,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1674 u128 128),(R Z5176 u78 78),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2515 113),Z5800,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3235 u64 64),(R Z7302 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R (R Z7410 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1039,(R Z4644 u102 102),Z1039,Z1039⟩,⟨Z1969,(R (R (R Z5355 u27 27) u91 91) u102 102),Z1969,Z1969⟩,⟨(R u113 Z2712 113),Z6312,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z315,Z3773,(R Z7656 u30 30),Z315⟩,⟨(R (R Z1275 u26 26) u27 27),(R Z5004 u102 102),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨(R u43 Z2221 43),(R (R Z5674 u27 27) u91 91),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2882,(R (R Z6847 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u43 Z519 43),Z4105,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1506,(R Z5087 u78 78),Z1506,Z1506⟩,⟨(R u109 Z2328 109),Z5748,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3087,(R (R Z7033 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z813,(R (R Z4491 u27 27) u91 91),Z813,Z813⟩,⟨Z1754,(R Z5192 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z5828 u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3327,(R Z7322 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z7454 u30 30),(R u65 Z130 65)⟩,⟨(R u22 Z1108 22),Z4704,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2049,Z5378,Z2049,Z2049⟩,⟨(R Z2782 u86 86),(R (R Z6492 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u72 Z382 72),Z3843,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u72 Z382 72)⟩,⟨(R u90 Z1346 90),Z5020,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2239 107),(R (R Z5690 u27 27) u91 91),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2949,(R Z6921 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z588 u16 16),(R Z4156 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1576,(R Z5143 u78 78),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5764 u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3124 45),(R Z7140 u30 30),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u90 Z923 90),(R (R Z4507 u27 27) u91 91),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u107 Z1818 107),(R (R Z5254 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z5854,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3412,(R Z7341 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z177,Z3686,Z7526,Z177⟩,⟨(R u87 Z1186 87),(R Z4918 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2083,Z5403,Z2083,Z2083⟩,⟨(R u87 Z2820 87),(R (R Z6688 u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u72 Z398 72),Z3873,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u72 Z398 72)⟩,⟨Z1431,Z5039,Z1431,Z1431⟩,⟨(R u107 Z2271 107),(R (R Z5706 u27 27) u91 91),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2984,Z6942,Z2984,Z2984⟩⟩,⟨⟨(R u45 Z628 45),Z4232,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1630,(R Z5160 u78 78),Z1630,Z1630⟩,⟨(R Z2484 u128 128),Z5782,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7233,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z995,Z4542,Z995,Z995⟩,⟨Z1863,Z5271,Z1863,Z1863⟩,⟨Z2651,(R (R Z6028 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3460,(R (R Z7362 u16 16) u30 30),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38520 ok38520)
