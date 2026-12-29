import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s32707 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17347443297) (lf 9019315927932964) (lf 3589)) (node (lf 5263726380768838660) (lf 34124382275) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 34275686047) (lf 14183080959048) (lf 34275686047) (lf 34275686047)) (node (lf 54885) (lf 8174062599686152) (lf 54885) (lf 54885))) (node (node (lf 4758337233298133508) (lf 198961) (lf 9021515219640358) (lf 4758337233298133508)) (node (lf 14641547789) (lf 10878088920088) (lf 14641547789) (lf 14641547789)) (node (lf 28104297097) (lf 28371355660) (lf 28104297097) (lf 28104297097)) (node (lf 63296201) (lf 11289062546444) (lf 63296201) (lf 63296201))) (node (node (lf 12853775) (lf 218465) (lf 8389847126954032) (lf 12853775)) (node (lf 6556824359486610) (lf 12806265531420) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 15192072783) (lf 14525086070822) (lf 15192072783) (lf 15192072783)) (node (lf 17343765073) (lf 16380497262604) (lf 17343765073) (lf 17343765073))) (node (node (lf 48053911) (lf 14594741413912) (lf 16793889462340) (lf 48053911)) (node (lf 5658706694147429402) (lf 8882975679766558) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 126687) (lf 15972899016766) (lf 126687) (lf 126687)) (node (lf 126695) (lf 6626776460582932) (lf 126695) (lf 126695)))) (node (node (node (lf 83591) (lf 199939) (lf 6909215659555876) (lf 83591)) (node (lf 10351220159693830) (lf 14587878455312) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 35395) (lf 8953350866919502) (lf 35395) (lf 35395)) (node (lf 124651) (lf 9018624975064072) (lf 124651) (lf 124651))) (node (node (lf 19667467) (lf 212283) (lf 6697972791801898) (lf 19667467)) (node (lf 50160295) (lf 14588955371544) (lf 50160295) (lf 50160295)) (node (lf 53843595) (lf 14525348215822) (lf 53843595) (lf 53843595)) (node (lf 16805844525) (lf 11429454825484) (lf 16805844525) (lf 16805844525))) (node (node (lf 23660403848) (lf 207213) (lf 8598067411450930) (lf 23660403848)) (node (lf 10840916898629652) (lf 17479744648220) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 28105874065) (lf 15349989276714) (lf 28105874065) (lf 28105874065)) (node (lf 32409232049) (lf 32779589644) (lf 32409232049) (lf 32409232049))) (node (node (lf 15480331) (lf 26221245468) (lf 17624163474540) (lf 15480331)) (node (lf 8809175004832922) (lf 17486992433192) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 56988313) (lf 16795926849616) (lf 56988313) (lf 56988313)) (node (lf 128635) (lf 8597925945964564) (lf 128635) (lf 128635)))) (node (node (node (lf 9710085) (lf 197903) (lf 16377276061732) (lf 9710085)) (node (lf 14105727497) (lf 6556819495873552) (lf 14105727497) (lf 14105727497)) (node (lf 30791801541) (lf 14522125405192) (lf 30791801541) (lf 30791801541)) (node (lf 30722597) (lf 8175024672367624) (lf 30722597) (lf 30722597))) (node (node (lf 4830535840238408708) (lf 206149) (lf 17615036667946) (lf 4830535840238408708)) (node (lf 13080367549582) (lf 17475986537500) (lf 13080367549582) (lf 13080367549582)) (node (lf 28105348805) (lf 14526155098132) (lf 28105348805) (lf 28105348805)) (node (lf 12885191691914318) (lf 13078996995084) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 11416121877) (lf 203659) (lf 9020281221839932) (lf 11416121877)) (node (lf 64318117) (lf 17482429013020) (lf 64318117) (lf 64318117)) (node (lf 124627) (lf 14526162438192) (lf 124627) (lf 124627)) (node (lf 65922739) (lf 6909075267811342) (lf 65922739) (lf 65922739))) (node (node (lf 15281266963598) (lf 34134096924) (lf 15281266963598) (lf 15281266963598)) (node (lf 32799285) (lf 8882977558814764) (lf 32799285) (lf 32799285)) (node (lf 114331) (lf 11288257239048) (lf 114331) (lf 114331)) (node (lf 17346914877) (lf 17612083877908) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 43848327) (lf 202021) (lf 12254375339046) (lf 43848327)) (node (lf 6588487181) (lf 8882973800718352) (lf 6588487181) (lf 6588487181)) (node (lf 102985) (lf 17620541702152) (lf 102985) (lf 102985)) (node (lf 62770887) (lf 7331836686534664) (lf 62770887) (lf 62770887))) (node (node (lf 41754251) (lf 212309) (lf 9020142172272688) (lf 41754251)) (node (lf 10703752284622864) (lf 14041878648860) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 32132931271) (lf 15349719267364) (lf 32132931271) (lf 32132931271)) (node (lf 66969295) (lf 13080339177484) (lf 66969295) (lf 66969295))) (node (node (lf 14588969297028) (lf 26212320792) (lf 16792815720508) (lf 14588969297028)) (node (lf 64843443) (lf 8878302755313694) (lf 64843443) (lf 64843443)) (node (lf 61017) (lf 17622163324978) (lf 61017) (lf 61017)) (node (lf 64349877) (lf 6625951826855956) (lf 64349877) (lf 64349877))) (node (node (lf 49681) (lf 17480967322678) (lf 49681) (lf 49681)) (node (lf 33872505004) (lf 17341768319030) (lf 33872505004) (lf 33872505004)) (node (lf 32815693) (lf 9016975707610120) (lf 32815693) (lf 32815693)) (node (lf 17626207205564) (lf 6626366291203108) (lf 17626207205564) (lf 17626207205564))))) (node (node (node (node (lf 5639) (lf 33881697) (lf 8175028430464036) (lf 5639)) (node (lf 30781295237) (lf 5569595485728784) (lf 30781295237) (lf 30781295237)) (node (lf 66944671) (lf 17481623715912) (lf 66944671) (lf 66944671)) (node (lf 52803) (lf 9018487536109576) (lf 52803) (lf 52803))) (node (node (lf 20573393541) (lf 199987) (lf 16789862930470) (lf 20573393541)) (node (lf 25412589221) (lf 11840176281624) (lf 25412589221) (lf 25412589221)) (node (lf 31329723081) (lf 58513420) (lf 31329723081) (lf 31329723081)) (node (lf 28628523) (lf 13075775757324) (lf 28628523) (lf 28628523))) (node (node (lf 10876099081) (lf 202083) (lf 16791205107760) (lf 10876099081)) (node (lf 8527424342803602) (lf 14592978742300) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15187876425) (lf 14527770435622) (lf 15187876425) (lf 15187876425)) (node (lf 17343762993) (lf 25529711628) (lf 17343762993) (lf 17343762993))) (node (node (lf 9857674860046344) (lf 26212352024) (lf 8389851421921360) (lf 9857674860046344)) (node (lf 25685227187) (lf 24184383528) (lf 25685227187) (lf 25685227187)) (node (lf 126615) (lf 16797532743742) (lf 126615) (lf 126615)) (node (lf 66973367) (lf 12114520465428) (lf 66973367) (lf 66973367)))) (node (node (node (lf 99979) (lf 206083) (lf 9020278000614436) (lf 99979)) (node (lf 60649127) (lf 17474107488272) (lf 60649127) (lf 60649127)) (node (lf 104131) (lf 8954176305952852) (lf 104131) (lf 104131)) (node (lf 124579) (lf 7330049980126216) (lf 124579) (lf 124579))) (node (node (lf 44906123) (lf 209815) (lf 12942106982442) (lf 44906123)) (node (lf 62750385) (lf 21216902172) (lf 62750385) (lf 62750385)) (node (lf 105037) (lf 16795909548046) (lf 105037) (lf 105037)) (node (lf 15195216429) (lf 12941289080844) (lf 15195216429) (lf 15195216429))) (node (node (lf 14317311564936) (lf 203119) (lf 9020692196526130) (lf 14317311564936)) (node (lf 47539877) (lf 16519547359260) (lf 47539877) (lf 47539877)) (node (lf 28105347729) (lf 28364560426) (lf 28105347729) (lf 28105347729)) (node (lf 34557239985) (lf 6625951021549582) (lf 34557239985) (lf 34557239985))) (node (node (lf 49100435) (lf 27700010012) (lf 49100435) (lf 49100435)) (node (lf 96829) (lf 12530055408684) (lf 96829) (lf 96829)) (node (lf 63051) (lf 16386429344872) (lf 63051) (lf 63051)) (node (lf 66976507) (lf 9020275853130772) (lf 66976507) (lf 66976507)))) (node (node (node (lf 43324037) (lf 208143) (lf 9023988852385828) (lf 43324037)) (node (lf 10492233063875594) (lf 7191375148781584) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 8036082504795268) (lf 14523736024072) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196965) (lf 6697968228399112) (lf 61196965) (lf 61196965))) (node (node (lf 9501844199707654) (lf 214345) (lf 6697286402335792) (lf 9501844199707654)) (node (lf 16380781481102) (lf 24979722268) (lf 16380781481102) (lf 16380781481102)) (node (lf 27971130564) (lf 16383594257428) (lf 27971130564) (lf 27971130564)) (node (lf 34288819943) (lf 12254897001484) (lf 34288819943) (lf 34288819943))) (node (node (lf 11422415381) (lf 212349) (lf 8387374836385852) (lf 11422415381)) (node (lf 32932981397) (lf 17483234322460) (lf 32932981397) (lf 32932981397)) (node (lf 15725791765) (lf 16795918460976) (lf 15725791765) (lf 15725791765)) (node (lf 16807945781) (lf 9020137608869902) (lf 16807945781) (lf 16807945781))) (node (node (lf 15901) (lf 42778664) (lf 15901) (lf 15901)) (node (lf 8201198109) (lf 12806007059508) (lf 8201198109) (lf 8201198109)) (node (lf 128715) (lf 12937530972168) (lf 128715) (lf 128715)) (node (lf 6849983639568037948) (lf 6203878945082404) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 43855495) (lf 197927) (lf 7331290957248550) (lf 43855495)) (node (lf 14641550885) (lf 11840162641944) (lf 14641550885) (lf 14641550885)) (node (lf 14114132489) (lf 28363475980) (lf 14114132489) (lf 14114132489)) (node (lf 8671741968485542) (lf 8177086256685064) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27824823943) (lf 221525) (lf 8598067143015472) (lf 27824823943)) (node (lf 32392960657) (lf 17340426115100) (lf 32392960657) (lf 32392960657)) (node (lf 8389164252632262) (lf 14527769911332) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17343766125) (lf 23650656268) (lf 17343766125) (lf 17343766125))) (node (node (lf 14592728181380) (lf 26210220048) (lf 9023992073611324) (lf 14592728181380)) (node (lf 8668436843023510) (lf 8949358694788126) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 36375) (lf 15350799304764) (lf 36375) (lf 36375)) (node (lf 64342741) (lf 11289886738452) (lf 64342741) (lf 64342741))) (node (node (lf 22051) (lf 14183106911304) (lf 22051) (lf 22051)) (node (lf 33324603) (lf 8950874281383994) (lf 33324603) (lf 33324603)) (node (lf 66435797) (lf 6906325683415048) (lf 66435797) (lf 66435797)) (node (lf 6886012574028577854) (lf 11704351085604) (lf 6886012574028577854) (lf 6886012574028577854))))) (node (node (node (node (lf 4650039322884967428) (lf 33874529) (lf 6697971986495524) (lf 4650039322884967428)) (node (lf 15691169481860) (lf 19337852944) (lf 15691169481860) (lf 15691169481860)) (node (lf 33848893) (lf 14595934693452) (lf 33848893) (lf 33848893)) (node (lf 118501) (lf 6626087655197704) (lf 118501) (lf 118501))) (node (node (lf 10464723799172) (lf 211253) (lf 6626779413372970) (lf 10464723799172)) (node (lf 23667758244) (lf 12802248963096) (lf 23667758244) (lf 23667758244)) (node (lf 8177095005538440) (lf 14519711049742) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772939) (lf 16374323223564) (lf 62772939) (lf 62772939))) (node (node (lf 12853769) (lf 199017) (lf 6697973865543730) (lf 12853769)) (node (lf 15719492147) (lf 17479207775260) (lf 15719492147) (lf 15719492147)) (node (lf 15187876369) (lf 16383598976038) (lf 15187876369) (lf 15187876369)) (node (lf 6633810031209914416) (lf 27945639948) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 40184457) (lf 21918923804) (lf 16795500075088) (lf 40184457)) (node (lf 25416263323) (lf 14595931543592) (lf 25416263323) (lf 25416263323)) (node (lf 23374361) (lf 15971289976900) (lf 23374361) (lf 23374361)) (node (lf 67496681) (lf 6697282644239380) (lf 67496681) (lf 67496681)))) (node (node (node (lf 68101) (lf 198921) (lf 8177090014781476) (lf 68101)) (node (lf 5513169417) (lf 10877029858320) (lf 5513169417) (lf 5513169417)) (node (lf 5840188786643076100) (lf 8954180064049264) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28627557) (lf 6697143594672136) (lf 28627557) (lf 28627557))) (node (node (lf 6047408653) (lf 217409) (lf 13491862800426) (lf 6047408653)) (node (lf 62740135) (lf 12803044293660) (lf 62740135) (lf 62740135)) (node (lf 10891856397) (lf 14522665423892) (lf 10891856397) (lf 10891856397)) (node (lf 6561189211801688108) (lf 15964957591564) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 39660179) (lf 211313) (lf 8600953629495346) (lf 39660179)) (node (lf 32932981427) (lf 14595931543580) (lf 32932981427) (lf 32932981427)) (node (lf 14390073069712) (lf 17620550615082) (lf 14390073069712) (lf 14390073069712)) (node (lf 17624595013808) (lf 6626088460504078) (lf 17624595013808) (lf 17624595013808))) (node (node (lf 16005653) (lf 42778652) (lf 16005653) (lf 16005653)) (node (lf 32799291) (lf 7191378906877996) (lf 32799291) (lf 32799291)) (node (lf 114397) (lf 32804497516) (lf 114397) (lf 114397)) (node (lf 66975475) (lf 14313543737364) (lf 66975475) (lf 66975475)))) (node (node (node (lf 51726981) (lf 206101) (lf 8174478943081510) (lf 51726981)) (node (lf 45438603) (lf 8458287431325712) (lf 45438603) (lf 45438603)) (node (lf 20746823) (lf 14526151952392) (lf 20746823) (lf 20746823)) (node (lf 118375) (lf 12937543579656) (lf 118375) (lf 118375))) (node (node (lf 21378702987) (lf 216397) (lf 8597242509288496) (lf 21378702987)) (node (lf 15179471401) (lf 28476198940) (lf 15179471401) (lf 15179471401)) (node (lf 106063) (lf 14522132745252) (lf 106063) (lf 106063)) (node (lf 66970351) (lf 14316489167884) (lf 66970351) (lf 66970351))) (node (node (lf 4974933053049678340) (lf 219517) (lf 14318912446524) (lf 4974933053049678340)) (node (lf 8470160935) (lf 17349552955420) (lf 8470160935) (lf 8470160935)) (node (lf 29181184661) (lf 14525357653042) (lf 29181184661) (lf 29181184661)) (node (lf 16807930421) (lf 15962005884942) (lf 16807930421) (lf 16807930421))) (node (node (lf 15889) (lf 26217594924) (lf 15889) (lf 15889)) (node (lf 34006726325) (lf 16516863017012) (lf 34006726325) (lf 34006726325)) (node (lf 113245) (lf 15961199482888) (lf 113245) (lf 113245)) (node (lf 34560404157) (lf 7329778860313636) (lf 34560404157) (lf 34560404157)))) (node (node (node (lf 5509489161) (lf 207143) (lf 8597928361883686) (lf 5509489161)) (node (lf 8200149541) (lf 13764315330584) (lf 8200149541) (lf 8200149541)) (node (lf 5912387943877872648) (lf 28366102540) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 12674084653025320) (lf 9021511193108488) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 74257) (lf 218455) (lf 13492668106800) (lf 74257)) (node (lf 7933290003) (lf 13768073439260) (lf 7933290003) (lf 7933290003)) (node (lf 8389164117101710) (lf 29973600292) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 15195755089) (lf 13080607613964) (lf 15195755089) (lf 15195755089))) (node (node (lf 14433815) (lf 19352536592) (lf 8600955240108094) (lf 14433815)) (node (lf 92825) (lf 8458014432464926) (lf 92825) (lf 92825)) (node (lf 114393) (lf 28369279036) (lf 114393) (lf 114393)) (node (lf 34021419701) (lf 6907564244618260) (lf 34021419701) (lf 34021419701))) (node (node (lf 87715) (lf 27700019278) (lf 87715) (lf 87715)) (node (lf 8471211551) (lf 16517668323386) (lf 8471211551) (lf 8471211551)) (node (lf 48719) (lf 5851894024521736) (lf 48719) (lf 48719)) (node (lf 34560931519) (lf 6274934884556836) (lf 34560931519) (lf 34560931519))))) (node (node (node (node (lf 83589) (lf 67500785) (lf 12941301676068) (lf 83589)) (node (lf 7392742919) (lf 12801165244432) (lf 7392742919) (lf 7392742919)) (node (lf 66109) (lf 8882981853782092) (lf 66109) (lf 66109)) (node (lf 117411) (lf 8174200038640648) (lf 117411) (lf 117411))) (node (node (lf 13764334260868) (lf 210231) (lf 8597104265027626) (lf 13764334260868)) (node (lf 46487207) (lf 7473126079240216) (lf 46487207) (lf 46487207)) (node (lf 104011) (lf 15348102881294) (lf 104011) (lf 104011)) (node (lf 17211874710698) (lf 12114504722444) (lf 17211874710698) (lf 17211874710698))) (node (node (lf 23794622089) (lf 209257) (lf 8597929972496434) (lf 23794622089)) (node (lf 8201194005) (lf 14593515615260) (lf 8201194005) (lf 8201194005)) (node (lf 15192072721) (lf 14523744937002) (lf 15192072721) (lf 15192072721)) (node (lf 32409244369) (lf 16386402865164) (lf 32409244369) (lf 32409244369))) (node (node (lf 14863981684872) (lf 26219669532) (lf 16798721300584) (lf 14863981684872)) (node (lf 25684698795) (lf 32241664040) (lf 25684698795) (lf 25684698795)) (node (lf 56994505) (lf 17620557430852) (lf 56994505) (lf 56994505)) (node (lf 131817) (lf 8597238751192084) (lf 131817) (lf 131817)))) (node (node (node (lf 18092549) (lf 198925) (lf 15964958674980) (lf 18092549)) (node (lf 14103629321) (lf 7189451003418640) (lf 14103629321) (lf 14103629321)) (node (lf 30789702341) (lf 14518904167432) (lf 30789702341) (lf 30789702341)) (node (lf 30726757) (lf 8597099701624840) (lf 30726757) (lf 30726757))) (node (node (lf 4829408839209325572) (lf 198981) (lf 8389846321647658) (lf 4829408839209325572)) (node (lf 50155151) (lf 14589757504540) (lf 50155151) (lf 50155151)) (node (lf 5984022775292528652) (lf 14525081352212) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 17075330639) (lf 17614231324684) (lf 17075330639) (lf 17075330639))) (node (node (lf 47003283) (lf 219505) (lf 6909218880781372) (lf 47003283)) (node (lf 49638053) (lf 17482160576540) (lf 49638053) (lf 49638053)) (node (lf 108115) (lf 14525088692272) (lf 108115) (lf 108115)) (node (lf 64875251) (lf 6697144399978510) (lf 64875251) (lf 64875251))) (node (node (lf 81439) (lf 32263430172) (lf 81439) (lf 81439)) (node (lf 16793237037) (lf 8458840945240108) (lf 16793237037) (lf 16793237037)) (node (lf 113307) (lf 17624188387438) (lf 113307) (lf 113307)) (node (lf 65918651) (lf 8389843368857620) (lf 65918651) (lf 65918651)))) (node (node (node (lf 10228231) (lf 220445) (lf 8597103728156710) (lf 10228231)) (node (lf 8245948021818506) (lf 14587881629712) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 52792967) (lf 15972884860936) (lf 52792967) (lf 52792967)) (node (lf 62771943) (lf 7331424369671176) (lf 62771943) (lf 62771943))) (node (node (lf 27821153927) (lf 218447) (lf 8175717235849264) (lf 27821153927)) (node (lf 12866065) (lf 34124353564) (lf 12866065) (lf 12866065)) (node (lf 6020685853485732878) (lf 14523474927652) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62772943) (lf 16790399767564) (lf 62772943) (lf 62772943))) (node (node (lf 28628560517) (lf 215423) (lf 8389848737566780) (lf 28628560517)) (node (lf 10915272581729302) (lf 12803044298782) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 8600134121530516) (lf 28366657586) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6705727163172169780) (lf 17611278571534) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 14865) (lf 24470405174) (lf 14865) (lf 14865)) (node (lf 17342724139180) (lf 8949636793922614) (lf 17342724139180) (lf 17342724139180)) (node (lf 25475613) (lf 6624438387743752) (lf 25475613) (lf 25475613)) (node (lf 17626208790716) (lf 8596416264948772) (lf 17626208790716) (lf 17626208790716)))) (node (node (node (lf 4758336132710927364) (lf 203051) (lf 13079009066022) (lf 4758336132710927364)) (node (lf 14645748269) (lf 20426274840) (lf 14645748269) (lf 14645748269)) (node (lf 31327621831) (lf 28369254412) (lf 31327621831) (lf 31327621831)) (node (lf 32407670473) (lf 9023160460562440) (lf 32407670473) (lf 32407670473))) (node (node (lf 10876100109) (lf 211297) (lf 8388197859500080) (lf 10876100109)) (node (lf 5516420680164066322) (lf 24184383516) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 15187877453) (lf 17622159654948) (lf 15187877453) (lf 15187877453)) (node (lf 15195742769) (lf 13494268229644) (lf 15195742769) (lf 15195742769))) (node (node (lf 40185479) (lf 21917349912) (lf 14319986188356) (lf 40185479)) (node (lf 8471737899) (lf 14589760677918) (lf 8471737899) (lf 8471737899)) (node (lf 108231) (lf 16797532219452) (lf 108231) (lf 108231)) (node (lf 33353319) (lf 6626364143719444) (lf 33353319) (lf 33353319))) (node (node (lf 7124306437) (lf 32241664067) (lf 7124306437) (lf 7124306437)) (node (lf 25684700831) (lf 7473132521691208) (lf 25684700831) (lf 25684700831)) (node (lf 114335) (lf 6625950216243208) (lf 114335) (lf 114335)) (node (lf 9024756338244798) (lf 7330466055086116) (lf 9024756338244798) (lf 9024756338244798)))))) (node (node (node (node (node (lf 5637) (lf 33881725) (lf 6626916047021092) (lf 5637)) (node (lf 5263726381305709572) (lf 34142485600) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 50163359) (lf 8458432386473032) (lf 50163359) (lf 50163359)) (node (lf 58981) (lf 11288276125704) (lf 58981) (lf 58981))) (node (node (lf 20573393543) (lf 201009) (lf 8389845784776742) (lf 20573393543)) (node (lf 14645746189) (lf 10878103600152) (lf 14645746189) (lf 14645746189)) (node (lf 31329718981) (lf 28374507532) (lf 31329718981) (lf 31329718981)) (node (lf 16524007557320) (lf 11701380979724) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 10884489743) (lf 220075) (lf 8600953361059888) (lf 10884489743)) (node (lf 8527424343074466) (lf 13768341875740) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 13040393745) (lf 14525354507302) (lf 13040393745) (lf 13040393745)) (node (lf 17343765041) (lf 16792815695884) (lf 17343765041) (lf 17343765041))) (node (node (lf 48049799) (lf 20426278424) (lf 17618526328900) (lf 48049799)) (node (lf 5660817894048293930) (lf 8953344424468510) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 114327) (lf 28369803326) (lf 114327) (lf 114327)) (node (lf 126647) (lf 6697145205284884) (lf 126647) (lf 126647)))) (node (node (node (lf 99975) (lf 201987) (lf 8175853064191012) (lf 99975)) (node (lf 5299825683971458054) (lf 19352533008) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 36419) (lf 16521157984340) (lf 36419) (lf 36419)) (node (lf 120515) (lf 6204150064894984) (lf 120515) (lf 120515))) (node (node (lf 11279883) (lf 215355) (lf 6909079025907754) (lf 11279883)) (node (lf 46485135) (lf 16513104920600) (lf 46485135) (lf 46485135)) (node (lf 61710027) (lf 14526153525262) (lf 61710027) (lf 61710027)) (node (lf 15195228717) (lf 11704333781004) (lf 15195228717) (lf 15195228717))) (node (node (lf 27955371144) (lf 209261) (lf 9020279879662642) (lf 27955371144)) (node (lf 10844766129644564) (lf 14045636759580) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 28105872017) (lf 14526160865322) (lf 28105872017) (lf 28105872017)) (node (lf 34557252305) (lf 34393348108) (lf 34557252305) (lf 34557252305))) (node (node (lf 41760403) (lf 26894700572) (lf 17624968783980) (lf 41760403)) (node (lf 8809175004828826) (lf 17488603052072) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 111257) (lf 17620560576592) (lf 111257) (lf 111257)) (node (lf 33356411) (lf 9020138414176276) (lf 33356411) (lf 33356411)))) (node (node (node (lf 18098693) (lf 200975) (lf 16789594495012) (lf 18098693)) (node (lf 87595) (lf 12526297312272) (lf 87595) (lf 87595)) (node (lf 28642216581) (lf 15346759126024) (lf 28642216581) (lf 28642216581)) (node (lf 26511909) (lf 12250348807176) (lf 26511909) (lf 26511909))) (node (node (lf 4830535840239196676) (lf 209221) (lf 9023577340828714) (lf 4830535840239196676)) (node (lf 16378902432910) (lf 23097004060) (lf 16378902432910) (lf 16378902432910)) (node (lf 29717011141) (lf 14527765717012) (lf 29717011141) (lf 29717011141)) (node (lf 34288819947) (lf 15965226028044) (lf 34288819947) (lf 34288819947))) (node (node (lf 11415071237) (lf 215971) (lf 7331843665856572) (lf 11415071237)) (node (lf 64318101) (lf 28479367196) (lf 64318101) (lf 64318101)) (node (lf 108179) (lf 15972895346736) (lf 108179) (lf 108179)) (node (lf 8813030826419378) (lf 7331287736023054) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 15281266961550) (lf 34142485532) (lf 15281266961550) (lf 15281266961550)) (node (lf 16013853) (lf 8954170937243692) (lf 16013853) (lf 16013853)) (node (lf 108235) (lf 11425696716808) (lf 108235) (lf 108235)) (node (lf 17346910781) (lf 9023574388038676) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 52236935) (lf 204069) (lf 9019453635322918) (lf 52236935)) (node (lf 14642600491) (lf 8953342545420304) (lf 14642600491) (lf 14642600491)) (node (lf 14114132549) (lf 28358748172) (lf 14114132549) (lf 14114132549)) (node (lf 62770855) (lf 8176261622958088) (lf 62770855) (lf 62770855))) (node (node (lf 27824823947) (lf 214357) (lf 8175854674803760) (lf 27824823947)) (node (lf 46488209) (lf 14591636559900) (lf 46488209) (lf 46488209)) (node (lf 28105870991) (lf 14525353983012) (lf 28105870991) (lf 28105870991)) (node (lf 8953355324476622) (lf 13492657610764) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 14592728181394) (lf 13420736819216) (lf 17617452587068) (lf 14592728181394)) (node (lf 50163367) (lf 12390737405982) (lf 50163367) (lf 50163367)) (node (lf 45591) (lf 14525360274492) (lf 45591) (lf 45591)) (node (lf 66448101) (lf 6696320571557908) (lf 66448101) (lf 66448101))) (node (node (lf 10139700265234448) (lf 25007276090) (lf 10139700265234448) (lf 10139700265234448)) (node (lf 97855) (lf 17479207796790) (lf 97855) (lf 97855)) (node (lf 24418845) (lf 5780425768183816) (lf 24418845) (lf 24418845)) (node (lf 130687) (lf 6696735035905060) (lf 130687) (lf 130687))))) (node (node (node (node (lf 9735) (lf 17346912865) (lf 12254106903588) (lf 9735)) (node (lf 30783392389) (lf 10464712994832) (lf 30783392389) (lf 30783392389)) (node (lf 17480431529118) (lf 8954174695340104) (lf 17480431529118) (lf 17480431529118)) (node (lf 58987) (lf 5992768952880136) (lf 58987) (lf 58987))) (node (node (lf 27015844485) (lf 202035) (lf 17614499797030) (lf 27015844485)) (node (lf 25413638821) (lf 8456089481795608) (lf 25413638821) (lf 25413638821)) (node (lf 31327621769) (lf 32804497420) (lf 31327621769) (lf 31327621769)) (node (lf 29152843) (lf 14312731057164) (lf 29152843) (lf 29152843))) (node (node (lf 12853773) (lf 204131) (lf 17615841974320) (lf 12853773)) (node (lf 92725) (lf 24452819996) (lf 92725) (lf 92725)) (node (lf 10891858449) (lf 15971282112550) (lf 10891858449) (lf 10891858449)) (node (lf 15194169905) (lf 17617720998924) (lf 15194169905) (lf 15194169905))) (node (node (lf 20574972553) (lf 16518886776856) (lf 8600957656027216) (lf 20574972553)) (node (lf 25685227179) (lf 24452820008) (lf 25685227179) (lf 25685227179)) (node (lf 8670640303869078) (lf 17620555857982) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 126709) (lf 8597101312237588) (lf 126709) (lf 126709)))) (node (node (node (lf 83603) (lf 207763) (lf 7331840444631076) (lf 83603)) (node (lf 60640903) (lf 10877015178256) (lf 60640903) (lf 60640903)) (node (lf 100933) (lf 17349552955488) (lf 100933) (lf 100933)) (node (lf 100003) (lf 8174474916549640) (lf 100003) (lf 100003))) (node (node (lf 53302923) (lf 211265) (lf 9020141366966314) (lf 53302923)) (node (lf 62743183) (lf 11840967949340) (lf 62743183) (lf 62743183)) (node (lf 10354461197) (lf 17622153887758) (lf 10354461197) (lf 10354461197)) (node (lf 16805829165) (lf 13078728558604) (lf 16805829165) (lf 16805829165))) (node (node (lf 27963499144) (lf 205711) (lf 8599304362041394) (lf 27963499144)) (node (lf 47539861) (lf 17344184225820) (lf 47539861) (lf 47539861)) (node (lf 32401365649) (lf 29975173162) (lf 32401365649) (lf 32401365649)) (node (lf 17624595026128) (lf 7329638468569102) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 49100427) (lf 28496930844) (lf 49100427) (lf 49100427)) (node (lf 16021045) (lf 7190416834196524) (lf 16021045) (lf 16021045)) (node (lf 38427) (lf 16798746208360) (lf 38427) (lf 38427)) (node (lf 66451187) (lf 8176263233570836) (lf 66451187) (lf 66451187)))) (node (node (node (lf 51712645) (lf 198933) (lf 6204154091426854) (lf 51712645)) (node (lf 5372024290913567754) (lf 13763247902736) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8036632260609156) (lf 14525078206472) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64342725) (lf 6909074462504968) (lf 64342725) (lf 64342725))) (node (node (lf 4866634042318787590) (lf 216393) (lf 7330605104653360) (lf 4866634042318787590)) (node (lf 90673) (lf 26862440476) (lf 90673) (lf 90673)) (node (lf 29582531274) (lf 16795911120916) (lf 29582531274) (lf 29582531274)) (node (lf 32409243343) (lf 12942094390284) (lf 32409243343) (lf 32409243343))) (node (node (lf 4973805503337735172) (lf 213919) (lf 8598481070491708) (lf 4973805503337735172)) (node (lf 32930876053) (lf 32241664028) (lf 32930876053) (lf 32930876053)) (node (lf 6128983214411523140) (lf 16797529073712) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 15733664309) (lf 7331425174977550) (lf 15733664309) (lf 15733664309))) (node (node (lf 25443869) (lf 51167272) (lf 25443869) (lf 25443869)) (node (lf 16793233949) (lf 8879267780785204) (lf 16793233949) (lf 16793233949)) (node (lf 104091) (lf 13074970449928) (lf 104091) (lf 104091)) (node (lf 34560407285) (lf 6274247689784356) (lf 34560407285) (lf 34560407285)))) (node (node (node (lf 52252295) (lf 200999) (lf 8175715893671974) (lf 52252295)) (node (lf 8199099917) (lf 12389920552984) (lf 8199099917) (lf 8199099917)) (node (lf 5912387943877872708) (lf 28364526604) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 119401) (lf 14311933124616) (lf 119401) (lf 119401))) (node (node (lf 54337159) (lf 210263) (lf 9020279611227184) (lf 54337159)) (node (lf 32258742416) (lf 17477865592860) (lf 32258742416) (lf 32258742416)) (node (lf 7825252091006094) (lf 15971281588260) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195757137) (lf 16378886643724) (lf 15195757137) (lf 15195757137))) (node (node (lf 77335) (lf 13421542128656) (lf 9020693807138878) (lf 77335)) (node (lf 48065177) (lf 12803054269470) (lf 48065177) (lf 48065177)) (node (lf 60951) (lf 14527776202812) (lf 60951) (lf 60951)) (node (lf 64334517) (lf 8596276678510612) (lf 64334517) (lf 64334517))) (node (node (lf 26147) (lf 17344202864712) (lf 26147) (lf 26147)) (node (lf 16543263) (lf 14181201910842) (lf 16543263) (lf 16543263)) (node (lf 66435789) (lf 7328538151626760) (lf 66435789) (lf 66435789)) (node (lf 6886012574026480702) (lf 8385584908751908) (lf 6886012574026480702) (lf 6886012574026480702))))) (node (node (node (node (lf 69253) (lf 67501821) (lf 6909078220601380) (lf 69253)) (node (lf 15692243223684) (lf 11839088900112) (lf 15692243223684) (lf 15692243223684)) (node (lf 32305) (lf 16520084242508) (lf 32305) (lf 32305)) (node (lf 120549) (lf 6696456399899656) (lf 120549) (lf 120549))) (node (node (lf 13763258682500) (lf 212277) (lf 6908254392180778) (lf 13763258682500)) (node (lf 25279158954) (lf 8879264022688792) (lf 25279158954) (lf 25279158954)) (node (lf 8177644761352328) (lf 14521858541582) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62772907) (lf 17611278523404) (lf 62772907) (lf 62772907))) (node (node (lf 21242377) (lf 201065) (lf 7331292567861298) (lf 21242377)) (node (lf 7126927893) (lf 13768878748700) (lf 7126927893) (lf 7126927893)) (node (lf 15192072777) (lf 16795915839526) (lf 15192072777) (lf 15192072777)) (node (lf 6633810031208865840) (lf 16383181627404) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 29165431433) (lf 26213891100) (lf 17620136941648) (lf 29165431433)) (node (lf 33738290867) (lf 27405621288) (lf 33738290867) (lf 33738290867)) (node (lf 25473609) (lf 28371376196) (lf 25473609) (lf 25473609)) (node (lf 131829) (lf 7330601346556948) (lf 131829) (lf 131829)))) (node (node (node (lf 3412485) (lf 201993) (lf 14315691221028) (lf 3412485)) (node (lf 14103629349) (lf 8947707548285968) (lf 14103629349) (lf 14103629349)) (node (lf 5840189336398889988) (lf 28364553770) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30724709) (lf 7330462296989704) (lf 30724709) (lf 30724709))) (node (node (lf 10342375949) (lf 219457) (lf 14316496527402) (lf 10342375949)) (node (lf 50157199) (lf 13765120637980) (lf 50157199) (lf 50157199)) (node (lf 14651005453) (lf 14523470733332) (lf 14651005453) (lf 14651005453)) (node (lf 6561611424266754092) (lf 22040037388) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 40708755) (lf 215409) (lf 16791473543218) (lf 40708755)) (node (lf 24340417173) (lf 27405621276) (lf 24340417173) (lf 24340417173)) (node (lf 16520780028048) (lf 17622161227818) (lf 16520780028048) (lf 16520780028048)) (node (lf 17624593440944) (lf 7329775907523598) (lf 17624593440944) (lf 17624593440944))) (node (node (lf 16005645) (lf 25200156) (lf 16005645) (lf 16005645)) (node (lf 8202775069) (lf 7473128763594796) (lf 8202775069) (lf 8202775069)) (node (lf 113363) (lf 34415116396) (lf 113363) (lf 113363)) (node (lf 66975467) (lf 8599300335509524) (lf 66975467) (lf 66975467)))) (node (node (node (lf 13491068014725) (lf 214297) (lf 11704619521062) (lf 13491068014725)) (node (lf 61692587) (lf 8950868644239376) (lf 61692587) (lf 61692587)) (node (lf 27037191) (lf 14527762571272) (lf 27037191) (lf 27037191)) (node (lf 29151847) (lf 8386818101245960) (lf 29151847) (lf 29151847))) (node (node (lf 38084235) (lf 210255) (lf 9019454977500208) (lf 38084235)) (node (lf 12868113) (lf 25186332) (lf 12868113) (lf 12868113)) (node (lf 14919441935) (lf 15346766466084) (lf 14919441935) (lf 14919441935)) (node (lf 63299279) (lf 15965762901004) (lf 63299279) (lf 63299279))) (node (node (lf 28628560531) (lf 210303) (lf 8388199470112828) (lf 28628560531)) (node (lf 10911423350197270) (lf 17486992433180) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 32939281045) (lf 15349991373874) (lf 32939281045) (lf 32939281045)) (node (lf 15729994293) (lf 8600948797657102) (lf 15729994293) (lf 15729994293))) (node (node (lf 49695) (lf 24201969716) (lf 49695) (lf 49695)) (node (lf 34006726317) (lf 17341499883572) (lf 34006726317) (lf 34006726317)) (node (lf 25475669) (lf 18281928712) (lf 25475669) (lf 25475669)) (node (lf 34560391869) (lf 8174203796737060) (lf 34560391869) (lf 34560391869)))) (node (node (node (lf 9808650761) (lf 208167) (lf 9020140830095398) (lf 9808650761)) (node (lf 6588484109) (lf 14039194286104) (lf 6588484109) (lf 6588484109)) (node (lf 5912387943877871624) (lf 29976715276) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 6489131342348980264) (lf 15961200578568) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 2285640201) (lf 212315) (lf 9020691928090672) (lf 2285640201)) (node (lf 15450533427) (lf 14042952394780) (lf 15450533427) (lf 15450533427)) (node (lf 107089) (lf 16383598451748) (lf 107089) (lf 107089)) (node (lf 15195755057) (lf 23919092748) (lf 15195755057) (lf 15195755057))) (node (node (lf 14429703) (lf 21915287568) (lf 9023167708319806) (lf 14429703)) (node (lf 47802520) (lf 14040004859934) (lf 47802520) (lf 47802520)) (node (lf 111303) (lf 29979891772) (lf 111303) (lf 111303)) (node (lf 8883330578753716) (lf 8174201649253396) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 91811) (lf 28496937044) (lf 91811) (lf 91811)) (node (lf 17062196791) (lf 17342305189946) (lf 17062196791) (lf 17062196791)) (node (lf 65119) (lf 5992631513925640) (lf 65119) (lf 65119)) (node (lf 34560925375) (lf 6626778608066596) (lf 34560925375) (lf 34560925375))))) (node (node (node (node (lf 99973) (lf 34560669936) (lf 8386821859342372) (lf 99973)) (node (lf 13838864935) (lf 13763241588752) (lf 13838864935) (lf 13838864935)) (node (lf 66097) (lf 8953350598484044) (lf 66097) (lf 66097)) (node (lf 120551) (lf 11425715080200) (lf 120551) (lf 120551))) (node (node (lf 71179) (lf 213303) (lf 9019316733239338) (lf 71179)) (node (lf 50160299) (lf 14039199553560) (lf 50160299) (lf 50160299)) (node (lf 20748875) (lf 14523737596942) (lf 20748875) (lf 20748875)) (node (lf 16806894187) (lf 12939141589004) (lf 16806894187) (lf 16806894187))) (node (node (lf 28089589385) (lf 199021) (lf 9020142440708146) (lf 28089589385)) (node (lf 15719492133) (lf 24989692956) (lf 15719492133) (lf 15719492133)) (node (lf 6056784125626454032) (lf 14525087119402) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 32409244337) (lf 16798721298444) (lf 32409244337) (lf 32409244337))) (node (node (lf 79387) (lf 24470383644) (lf 17623358167144) (lf 79387)) (node (lf 33737762475) (lf 33855422504) (lf 33737762475) (lf 33737762475)) (node (lf 111317) (lf 15971293122640) (lf 111317) (lf 111317)) (node (lf 131801) (lf 9019451219403796) (lf 131801) (lf 131801)))) (node (node (node (lf 5511685) (lf 203021) (lf 8389845516341284) (lf 5511685)) (node (lf 6587435529) (lf 11839102539792) (lf 6587435529) (lf 6587435529)) (node (lf 27567426181) (lf 14519709476872) (lf 27567426181) (lf 27567426181)) (node (lf 28625477) (lf 9019312169836552) (lf 28625477) (lf 28625477))) (node (node (lf 4830534739116168196) (lf 200005) (lf 9023165023965226) (lf 4830534739116168196)) (node (lf 62750375) (lf 21231582236) (lf 62750375) (lf 62750375)) (node (lf 5984585725245949964) (lf 15349715073044) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 17074804303) (lf 11704602217484) (lf 17074804303) (lf 17074804303))) (node (node (lf 7400970914441363) (lf 199029) (lf 7331431348993084) (lf 7400970914441363)) (node (lf 49638037) (lf 27674057756) (lf 49638037) (lf 49638037)) (node (lf 43603) (lf 15349722413104) (lf 43603) (lf 43603)) (node (lf 65923827) (lf 7330463102296078) (lf 65923827) (lf 65923827))) (node (node (lf 16530959) (lf 33865660444) (lf 16530959) (lf 16530959)) (node (lf 16793237021) (lf 16515789275180) (lf 16793237021) (lf 16793237021)) (node (lf 114387) (lf 17624990548084) (lf 114387) (lf 114387)) (node (lf 8954181570909370) (lf 8600949602963476) (lf 8954181570909370) (lf 8954181570909370)))) (node (node (node (lf 10231303) (lf 198945) (lf 9019316196368422) (lf 10231303)) (node (lf 88621) (lf 16512031178768) (lf 88621) (lf 88621)) (node (lf 60661447) (lf 28355647496) (lf 60661447) (lf 60661447)) (node (lf 64869095) (lf 8175849306094600) (lf 64869095) (lf 64869095))) (node (node (lf 41755279) (lf 201041) (lf 12942912288816) (lf 41755279)) (node (lf 29647401) (lf 12392604915740) (lf 29647401) (lf 29647401)) (node (lf 6020685853485730830) (lf 15348108648484) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288291535) (lf 17615036634124) (lf 34288291535) (lf 34288291535))) (node (node (lf 28635902613) (lf 217471) (lf 8600954971672636) (lf 28635902613)) (node (lf 50163379) (lf 21231587358) (lf 50163379) (lf 50163379)) (node (lf 8599858840176788) (lf 16383602121778) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 13097123361892404) (lf 5851895635134484) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 49693) (lf 24452826678) (lf 49693) (lf 49693)) (node (lf 33872508084) (lf 14180665039926) (lf 33872508084) (lf 33872508084)) (node (lf 24422989) (lf 6694807132445704) (lf 24422989) (lf 24422989)) (node (lf 9024618900863164) (lf 9018628733160484) (lf 9024618900863164) (lf 9024618900863164)))) (node (node (node (lf 4758337232222555140) (lf 204075) (lf 8598065800838182) (lf 4758337232222555140)) (node (lf 14642600461) (lf 16513104885784) (lf 14642600461) (lf 14642600461)) (node (lf 28104298121) (lf 29979867148) (lf 28104298121) (lf 28104298121)) (node (lf 61198025) (lf 16785836398600) (lf 61198025) (lf 61198025))) (node (node (lf 4464137) (lf 213345) (lf 8599304093605936) (lf 4464137)) (node (lf 5516420955041973266) (lf 16516862994460) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 10892384785) (lf 14522670142502) (lf 10892384785) (lf 10892384785)) (node (lf 17343765097) (lf 14318905096204) (lf 17343765097) (lf 17343765097))) (node (node (lf 48050839) (lf 26212317208) (lf 9021519246172228) (lf 48050839)) (node (lf 8202774059) (lf 16513910226974) (lf 8202774059) (lf 8202774059)) (node (lf 126675) (lf 17620555333692) (lf 126675) (lf 126675)) (node (lf 33353271) (lf 11702203601940) (lf 33353271) (lf 33353271))) (node (node (lf 5262036981152760836) (lf 33865660512) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 34275686071) (lf 14045642004552) (lf 34275686071) (lf 34275686071)) (node (lf 33866321) (lf 6696318960945160) (lf 33866321) (lf 33866321)) (node (lf 9024755801373886) (lf 8174890991509540) (lf 9024755801373886) (lf 9024755801373886)))))) (node (node (node (node (node (lf 9733) (lf 17347437153) (lf 6697284791723044) (lf 9733)) (node (lf 24338844293) (lf 17488621141116) (lf 24338844293) (lf 24338844293)) (node (lf 66944695) (lf 16519547371592) (lf 66944695) (lf 66944695)) (node (lf 51779) (lf 8385168833792008) (lf 51779) (lf 51779))) (node (node (lf 27015844487) (lf 208177) (lf 8600952018882598) (lf 27015844487)) (node (lf 23801976485) (lf 8877339877325848) (lf 23801976485) (lf 23801976485)) (node (lf 29178038921) (lf 31193878540) (lf 29178038921) (lf 29178038921)) (node (lf 120427) (lf 12113699413004) (lf 120427) (lf 120427))) (node (node (lf 4463113) (lf 221537) (lf 9023165829271600) (lf 4463113)) (node (lf 8527149196461202) (lf 14043220831260) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 15187877393) (lf 15349988228134) (lf 15187877393) (lf 15187877393)) (node (lf 15195218481) (lf 17617452562444) (lf 15195218481) (lf 15195218481))) (node (node (lf 78361) (lf 21917384728) (lf 9023993147353156) (lf 78361)) (node (lf 5660817894048293914) (lf 14041878648872) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126663) (lf 29980416062) (lf 126663) (lf 126663)) (node (lf 66973427) (lf 6908251439390740) (lf 66973427) (lf 66973427)))) (node (node (node (lf 75403) (lf 203659) (lf 13078740630564) (lf 75403)) (node (lf 10351222038742022) (lf 16512031143952) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 101059) (lf 17345794850900) (lf 101059) (lf 101059)) (node (lf 120483) (lf 6626362533106696) (lf 120483) (lf 120483))) (node (node (lf 19682827) (lf 219451) (lf 7331291494119466) (lf 19682827)) (node (lf 62743207) (lf 17337741787160) (lf 62743207) (lf 62743207)) (node (lf 54367883) (lf 15971275821070) (lf 54367883) (lf 54367883)) (node (lf 16806894157) (lf 12116652214284) (lf 16806894157) (lf 16806894157))) (node (node (lf 14317311564936) (lf 197999) (lf 8176267260102706) (lf 14317311564936)) (node (lf 10844766129637396) (lf 14183076237340) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 32401366673) (lf 14527771484202) (lf 32401366673) (lf 32401366673)) (node (lf 34557252273) (lf 17624163474444) (lf 34557252273) (lf 34557252273))) (node (node (lf 41760395) (lf 27423184924) (lf 9023998784497774) (lf 41760395)) (node (lf 8809037429298330) (lf 7190004517333036) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 47691) (lf 17622171189328) (lf 47691) (lf 47691)) (node (lf 32831035) (lf 8175850916707348) (lf 32831035) (lf 32831035)))) (node (node (node (lf 18106885) (lf 203023) (lf 17614231361572) (lf 18106885)) (node (lf 10488934528992266) (lf 12801175221264) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 8036632798268098) (lf 14522662278152) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64344805) (lf 8597237140579336) (lf 64344805) (lf 64344805))) (node (node (lf 73231) (lf 211273) (lf 9023989657692202) (lf 73231)) (node (lf 16380783056014) (lf 24172843036) (lf 16380783056014) (lf 16380783056014)) (node (lf 15146256012484) (lf 15971277393940) (lf 15146256012484) (lf 15146256012484)) (node (lf 32409245391) (lf 22308473868) (lf 32409245391) (lf 32409245391))) (node (node (lf 11422413333) (lf 199555) (lf 8176268602279996) (lf 11422413333)) (node (lf 25414683285) (lf 16521157978140) (lf 25414683285) (lf 25414683285)) (node (lf 109141) (lf 28366133296) (lf 109141) (lf 109141)) (node (lf 125557) (lf 8175712672446478) (lf 125557) (lf 125557))) (node (node (lf 7824008685366414) (lf 21918957598) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 32799277) (lf 12531129150516) (lf 32799277) (lf 32799277)) (node (lf 128723) (lf 11700575672328) (lf 128723) (lf 128723)) (node (lf 16807942717) (lf 9023986704902164) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 43851399) (lf 207141) (lf 6697972254930982) (lf 43851399)) (node (lf 8199099941) (lf 10878086297624) (lf 8199099941) (lf 8199099941)) (node (lf 10890807817) (lf 28362950668) (lf 10890807817) (lf 10890807817)) (node (lf 64868007) (lf 13487299397640) (lf 64868007) (lf 64868007))) (node (node (lf 54337163) (lf 217429) (lf 13080351243312) (lf 54337163)) (node (lf 63267501) (lf 23110637596) (lf 63267501) (lf 63267501)) (node (lf 32132931215) (lf 15349987703844) (lf 32132931215) (lf 32132931215)) (node (lf 123505) (lf 14317294477324) (lf 123505) (lf 123505))) (node (node (lf 7471476828873860) (lf 21915252752) (lf 8601367288536124) (lf 7471476828873860)) (node (lf 48058007) (lf 6556821374921758) (lf 48058007) (lf 48058007)) (node (lf 42519) (lf 15349993995324) (lf 42519) (lf 42519)) (node (lf 66448085) (lf 7329639273875476) (lf 66448085) (lf 66448085))) (node (node (lf 18979) (lf 26221264954) (lf 18979) (lf 18979)) (node (lf 16545335) (lf 8880230658773050) (lf 16545335) (lf 16545335)) (node (lf 32815645) (lf 6273006981097480) (lf 32815645) (lf 32815645)) (node (lf 17347436095) (lf 7330053738222628) (lf 17347436095) (lf 17347436095))))) (node (node (node (node (lf 9739) (lf 33880689) (lf 8597240898675748) (lf 9739)) (node (lf 12392634598532) (lf 8454714018508816) (lf 12392634598532) (lf 12392634598532)) (node (lf 16546353) (lf 14183617829964) (lf 16546353) (lf 16546353)) (node (lf 54851) (lf 6203875186985992) (lf 54851) (lf 54851))) (node (node (lf 27017941637) (lf 205107) (lf 9023989120821286) (lf 27017941637)) (node (lf 12942929384612) (lf 12389932099608) (lf 12942929384612) (lf 12942929384612)) (node (lf 8177645701663940) (lf 34415116300) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29152811) (lf 15962004790284) (lf 29152811) (lf 29152811))) (node (node (lf 21242381) (lf 207203) (lf 9023578146135088) (lf 21242381)) (node (lf 8201201189) (lf 16517131430940) (lf 8201201189) (lf 8201201189)) (node (lf 15192072781) (lf 15972892725286) (lf 15192072781) (lf 15192072781)) (node (lf 17343750705) (lf 26335021068) (lf 17343750705) (lf 17343750705))) (node (node (lf 40185493) (lf 17343520503832) (lf 9023170124238928) (lf 40185493)) (node (lf 25685227163) (lf 24989692968) (lf 25685227163) (lf 25685227163)) (node (lf 25473621) (lf 17622166470718) (lf 25473621) (lf 25473621)) (node (lf 131831) (lf 9019313780449300) (lf 131831) (lf 131831)))) (node (node (node (lf 99987) (lf 209815) (lf 8176265381054500) (lf 99987)) (node (lf 15829951136902) (lf 6414432739015696) (lf 15829951136902) (lf 15829951136902)) (node (lf 11428729413) (lf 17486992433248) (lf 11428729413) (lf 11428729413)) (node (lf 8530729332999330) (lf 11700592989192) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 13904191757451) (lf 213313) (lf 13079545936938) (lf 13904191757451)) (node (lf 50157223) (lf 12390725860380) (lf 50157223) (lf 50157223)) (node (lf 14649955853) (lf 14521860114452) (lf 14649955853) (lf 14649955853)) (node (lf 6561611630829422668) (lf 13491046991884) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 75283) (lf 207215) (lf 15966837723186) (lf 75283)) (node (lf 64318131) (lf 17481623703580) (lf 64318131) (lf 64318131)) (node (lf 32401363601) (lf 16383600024618) (lf 32401363601) (lf 32401363601)) (node (lf 17624595026096) (lf 8174063404992526) (lf 17624595026096) (lf 17624595026096))) (node (node (lf 12803069781130) (lf 28505319452) (lf 12803069781130) (lf 12803069781130)) (node (lf 16021037) (lf 12804933317676) (lf 16021037) (lf 16021037)) (node (lf 63003) (lf 17623379935336) (lf 63003) (lf 63003)) (node (lf 66451179) (lf 13488910010388) (lf 66451179) (lf 66451179)))) (node (node (node (lf 43330181) (lf 202005) (lf 6626366559638566) (lf 43330181)) (node (lf 10492234942923786) (lf 8458012553416720) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8036632797480068) (lf 14525346642952) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64342693) (lf 7331286930716680) (lf 64342693) (lf 64342693))) (node (node (lf 9505142734590982) (lf 211277) (lf 8175030041076784) (lf 9505142734590982)) (node (lf 12868137) (lf 27400359964) (lf 12868137) (lf 12868137)) (node (lf 29581743300) (lf 17620544847892) (lf 29581743300) (lf 29581743300)) (node (lf 63299303) (lf 13079533868044) (lf 63299303) (lf 63299303))) (node (node (lf 4974933052512019460) (lf 215421) (lf 9020693538703420) (lf 4974933052512019460)) (node (lf 8597930391455892) (lf 33855422492) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 6128138514200037396) (lf 17622162800688) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 16807938645) (lf 14312738430990) (lf 16807938645) (lf 16807938645))) (node (node (lf 15897) (lf 23128227884) (lf 15897) (lf 15897)) (node (lf 5696916990821685276) (lf 7473129837336628) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 128667) (lf 13487288883208) (lf 128667) (lf 128667)) (node (lf 34560407229) (lf 6626091413294116) (lf 34560407229) (lf 34560407229)))) (node (node (node (lf 6977933276680327) (lf 202023) (lf 12941570111526) (lf 6977933276680327)) (node (lf 14645746219) (lf 12527360030744) (lf 14645746219) (lf 14645746219)) (node (lf 5911824443228325896) (lf 29975139340) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 15194165801) (lf 8388192490790920) (lf 15194165801) (lf 15194165801))) (node (node (lf 54345359) (lf 214359) (lf 7331842055243824) (lf 54345359)) (node (lf 91699) (lf 12531118139420) (lf 91699) (lf 91699)) (node (lf 8389164252632206) (lf 15972892200996) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 15195757105) (lf 16791205077004) (lf 15195757105) (lf 15195757105))) (node (node (lf 14430743) (lf 21915258896) (lf 15968448335934) (lf 14430743)) (node (lf 93877) (lf 8949633572697118) (lf 93877) (lf 93877)) (node (lf 6165082517612825622) (lf 15971287879740) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34021427925) (lf 9018489146722324) (lf 34021427925) (lf 34021427925))) (node (node (lf 84643) (lf 14183643782220) (lf 84643) (lf 84643)) (node (lf 33324599) (lf 14593518774330) (lf 33324599) (lf 33324599)) (node (lf 33880910028) (lf 10188764489736) (lf 33880910028) (lf 33880910028)) (node (lf 6886012573489609790) (lf 8596691142857764) (lf 6886012573489609790) (lf 6886012573489609790))))) (node (node (node (node (lf 71301) (lf 34560932593) (lf 7331290688813092) (lf 71301)) (node (lf 8034429470852228) (lf 12388846811152) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 66111) (lf 17344721109068) (lf 66111) (lf 66111)) (node (lf 124645) (lf 6907562634005512) (lf 124645) (lf 124645))) (node (node (lf 13764332424324) (lf 214325) (lf 8174891796815914) (lf 13764332424324)) (node (lf 25278370980) (lf 7472851201331224) (lf 25278370980) (lf 25278370980)) (node (lf 8177645701663880) (lf 14522126978062) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65918635) (lf 11289867855884) (lf 65918635) (lf 65918635))) (node (node (lf 10884489737) (lf 202089) (lf 8175717504284722) (lf 10884489737)) (node (lf 15717393957) (lf 14043757704220) (lf 15717393957) (lf 15717393957)) (node (lf 13040390673) (lf 14523476500522) (lf 13040390673) (lf 13040390673)) (node (lf 6633810030940430384) (lf 17620136927244) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 56963733) (lf 51138588) (lf 9023994757965904) (lf 56963733)) (node (lf 25416259227) (lf 16520084232232) (lf 25416259227) (lf 25416259227)) (node (lf 25473561) (lf 16383606840388) (lf 25473561) (lf 25473561)) (node (lf 125673) (lf 8175026282980372) (lf 125673) (lf 125673)))) (node (node (node (lf 5509637) (lf 206089) (lf 8599302482993188) (lf 5509637)) (node (lf 6587436553) (lf 14175560028176) (lf 6587436553) (lf 6587436553)) (node (lf 5840189336935760900) (lf 28355598344) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27576901) (lf 8174887233413128) (lf 27576901) (lf 27576901))) (node (node (lf 10346570253) (lf 220481) (lf 9021515756511274) (lf 10346570253)) (node (lf 62750379) (lf 14039999593500) (lf 62750379) (lf 62750379)) (node (lf 14649952781) (lf 15348104454164) (lf 14649952781) (lf 14649952781)) (node (lf 6561611630827837484) (lf 16377276024844) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 47000211) (lf 216433) (lf 17616110409778) (lf 47000211)) (node (lf 32930883237) (lf 16520084232220) (lf 32930883237) (lf 32930883237)) (node (lf 16520780026000) (lf 14523746509872) (lf 16520780026000) (lf 16520780026000)) (node (lf 124531) (lf 7330050785432590) (lf 124531) (lf 124531))) (node (node (lf 8194894349) (lf 51167260) (lf 8194894349) (lf 8194894349)) (node (lf 16793237045) (lf 8458291189422124) (lf 16793237045) (lf 16793237045)) (node (lf 113355) (lf 16799551514734) (lf 113355) (lf 113355)) (node (lf 66975419) (lf 9021512803721236) (lf 66975419) (lf 66975419)))) (node (node (node (lf 69127) (lf 212253) (lf 6626778876502054) (lf 69127)) (node (lf 25144153739) (lf 14175564766224) (lf 25144153739) (lf 25144153739)) (node (lf 54366919) (lf 15352396292104) (lf 54366919) (lf 54366919)) (node (lf 27577895) (lf 8597924335351816) (lf 27577895) (lf 27577895))) (node (node (lf 21378702983) (lf 213327) (lf 6909079831214128) (lf 21378702983)) (node (lf 29647405) (lf 32241635356) (lf 29647405) (lf 29647405)) (node (lf 6020685853485732934) (lf 14522669618212) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288293583) (lf 22845346828) (lf 34288293583) (lf 34288293583))) (node (node (lf 28635900563) (lf 211867) (lf 9021518172430396) (lf 28635900563)) (node (lf 10915272581735462) (lf 17488603052060) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 8600134121530564) (lf 14526162962482) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 13097123365570612) (lf 9023161265868814) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 14873) (lf 24184391220) (lf 14873) (lf 14873)) (node (lf 34006723245) (lf 17478939361332) (lf 34006723245) (lf 34006723245)) (node (lf 25475661) (lf 17610473216008) (lf 25475661) (lf 25475661)) (node (lf 34021423805) (lf 11429473176612) (lf 34021423805) (lf 34021423805)))) (node (node (node (lf 9808654857) (lf 197931) (lf 6909215927991334) (lf 9808654857)) (node (lf 14642600485) (lf 14176633763864) (lf 14642600485) (lf 14642600485)) (node (lf 28104298181) (lf 28366627852) (lf 28104298181) (lf 28104298181)) (node (lf 12673603213496360) (lf 8389841758244872) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 4464141) (lf 218459) (lf 8177091625394224) (lf 4464141)) (node (lf 5514450355327091730) (lf 14180391872540) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 10892384841) (lf 16795915315236) (lf 10892384841) (lf 10892384841)) (node (lf 17343766097) (lf 17616110380044) (lf 17343766097) (lf 17343766097))) (node (node (lf 40185491) (lf 19352552976) (lf 17617721022526) (lf 40185491)) (node (lf 95803) (lf 8458289310373918) (lf 95803) (lf 95803)) (node (lf 126681) (lf 16383604743228) (lf 126681) (lf 126681)) (node (lf 126583) (lf 11427325692948) (lf 126583) (lf 126583))) (node (node (lf 84517) (lf 28479367235) (lf 84517) (lf 84517)) (node (lf 17062196767) (lf 17479744667706) (lf 17062196767) (lf 17062196767)) (node (lf 114383) (lf 6203737748031496) (lf 114383) (lf 114383)) (node (lf 9024756340350174) (lf 6697147352768548) (lf 9024756340350174) (lf 9024756340350174))))) (node (node (node (node (lf 71303) (lf 197891) (lf 8597928093448228) (lf 71303)) (node (lf 10347921624810502) (lf 14038120544272) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 22007428708400) (lf 8954175232211020) (lf 22007428708400) (lf 22007428708400)) (node (lf 124647) (lf 8385306272746504) (lf 124647) (lf 124647))) (node (node (lf 3938827) (lf 214327) (lf 12254912209962) (lf 3938827)) (node (lf 46487183) (lf 8458288505067544) (lf 46487183) (lf 46487183)) (node (lf 54368971) (lf 14525079779342) (lf 54368971) (lf 54368971)) (node (lf 15195231789) (lf 19892545548) (lf 15195231789) (lf 15195231789))) (node (node (lf 28097979023) (lf 200045) (lf 8175854943239218) (lf 28097979023)) (node (lf 15719492117) (lf 16517668303900) (lf 15719492117) (lf 15719492117)) (node (lf 28105874121) (lf 15349720840234) (lf 28105874121) (lf 28105874121)) (node (lf 34557255377) (lf 17623358165004) (lf 34557255377) (lf 34557255377))) (node (node (lf 15481371) (lf 26220194844) (lf 9023997979191400) (lf 15481371)) (node (lf 6697975103968410) (lf 34124382248) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 56994457) (lf 28374521936) (lf 56994457) (lf 56994457)) (node (lf 119513) (lf 8175713477752852) (lf 119513) (lf 119513)))) (node (node (node (lf 9705989) (lf 206093) (lf 8600951750447140) (lf 9705989)) (node (lf 14105727525) (lf 12388858357776) (lf 14105727525) (lf 14105727525)) (node (lf 30791799493) (lf 14521856968712) (lf 30791799493) (lf 30791799493)) (node (lf 28625445) (lf 6626912288924680) (lf 28625445) (lf 28625445))) (node (node (lf 4830535838627795972) (lf 202053) (lf 16378081368106) (lf 4830535838627795972)) (node (lf 62738063) (lf 16513910193180) (lf 62738063) (lf 62738063)) (node (lf 5984586550283113484) (lf 14525349788692) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17074802255) (lf 12116920650764) (lf 17074802255) (lf 17074802255))) (node (node (lf 76309) (lf 205173) (lf 8175856285416508) (lf 76309)) (node (lf 64322229) (lf 16520352668700) (lf 64322229) (lf 64322229)) (node (lf 109267) (lf 14525357128752) (lf 109267) (lf 109267)) (node (lf 64349875) (lf 9019312975142926) (lf 64349875) (lf 64349875))) (node (node (lf 15277104901262) (lf 33855407644) (lf 15277104901262) (lf 15277104901262)) (node (lf 16017965) (lf 17340426141740) (lf 16017965) (lf 16017965)) (node (lf 114379) (lf 17624993693812) (lf 114379) (lf 114379)) (node (lf 129661) (lf 9023162071175188) (lf 129661) (lf 129661)))) (node (node (node (lf 37556871) (lf 198949) (lf 6697285060158502) (lf 37556871)) (node (lf 6588487205) (lf 17336668045328) (lf 6588487205) (lf 6588487205)) (node (lf 54365831) (lf 16383591111688) (lf 54365831) (lf 54365831)) (node (lf 61198023) (lf 13074982534152) (lf 61198023) (lf 61198023))) (node (node (lf 27824824975) (lf 203089) (lf 8386823469955120) (lf 27824824975)) (node (lf 15179469329) (lf 12530044393500) (lf 15179469329) (lf 15179469329)) (node (lf 6020685853350202382) (lf 14523743364132) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 66969319) (lf 12255702310924) (lf 66969319) (lf 66969319))) (node (node (lf 28635900549) (lf 219519) (lf 9023167439884348) (lf 28635900549)) (node (lf 48064167) (lf 7189452882466846) (lf 48064167) (lf 48064167)) (node (lf 8600133718083732) (lf 16795918985266) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66448115) (lf 6203739358644244) (lf 66448115) (lf 66448115))) (node (node (lf 12817) (lf 26220216374) (lf 12817) (lf 12817)) (node (lf 33872508076) (lf 14592981903414) (lf 33872508076) (lf 33872508076)) (node (lf 32815701) (lf 7328125834763272) (lf 32815701) (lf 32815701)) (node (lf 17626208778428) (lf 6204153822991396) (lf 17626208778428) (lf 17626208778428)))) (node (node (node (lf 4758337233296296964) (lf 207147) (lf 9020278269049894) (lf 4758337233296296964)) (node (lf 8199096845) (lf 17337741752344) (lf 8199096845) (lf 8199096845)) (node (lf 31325523593) (lf 28369779724) (lf 31325523593) (lf 31325523593)) (node (lf 63296229) (lf 17610473265160) (lf 63296229) (lf 63296229))) (node (node (lf 6581132809) (lf 215393) (lf 9021516561817648) (lf 6581132809)) (node (lf 25146254995) (lf 17341499861020) (lf 25146254995) (lf 25146254995)) (node (lf 13040393801) (lf 15348109172774) (lf 13040393801) (lf 13040393801)) (node (lf 15195230801) (lf 15968178829324) (lf 15195230801) (lf 15195230801))) (node (node (lf 41758355) (lf 13424765463576) (lf 15969253642308) (lf 41758355)) (node (lf 8202774043) (lf 17338547093534) (lf 8202774043) (lf 8202774043)) (node (lf 108183) (lf 17622165946428) (lf 108183) (lf 108183)) (node (lf 126707) (lf 9018901463585812) (lf 126707) (lf 126707))) (node (node (lf 5263726381306497570) (lf 33874049120) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 50165407) (lf 8458294947518536) (lf 50165407) (lf 50165407)) (node (lf 6345578553394901072) (lf 6907425195051016) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 8989227831901374) (lf 12116667949092) (lf 8989227831901374) (lf 8989227831901374)))))) (node (node (node (node (node (lf 34309) (lf 33881713) (lf 7330603494040612) (lf 34309)) (node (lf 30783396517) (lf 10464695169040) (lf 30783396517) (lf 30783396517)) (node (lf 34275683999) (lf 17344184238152) (lf 34275683999) (lf 34275683999)) (node (lf 54887) (lf 8596275067897864) (lf 54887) (lf 54887))) (node (node (lf 27017941639) (lf 197939) (lf 9023164487094310) (lf 27017941639)) (node (lf 25413638827) (lf 20426280984) (lf 25413638827) (lf 25413638827)) (node (lf 31325522569) (lf 55367692) (lf 31325522569) (lf 31325522569)) (node (lf 29153899) (lf 12938336279564) (lf 29153899) (lf 29153899))) (node (node (lf 6581131785) (lf 197987) (lf 16378886674480) (lf 6581131785)) (node (lf 8527424074368146) (lf 14180660309020) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 13040392777) (lf 14526159816742) (lf 13040392777) (lf 13040392777)) (node (lf 17343763025) (lf 14319173532684) (lf 17343763025) (lf 17343763025))) (node (node (lf 6564361) (lf 20426294808) (lf 15970864255056) (lf 6564361)) (node (lf 5660817894048289818) (lf 23110637608) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 102039) (lf 16795922131006) (lf 102039) (lf 102039)) (node (lf 66973415) (lf 7330463907602452) (lf 66973415) (lf 66973415)))) (node (node (node (lf 83595) (lf 204035) (lf 8598065532402724) (lf 83595)) (node (lf 48057991) (lf 17336668010512) (lf 48057991) (lf 48057991)) (node (lf 102083) (lf 17483234328660) (lf 102083) (lf 102083)) (node (lf 124611) (lf 6907837511914504) (lf 124611) (lf 124611))) (node (node (lf 44899979) (lf 203069) (lf 8175716430542890) (lf 44899979)) (node (lf 50160271) (lf 17475181264920) (lf 50160271) (lf 50160271)) (node (lf 8247326714725514) (lf 16383592684558) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16806894125) (lf 12254091692044) (lf 16806894125) (lf 16806894125))) (node (node (lf 27963499150) (lf 201071) (lf 13492936542258) (lf 27963499150)) (node (lf 49638067) (lf 26868748316) (lf 49638067) (lf 49638067)) (node (lf 32401365705) (lf 15971283161130) (lf 32401365705) (lf 32401365705)) (node (lf 32407659185) (lf 17624968783884) (lf 32407659185) (lf 32407659185))) (node (node (lf 49102491) (lf 27431573532) (lf 49102491) (lf 49102491)) (node (lf 8809174868251802) (lf 12392616454188) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 47643) (lf 31193880680) (lf 47643) (lf 47643)) (node (lf 33355323) (lf 8598063384919060) (lf 33355323) (lf 33355323)))) (node (node (node (lf 39129733) (lf 206095) (lf 9023576535522340) (lf 39129733)) (node (lf 10492234943190562) (lf 8949631693648912) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 7473132551373956) (lf 14523467587592) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61196997) (lf 9019449608791048) (lf 61196997) (lf 61196997))) (node (node (lf 10611335695) (lf 213321) (lf 6626917657633840) (lf 10611335695)) (node (lf 16380783053966) (lf 24441802780) (lf 16380783053966) (lf 16380783053966)) (node (lf 15146256012484) (lf 28358793236) (lf 15146256012484) (lf 15146256012484)) (node (lf 63299307) (lf 12117457523724) (lf 63299307) (lf 63299307))) (node (node (lf 11416119813) (lf 201607) (lf 13494278719548) (lf 11416119813)) (node (lf 32932981413) (lf 17345794844700) (lf 32932981413) (lf 32932981413)) (node (lf 15726848533) (lf 29976746032) (lf 15726848533) (lf 15726848533)) (node (lf 16807945813) (lf 12938348886030) (lf 16807945813) (lf 16807945813))) (node (node (lf 8141337) (lf 26213924894) (lf 8141337) (lf 8141337)) (node (lf 32799261) (lf 7190417907938356) (lf 32799261) (lf 32799261)) (node (lf 108187) (lf 12112894105608) (lf 108187) (lf 108187)) (node (lf 6849983639570135100) (lf 5992772710976548) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 52240007) (lf 208165) (lf 6909078489036838) (lf 52240007)) (node (lf 6051088909) (lf 20411594776) (lf 6051088909) (lf 6051088909)) (node (lf 14112033289) (lf 29973563404) (lf 14112033289) (lf 14112033289)) (node (lf 60657319) (lf 9020686559381512) (lf 60657319) (lf 60657319))) (node (node (lf 41754247) (lf 218453) (lf 8386960908909616) (lf 41754247)) (node (lf 63267473) (lf 16515789248540) (lf 63267473) (lf 63267473)) (node (lf 32132402831) (lf 14526159292452) (lf 32132402831) (lf 32132402831)) (node (lf 15195757161) (lf 15966568210444) (lf 15195757161) (lf 15195757161))) (node (node (lf 14592727393412) (lf 19344930832) (lf 9023579756747836) (lf 14592727393412)) (node (lf 33199842983) (lf 12528176360478) (lf 33199842983) (lf 33199842983)) (node (lf 60999) (lf 14526165583932) (lf 60999) (lf 60999)) (node (lf 66448053) (lf 8174064210298900) (lf 66448053) (lf 66448053))) (node (node (lf 20003) (lf 14045667956808) (lf 20003) (lf 20003)) (node (lf 16545311) (lf 14043762956346) (lf 16545311) (lf 16545311)) (node (lf 58043085) (lf 6624850704607240) (lf 58043085) (lf 58043085)) (node (lf 6886012574028586078) (lf 8174478674646052) (lf 6886012574028586078) (lf 6886012574028586078))))) (node (node (node (node (lf 34323) (lf 33880673) (lf 9019453366887460) (lf 34323)) (node (lf 15692245060258) (lf 10877012555792) (lf 15692245060258) (lf 15692245060258)) (node (lf 32317) (lf 8458432923343948) (lf 32317) (lf 32317)) (node (lf 6381115388755739682) (lf 6274243931687944) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 27017945737) (lf 207155) (lf 6274935689863210) (lf 27017945737)) (node (lf 12942929384612) (lf 12527371054104) (lf 12942929384612) (lf 12942929384612)) (node (lf 7614145052117128) (lf 34418262028) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65920747) (lf 19087236108) (lf 65920747) (lf 65920747))) (node (node (lf 10884489741) (lf 209251) (lf 9023990462998576) (lf 10884489741)) (node (lf 8201201173) (lf 17341768297500) (lf 8201201173) (lf 8201201173)) (node (lf 13040392721) (lf 28363511846) (lf 13040392721) (lf 13040392721)) (node (lf 6633810031209926704) (lf 17618526308364) (lf 6633810031209926704) (lf 6633810031209926704))) (node (node (lf 40185481) (lf 17480959458328) (lf 16383181641808) (lf 40185481)) (node (lf 25416263339) (lf 14595394670632) (lf 25416263339) (lf 25416263339)) (node (lf 23374409) (lf 14527778299972) (lf 23374409) (lf 23374409)) (node (lf 126697) (lf 6626913899537428) (lf 126697) (lf 126697)))) (node (node (node (lf 6836920372497540) (lf 220075) (lf 13491057494052) (lf 6836920372497540)) (node (lf 6587436581) (lf 6555170228419600) (lf 6587436581) (lf 6587436581)) (node (lf 13578310213) (lf 17488603052128) (lf 13578310213) (lf 13578310213)) (node (lf 117349) (lf 6626774849970184) (lf 117349) (lf 117349))) (node (node (lf 10339228171) (lf 215361) (lf 9020278805920810) (lf 10339228171)) (node (lf 44912271) (lf 12528165338140) (lf 44912271) (lf 44912271)) (node (lf 14651005509) (lf 14522128550932) (lf 14651005509) (lf 14651005509)) (node (lf 6561611630829422636) (lf 14315683858444) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 13380115) (lf 209263) (lf 8389847395389490) (lf 13380115)) (node (lf 25414690469) (lf 14183613110300) (lf 25414690469) (lf 25414690469)) (node (lf 16520780028104) (lf 16795916888106) (lf 16520780028104) (lf 16520780028104)) (node (lf 16593398636720) (lf 11289081432078) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 7612941) (lf 25183772) (lf 7612941) (lf 7612941)) (node (lf 16021021) (lf 8879266707043372) (lf 16021021) (lf 16021021)) (node (lf 6237280849675981850) (lf 31999188076) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66451131) (lf 9020688169994260) (lf 66451131) (lf 66451131)))) (node (node (node (lf 51718789) (lf 205077) (lf 6696735304340518) (lf 51718789)) (node (lf 49109675) (lf 14038125811728) (lf 49109675) (lf 49109675)) (node (lf 101959) (lf 15349980363784) (lf 101959) (lf 101959)) (node (lf 60132005) (lf 8175711867140104) (lf 60132005) (lf 60132005))) (node (node (lf 9505144613903882) (lf 212301) (lf 12255717516336) (lf 9505144613903882)) (node (lf 6588486161) (lf 27669319708) (lf 6588486161) (lf 6588486161)) (node (lf 29582531268) (lf 17622155460628) (lf 29582531268) (lf 29582531268)) (node (lf 34288819919) (lf 13491852301324) (lf 34288819919) (lf 34288819919))) (node (node (lf 4974933053048890372) (lf 217469) (lf 8177093236006972) (lf 4974933053048890372)) (node (lf 93751) (lf 34124382236) (lf 93751) (lf 93751)) (node (lf 6128983214411523092) (lf 14525089216562) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16807938613) (lf 8388193296097294) (lf 16807938613) (lf 16807938613))) (node (node (lf 25443865) (lf 23110649388) (lf 25443865) (lf 25443865)) (node (lf 25416264365) (lf 14592713467956) (lf 25416264365) (lf 25416264365)) (node (lf 8811378329097370) (lf 14311925749768) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 34560404189) (lf 6696460157996068) (lf 34560404189) (lf 34560404189)))) (node (node (node (lf 70153) (lf 204071) (lf 8386822127777830) (lf 70153)) (node (lf 14641550861) (lf 12802238986264) (lf 14641550861) (lf 14641550861)) (node (lf 5912387393181747208) (lf 23644102668) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 12674084653025352) (lf 8599298724896776) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 7258857692533894) (lf 217431) (lf 8176266991667248) (lf 7258857692533894)) (node (lf 7933291059) (lf 12805997094940) (lf 7933291059) (lf 7933291059)) (node (lf 8389164252630158) (lf 28362987556) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17343766121) (lf 17615841943564) (lf 17343766121) (lf 17343766121))) (node (node (lf 14429715) (lf 13425300239376) (lf 8389849006002238) (lf 14429715)) (node (lf 93849) (lf 13765126950942) (lf 93849) (lf 93849)) (node (lf 111315) (lf 15972898492476) (lf 111315) (lf 111315)) (node (lf 34021427893) (lf 6696458010512404) (lf 34021427893) (lf 34021427893))) (node (node (lf 85667) (lf 27431583820) (lf 85667) (lf 85667)) (node (lf 33324575) (lf 8881055292500026) (lf 33324575) (lf 33324575)) (node (lf 49759) (lf 8595175556261896) (lf 49759) (lf 49759)) (node (lf 6885977045520137278) (lf 9018903611069476) (lf 6885977045520137278) (lf 6885977045520137278))))) (node (node (node (node (lf 75397) (lf 67501809) (lf 8175715625236516) (lf 75397)) (node (lf 85543) (lf 12526286288912) (lf 85543) (lf 85543)) (node (lf 31281) (lf 17482160586828) (lf 31281) (lf 31281)) (node (lf 117443) (lf 7329775102217224) (lf 117443) (lf 117443))) (node (node (lf 13764334260870) (lf 219445) (lf 12117473255466) (lf 13764334260870)) (node (lf 25279158948) (lf 13764321644568) (lf 25279158948) (lf 25279158948)) (node (lf 8177645701662856) (lf 14522663851022) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61707947) (lf 11702186289164) (lf 61707947) (lf 61707947))) (node (node (lf 21258769) (lf 207209) (lf 12943180724274) (lf 21258769)) (node (lf 15717393941) (lf 14181197181980) (lf 15717393941) (lf 15717393941)) (node (lf 15187874321) (lf 15348110221354) (lf 15187874321) (lf 15187874321)) (node (lf 34557255401) (lf 31166877708) (lf 34557255401) (lf 34557255401))) (node (node (lf 56963721) (lf 24201947164) (lf 16386402867304) (lf 56963721)) (node (lf 33738290859) (lf 28479367208) (lf 33738290859) (lf 33738290859)) (node (lf 23368217) (lf 16795923703876) (lf 23368217) (lf 23368217)) (node (lf 125657) (lf 12251959419924) (lf 125657) (lf 125657)))) (node (node (node (lf 9703941) (lf 208137) (lf 9021514951204900) (lf 9703941)) (node (lf 14105727527) (lf 19352539152) (lf 14105727527) (lf 14105727527)) (node (lf 28642218693) (lf 29966211080) (lf 28642218693) (lf 28642218693)) (node (lf 27576869) (lf 12112909852680) (lf 27576869) (lf 27576869))) (node (node (lf 10346576397) (lf 222127) (lf 15965763981354) (lf 10346576397)) (node (lf 62740111) (lf 14177439071260) (lf 62740111) (lf 62740111)) (node (lf 5984586550283113540) (lf 14523739169812) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 122479) (lf 16789594458124) (lf 122479) (lf 122479))) (node (node (lf 47001235) (lf 218023) (lf 9023990731434034) (lf 47001235)) (node (lf 32930883221) (lf 17344721098780) (lf 32930883221) (lf 32930883221)) (node (lf 16520779501712) (lf 15348380230704) (lf 16520779501712) (lf 16520779501712)) (node (lf 30729779) (lf 6626775655276558) (lf 30729779) (lf 30729779))) (node (node (lf 5119330265992800268) (lf 32255041564) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 8202770973) (lf 8950872402335788) (lf 8202770973) (lf 8202770973)) (node (lf 128733) (lf 17624185241710) (lf 128733) (lf 128733)) (node (lf 65922747) (lf 15962811191316) (lf 65922747) (lf 65922747)))) (node (node (node (lf 3936775) (lf 218397) (lf 8174891259944998) (lf 3936775)) (node (lf 49108619) (lf 8458424870280208) (lf 49108619) (lf 49108619)) (node (lf 60658375) (lf 15971274248200) (lf 60658375) (lf 60658375)) (node (lf 29150759) (lf 9020136803563528) (lf 29150759) (lf 29150759))) (node (node (lf 38084231) (lf 216399) (lf 7331292299425840) (lf 38084231)) (node (lf 15179471377) (lf 33855393820) (lf 15179471377) (lf 15179471377)) (node (lf 6020121941324106766) (lf 15347303339044) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 66969323) (lf 16378081334284) (lf 66969323) (lf 66969323))) (node (node (lf 24333593221) (lf 213375) (lf 15968179900476) (lf 24333593221)) (node (lf 10915272581735446) (lf 12528165343262) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 7755433910044820) (lf 15971285258290) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 13096641922902068) (lf 16786641704974) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 25442841) (lf 26219692084) (lf 25442841) (lf 25442841)) (node (lf 25416001708) (lf 12806275494966) (lf 25416001708) (lf 25416001708)) (node (lf 32817757) (lf 6202225919532040) (lf 32817757) (lf 32817757)) (node (lf 17626208790748) (lf 8385310030842916) (lf 17626208790748) (lf 17626208790748)))) (node (node (node (lf 4757210232804084740) (lf 199979) (lf 8175853332626470) (lf 4757210232804084740)) (node (lf 8200149517) (lf 14588952197144) (lf 8200149517) (lf 8200149517)) (node (lf 31325523653) (lf 25254721548) (lf 31325523653) (lf 31325523653)) (node (lf 63296231) (lf 8600947992350728) (lf 63296231) (lf 63296231))) (node (node (lf 6581132813) (lf 207763) (lf 14317301833776) (lf 6581132813)) (node (lf 5516420955310679586) (lf 14592710305820) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 13040393805) (lf 17620549042212) (lf 13040393805) (lf 13040393805)) (node (lf 17343766065) (lf 13081949796364) (lf 17343766065) (lf 17343766065))) (node (node (lf 41759383) (lf 26210254864) (lf 9023992342046782) (lf 41759383)) (node (lf 8471737907) (lf 14177443814430) (lf 8471737907) (lf 8471737907)) (node (lf 111255) (lf 16795921606716) (lf 111255) (lf 111255)) (node (lf 33353331) (lf 6204151675507732) (lf 33353331) (lf 33353331))) (node (node (lf 7125357093) (lf 28505325652) (lf 7125357093) (lf 7125357093)) (node (lf 17062194719) (lf 7262026287585352) (lf 17062194719) (lf 17062194719)) (node (lf 130783) (lf 6274106492733448) (lf 130783) (lf 130783)) (node (lf 9024756340341950) (lf 6908253586874404) (lf 9024756340341950) (lf 9024756340341950))))) (node (node (node (node (lf 75399) (lf 199555) (lf 9020140561659940) (lf 75399)) (node (lf 10351222039006754) (lf 14175560022032) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 99907) (lf 14596203128910) (lf 99907) (lf 99907)) (node (lf 118467) (lf 8596412506852360) (lf 118467) (lf 118467))) (node (node (lf 11278859) (lf 210235) (lf 9019454172193834) (lf 11278859)) (node (lf 62743211) (lf 14176638508056) (lf 62743211) (lf 62743211)) (node (lf 61709003) (lf 15349713500174) (lf 61709003) (lf 61709003)) (node (lf 16805844557) (lf 17612083832844) (lf 16805844557) (lf 16805844557))) (node (node (lf 28097979017) (lf 203117) (lf 13080619678770) (lf 28097979017)) (node (lf 15717386773) (lf 17342305170460) (lf 15717386773) (lf 15717386773)) (node (lf 32401366733) (lf 14525355555882) (lf 32401366733) (lf 32401366733)) (node (lf 34557255345) (lf 31972710412) (lf 34557255345) (lf 34557255345))) (node (node (lf 15482395) (lf 25007256604) (lf 16799526607980) (lf 15482395)) (node (lf 8809175004832938) (lf 17349552955432) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 111305) (lf 16383609986128) (lf 111305) (lf 111305)) (node (lf 17625267687640) (lf 12939154192404) (lf 17625267687640) (lf 17625267687640)))) (node (node (node (lf 18094597) (lf 208141) (lf 9023164218658852) (lf 18094597)) (node (lf 14103628297) (lf 8456638163871760) (lf 14103628297) (lf 14103628297)) (node (lf 28641168005) (lf 15346490689544) (lf 28641168005) (lf 28641168005)) (node (lf 30722629) (lf 7330599735944200) (lf 30722629) (lf 30722629))) (node (node (lf 4830535840239196682) (lf 204101) (lf 16790399801386) (lf 4830535840239196682)) (node (lf 62750351) (lf 17338547059740) (lf 62750351) (lf 62750351)) (node (lf 5984586550283110412) (lf 15349983509524) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 12886153900119142) (lf 12941557517324) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 7121154581) (lf 207221) (lf 13081961856060) (lf 7121154581)) (node (lf 47532693) (lf 17344989535260) (lf 47532693) (lf 47532693)) (node (lf 108227) (lf 15349990849584) (lf 108227) (lf 108227)) (node (lf 64874163) (lf 12251154113550) (lf 64874163) (lf 64874163))) (node (node (lf 15281266963606) (lf 33874049052) (lf 15281266963606) (lf 15281266963606)) (node (lf 16017949) (lf 17477865619500) (lf 16017949) (lf 16017949)) (node (lf 128735) (lf 9776422983688) (lf 128735) (lf 128735)) (node (lf 17346914925) (lf 16787447011348) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 39654023) (lf 199973) (lf 8175028698899494) (lf 39654023)) (node (lf 8200149547) (lf 17474107523088) (lf 8200149547) (lf 8200149547)) (node (lf 8106588688450694) (lf 16795907975176) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61197991) (lf 9020274242518024) (lf 61197991) (lf 61197991))) (node (node (lf 54338191) (lf 211285) (lf 8597929704060976) (lf 54338191)) (node (lf 29647377) (lf 12804923349020) (lf 29647377) (lf 29647377)) (node (lf 32132931275) (lf 14525085546532) (lf 32132931275) (lf 32132931275)) (node (lf 62770895) (lf 12942899699724) (lf 62770895) (lf 62770895))) (node (node (lf 12389946041476) (lf 221567) (lf 16380497287228) (lf 12389946041476)) (node (lf 48064151) (lf 11840981587998) (lf 48064151) (lf 48064151)) (node (lf 45639) (lf 17620552712242) (lf 45639) (lf 45639)) (node (lf 64349909) (lf 6274108103346196) (lf 64349909) (lf 64349909))) (node (node (lf 49689) (lf 17343528368182) (lf 49689) (lf 49689)) (node (lf 17342724139180) (lf 16517131452470) (lf 17342724139180) (lf 17342724139180)) (node (lf 24422941) (lf 8172550771186696) (lf 24422941) (lf 24422941)) (node (lf 17419646122172) (lf 6274522567693348) (lf 17419646122172) (lf 17419646122172)))) (node (node (node (lf 4758337233298133510) (lf 208171) (lf 8177090283216934) (lf 4758337233298133510)) (node (lf 14645746213) (lf 17475181230104) (lf 14645746213) (lf 14645746213)) (node (lf 31327621829) (lf 29980392460) (lf 31327621829) (lf 31327621829)) (node (lf 61197001) (lf 9023985094289416) (lf 61197001) (lf 61197001))) (node (node (lf 10876100105) (lf 217441) (lf 15966569287728) (lf 10876100105)) (node (lf 32664021683) (lf 17478939338780) (lf 32664021683) (lf 32664021683)) (node (lf 15187877449) (lf 14523743888422) (lf 15187877449) (lf 15187877449)) (node (lf 15195230769) (lf 25261275148) (lf 15195230769) (lf 15195230769))) (node (node (lf 41758343) (lf 13770107686936) (lf 9023168513626180) (lf 41758343)) (node (lf 8471209515) (lf 17475986571294) (lf 8471209515) (lf 8471209515)) (node (lf 114375) (lf 15971288404030) (lf 114375) (lf 114375)) (node (lf 130807) (lf 6274932737073172) (lf 130807) (lf 130807))) (node (node (lf 5263725831013024772) (lf 34134096992) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 66944699) (lf 8880507415730248) (lf 66944699) (lf 66944699)) (node (lf 52837) (lf 7329637663262728) (lf 52837) (lf 52837)) (node (lf 131713) (lf 8597103459721252) (lf 131713) (lf 131713)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e4899590cceb20a7927f428927d906ceb2254a41990bcd0e329a42b357904b30792364a2920d3f0c57672c4fb33ec8b6e3f044174129c9a105882e71964230858171906ca8a2a4889a73063b721288995d2ccb2341507b45f90574959279412c6724159cde4128416719a40e7308c7e41e8c927349cd637f9b9e264896a5d28512714970b34483d2906507b4159cde9039cc231f88420f6841e1098512018809a7149b9e7359bd60f4813e344896a2a4849221a90ea4a29171415c3da326905641e9c9a1a38512107507b54e8c9a0f6907a6e79cd641280a2102809a73089926f5896a0da95e554ecc9a0f69539415cc9a0f6905654ec68210750571059056149507b1a08425415dc527358d1210590560f4868e9039b9e730813e25a8c768ed504b5c284b641e904a737507b18583da41e84260269bd66e780625c284b69039cc2210a42231f863a72685127149cd654e813e25a84928f4a3ad41edb9e5c284b641e9c521059c663249cd27358dfe54e8c5e185a40e730a422906c13e25aa3b7358923640fd03e43a84915c2c4167199cd69069709491c3da8ed505b4169245909d28a43464230f49c528ec907b412970a41e9cdd907dcd6906c4f66e764173ca9cd1904c13e25aa3a2125640f0f680a232784258e7cc72210807e25a886a3a88d655c2dcd6185841671983da8f3841e7308c927349b9e2648dfe25a976a8e7970a15e8e5d54ed04a7379cd61059c663438d127369c5241ea3ce7309b9e264856e25aa39d41ec6160f68512726862218e9c7e6f5809a09a842630a849e183504b735861610583da326841e109802e01880a20269b9e73089926f590564128d127148512726861e71f849e1ef50577359c6637f8e067348f22738504b7358c7625a884218584160f68d6248f9242412905645e907a21a82920a2818204f9c521449c9a1879c7e39e860a3ca8f261b78e6654e640b11080b66ee63ab8ea90d1901d04a436521f307905a48749cf21380ce2738cc222f63bb8ee9c51900cd121235103434928a44063ff01284aa18363b36e7841671984f673544178ec84158fed28e43b45eb09785e98fde3d241c63f321280a232788918fbc84a0288c9e22563df2cd8ab5428d05642863d34a290e9267d0d64a39111005c3d600580aa17c869e11649932678b6a26463b30f685161429cd67269b9e714a3d28ec9cc232784268ec9cc23279cd61459c9a6e7850a714a3d234484b6185867e6f5a3de1949c7d8fac1828f9d2428f8d1ee41e63df01d836a212813e0f486f6097849643a903e41c9096060829e2548a8a22663b36e7850a714813e7358d120f4851672684b631d896a01fa3b28f79c7e1bd849643a903e41c92360608d660da8f8a6f5869673763df01f8842199866a6f59cde0da8a92060886a8f6d0768f5d28245e63b36e7807e735896a31d88421459c9a1429c528f4813e34483d212d83da1098c2a3269cde3e28d6648d923e40f904a43a917a125886a1ba86f62a49c7e8ec9bd58f4c13e34483d212d83da00b8062028840a0269cc26f5884231d896a0da818241c907640f904a43a917a125886a1ba86f62a49c7e73787bf39e860d105c3da8f39cc28f580620269b9e6f584161078616194868219c9c7e7379c9a0f5825e39b8a920da829e8f49095105c09a6f59b9e018802e21083da30a8c5e3248c9a1059cd27359cde25a8a9221a917245e903e41290d243a920e41d923e8f69c520f48d1204f84de125818235986ea0da8f7a1ef9c998f6c53e14e85327369bba70b8d0e32980b60f38c1e1128e6e1a7860a71f63d78f39cc20f6841a108861619f86521a086723179bd671f9cde7269cd60978a920f58e6e3e28eb249da3d340f910e17d86f61bb9c5214d9cb18f3c3da0288c9e10863cb48fa3c74a090c18f0cc7a02084058efcd2e05584b18eec71e72663b73268e7a183802e10a63b309a860d5c2dc2e11b97098ebd07245c81820a488698ead03e4888ce18e9d04a4848c1d8e8cd6243a928a48d639f6e785966ee824a07b94718e6c3d202d8441739dbfe72686326f55cc77319ce625a9ba18e5e3967b3863a80b639718d863e7ce634b02c8caa110633f8cf8df6373a3498cfe33e377a3458e4c1562e7519749b91956f7c46e1179c016f1dbc66f786267035bc718b862a6f1637b2faa379241dffa2579ff123bc90623b8b1563ed8fa63f8b153dccd1e3714f6f3dc8f6e316638f8db838a24bc34a017492324b8ae6248638b2128aa63258899347cd223478b9d8e1d1f646cd296470505f41791b18e0cbea22a893a28e89d58dfcf5e12787a61d1637b22a89dd8ddcf5e3ef47670ce87661c251b71ca815212c473f45d928e46d473b1cf8b9a1ce63733448d5d8dbc2fa0d183898dae36a58d875a572636b1d787865d663670d3837d8d8c7ca17786ad8d7c5de1d586458d6cde2375a2ad8d5dcda7358dda71963530f486f2123634f09a8609756c3ca0ff5bfb6fe807a01b9b996fedd5a0199bf9) (ReplayFast.packedGroup 6 0x208406431925642790c24a0923e42e928a43a864e72683e662998aa6e7836a8d49c2e902846673486da184802e016825a09b829e2a28a92730a462323889623b8cb63166463309a462226c95222663533f0854a15085327369cb28d49c51902c6566f5864e1059bfe0f2865a7378c82185808210190ba4a290d23f0a4a29028cae14f9cd9902c4166ff83ca14ea409928db9e43a90d272684166ff83ca714813e124a4c630386f28e69cb21539bb9918cd0a1059bfe320a461924c65a73786161959bd61938eaa726642f373a42d923c8b20174eab39a84166ff83ca320808210190c6495927a3aa8f8a735641b04f81813f0c3e61059bfe62998aa7198fc2117847a70b9cd21ae8cbe116803e03580d2906a4a2184643b2108a92219641b71984166ff8fc21179c2e1ae83e611e9cd232f845a03480d600f83ca62998aa928860a1858656193865a6f59c9a737808232084e210190ba4a290ea9239cd53f0dc660f9a41a1ae8fc21baa4ae714a43a11684166ff8c3a3318cbe7369cd231ba4a990ec6ea62998aa009803e03580d2032a43a6ee8e7e39e85fe2c5a49273764af719a41a3f0855a92b64ab0f984166ff83ca12e8d1a12390f24a090c20fe83fe18580828d39bd590ec6ea1ae83e61059bfe00f80ca1829bba1939c9a90e90ba4a290ea92d9c52051a4a9924c4166ff8c820f284ba051848a43c928243083fa18f9bd60ca82bd916c03e1844fc3719a41a1ae83e662998aa92fa49200f80d603480ca18086126ee864e39f9c9a2c5a43a42e928a43a8fc27148f3a91664bf719a41a93086ba0f984166ff83ca30d8c3a32fa4be1819cd291686161938c6e71483fa726881a42e9cb24a2857243a9bba3f0c1463f0649390686ba0f984598d4cd1a8d4645b719a41a1ae8562157855a72ca4927349c667368de66ee83e61059bfe19386061808e7a09a9cde6f5863e397a45a6e764c31ae83e61059bfe012813618086561939bd67268082138a43a42e90c24a2928243a90763f09c521579bba6e7a41f0daa4b93f0c4166ff84e20f2849292a8d1a1bc8fc2736641b71984166ff83ca906928a42ea41e91fa48b91383fd91fc4169229bfd90ec3e61059bfe0f28752138a43a737865a39e9cd631e83fa0ff9ce6018808a8d3826a7308aa61b782c9913c07a6e7643b0f28c8218d83f9906dc2e71984166ff83ca43490ea91fa41a1858656193865a6f59c9a73784e290e9c5293186f272ca44e3e09ce2930a4677368cae346a465930c57e3cc9bba7348caa8e6644f1059bfe0f280820fd90c6495927a320a4c21248c163aa643b1059bfe0f29c6672684e202083f6430928241d9b9e90e84166ff9c6672684e2020836a913a4bb04e81ee05c647f43a90d21059bfe0f2869e91f843a3038cae00480b67369bba907849215b9c5192cc4e66e7641b70b9c660f984166ffa41a180a4ba1059bfe1ba83ca92ca4c743a90d2123848a303801211064b71cca439923c6ea1059bfe0f2a40292c641b43a9c660f984166ff83ca012802e016826e09a9bd6020a48e92d860630a8c4239a8e7e39e9cde320863e10090c24319282495923e49ea4be9069c9a735a4c63ac8f7a1ed64c71059bfe32098a662a8a8a2a49cc2225889a23b89527348dfe358641b1059bfe18f8c827358f8a9068d65930c13e6e764bf1059bfe12d84ba12c9c5192dc4166ffa4b692ec4e212ea3b992dc6ea1059bfe0f2848e92c648f1059bfe4349c2e0f28c0e11080b69239bb992cdc521cca4af1c7a49272c64ab0f284ba122648f9239cd5924c81a726648f3448d0e714856e736647f1059bfe0f2869e1ae9c2e117843d8e7d0ba1059bfe01e83ca923a47e70b923645c90ba1059bfe01e98a662a86167358d1231e9d5a1199cd29249cde18a863e8e79c7e6f59cc22128c8e0278f1e3cc9ce23df8d66254889223b86be0c686e5924dc2e1059bfe42e807a31ea49275664a731ba415924c46690564872cc8b1591fd0ba1059bfe01e98a662a83de91f9cd232fa48671fa4921858f2a737863e6f586ba116a34e03480d6928ce7e927cf3a2c5649b0278aa60b3649723b8d05924c4166ff83ca923c406922cc7a735648791f9cd242e84166ff807a0f2a4861018c82920648791f9cd21059bfe18aa4833ca9cdd91fd23642e84166ff807a0f28c6e756840611e9c66735a47e373854a736646f91b9cc191fcd1218583de1059bfe62998aa3588d5e5c28952730a46e71f86ba1b98b4691d9cde18f8f7e6f59ce28d3831a3c68c3a2c5a47b035845991dc6ba0f78e7a3c5860a00f826e116a4733338b1591bc4166ff862618a9bd6737a38b027a38948ad28248a646b0d5835201764670f490d243a84420048491918dcd63e28d65917cd1a736503b40e8021410d042008645b09281ee51f645739e9cdd914c3ce10f84421a880b672ca44f1599bb9912cca6911cde633864434a0923d90fc84231f8a9221a63b32cc8ab1105e3b2105643b2069cb1443d28a4436437)) (q (ReplayFast.packedGroup 6 0x905ca823d88e858f7ca7a8f7640b06e89d5900ca7a2f38ab18eeca7a2ac639f21b8aa98dcca4224e898d8d5ca7a2aa52034819201739c26a18041332fb88123688ff504bc12e009813143dccfa43d5cdf36b8dba3165cdb3d287623e35cd7177a221730c34a0688379714d2024819165437c7824375c2f47c9bbb4aa92a56e7cbd63ee55872f98ef61f68fd1460d18256158ab2f98ef61fb8fd14a6cef61f691194a4d2964a451c74a6927a2a751c34718f8e4a19299463d1c24a5918d5c3c5de1c2527b4a191c5484c7f20c0a365460c3b65c3511b2f98f4640190de3f49292444d2964ab50f73bf8bee33b8c5a3d98d863fa50ef3ae8ec631650ab4a590a943ad2aa45550df4018f463e350db0bba3650ffc08a0ff50d32f3886e2ab50c303d8ccf434928a4184c4b3c48fed1e6c3de333a47917bcf0291c448f3108c4a09c860d003c4a6316400b0029c66003882672c40d744390b9002c00e72c825a71f84166ff83ca4309cde18a8c8239b80d61ba86fe1bb9c52726853a14c853e6ee9c2e73680b61a88cae11290d2435928a4a390ba44485f2002825e1019bd619da461035c25a71f90c27378e6e1059bfe320862a0f298a662a90da714848e70b83de152854643a9cda6ee814612690f24a0911648485ee17d869e0078c1e3288ca61169cd203580d23c7a49d123d0da714825a71f90c27378e6e1059bfe18a800e72c83ca1a885ee446925643790f61e69bba1559cda3468cae123479b05180b61e68499436c25a71f90c27378e6e1059bfe18a800e72c83ca14e853214f9bba70b9cda1a880b632b85ee2678449430d0c230390ee73690da73550ef3439cd543ac532152a45e71450c343090ea736854a6e79c2d43acca690550c373590da4309cd9436c00e72c825a71f84166ff83ca14f854a1559c5270b9bba45386a202d90f29018449430dcd60039cb20969c7e1059bfe0f290ea4a390ee4539c5214e85326ee9c2e02d86a211290da4a09252430514f0f286fe134a40143adcd60039cb249390c33c99ce23f28dd235f503f3f28dde35f448f1128012126400f1059bfe40f9c52123800d40fd14e1059bfe14d855a719845e70b400f45384166ff83ca003928243c90ea719845e70b857615c903d003d14e0969c7e1059bfe430921291f9182150855270b9cda1198d1a32b9cd292083ca18a8e6e0038405460e47e430914e1059bfe719847a734825a71f84166ff83ca3ca9cde18aa44e101514f0969c7e1059bfe0f2918270b8542156857615c9c667149cda6ee84ba3f090f24a090c2453862a737a4a61059bfe0f2a489460c25a71f84166ff83ca4609c527358c7a34484d249e862a7379cc21779ce64a090f2124800600483fe17e8439739c3ca43090da0ff800210e5cc31059bfe1348c7a0f2a40293190f24a2928242e90da0ff80021109b9f32aa41549ed18271484166ff914e0fe90ba6ee928a15fa465003c00e30751830969c7e1059bfe14d856a7199cda32ba452434928a48d90ba92c9cda0969c7e1059bfe0f2914e735a35631e8d0e35883fe254808a91b514f1059bfe0f2a44e0fd50eb154a45e1059bfe0f2854e12481466ee46cf0f98e7e1b3a45a116466f0f9866d40fdcda6ee8fc334683610fec0b60f28fc21108bfe30383fa3aa83613f0c3ca43490d64a2928e42e90ee0fe8c020d8466f09a866e1ef43630518491096c3621ad825a928479b30384491ccc84225a8869096c25a1ba871e714879a7359b9e1059bfe0f287311e6c25a1c79c52105848e6ff436309684166ff9cd60d884fe134a3b90d8dcd61059bfe09686ea0f29b9e0d89c9a1c79c521cccd1204f849643a928a8e743631059bfe6e7807a735836239a9cde320825a1ba83ca1cc8f8a10190c24a0914e1e64eab8f490b939ac3e61968e7a182482347b91811e6c3661e647330f984166ff861618da45618245fb90990b90d8c25a1059bfe0d8a40a726871e714848f1339b9d0d8dcd609a84161239ce67269bd609686ea6ff83ca8f090c24a0914e17e9cde3e283621e645fb09a84161239ce66ff83ca6f5a3c2430928248f9c9a1059bfe31e825a3ca8f267349ce237d8f868dc8822714873272c448f1059bfe09a9bd6020825a17e86ea3f083ca62998aa91f871e714848e18f9cde735a40243c928243083fe3ca8f2e734a476226c46670b448f1059bfe0f2840642e928a43a848e1228d1a0519cda1559bb9096cfc20f984166ff83ca096a49240f86061808c2a3138e6a39e802e09a9cde6f58c82020863e10190c24319282495923e49e8eaa72687ae1ed850e3de9c527358eb23448a8a2a48d662269cc13aac4166ff825a0f9903e1818e7a737860209a9bd618fa4923aa503f924825a3f084166ff83ca92a87ae1439b9e7149cd6344813e40fa39d92ac6b6928dcb22079c99924c25a918c4b690287ae726640b105a40a6ff425b1059bfe1939c9a096a40b13e9b9d8d4cd12359425b92484166ff83ca1969cde32086161959bd6) (ReplayFast.packedGroup 6 0x94a8fb5955c942263655322889ad948c09622363878e18a95937c85a2a6896e46891c949cc81290548d72ed885a2358a99417d05e49c64d30be805d91bcf463f464673258891904cc6e75663ff0be82758f0d05247863af03585f18e3cc8e224634b0288c9e10a5bdf24d89a90aee3568ee82ba224570b02788914aad28a05e529724e89d54a3cd7226a528b41190754a1c08e0258aad031c0c62c54883220a355466c9f2352896e26a91a6466528333ba46549bc8428eb525f31da411005c3de00552572fca38d43dd02e43d503f329903d492c4de5c2523b2faa46d48cd03293743ff32183fd0d8c3ce0d8473331d8731486c46a6f75217013a3fd17ac3d617a520711ca3492fec3ca8f0443b0f3843917cc3d617c45f70f585f5110c3ce110444b0f3844910fc3ce10f44930f48491122c3d212244970f48495126c3d212648632108861219c842219486b2108869101c3ca10149af2f889ad2a7ca762a74a9729d8a952f7cbde2fe4fd32f98fd13f5cbe63f54fcf2f98fcd3f7cbe63f749bb2f889b926dcbe226d49ab2f889a926ccbe226c44030f284010fdc3ca0fd4b5f4818b5d413d20641350af48190ad411d282411509b4a09099419d28241950434a3904145dd28e45d50bf4a390bd483d28e48e51a349b91a1476d286476512b4a19129477d296477519f4a5919d449d296449513f4aa913d454d15249751ef4549231461d152461508f47b908d41ad1ee41a509f495909d479d28a479503b4a2903947ad28a49250834a29081307d21630751e74838c1d478d21a3074b5f47a8b5d477d1e62d74adb4778ad9476d1da2b6504f4788ad9008d04e00850474118021111c3ce11164772f7a47592cc65a39e826e1af86098e7cb322f3a39d90fc2ee0df4fdb2f98fd921ecbd221e5ce72d0a521332c3e673946cf33286cd491c08690f4fc30f48fc11efc3e61ef466b19a924510ac3da10a44270f68425222c84a222489721288953a1ca823a151b70f891b509dca8609d441f0f6841d108c3da108441b0f68419116c3de1164abb29e8ab92abca7a2ab4ab729e8ab5253c852253488f212888d224c84a22449d72fa89d522fc84e22f44b30f884b1276cbea27649d32fa89d1277cbea27749e32fa89e13fecbee3fe4feb2fb8fe93fccbee3fc5bff1059bfd71fc25a71f460f0f9860d184c3e6184460b0f98609180c3e618046070f986058d3c3e68d343872fc83850decbf20de437f2fc837d3fbcbee3fb4ff72fb8ff51fcc7f292c64173d4a4d13c2cf0a90563bf0f8a3bd8dbcbf28db654f0ba8331952c096048438b2fc8389951c8ae2c5654348486e594fca1a352a32594ec8aa291892994dc93a26565332cf90323408f3d930c1b6918c34e1fe83832fc8381910ca52247487b29e8eda21e5cc32fa88aa2c552672fc9cc1471c8fa2c551932a49a911e5cea21e5517b91091793e3ce2649991911e5ca762f287963e3518f3248d053e3cf8e0a491c5235d18e235577306881aa017551754582825dc52a70f6a46145bd16e3d4a4d2204a4cd45be4ee930916e0ed975a460977e1f4875e5dd85b6403883a45592aa4a991421b7975194bd0ea20e652b3d68f5631665272dc8b9a3ef54774a1919145be4ee0ed83b293394764e693a294450b345b90b1948c2ee0478331933c39293364eb3d4881293a651f4aa8be64a98fd1445d282445651b177a18d450cf4e2f987e63bd8fd1444d11245065173d387e61d965130bb8bf217381b60de83460d2a4a6090650f0bb8bf217381b6094837a04181120d1892d902cbf222a8a46902647b2cea479312cbf22038c49942d1a64624a9b29d8a99941c8a223852674a19265917cb36917650321688d5930c392930505300891ee414647b3b8a4792acca7a2f48ab193fc11e296825170ecb0e0cc51cf48191cd702dcea702846670e51a74aa91a593ecece3ed4d1f3478cb237164c3930a4cd93dcf3e90590f593acbee93a64c30eda4c2914cbf2914645f29ea45d93ccac62b086b18e7ca7a8e750d329e90d193bc3b693064eb40a8da23fc526b49b9269939cf0233b8f3d938e1d27fa862a86464df33e8e59936cb163cf8d0222f64d72f58fad2aacf5e200a4d121ec87a2aa64d32fb90263bf8fed8ecca7a2f48ee28ec50db2008bee43664cf0ed96bd917ceca91764cb40c8e61931cbf243663672fca365930c3aa54464bf836896675f647b29e8bd291e64b729ea4790aac2ba0aa805d92ccbf20c0834e0e264af2f48fbd92acb9626652132fc9211929c112041805d928c33e1ab870a44dd136927d29645058ab3d198a944cd2aa44c649336ba489475d2aa4758ad9922cf0a3c38c592accb3a2ac516b45b9169920d2b646bd26e46b647f29589951d9c5de1d9647b0ad8ab191dcb262898bf991ccf563ed646f29289dd919ccfa3168f5a3eb6463324841d917cbd22ac638306fa381916c6ae44ed28644e50a74a190a5915cf023be8c5943ad0ea4a964531fe90d9913cf663d88c59))) (q (q (ReplayFast.packedGroup 6 0x101445730f845601756b332f845915ccb822df989e12787461d286ea5ac84b6185865a194865615c883620b9afa6708f3211e9add15cda7666d9a9665a9a2e20c8c820209a9a1018f3242e99fa8f48572122814664c548f6278b822df87c6986948d627c79e627948f1b6a791519d4661f3948d682cb022c1864e1b4589f682989d690c35e92e5a0b1e78bf22fb997f1b688153aaceaa101524b31d9249627d89e19c99c9627d6b212d861619d864e19e997e6a99b120208e6e0978c8210190ba8f4910e17c869e6909a7e11e845e11d9b02682989e9eeccbe0308459690c4b62bf8b022c18ae21439a4263e9b0a04fa7b734484918ebce6e097a3ae101439f2fc94fa55f839e5a667b301e84059e1cd0e3585a8701d836a9e159fb67e9a86669847a6865a8711b845e67659fb66d9a8611999f99ebc1e602b80ed9eac8c229767a32fca79a9e8a7a70ed83b251867a39e68bf29e7d5760f0941d9e6c3a20e483a6511679720b9ac99e4cbf29e496cb1f787da1f496c99e4cbee2fca7925ec87ce5b467932fb8bf21f287d65b6678f99281719e2c04631667878f881719e0cbf29dde7769dfd5529dec3b65ad67770e4a7730e995a59dbc35e05c676b0dd81919d2c0b29d2676705184919d8d022403901a617444702c84459d7c8d2339675b34684919d5cca6339675302da7499d3c0c2017674b32b8441540c6d6540674702d8caa110674333991ee43956b31b89503540a7425ac95a5540cbf254095519d0c38e9d055032fc96b60eb95019d0c39654356b30e794cd2b5d6b20e595911aac07a0fd46a71aa8ad61a9673f01f88628f681759cec06e75663cb31ea7368f28d619a0cca631ba6829cdc07a7566733240a3f19cbc0b632a910317091021104bff2ff8c0e358672b461906d9c9c13e124581f39e8609601d8065fe89fa60757ef28697ed9c8c9f227f97f55fbca0228997ed601c9ee283980594fd01694f671f02f83169b9671b2cd8bd23b2a3559c5c90e323809622567132c989fa2f7670f2c9a70b2eb8bdd90bcc6290b670729285d239767032808d729bf8fce2b08ace2f7a59626a66ff4ad92ba46b920226a8abe2f766fb35c928e3bda5859bdcb3a04482b20cc66f32c98a2694766ef76f9fe6140a1b59bac096323890e2245f9349a91fd706cbd22f5a3b56facc963ec5be36fa847a11b84826f85beb6fa847e1199c196fadf926fa5c8380084fa7775c1f720847e1199c1d720e0be1189c819b9c08e04a66e30c882c59b2e6e29b29d961349d519b2c4de9b266e377fa032133a1519b7e6de13584fa7f466df76a84ca75966db137a2a19b5c02a01282c1850e1429b5a15a1359e119b5c4da1419d99850e27e85084de77b66d3119846e7fa66cf326841d9b2c5027f066c72f48eda3eb66c318a9f899afe00275c84f68225f9311c9f917efdfbe9af84d21339de59afe0161379d4d7efe13a7ef850276466bb01282cd9ade3560b366b32f1816e0db66af2ea8bdd9aacbaa2838bdd9a9ce662728e599a8c09a2ae669f02680a22ab669b2d489a99a5ca5a8fc494b252805d9a4c9de2768b0e2e58389434cb32434577399a977224be66a0e183820bf892d9a3e48a3fd668b06981ae01764933fba4923fc668730a86059a0cce699fd1ee433667b3d3a51d99dc34e0e066732bb8b0e24941b322e81b2275666f17e844199ac3460be837d999cef61ab65e79798861998ca5a09563ff0d1a3fd997cce603d906a48b665b945911245066570d18b9d994c9ca299664f3d78741934c2fe934528f2848936228928d238cbe222888e1985cf4a3528f914a8cb5e4a846472a7a616191664b8f1907598fe63e991a64284884fa763663f98f9fe675284d67ee663f98f9d4613b9fc1991c4ba13a84e2854664313284d286d663f13084be754663b026a6373268429937c1be09448d72ed89362358df6937491324488f22c54cbb32e8cb62c566332c68b222c7952d98be52a98acc8a3ec66271779485947e51e2f766232168a99987c146122661b1278745985d1ce44b661345087e60b685de916cef691692b144dc5de1f98ef694591361ab660f4168d61982cda23fd651f94791f10b4cbd626242c70b4802e0b166072cf8d02246660307689e197fc9ca29a47973d1879597ed1e645c65f7025a3b597cccb291365ef3da874197ae3da21865e746190cd978e1e62a49f19977cdb636a8c59071c34a0718379976c8be2c565d73bd91da4ac65d33258889973cf6a3fe65cb22a89d1971cefa3a165c32ba8b120cc65bf2958e6596ecb9626565b7325889596cc8a26f765af0e281cf07081ce01765ab9608fbd969d0263d4a5a33bf8fe991bcef691b659f24e89e1966cc9e8ed659746b91fd964c8aa299658f36e8dae43b658b203837d961d1ae4ad8fd9960cb92266657f200a57595ec03e0af65773da8fed95cd2b20b691d995bc93e316656b2d48fcd465c4ae1d148e32b6919623865670d38389958c04a0af655f22a89d5956e4e6) (ReplayFast.packedGroup 6 0x7a9497f0f683e2146497725d8b4a25f529f699929d8e3c8fe8e3465709a865618268073e2a335a00c0ea0c467ff02e81219fecf123fd66af27ba6ad9fdc1be09367f312a87459fbe40e24867eb32684259f9c8ba27867e336981be27641d7075805d964c92696489219f7cf469476387283885a8e18bdd8e4c9da27888aa29b57b32fb8f6a8e48745526ca0e52656db4a183315b4c7d61f397b15b2d6ca5b496d99f6da8a6d38de66d767d79f5a15a88f86f689f67d79f5a1521bba1399f5c6fe1bca22d10ac4b230984299f4c84e29f8b159f3cd5238867bf4b483c24da67a34c983a64da654f2ce82a6953679f27a8a0e59d67934d883a64c867839e6a79d9cbc54a1508ff99c9e23a7d2862e8b8672322e8a5d962c1ae113a5899c0cade2be83319a6ddda2a49d31990e64213d84c2858664387884de849663b0ba8275937c5ce292a4dd988c41e3268fad985dcbe8b9847e814660786aa1be2a49f0170ecae670e658b22c80d95b4c7ce5b4655f24a891e323a3b5921cf52368902a3fa54ab2888a1a27c94a98f2d2ae92787092edca762ed91dd8d9d3564d6805d4ced33a4cd805d040d05e38940ff03f800204063131fea365841cf522048fed82bc1be81dca469575ff71d685aa20e5faf1f487ca5885ceb0c088060e15c6b27c8e2170ccbb698856d31f287d25b45c2f0ee9c0b0ef9445504d4120e883a6505541354183c25045be3140a3c96c4c46e9cb5b032f0a615618c23e6185807130a7255fbd7ee6015af3280a7210bec2fa0de5ad312ea64168bcbee68b58fb2e998f92a9cc962a958f73d198f56b2c0921065a970c0a5890ffc3ca0ff473301f87316a3c69698e487b2cc887917fc5fe3c25a7735ca69a3f5494b27789da22e894969be47628991fe699d26a38a5a5729ea48526ac9fa22889a9466c9362f0919968ec34e0de5a2f29f884e2d19a1b3bf8b15682cf4e9c059db1d8a615672cece3ec51c33a891c22a753db4f69c0a11c847e7eb43170c58b15670e30e87a8dda8c4597f2e68fb94f6dcea841846281d521b6f8997e4869fa611d9c314f4c3964b453cf0faa6ca13fa6dd0b4c9e665d82d24f389ee28393d14f3d3da27e93cd0b4c84a21482d166bc84a213811e2d0891d669c84a214999f2f5899965fdbe271a9ff6118a0ad65dc84a213a60564fd02264f596b2cd8aad0bdcb4629f884e3c182f62c5593f316900e5018efe2fb8a7e213993e2d18b160bb9501655c3924da593f4c4991f0ea9369540d5024da591340ba5a163ecb1a2f74aa72a9889563dd00656147071ffa5751c0c7062d68701639dc2e3f558b33668d8e31658876c498f663384fe644587f34c8c59540c3924e3510302d9101481c3ce48140d703585f52bfcafe66999da11c987d2bfcafe621846662c4aff118847e6864ae3030812115ccb062b88331132e67e338438f2fb8bf26a384ca19c98fa0e3997e2bf99c90e3d8fa132a7a219c95026a38bee1e8838e63985710e3d91e1b8838d15cdb1a67c871615c591f2fb8bf2401901e5a798ff0e496fd63ec4ca19d867a19386725409a8e1858bf220a98fa67c999e6b09b7a64785720d780760978e6e63f86ea14e85f6655911e0dd90a255d83be0a558fb132a7a25409a8e2fb98fa63698fe1e898e563fc7c613298fe54058fb54084ca1f186726a398ce67884de66b98fa1e898ff9e4853268258fb540a7a22fb98e717390352bfcafe2c08b062b89b0263e58db63998da1349911639c4ce1409a552e0d8ce66b84de678457369984ce64744cb1329a8e63d857267084ce68e95022e085366b24b8313295026a3857263d99c21339a3a14e993e2fc837663986e21e1c3aa0ed9505132c5725409a8e207878663398fe1328536636478713e84d6672853666b45736a3857263d87862e045732d885722fc8ae265a867e1a0a3ba65d9af28f3835e6b48a9255c83a65a1596b0d98b832e0950215c8b7e19498e60e9a36a1d085361d258e72fc95760ef86e253255036a386162fc9502639a7be194867e1a0a78269d996a69b9a960d9875a01d825e39b85f644790a268b82959e0da8e166a781639d8e620b98f56a3c5726a355130e683a65445a8f2fca4ce55583a6572550319ca7d254099b61409a8d540c6722fb8bf220984e616684c267295029f399ad9f4c6722fb8bf263998ce209859a12e98fe54098da9f3c71620567cb39b85f59efe7be66d84ee67067c711ea7c313991819efc4e613e9a759ecc07a45b99315e1d77a40497854e5d06643c53934e593929296797324a78f02484216c4db1214084fa6b9678b25995c1907d06a03b5b1367085066785b031409b096b7ca925a3586339385d5615c96a5d8457315c85c69e8550b320a7b1115d86240498550e7c4a612884569e284590e3c39e2fc838e5be83ae542438f0e383965525aa73318459627c076907548f8fd8fc115cdaa615c948e6278bee2fc86da205a7956a9c5725238bee2fc997e69f5a2f0ef99fb0e6957564ce78e)) (q (ReplayFast.packedGroup 6 0x3fd40d73008c16035840561fca7e2a08b862e2987d3adcc7e3ad6767344a765a81c95e232886141ec8fe2224eb72a4a43a41e8eb5a1dca9290e907a3ab67a737589a628d46cb2bb86ca034623343ca3c6445a875806d01e5dd5f331458672107479b04f8d1212540d31e6845a0348b157c7c63e2fe5ed71348bf97b0e79a9e9a7817afdebe88c9f1e18d861a7cc5ebf7af9ec280e862e8015ec3187863a8065ebf7af9ec21889ed57c7e2327c7862a7d0623318f8632189a2319b7c03a00a81219b2e6ca9b785061369d45a80cdda9e169ff375a7850a6c25e0a669fb39b85f1100cc8218f808210069f700a84a210869f343990fea7bc442004849126dc30226da9eb2e68389a79d006a4e69e316588399bec7ee9be425306e8a4a0945a776ee91a635c89b20dd9a75a77cf4e1f48fd5955c2360d18379923c2f206a8379029c11e2d08bce21b90d229480a624782a6955a48d505c3b60ec941549fc3b20ed94793acc25e2a48e6e0a6927e3ac68f70a6a8f621a42970978295a76c46211da0b5a71e9c6a75e59229b6627522a62651e69d3a74a9d67b6861e80769d718c861a7cd69d380f9f46189a235a73dcae233a299a72c8ae24969c72cf8a6da70cde637fa341961c9f296169bf1808cca09b8331a6ec2660d669b72e98baa2ec96619cac79a1168cbe24956af0e596ad875e40e1098c9224960fb31a88ce03fa72a2185cbf875a0fa11b846a117a2e672fa052a6cc092a6bcc9210969ab2a18a7a0b356db2ce82b25b6694739e8605094c2ee499837a0948346929680f1a5a80d45dcc6a481886245d90d59bbe6eea5157b3200834e3da8bee5ec64b72cea4b5a69c36a0a74d2b34a84b16afe9366af69a306d87f126cd1a66ee89b1367cd9e3d4991165ad96a3b9442b19785121c7a966183804a10a699f01d836a05c699b1a0a7e9a65c47a9cd699302d8441a63c0c204a698b0da95c19bbe98a9bb84e21399dfd9bbe98a77484fa9bb698b13f850213a9dbda51e98aa519d4a141a6eda51c4f2a51698b7fe9d6613ba031a61ca9218f9799a60cef61ac697f17298b239669431e9a941a5ec7aa67269773bd901294769732f48f523eb656b29e8a823b949b73c48ff926cc9b626c8ace95a696f0bb8385a5ac02e009860a30e8459a59c02e00a871e14484b2310860d49bcc7625a926da58c066318896a614c8ce21851c33a891c2446cac24465817404901e61456d34079815220ced22cd88815b2d6d25b25c2f0ea9c2d676d01a6765c332c79c310bec3460be64db939a4d90e7c3de0e748d727f88d5a57cbd23eb528340c928149bc07e49b66f3402a6f1497c3d24975a0b4029a09676cbc2676695b3e29c71a55ccf622b891936fcdbe27858174049815a54c7fe973694f3689911a52cc9a3b95a6f3369a6da51c4f6754694312785c6149693f214884a266693b3d18f91745dd160839e75a4dca862a0860969dcfda2b39a75a4cc8ce69b692f33b8c59a4acf463f5692712b8159a48c93a9f9691f3538f91a46cb3690069173a38e9a47869131718581a43c942056690b135a135a41cbae3e46903266899224e8a69a3fdfde82284de75c68fb06f89db290893a27668f7427917da3cca862a08611a25cf4a353a895075c5a616c9181072c1ca07568ef45d922548ec8b648e647f22aa8a583fcbd691f5cd3734a062118a0fda3ae68a09068373d4a8351e4c7929ac658735ca5866f7519791a919601768e78ee8aba2cca3f109ac26aa38c09a0b368df279824d2a9c09e2a964672aba4668ee68db2f5a87da35c09a10668d3171849e16040a72d082b202968cf0e4964da32c5c609068c7090825606289e626b56d31f796d1a30c3a659368bf2958e617e4df92389658b57c877a5724307042830696268bb0f983e21ce68b76faa3b5a2cca5209564af3b8a4ada2bd62e27b9629a2ac54e3fe68a706f8da648e68a3174852d236c8a227a88d9032c0ca116689f953805da26cda23fa52972909295a25c7723e46893093825606980ba017688f2958255595d68e595885a59b688b2958991a21e3e63586883295824da1fc93a2908995a1ecc6e101568b5a285b6568687717d8c0610140a721f92869a780a596cc9ea96c68730e99699a1bc39a53c686b0e683a60e494f1a19e40e1484b531df963d270c9c22c5496f2f08f922d4896da18ca5a399685f1278521a16cd4a5a5685709a874d5ecd7b22e768537779c760799e79a13c5b25cc47f73c487f6973684b16688397fdd0ea7fd5cdb2f09cd9a11e2467d48626814684390190759f3c5aa9f357b33da97b21d18d2f34b894da0fe28625a9df5a0ec7d689f648f213a48da0dcf122028ff9a0ccf12202a609a0bc5b65434bb724d8bb5a0ad20602c90c1a09d06a03d4edb3b68fbda08ca468de681f17b8459a06db2e25a9b61a05c1be2976663047a661966c0a2966681319fa80f0268425a02c26a18348bb22e8b1516bcd5216b816a7745a5722c9a557a9e3be2e75a678b88376) (ReplayFast.packedGroup 6 0x24d8bc61b893ae945914a44d8aca2d74d5b4da8d5a1b893ad356e65a40199a64fe4bb33a89299281c5b620e483f4e3804701180510b4c7d2aaa40530e983b64c940474f8aabaaaf93e24d482d265d8f4a2fc8b460bba7d201191f26ee93c2450aac1011cbae9c4804663e83b6279934666ba7bd011cbae9c48bf20bd83b62eb87622128036016805201193864d6933a4d1929a3a2977a8e79332907934d0b4eabe2fc93e220f940a4c682f64ef91424ae92020b4885f2ec8ba6a3142d34d4a7124f5885e2798a0628082d266b94c1217d8fa0eda8c520feabe4f89352212883e9c6a3664b0931e4c08f4e1f48b1a2e9aac663ea97694791f24be8ef23bb9bba610aaaa3f58b3e4c58d764bf9032201a2d6216885e4799236356a2e9ab1d35228082d24c563674d48bf20bd80360168052011a3660ed93398d9c84a9c680360168052011aac60eda365ab1c7ca2c68ba60eda7be4e18f4ea5d89e627e99ae4d16abf404aabeab0c3b64e16abf4f8aabb68b99770ed92f50b4d35227e89e60b499764f56ab70ee92d1975c2da9759141aaacf4e35c8fd5a9fc84aa9f53c33ba8f064f087d23f46a7f4fea71a4fb68c721280360168052011a3669c6937d647cefe40b81314f8c3be64753534d493e168bc2ee68b53530ed9351a0ccb3a2ab577b2ce9779610cf062fc83029f457072e28b7e2c554c70458255063d4c65c1818e610597f2dc997d9abc5ce7b0662f98b8fb99a1c5165af66572f4a355454d03e45490fd360cd0e360468b026868a10640ff08988d203f655b31988ce90e650b142a78d601cd1260149af228885a24d88da94289ad5d4c68e9fa51d7956884a9c6518b2f88adb2288a7621691d62b6918a46b9751956cb36956521f0f38cae48764879a1842556fc09204a55b757595b61f6a48556dd5caaa0aab61ec95ba93095be0bb81b60de833699586e256d66573d387568f249b32808d7226c65f39358b9283f6487aa095b9907c5de45092ba48092b244e87e63bda6ae2b186ad88ac37a2e5a409801cdc29695b03019a41d5dec2b62ad55d357483b65de5853204978706da96d417d05e6f7578316e91814a8d2a26c0575f0bb975b06d83795d4c8da037a8c55d3e69e98d56c32a1a655444cef63d3a5164448fdd5afc68e9b3551344ca3614e8c072614539b2948995300cefe300a5f23fb47b33ff97863bfa4861c1975a5e08da2a0c8132982a89a1f18f423d896c240787625af833e54493a24e690f65d491821b8aa7e1ec86065d3a6ce177a00688a870a119aaa95b0cefe04c96c25de575b5e18efe3ff8706921975a407975d5b0c3a65b064875e1916eaae8efe9216abb57290225736ab70ef94d1865c5de8656ab3027888d5e1d78645baab240495d5aacd78645b95c9956e71a3b28bd26faa559aabc32a0c68b15aaad14644e86a59a8e6ce3ec64a39b3a6a21065cd71f29cd5806c5de9285783806977a4089781806d01a80657875e1901e401977daa9c71219386058e6c0b68e69093064908e4384d833758cae269819a360915242468f70f4814602b90393acca9231d825e3ac8d56a3d6aa32cea3559d0c47232a88ce01c8c7645d9206354a74190ec08690e6a9f02f831e0486a9b45e8d599f2c25e9f240fb461906e03e6a9732a8441aa4cb0a3cf6a8f3cf8f063be860954cc96a2a4953190cca92021825e39b862e90c6a8b8f88179aa1c3aa57c66a3028a6a1aa0c1b673a68c72288936a3149b326c98f993dcefe93d6a7f2d18efe40b94b23cf6a7b3768dfe6d46a772f5a46595dcefe95d64839209bdd95fcefe95f658f3b5a9195efc2aa8ee561b58683b65ef65570bb9266955a4a5876e58e9694ed33af8ed27374d23216a1d9253cd222536a733238f3da9bcb962dc8a5221d898da9acbd696a6a672cf8929a03cc9aa03585331a9851a98c34e3da88021d169ef32b8d1aa7b6a5f909a3d28e68c0e0d863ab8ea9fa211c9cd18eac3ea11f9cd1110e3aa1105bfb01c9bf9a96c8120768ffa2e48b9a2788b0e0e26a57073856699a62cb8b0a2ca373a2b5a94cd1204f81828fd8491a93ca8218361cf0bb8379872e1c68738dce8726a4b8f68181a91c1f607a9b8da90c8ce9cf6a3f0bc80c5a8ec13a07a9931991c96a9cf59331408c7a64c5fbb1379fb932edbae0829d0932dccb632e88ee8d6cb362255fc37f0a35a8a78dce8a85fc38a9a2b237ea2bd6b4dfc29919ad28485fc37f9a0321319fc1a8dc34a0de6807a01a3399fcc05e91aa7f19fbca5a340a7ee4866a33041811e0c7a5d9a8ac322a8a6a2f1459ac9a8ac08e08ca7fda89cc7a140a735815ea268198c768156a273218c7a8bc6a230bb9a39a87d1a66ee9bde2b38fcda86c08e0b363cb177a3ca4506a173d287760ce8709644c34e644697b40ca979a84cc4a8dfcb9a6a559131fea37d52cd0f63d89911510d4b20ed944126cc9b247c6a0f1e088397fdc7d24039ff645050eb43a9141919cf5e1e98fb94a1d2869196a0b0c0837d300cefe)))) (q (q (q (ReplayFast.packedGroup 6 0x100cd4268a85c6007418f6228d4268a80fe063a76503fda4e03f840262240ff622806e11f8cea432906a8f88d4268a801e12d939e69293aa696922239088c263580fe254817a04e992e08ea5fd03fd88a2339a462308a7a2be8adeaac99620cc830e03f53ab622806e31b847e33a90ce47b8ca66948dce338539f234922303d80ae02c992e3f2c54667d4d43165801e0fa852134dc06e2e38afa33a90ba432a42641a8a7264b837a02b81f69a6945533ac01e12d9d5a3208c6e6978f2a6934a731558546696a74a67d440308298d5063cb8e2e28b862bc8af62be846267d85469cb854a150992e69689e268f838a3f2818e3749a51007c01ea599181007c01e9f48e8a2e28b6629c84023ef4a733cca995100da529f48b8629e8b66693846611f99f662283ca658840202598d6691899a14088472a4896a5d944030f280c20f79a5229f8a8601781369f4996218f801e32098d6140835e9ec83c257243cb29e8a8619daa19007e9969f4a7ca2e38b8629f8a862d98f326938d360079a520f284026928dfaa598846119847e67d988a0f780c2025805e0f098d6265815a259823251c48473208a71100da52a65a7ca39498d6140a9963cc9a4e40da9a646043cb694a7caa658f326938d369f48c820f29a4602288463949036a6991821008d5229cc4caa70484769188426949a4e2e18a7a2bc8b662b79a4a246898a231895e5ff976221897f23508822a4544039f28d369f48c8229c8822432922e1008cea65888c223388466224a7349193a2218996262288c2211c23e0c8812d007e7caa658f326938d369f49a52a1d8f8a68d884629c801e4884d3732a8ca667d854a6964a7334d8d0e3509a5a38f9775211ca7a3a48e6e3a39a32193979d007d10e9f48f8a68da9963ff8c820f2986629c8a7a4798846007939e4fa8d4e3a893f24ea902e19386761b686e25009a3265893b64c385f62a3a5d5488e7caa658f32693a7d23208b8629e8b6642e9222a70846611f99f6622854a6968dce33788c2a6990363949a4a2319a46265a521a70ea2663569a79f28b8a2bd84669cb99f5a1dda52a1d95d1a65da62a5987b1a63c6ea66b517723391759f4e7d2a59da52a1dc50263567d369787b23c99a619f2da2a9f284e663567cb68a918211e845e11d9a4e67d988a9ee86c62099a3d9ebc6ea1ee67673cc9a6103fd8d64f4992e658835e08280fe503823a69266f32a49a5d9b2c0ae07e80f528dcb8629e8b66265888d1cfc8621cf8a35360c1f2360669b0e680ed994c9a69d490e2423819997bc4be77f612397ba12276384da76f612314184de84865ef774a12e135a1b512ec4ba13984f61309fd112edd4675984ba76a5d4713184ea75165e713984f667765e38fca80e8d54a972c78a958cec96a6c763272599b255feca2a28c97f973fe11a8ce847273f62f78bd8a2228694958bdd49228c97f5787e326787a2f6259a3058c9e5e28c9896279165e3257896a78a4d8302d813a3605c2f40d8f223ef541770b941653c83c250365d39a69dc5936c34e97b488b222a5d2a9c643b233886590cce429944eb70218eb564cc07a64c642301eaa39907c076a695a4301d9a4145dc07245d60fb01ca0f9235c8a223543ff02283fd4f4c0669eb52df14493d1089c2264b752ff2f292fd475d032475638731fa431444c7e6444636731daa056fec4e6a654e13384a9c1356cbaa356525f137925d6f7c4c69d959af18ba7c9669c6b6aa959770379bf9655cc7e90e593f024a98d197c65ea595843024a99934bc15634b48832f388815dec04693648d72c788d5497cd124974db336c8d31540c2ee9bd97711ddcd1204f917220891868f4924241f8496359877606043ff321a5e60ff54c3026867e106540b31e9d594f8c07a25981f205e4663198872209c87bd4f7c62618ba0914f5e5e288753d319c93bd4f3cc7ea1d53c32fc8b9e2be837d4efc41e1068c2600a84b14d6cef69bc535331ea73921acc76aa688694c6cab62f652df088820a77252d7064908241c52d30d7a4214b1c8c222f4787a1a878653283be55d4fcf370aa592abc96a8a646978d586962ab4eef1e392992eccd724038fd9014cbba1e08bb1011c0525408fce4b180463bb83b24d04eef4b1a4520ec8eed4b1c0464b7a4524b183aa4b44fcf014804693093c91b2cb121b24acf27b8baa2b08ace2f7a5966f74acb2ea89369bfaa1e3f391f22b08bdd014c3c201447073bf90261c140530148aca4f492d52b2d31a014a4522b2533364f93714c7cefe40b8705014c0524c6c0460ed93414c5ccda941405393080514c0cefe1c152ff1e3a9e54beca927cf42d340382d14b0c3be65d52a33d28be224d92a13bce08a79184ce8604eefaad92f535de15687084c68b149b720389b5356cb1a8e14bc761093b92b2d2c60eb92d1217d3ce9b2483f20f936a2f28bbea9f483f2eb885d0bdcb9a3eb404701182f6655883d0bdc0464f893524c49a2e5018f4e2fc82f64ee8be24da833a35693de) (ReplayFast.packedGroup 6 0x9d6468f12185961499aea6b184c22e38afa1ec9af63f9881615f837917dd11666b40d717d84c204f86161a3807609780d612299be43c867a44599ae67a40d7035a232125468f130813e1859972656867a01e999632084061db90b917dc5f619c997117dc4c204f80761a3825e01d84c204f861617d8c161258e6b0f290f934dc6726254ceb01d92d11dbe3d2122468f44783cb8f892d10b0da02689868e668427f2d988562e1899a29e98b62119875020e3f605e401f00799aa0b0827e0208672a6c408300799aa09f82c20209a2a2e18a8229e8a862d99a4e1db9a46635984269783ca19c99622a49a52266896a5c8979a11b862e67d9a321ae860929cc952491476f29e801e66aa3ee09f890296685eb2e18b66265427f0b0808268a801e66a988a19c827e0c285ea69384826359a52083876e9039a451dbc96a83e45eb00799aa0b08672622808268a8b8629e8b663248f2aa6b9a5e903a81200998d6691899a6589a5225a8a925c8979a11a862e67d9a321ae96b109fc01e66a82c219c988a0209a2a2e18a7a2d985ea3248f2aa6b9a5e4a9a40ea04806263584b6691899a658820e694896a2a49532491979a461827e41f818517ac01e66a82c219c988a0209a2a6938482635820e17a84b66948c6237f876e69188cea58896a208924248b8bfe339476f00799aa2e18a7a2a18b66966a3ee02889960b28a4e2949962506947e0a2944117ada4e00799aa0b086726228af22b7a34a69189262339a46635808268a8b862d99a5226684f661542c30209a2a20b9a3503fc952966408300799aa03f85162e38b8a2a08a860208652183860a04dc6b61d1408300799aa03f9a521459a3663580826228b8a2e18a7a2d99a3204d867e1a099626978fbe0da8f8a8e19a46966a3ee0828996294944d04dc01e66a80fe1459a3668c81362e28b8e1d29a526358b862d9a40e691899a25a978e2d98b86903899a1d795e504dc01e66a861e1889962a039a5d03fc01e66a953a69780fe00794c266a40ff00799aa2e38b8a29e99628f39a462a480fe6938c924a99f32635865268d9a321d2836a8e196321dc95c503fd96200799aa8f39a462a480822be8ade0cc8af22b7808233589266229a462338a7a0c39529020c01e66a80922e38b8a29e8b66a669a5e020996203f9aca8f386721949a466948fbe68d9a321d28a923e2a3865f7876e57440ff00799aa0209962024a99a6978b8a2e18a7a2d985166359a366948fbe3e2836a5a38a92691a59a8fb890226540830248a7a2a1867e0c882c9007c01e65882c203f401f00783ea1488b8e2be81360de8d366978b8a2a18af633a99f6150a72e68f808239a874e5b2408368f854a6968d36697808229c9a4e31b801e12d8b8e2e2869e1ae9a321d3825e189840642e910e47a85ea17c86ee3059a3640f867a6988fa21ed4ceb04d992e0208a72693846632a80b699b8ce904dc13669198d63f2896a6944fcb3f298d60d78b6604d8b8626695993f2ca72693847a1198fca68a440302e812504dc3ea00780fe34d9a5e488808229c9a4e31b84b62a08a7a2a1809696d8c96240a3b6692895204d8406185862618ca56a68c9a361e9860d04dc0fe0258a7269390ca8f881360f799f6119939e4b64137100813534dc0fe00783ea34d90c6488c23214850c764b8d36078801e12d808229c9a4e31b863e10190ca8f898d604ea76d34dc01e12d808229c9a4e31b863e10190ca8f890ba90980fe34d9a4602590c648899f61198caa4ed92da4ea813703f801e12d8a7e2a180ba01798d604d81794edca726938caa119939e4eae99264b539f03f809602e81262408402692522303f809603081262409a4a1008a7e2a180fe02583de030805e04d801e12d8a726938c6e10190ca8f8817a63550c703f8a7a254a5222409a52692896663550a331b846632a8ce534dc01e12d808229c9a4e31b863e10190ca20890c642780fe2a4924665588c234d4d43193851934dca7a350944129cc0fe00784b629ea716691808a3218a7234d99623ca9a5e2a4944218f84064328822428924665588c2350c12e0c282a205998d534dca7203f8a7a9c59a46321808a00784b62a1832202382ca04b861623089161019a4a432882221889626354a7303f8a7a9c59a46321808a00784b60fa81e263582c26588a7268d851a18c823208f840664b9a4a432813a258aa8929cc3ea00780fe29c898a6924a7303f82c265898d629ea716691835e2e18b6627989622638a72598867a9bc42c329e8a860c8808e0b04a7303f8a7a9c59a463caa986697498b08f8521100c21a635418f230812d03fcb862bc8b662b7988a03f8d366928a7264b81fe100818e3239a522629a46247895e2329491063c0fe622922211899f632f83de1008d4268a818e38d987d488c40234d9a4a6228a7264b81fe02b8af22e189d601b8cea51a946e43289faa094a736228d4268a854667d846201b8cea42ea42629c4d3762280fe3509a2a39384020638d35)) (q (ReplayFast.packedGroup 6 0x39b98b63ef8f8a4dea42d267ca7a8f395c62a498a11facc22035801e0f88a7e2a1899d17ec0d600783e21858a7e2a185fa1fa8c2232f998a1209876267c0920308422128805d1fac616035801e17e85f20f88b8a2a08a7e2d987ea61d8482662868219c8c92665997231684ee6638fbe3e284a657447eb0f88b8e2e28b8629f8a862bd8afa2d98092030805e157855a12b84a23fe838a65ea3ce663848626684f65d596ba1fa976d17eca7a39a995a139847a11d998a61d855e9c59922660813a07b8c8610190ca8f8848605e45f3035801e17c85fa656899e1178c09267c0d600785f239a85fa65684e6301992218583f642e90ca420a3e22678c0b158995d17ec0d6007856e17e476f117876d301c0d615b801d17ec82e17e46ab11ba74517ec5f239a80d60078a7a17e84b61aa83ce301992666f864e66e813a07b80b609799de302846a11b987a675a716673884225a92a9302c13a30290726904c0b02d83ce909903a304a991301c4b6185845e0fd90ba4329082443a3e2267993a193867a64d9952097a9fa1a8856a650499f04e81ee02da4ba1d1c39206446ab17e84b617c8e6a035801e1d1864e19e85626689a2667f992a687813a07b9f1e42e90ca420910e8f8906a66b817a4f8895225a9a1268386aa025988215a80ae68187ce06446ab29ea38e2239a16230890211ea6ca62045fb17c8e6a035801e17e86aa1d1c56268046ab185864e19e856268999fe668825e1398c8210190ba443a9fa66b87ca15a9a0517ec5f239a80d60078b8629e8b6617e845e11a846e66f99d661e867a9c599ea97986aa67745fb34983e217e87469f099bd1d1cb862a08a7e29e8b6619ea7c267a99d632c8c5a97999de32386ab266884667345fb1858caa17e864e19e86aa9f199251aace2e32aa99243590be6fe99ba67a825e1d1856a67145fb66f993a13983f617ea99117cc0d6007856a19c868219480d600783e234986aa185856e158899e17c881a68145f313b881a6509afe17c846ea10a745267da9e6bb99726b69ac664e9a0209787471a8846e9d1899ea7e46ab2a08a7e32c8c9231645f36b1997a6279941121d98e25a99810fec4e613b99bd035cc1a0358c0613084860fe85f21aa864e165865266f851a0da87b25738e3a67b46ab035864e121859630280d60fe85f230184c204f8a822a186525e099bea67881a41c99c68f486b615f861264986ea98743fb03584c204f861601e83fa1aa87463f9997219697826658c8210190ba432a3d28f8817244586f21224fe701e84c204f86162e28b661968fbe57497823f990768f19ed61018c826d84fe7a67817a3529ae1350e87a1018c826d5474719380d51aac3ea03584861658d410fec0d61938fe60fa8c1a0358c06130848616586162e38b8a14687b2431922243ca3c61aa845e4b486ea1d1857668083fa65752d32a08a861b68611488cb8e13095ce035813e1218b8a2a08a7a2a191161f1874612286121bc99721b59515445c0d6130813e2a08a8612286ea184875e1ad9ac5431ce3a6d94fe701e84c204f861631e840642e8fcb8f4a7b5306c0d61938c1939ac07a01d995938bcc6e31999e9306cc1a66199722d984c212185962e18526663899625983665704c1b30184c204f84861658b862d9807614989961ec8c1a0da9ad66b89af60878d122598e0a05e976a41f8e2e4169ada3188d61306cb662e18996121859614984c25708c1a6b589666b84c1b1308b6612185961498b8626595c20358616306865239a4eab258a32539ac076130813e29e8e6a0878962259a99e6779b266d390769c5a3c662d84760fd4e6b29e9b366ce99d264c896a0839b1e9c598a5306c6161308b6612185961498b8626595c20358b8a194865a3ef95d23069b3a3e29b41306c076130813e0878966a6799de41da3c6a1e4c0b19485190f2c9969e240d7035996e30183ca6a7881a6a884c204f8216a6790728f49ab26f7857e64d43cb01d84c204f83ca1a34c07301882e03584c204f861601d8c0a194865a1939aea66f9aee9d68c823aa4c0b130813e6ad9a9e9d690f28f1868f185867219e99ba1a39ab9301c0d6130813e185996e664a75a194865a43c995a665a3c6542468f320840517cc65265643fb130813e12290fa16c9a85035c82e130813e18580d61bf868e01e85f265c997a19e9996320840642ea3d29d6999215d995e11783fa15f992117cc68e01e84c204f83d2185825e306a75a43c90fa8f191160fd840611e845e3018c0a32085f2414869e02a8fca19e8e693f2da025ac9ad939adb565ac9a25306c68e39a807a130813e1858fca01e84c204f847a1179a163ca8c1a6894e6b1a3807a03586fe130813e1858e6a6b1867a3069b0d39ac68e15d8e693f2c3ca1aa4e6b01e84c204f86166ba867a6da8c1b32084060f2c3ca432443f32b843d305cc1a124468f1a3995a01d84c204f8e6a130813e9ed99dd1dbc46e675468f03586fe1ba867265c86da19c8076130813e1a38e6a) (ReplayFast.packedGroup 6 0x3798ca629e99de3188d0e911922647b920e442827e35885c26738952259820e674987a240a5210e7c0fe656835e16580fe0a085f267999de376839e39a801656a99e63438dda0fe99ee1ec87aa19e99ea3df95ad0fecf2239199ea6748c7208789660f2e886061439f677995a2e18b6614b99be1ec836a67b95ce39183ca674428397980ff17c80160a086720e7882e29e9ae26ba9adaa9e8d0e3298c623389226483827e35880fe6b3439f13b84f66b842c36639b622a49b250a0c672304801617c82820e782c2121836a56a83fa6c98a7a5688a921a09b610fec96a3769b290b0c5f200582820b0839f2d98b86304899a6b89aea6b38dda25a97290a0cb662e18c1226680160a09ae265c9ace25a835e56642830a08b6630480162e282c21218eaa0da83fa0d9ca7a568896a2169b3a24595950b0cb662e18c1226680160d995990a0cb662e18c12266801617c82820b0987662898b60da896a56642c33728b6630480162e2820e0b084863aa836a0e783fb6c99b1e3918fba6cc8f8656b439f3048eaa29e896a6ce95a2508885a29695950b0c4ee2d98b86304899a00585f2566836a664998e0b0998231d827d0b0c20e416910a17042836b8989665c9aea6b384f6083806631d896a09f923e490a3d6419a3e21cc817a06180120a080ed005c2c2005846a11785f21658b8629e8b660e7995a1db99e661e99de9c5899a6738c7625a827e48fa3d649199ea19e852ea6299bd0e7c39e1d482c2005846e11a83ce17c80d600786521a083fa6629b526ab9b560da8cae39b8c050fecb662e287523ef8b86304899a17e987662d98be0da83f917ecb662e18c122668b8a1d48fbe024a79617e998e6ac9b626c9836a8e18f823cc9b6517ec3ce17e9992660996e6658cae343884231d827e39b904917ec3e229f8a8601d836a0fe9b6a6cb8c7609f9242128a3e2017a4ba02e99510fec3ce3e28c724de966e25a9b2a6aa8cae3768d0e39ba4290e7c01611b83ce17c867265c9ae26ba9ada19486823438cae3049a9e6bb9ace39b8c722a4884247888221cc42c313b84f697986726b84017005839e0b084ee19c9a010b0c39e0058b8629e8b660b0a59a8fb8c122659a16240848262042c30059a1e0e783ea657807617c9a226838c7625a827e48f92428f5a3e249182c20da8216061439f005995e01d85f2688861629e99a2139847a11d9a16620a7166838c8610190ce4169a1e09fcdda343896a358401717c80d6007861629e85fa01d827e0e783fa1578cbe979868e11d80169eea7161a7864e2fe8746432994e6caa3e204e81ee25a8179193c6166c9864e19e8c866aca3ae6d8474729ea7161858c7a2fe8dda34390ca433a3e24168d6225a9a426514017185987262d813a07b864e19e8bfa64c989262f90ba39b908244380161d1468f979855e01d861629e99e664987ea49090ca44799de3768d0e20699ce9c5864e19e868e67a825e66ba9fa1f2855a211481b2068c7635847eb07b813a01da3e21fa99ce206a5e605e481b25a99dd1fad08e8f881ee04e8a7a9c58c8e61e80ae066a5e6269817a674895241e43fb09fa5e609f839e17e85f2035801e0fe87ea1b68b8e2e28af62be855e1568ffa671838a267849e5b247eb01d861611e867a35090ca8f8a4ba15799490fec35e17e439f09f85fa17c80d600786160fe87ea3088cbe328836a30280762e28af6306855a3fe881a2be855e2e3855a0e28a822a1847a6529afe92e899e41d839e8f180961018c866c84ca366f847a6b64c1b30686c6206c81a6714c1b11e86c62069afd302cc0a11e847662b4c0b61e848267547eb09f83fa2e385fa17c80d600785962e28af62be855e1568ffa0e286da11680c2211852e267836a1fa99bd267d5ba57587ee5554847671847662647eb11d989509fc5fa035801e0f88b8629e8b661fa827e32884a2a7da3ce326899a19c9ae26bb9ace13d884509fc7ea035801e1a0899e62598b662f851213da3ce09f98a1267c7ea1a080d600785fa120867201d9ae26bb9ada194855e3049a9e64e9ace0f5825e04e80ae2108a9240e91721cc47eb035801e1fa85fa17c8c0a1a0836a13b83e22a08a7e3068c5aa7d8ca262f84a62674ca329f8a86024a74d306cb662e287523ef836a2e18a7a327840e26695c657495c2a068a923e29b25302c4821a0836a13b80763029b56194855e3049aba6549b2e0f5825e04e80ae92e88424a24c0b2d98b8a1d48fbe083836a302855e304836a29e86523069ab26aa8f8a6b74c1b08380de0da80761658a7a0f5825e3068a920909441306c4ee6c999463e2813a02ba4ba4de9289304cb8629e8b66966a3ee23f8995302c59629e9b526d386523768f8a6aba3865a8944e6c88e5e295a5991fac5fa17c8ca232f87ea1209b52194868219c9aae6d59ada0f58e6e13b836a301dada6d58b8a2d98fbe6d38dda3438f8a31c8d5e4de90491faccbe17e85f22e28b661fa98ba62b8d361d484ee0da86521a0989262f83d6))) (q (q (ReplayFast.packedGroup 6 0x571c4f213d84c676555bb1068092090432729289d50c5c326a6a8315565c03e00982cd54cc1ce24b51e32ce953125dca12216897512ec4ba47855332f4a34a5d3a6552aecbd22ae552b7bb84f674b551784c9db213da17d542d50a13084de7c4550b74c84c674e51e3478947f51f85027ee547f75284d2763547300aa6b951add7280084c27f7546333b90ed506cb622df8fad504c59608a81fa7455403165a6be13a84e67914f6336e8f0ea544e733d88e723fe53f33d793eb2f58fbd4f8c09aa028c2a10953b73bf8fed4eacefe1708fed30dcc2230da68d4e7cbce2cda3554deca5226452db2f5a9014b4d6ae56352ab2248ab54a2cb4294e52272e58b7229081ba263809609152233d490263ee520f1f6a975478c4ba7fea12e1339dd145ee69e1064d6731d8cce45e8d6519cc6725c4510b50483ba44251b746d9ea5460c266a6e87a20b3513f44f91827f184de755518314084d2766513f784a04a133a159445c3b60f09425442d4120ef839a5185107200a4d9431cdce9e14ccf31d807e21845eb03b8cce9d243af2c583ae08e85e93f9cc6e11f9d590ebcb160eb823a08c8fe6027833206d878541ed666412c3be5394fe729ea55e28d4fe32fd982538ec47238e43af08c823a2c58fe26299b1e1738fe62e18b66263891e4128f862339b360eb8f8360983b659a43af08c823a62985466849b1e01f8b862d9898e24781e25c1907a0eb9b3e6ce8dd23cc8f810ebc0b20788cb246399d21189b3a140aa26432a3e241a81860eb80ed41ec23a1519a1208c98a641e8cb246399d2118972541ecb862749b3e6068d72a2a982d412c23a2c585ce0358fe53f8cb161738fe608e8b862d9898e08c891e3f8904a035823262888d26c8823a2e18b66263907a6c98e023cc9b31412c23a08c8b862d9898e25888ca23198ae412907b60983a65fb81ba5ba504b08c98b63808f326304fe708e8b862d9898e08c891e641986a64088ca3f8cf863f8980a6bc980206ea8ce5b74fe35fb8a1a06e83a65b84f875fd83b65914f830359b326309b466d9807e8d988ca46197f641f906e0ef83b603c801205d4f673ae8e853aacbd62654e6b7919e2a37e9e3938ec066a0a4e2f2f3a53535ac6dea1a4d5f78a820a7384d438599e22133a06534dc0b248188d201a90c1328c51e6b487b1322c55e0904c1b3d88f66737a68d1bfe2821bfa235304c02695e46ff1bfa155302c322090444332a8c6e110468fa03868d121c4867084c071a786e5267c02a958476f00b8125170c5c22678b9a1db45c31708b532fe8b5257c4bfb0ed83925b14b530e99559267c5c22678a7f53583b6546499f170881b0efaa851fac6de1e1473302daa9519cd7161779719170c5c21e08f523da87b63d887321fa881a1e186721b786067359616211c3a655746739e0878617087823d48f6a1ed8f623f886de181867240783a688d85de55746731e09616177a236406883619c9695206cf6a55883a658d47eb1cc8f6a2e687ea58d83be1db94dd1facf6a3d88b9a6a586061cc85c21e08f521ed87ea0ef8812735a43e53647eb3da8f622e69a96181873217087823d487b65858812735473320683721cc87e9206cf6a0ed83921cc96d51fac3aa2e68f6a0ed95221dbc81290f4487121a0d51ccc5c21e08f523da87b63d88b9a1cc9a9618183aa0ed8812735a43e547474792983311ccc5c23d48f6a1ed87860ed9ec21b787823d88f6a18196ce73585de3f8a23640688365bd8673173a18d17cccc222f45c317085f219c468f9038c9a65a467b026a9ad19ccf5217ec3b60e496f917cc5c217c8f523da83b65f945f317083b63da8f622e69a961818f520fd87b617c85de5f045f32e69a963d497c21f2881288845c33da8f520fd87b63d88b9a58f85c2181961e1f285de8888fe288d85f255f85fa5a6464f44f915517ec8360ef8bf60f0a18e53ea226513823a87345f33d4a871170e37e3d4a87255f448711f9f990fec30206d83890fdc7562d4439f1e3876257743672a1aa4d0a0c7da94ba46d059cd4a57040ff1fea5ad035ceaa8ce9b39005c0d617c801616580fe3cca7d903fcf32a9e4017185801603f8e6a0a0839e0fd90be441821617040d7035883620b9af5035c61600580fe39a82820e783f643391ee41685f246087aa12185fa0358dee3819b5d035c5f20a0839e185801603f8e6a0fd90ce41680d6007918247b87aa12185fa2e28af63fa90be44190ca0f8859629e83fa39889e619c998e19e89521939b26170820e059836662d467b46088220f884a62a08a7e19e9b624919b26323a92d19eca8229f868d19cca8229f8c7a19c867a3588d6a3428f7e6da868f322a92d19eca7a254896a1939b2919ccc7a29e8d0e09f9be235789523df864e19e9b2d193cc8e41e45fb29e9b6e6d98c7a3768d0e09f8d626cc89522598c8e41e9b45121cb8a2bd8fea1658e5a1219b5a6db8c6e912448716583fa381a7d90fed73e40197410e7c0fe17c839e675828200599e6) (ReplayFast.packedGroup 6 0x6548b460bb9786aa081b649987c60de83360d197ce5df995a0cc93925e293b24eea4a5656ca8a0b383220268242171853645b87ae217577f5ea93fe50197c65ce829292985de281915a449824219085c60fb977d5f3c7c665497925fa93c64f297ae5c682929298ef628191564569bba42a82422ec85c615497d645ba8fa9ac97cd654c75e1df9791520c7da1f494812fed2a2654877e914994e2fe59534a886de4a8a4526539ec216883b60e496c65b396fe0a48ef61f696b628191564569bba46c8bb23f696ee35b81bea3ea8225b99c325b7594f1b892a364c92a21d783aa0ed95214a8c78664c85a20ea92a2652ea8250552a30ed9522553951e1f292a245059372f5a37164cd8b25054ac32b0aa3d21cc992265887295b467364c86de64c85a219c9936651c3b20ed94b9650c34e1fea61964dc3b20ed94be1b8947a014948564cc672505578b43a8a05541c7ca281467364c9506168845665086720ed97e61b786e25f0878f99697a519cd942168845664c95060ed878e651833a1f487961b7993619c86e25e246731f48f4663d92ae4afa49e45a870a28186e219c59471b8979201486de5eb594316899420ed985d650c5a2115993254183b65fa985a0ce8f4a1b897aa5ce85b619386de5f1593354185a211583aa0ed9526552954655395221f48796546993264ec6da54759331f483b60ea98f64a8d2a24af592f201aa09541c5a254186de64b528b4238191446c11e3cc92891e5d0061e38bbe3a8911a1e5592f54183920ed992e91485f964bd92e914993164dc6e25e859335b380521b896c564be4525bf55070e483b60eaa4c254144579d884564079006616592b1e98fb1648c2ee0de8b723eb590720498d699a804654c58d72048fce0768b120e158c32da8d313fccff63fc8b12a7a58bf200834e1d3527f7d188367c045a3168927e62ec6e23b9c5c2a534c533148a8a30c8ee60f883da14898b9262c98a0cc538b0ed83924e258bb0f883da12e916d43dc6de0118b4640b8efe2fb8d023ca90f693d8a82180803e0baa5d962bc292191527f49f85a1629c3aa552527f647878536ecdc20119cdd235e44e96845a30ed88d61688dba7b0927220498ae43687b61b783b249fa66a52294861809cd55bdc5be16d946d235c3b623585a261495130e496f5448c77e0e74ac32e38379191c5de8d786464488ac62b09511628c6de5b34dbb1b885a136bc23e26448d716898a662e83b60e498521b885c29688dc201193aa1548dae36e86de4c08b463bf938a5b596ce5b196ee0a485de62f98a28768f3e63096de235a4d65b958c32d1811e33fa9be3d98c5962fdf1a332a1a562ec5a2614902662e878e17e58bb0ed98a616886de409985217e83923ff96ce62e96d60ce8f4a1b8864e5b158bb0e4985240985fa2d18efe2fba9523d88dc21b896c60a48ea23c98f325ad98ba171a4ce1f083ee7d094c280e58bb6a4a2065d980d271c847282c58a716d85a261483b60e496b5168d4161e185a20ed83aa49c98a5168c3b61e183aaaa0954662c85a249c9549276c1ba27652a345a8a0654345a33de951e54887ca1d7833a3bf8bbe29d88123f3953e4a89536168835e77b87ba171a82e77045a306d87ca4c293120e183825dcaa6e54b89fe62e85c693b950e33685a162ec2429c7950e16d9f0562ce4c21e1529706e929534bc9fe34b57035c098a1549c75e1e3952562bc77e1e397a5629d54640695495c0d0224079701628d6fa40696f5388ca1a3884e1f3528e1d4a7cdc2a54525707181d201743fb200a6750c1c3020fe81b60c1aa6e49545a3a258d4e168929d627ca4a9f8589b06fa3be16258978e48a65193c7ca1d585de1938839624c11ea2c588b0ef94ed193c64e1c2588340ca5bd61de52a6e75873295a50d0d5c9420d581a6a4953f31e993f149be3d249b586761585d2a228716a1957ff29597fd615e88a903a8a1608c9e2011580312985255ffd03283f8e66935893e51857f73bf8ff95fccb0e959566359883b660857ef36888123fc5317047928948ed31648e57df5f797ee80b850675857ef13f850277e57df78ba07213ea2ad5e5e57a04a53178fc869534bcb2e03a93151cbc72e1ca8d2e2e7523b9a7a5e29faa8e5365cd9648e43f71e083f50e7c39e57e875e5e5579f74d9f3e1379ef15e6dcae80f847e8ae578f782a2c6137a1555e0d69e40196995ddd0ee3ec576f0ef92f15dacb3a0c892855d9c32ea8c576318fa1a14b4d95a66e862e67a4ad719c8ad617792d15d5de4218b9de55d3e6363ec574302c8caa997572b3d78749139c85213957272da8b7205644bf12fa15613b9db512fc4c212f9e09274c84e21489d2011572322896dd5bacd2a3ee56e32b9aa915aec6829a856af396856248644e7213832601144e31399c8213884ee75c44e7782a03e139a1c12f8cda601198b12edcbe22ed55d3574846e11a9ba1574db861209d85573db8e75e847277355c784895c657384c297b55cf571a15213b9da9)) (q (ReplayFast.packedGroup 6 0x29e8b46a5487fe3d880d216882f22c58642a34a68a273811e95346430ed83925ad96fa5b1877e544a4ce1f0841a35383ee80c42f30ba82f29a2805e46584aea4487c1168cdc25bb938e3b48d6e2d182b21688ab65b9885621f972246643f31b786420bb8bf21b88a7a2d183b619ca6f6499a4c265482de0fc8bc658693b25eb97164038f4e16d883a5d791560d19bba0178fd2aaa8eea22e97b50fcc3b619086e219ca4c20b782ee9bd8e966548fc60fc97a25f885de9968d163ff975e3b28b9aa5743f30ed99520bb92660fc975e06d8b960d18ea50fcd00e0fca65a5c44ea74038ef64f1971a4f2805e28191566ee8bb23f697d635ba7e519cc3b60ec948652d947a403a65a9149489190c6de0bb86e22d183b60ec86725ea97c661694064ff94be5ce877e540a6f649985b61f1a4c25fa8e965d781b61778b9a0d1a4a60cc827a3458eca1908ffe648464320e9156456913244986a6190842e1189c1e3cc9c8d345d03611587b688d46731b890da19c98523454e971b88b46181a946a6f8cca30a811e3a3e91a4aa4d170ed83b252194b651e948a6518d165bd864f0ce8f4a19349af61196f251089ae5cb97ba614984e0fca4c25f64b5f0ed83aa1e19416550aa821e195460ed83aa5478b5e553950e3a383f31f6900e0fc4e8f4e495212d7c3aa0ed878650586e64c4930a06d88126418382009802a2dc8b5d384e1ca384a2de37ba2e5388ceca409a971345d4ba40694b527ac9ea9544c53929a8e9312c8165b2a28117fc5fe2fecdbaa54497325c981640198492f2c7fa07697f2275478f1e397e52efcbca3bb4b5f2cd8ed65ef479716fa84d19cc6721e54a9f3c28db92a3c2a60ac81cd26bc6de5504973605984d1e5d0263d48efe2fc8a7a2cd8bd23b2a45e9c6a6c63ed8f3e5c2867623b82ee1e5495b21787b1221cd4a38847971708c4a1b947670f783e216046733b290263d4a4d5192ca52a5545a32218ed24e743f31d797890c9cb1e27a89ad0b9c0469a241430fc83260b9814219c85a20e486de19288165b283b65b196d65b3829299685de7b08836173a1923329f05192c6de9de87662ef85fa40c83b67b096c60a4877e1e58e8a3ca895a192912e4738a9e2c796de229ca5a17388a5256c77e7b083ea0fba4ce1e985d22a3851e0c896ad1e5d6ce3bd814a3d7903264aa4d645b96e625696de340a5322c28795256c16e0a48bbe70c885a46f91ca4749bba46890b21e48b562d689723f789e635b85ce93247970478a5aa9947671b783b65b1814a1e543f31b882e50dbca0e94043270e485a205083b65bf42e70508785052c7da1f796cd050c672168814a0c983b205042df1f687d25eb41431b88766914895a1b783b65208be62ef8a7698992e252192ea51e9952522946e44491360a4a5160ce8f4e0b782e619191464528ea63a5912a44e90ae2d786421a9836e34581420fc84368f04a9b2f888529808045256e4521b882ee40c81b617384e60de8b722e6895a1eb997d256d0323eb8ec63ae8f2a314a97d255c16e52747671b890320ed977d0c9c14a19c85a20c9895a0ed83b24488bbe29d8bfa61797e64fe97a64fd94ba2f9833a3d387d20a486de5f0876644d91464528ac649e90ae2d78a9a61c836e25598292fed1222fe8e8e1f487964eb93a694494793a3d48a5e4aa8201497ad2fecbbe5ea97ea52f82923a8aa8219197c52b0c2ee2fc81c64958ac2017495b1b881490c9e452052428f8a7a02a119a0d1052c672168814a25683b665283aa548875e2ef951e3a383aa0a38bfa505951e3bd8be640c85ce0c991db340a8610c9d5364c2931240c81b60c98e9b3eb8adb40c8b9a3d5837a4a08aee2c48f3d0c9c5ce06d952e98c8b6a2dc837a0b58b0e2b6832654f4bfb0ea9522652875e2ef951e2fe8e8f3a28ece62b95192fed0329358b9283f9415256c67205292122564a8f1e985d249f495b1b990323b387a23ec48a740c8d02399414b1689392052828e0ea83b6552951a54887d21e5414b4e48672168814a0ea83b664e428f0ea8bf9052cbbe29d83aa50583b654998a6548954e3d18eee40198f60ce87d22f98ef64ab92b24af91de42aa49e4a4916aa85870e4bf85e20528d126298e9a3a395220ce93064c395262ef8a7606d85ce256836e0a38a8e22990f212484c620e48a7411a3a60b988a6476495b256824e29595352fec3b655346732fe867216898fe544994e5518ffe2ef82ee4a890125e882921dfa4525f883b252d81b6aa0837a5f39619653c6e255158ff0ec85a22fe98fe54486e24a8a4520ed94b65f897a2aa0a65a58655130ed951163fcbfa551c3aa0ed95454e4e4c250552a30ed98592fec3b219c85a22fe8ffe40390224e492a25dfcbbe52f97aa0a4877e5df98fe5fa97aa0bbaa8206d97c60de97cf2e686463a299215dfe45263f52a340390224a853931b892a30ea954d2fed2a219c85a22fe994e0ed83924e4948a51e94be4eee65a1b794854e4d3925b196d65bfa65a6285393) (ReplayFast.packedGroup 6 0x43495ca44a8d75434d0d272b51131468aae0f191122968a4608e969659d9e9291895760dda2824c085525a78d728b35113782966644ba2a9146de0a5998aae444912e8aa823e870851a44d95c9146caae599912e8aa823e078851a0f1511378290c644495ca44ca1c244dc4f68b151335939666569912e8aa8e4e8ae979a8fca9cd44bc9668b151134449e09431de0a5998aae0f1969643195ca354a2c5431dcae01981e2431512b15b8e61449c30e7d151232598e0a59a511372b80662ab81e243183c52abde0a2aba1c20859445146c49e431851a01fa7328a650d301990c712d86ea127a15604f848a8fd81713bae2c614b896a2c74aaf2ab8ee942dc1ea7a450b308694392abc5ca2ab50af259896a8aa8bbf240a2992abd69659994463ba8a228aa8a6e2ab89028a68bbe5994aaf59996962888aae8aa50ab151a0e52abd5a659983c68b18d869198bd22ab9e0a8b1896a14aa59a8a64aaf142979a78288fe2ab4fe73c780d12f0c9662f04fdf8a6896a0829439364c56e7a44c4b04e81e605c4bc308494392c7e3f28a647cf2c791891c3c8123688ff10f1c7ce36481b658d8d921f39e9231285ce870aa8258582de5a791424ad91ae4ac913a4aba49e3bd8f4e3da81e25998dca569859a57283c653c86e60b6a97a1ac969a6c4846a1178bc24a6a2ba72ba03e3a2a6ea3408f3a19fa29a2ad964e21696850f1c1e24d8936a0dc830a5d7a4fe09483c60cd964e59d90b61c3a5b28f48fc1364d4463f78d928704fdf3ba85ca3124fd31b79415274ce6e2744f6b7eb96421f696013d9c4b61754f638a68bbf2ef9e09312c7ce31296365a5aa8258587ca8a088125a78ea75e295a5312d69631296361f395a663581da5a79cea1f4978a5854d6b284949d312ca668aa94aa3a947cf55d87ce35a8c4a3b986e2a1b4ed30879e091f3c7ce1e14eb355a95662169571123c48e2e747cf3b4963655d87ce3ac4ed33b49696969a416154a1c23bbc5b65694eeb5729666511816a7824ed3361a2c53ace2821b788153a9d49e299981a282a2a93a6c7d25174e972f0a93936cc7de1f397d1364c21678241673538165361d69aa16966535ec5668a04d178fda759162c46a7ed4583128858a6a98581333c99609189429294cb7174a881251c94636c4c533b282c5306c5028854c0b71781e679b40ff0d380fd301c0863ac49579bda89d058c1622554bc729e9a569c88b152efc96a8b14b5f174a88d2d6c7da2ec4acb48790e52a6c9ee2b249d302193cd193cf4e193494b27489492a3c2f294343f70fd839d27acc6243149cf51f84f675149af31aa43922ec23a90c46cb2be86c921fd38a9e442f321382f11ffcf6a62f47e319993e11e4c06e3f9478f25a8ccd1dfcefa3d9475f01ca3651d1cc6e6fe470b9698d863648d9e01190ed1a4c7e280646773088cb519cd02e93d464f1f9a3c9190c1468e645fb037a3a9168c3e2a9544e743486928e743f307b9bc10edc81205243b3172a85d040cd72040928d0e4e3fe0ce435324d89e90cec2ee49987450bccc2e3138a990b7c81236881b63fc42d72138852608414b306a491050c14a0e483b605082de0bc96f20e483b60d496d61b896c63b996fe7b085ce62887d23d3833a1df869e8f29136177881620d82d6864a6f63a543530ed83920ea96fa0d498a10eaceca2f490323d78fad0d4c3b60e4938a1b896c61df8ee65bf87da1a79ec2173900663d8bbe4ac92b64af947644e91ae45a883a5ad859a933849e0d48da693781be161a7ba9c143531b88e8a0ea8ef62d196ee0ec82a60d4a54e09d8ab6a4680de04785da21596e65b786ae2b188d90ecc6e23a283aa127869e1738b460ec8b62a19a3550ecc6e25bb938e9bda68a173a4fe5b783b229e8b46a07803a31443b312785ce16085866198d6e96c96e50eac5ce2d1a85e903831a2ad42f30ed83b20bc86e20ed83b291483aa0fc947a52293ba0ec83b60fc92ee4b983aa3ff90066518eca9178bd22a38e990fcc3b60bbaa82499a6f617381b65d784e60d183f24ec8c510fce4521b882ee9bd85ce5d78b722e685a21edaa823a583b20ed83aa65483f21e397e65e9883694645a33b290323eb43f35d78b7206d85ce2d18bbe3a28c0a8ee43ab64793fe52f940694442f34fb93e694494410b7c3b60ea930a05095425058786052aa8254782de552a45e475867630142df0ed83aa1e1814a647954e4e495223d3875e0ce9416aa082de54781b617393064c3814240198f62efa65a4ab92b6927929246b870e1c292fe34485e631c8eae49d91e60938a562968a4a54d952e54f8d7a96c414b05083920ed83b20ea8b5e26b86de0ed83921b883f25b1877e7b095125b382f25bf814a4038ef699696d65ad8a06455915a6ee90aa63d95863f68bb217e8b5a35b96ee3b2a45e2f4a8fa09e96e68dd87921e9a4cd0bcc3b60e486e20fc96c65b3951238896fa5c096b616d82f219396d50bcc3b60e483f21b88e225be85c23bf8bee4e3938a7b09512))))) (q (q (q (ReplayFast.packedGroup 6 0x8f4a3e2416914e09fe4baa808d91059c3229b940ef0599cae8708012254a2c6782806613d820e061907641c907e48a90668f4905a601a15603ba2aa2648e0a0288bfe09f83c68ae8c62120a75d0f1de0a13d80660048952083818641c9076419a3d2601a1560288c9e158a0e602c846a03d88c28fba9ae0cbe812963427f8aaa2c68b3a9fe31ca99a8b440ef25484f609fa2ce420820e019856e7a480ae04e8562839846a03b839a064427fa8089ea31d8c728aea29a8b480a223fa7ea3b5a5b5066e9ce4e8a8ee465416772ba1c2004895280f806e11d9e0a138820e06190768f18746059a739065c3be53a41678ae8c823caa2d1004e2c678281668aa89660048196066811e41e419b065819a004a2c678281668aa896609f83c68fc96468a68a26231966a8ae85d29e5419b004a2c678281668aa896609f83c680f85025708196174966a41e8a260479645065e2c678281668aa896642c40138b19e0a059a2aa259827e72b8bc206583fe004a2ba2488dfa59a85d28f3401372b81960ff88c2059a2aa782a2c625983c6004a29a90386e241240133248212019896631d91be451875e12d8012461842241b809a44980f1065e2c678281668aa896609f83c60f296462899669059c27e782a2c6065823e474a2ba318819a80f80929cca29a25a943a0c788c21e391ca20884b6137922e9e3a15632685323eca0e659b8caa0598cdd0c7c12602e90b5066c27e06591d28ae9e0a8b1850206688c242b8902472a299066d1d28ae823e6bd9afa44a8dca390a2ce066846604ba0e60cb831e03085ee116854673a9ec1066cca631884caa89419709f9e0a8b19cae019819a10081e208e9e9204e81968ae90d28a68c9e966a3ce903a8122a284b61859f46312830e41d909a0a84197782827e100823a7a4813a078a2c606588c223fa29a2c7cc76991419709f8e4e100823a7a4819a782a2c68fc8a5e8a689a225a8195272c8fe8fc44030669e0a72b806609fa2c61009e9207992ce50e896a8a6a3ce90384b6142867e1948c4a8559f4688d9072097a8f5100dcae09f84028ae89ca11c90a92abc4b610849cb0f187930f09421100dcae09f9e0a8b183c63938aae23f8fdd066de0a72b806609fa2c60f1a03e14083fe4318aae29781e208e89a27a480ae04e8c4a41c908206643ff09f9e0a8b188c21e483fe8a6427f782a2c60f1a1c213d827e8aa89664488e6239984029baa29a31d91a227e8da65974403782a2c6870827e8aa89664488e621009cae092857a839846a566427f1009e0a8b1a1c213d89ca72b82367a48b1e9cca29a01f8c7625a918a92e95c241d907e149a406416827e8b38ed28ae86aa158a0e53b4ce3244c4b1f10089ca72b82367a49e0a8b1a1c213da03e14b807a570a4ba25a90768a6a3c69ba87468ae49cb27984020789e0a8b1a1c20f18ed227288c2296916e8a688fe8ae8dfe47749cb782a2c62728b1d3b4de0a01981e28b1a1c213da03e11daa26432a3e241a817200491d5100e1c2782a2c6100a2aa3b4896650e44033ba9cae8709e0a8b191e614ba7328a6918a1008a6d479ceea72b9e0a8b1a1c213d942657081ee25a90ae7a4a29a29b8a629baa6a53bade0a8b1a1c213d80660838bc250e94268aa896a3ba85268a688c223fa2ba37f8c621209742512a0e61588e59477c48256a51d70ef80ed474ce4e2459129146c51a473ca1e5fe5197373a75522ec13e3449f4635880768fa479372b8066230a03e1408792870820e11d9352432a3e241a817200480f51e4e03e1409cae01988c2465a2aa23fa2ba5e68792432a3e23129e9222ea2ce373a681465e03e1408c7a72b80666bd9afa084896644b81868b390768f19d5a5e6846232ca0e61b28f1e23b518b23090ae31d878e13d916e20891a246581ee490a2aa04f9e92462a155472c78e208924231d919627a813a8b388ba7a4519b04e919946fc78e208924231d9196a7f813e04e8d938b38d9285551a301f821e258a5ea061519b07c9111465c07ea928861462c91615ba2ba27aa2cd45bc07e13d896a1e3a3da061514b0828185451c212258a73d0ffe03e72b807e25a878e14083fe461846241fa0e631285467a4513708d8125100e2c631da1c213d807e29884027a4a4ba41f905a09f8da68b34403024840144cccb246349cb8aa806608384f631d896a061907641c907e8f5908241693a209fa2ba8b38e3229789a22729e9202b813a066451b1468a1a5265113231911144bc1868f9a9fd44ac23e29b51132588c6a9cf50c73729cae0f2a2aa3938e42431a2cd434cc6225aaa41431e2ba3298c6272b90c68a6a3f280f979a14084ca4d450c73298c62233a962208922e33743cb08489660f285ce52443cb2598212372806623488ca8aea29a38da3f28b3a03e343850231e83c9065c13a72b80ae07880660f1817641c90820e981952abca6e8aa8212259851b5288a2652443c75999e0a14683c642ba2c50f1c51a7828aae07883c644490c6296824a) (ReplayFast.packedGroup 5 0x4119246097a2d2196a23513ac27e138e2c680f832f1409e09066dcae066a29909fe2ce8b180ee00489520cba2ba27a923648fa3d28f5827e1389cae13aa1569d6813e78244eb942850a3268c9e8b4a29a49194c27d144e38b3801225489ea490a3e248da426138920683944e303b801225485328559e0a04f8066060427f8b3801225489ea490a3e280f827e8559e0a10fc07a906427f004895227a923e8f1a03e09fa0e6119aa26782432f8b1a2ce03b8012254832e3249e0a10f9caea6ca50a855813e9d690fa8f8818205f807601f81e27d1a29aa03a7162438bce92d812d10fc0ee782a2ce0048952019843e3248d0e14c850a83984224a9a3ce0f38cae026a29a7d1884231d8682194a2d2132e2364918e6e97e432f8b18012254a03e782807a0cb843fa94a155100c1820f2cfca41c432f80f801203ba2ce8b1832e72b9e0a01e895214ca0e614e9e9204e8d82060a2aa41d823e245a3c604b8f2a0c8a2d27c79f450cbe03e31ea2ce03b806e782832e839854609f9e92855948e312432f01b801225484629ce90ca8f8914909fc53203b416704f8d1606040ef8708012254a2c60cba2ba37f8c6203ba2aa3999e0a13d821e09fa2ce059a0e611b95a909fcc6227a912e49080068f8817d059e2c6870857a7a485628558d7609f40ef8b1832e8ae8c628708dfe05980ee004895278284f613284028b3843e839846e32a83ca855856e7a481ee6c4443f0309aa61b7993d100e2c600480ee059832e78284ca87084f68ae8dfe2548d0e32989ea48d9242909a3d247aa3e2100a0e611b86aaa7b843e35f9e9285587da35e4403024801225480c210081267a481e204e817d132c0ee870918a2ef44073268be10cbc16603b8012324a9b210183fe264832e9c5440705980eea6c8c9202480126bd9afa8b3840639889929c5890e34186769c7a58d101e2c68709e0a03b81669e584b6024801225489161009e9204e81ee05f907e4169842a808c728b4440302e91350ffc9163b443cb344a60ea7c43c72308125059e2c687081668aa8e0a80f84ea31e80122549e0a087807a061912e41d907e8b3a3c6416aa26358845e34483c6839427f344a3a26f741678b1a1c280f80122549e0a09fa0e6059a2ba37f847a6f88d0e344a2ce0f1c562855427f01ea1c213a8c7a0048952117940a42e90ca433a3d28f8905a601827d059c0ee245a03e01ea1c213a8c7a0048952030a7ba1b186ba8a0a236059a9d210190ba43290ce)) (q (ReplayFast.packedGroup 3 0xff80ee066853e85584de04f8012254806610043cb0049e0a8b1895280f8502138a15604f83ca10f44e303b853e06643ff72b83fe2438991060c13e1378181132c19a15280ed108c6da5ac427f10fa64a9cd419b8b380ee004a2c609f819a10884b68b18d0e25484e29e59aca9e385328f3a2ba3178c9a839a29a329a2d20f3884253086521329f45066c27e12da2ce8b184ea066842385584de782419b72ba2c603b8012254853283984228ae8c6211ca3ce066442303b853283980b20f380122548c924a99e0a108a3ce019809a8a69f46210853a7a481e604e817641da3d6) (ReplayFast.packedGroup 2 0x327a3ce942a81212d88ba855418306680ee1009cae0f28092004a2c6782895208f855614f9e92855813a137a7b643ea3e2060817e01f8bbe0c744030ffa2ba132a0e60049e0a01989521009e9204e81e605d90769019205100c0ee15581990ffe2c606680ee0048e3632c9e0a0f2918e))) (ReplayFast.packedGroup 0 0x4c0ee00489528b183fe8ae8c6278283ca1009cae060a2aa2648dfa)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,27952979976),(3,4367592538999445154),(4,17617452562460),(5,14524141822477),(7,55399466),(8,7172055114212445188),(17,105667),(20,8744173071925),(32,5388982192421737476),(41,7508385767961233),(49,4439367835568378503),(50,30917873295),(52,4439649723683007655),(53,14527778298381),(62,5857215542374697988),(63,3501383942355362948),(64,605636317347709594145328),(75,26883465353),(76,17626476176031),(77,4510227164474201242),(80,29),(82,9024753373904034),(88,7187520407484941),(89,2002275276266936836),(99,20438913609),(101,14176638770204),(108,14321487258247),(113,27824827531),(114,7296518382493316),(115,6836922119429764),(117,45113873),(137,27963433481),(148,2226568479258061910673),(150,14317711826952),(154,14592735267477),(157,12252775786643),(159,923707849044886042637),(160,4512343793888816),(163,2143575933531698788393),(165,4973807084423358980),(166,4974933056136686084),(170,3843905110712587398),(174,2254617815286635663541),(176,8599512944793685),(177,28501422229),(180,26267915427387),(181,62490254),(183,17626474823313),(185,7259132839403140),(188,32397673631),(189,17626207205531),(190,41756302),(193,1894419000505125125777),(197,2272955696431133692548),(201,2996110820121608),(203,4618309491118594597),(206,1995748864086720455825),(212,22962928652814),(213,27563729547),(216,10492233063878159),(217,28368791731),(219,3027142944476187890246),(222,21381065870),(223,25543128214),(224,25543128206),(225,25543126158),(226,13078081645710),(227,114357),(228,1995749427243638925457),(231,17342319852084),(234,34020371131),(235,2272956330990003364495),(236,32395582116),(237,9024753373889695),(241,9914027673673),(252,2363746079900447283720),(253,33871718461),(254,34274623118),(257,8636833684343458),(261,14315832778760),(262,24204364420),(263,30648916133),(264,31320264326),(265,30648912516),(266,16655527532197),(270,20210784423430),(272,3947870597958150),(273,10351222039006729),(274,20217230544390),(277,34157486209),(278,30917873286),(289,2143214871364120891942),(290,20486200251914),(291,1182763120097561391229107),(292,20492642702858),(293,10492234943190538),(294,20492646372874),(300,16105367230090),(302,23666968621),(303,9020141366960685),(313,14664815966901),(326,8458294955917905),(348,29970737288),(352,3429151390406612614),(354,2364179410627099641865),(360,13354571472516),(363,12109814716945),(368,66975412),(378,1024516245873188146180),(379,8142874722520726),(380,16451656322694),(381,27297350968853),(382,4186670233060135433),(383,4602343773654837922),(384,12806297577106),(385,16655125670067),(386,16654588274322),(387,16655125145234),(388,16655125669522),(400,1838984329988415503),(401,1071571475740755782164),(402,8142460926920849),(403,2310315555570870810),(405,32528492181),(407,13012050987653),(408,32932980379),(410,16861283309733),(411,32932193941),(412,4602273197143450786),(413,4205497726623100036),(414,31320001173),(418,25412323989),(419,8883330576640165),(420,1127379202644571864598),(421,7755433906367141),(425,21311373730854),(426,20217631886863),(434,30928359063),(435,33200629415),(447,2364612604068494342203),(448,11052161512006698),(449,66976443),(450,17557488001698),(451,17626474823310),(459,2051559162755627185835),(460,3947878651285007),(462,13081982624938),(463,529828845200978394488836),(471,22279761463817),(473,25547589262),(475,13763663172230),(477,1535776258602712896903684),(479,34022745778),(481,81048),(483,22279759104525),(484,19352801308),(485,32237445649),(486,10492441101620749),(492,45154860),(495,16861283575442),(499,1625929723878000857622),(504,25011505813),(506,93854),(508,25146769038),(509,34288006839),(511,17548612031647),(518,47212569),(527,99933),(529,12528176622620),(535,25277581357),(536,11406618723912196),(537,11406619797654020),(538,1145719587595170646532),(540,2236207099459114730658),(542,34017225417),(543,83614),(544,60140237),(545,3396511158398372583984),(546,4620356245875953861),(547,14595962014340),(548,15695473642116),(549,15696547383940),(550,1921456566119264700936),(553,34020364945),(559,15833181032070),(565,4620674419475448994),(566,5911824375046506504),(568,558200063828146558086152),(571,4439755275991616150),(577,3753198619806949412),(580,4439755275993715350),(584,15970888681608),(587,6838846670838916),(593,33616141994),(594,4294759441364491396),(595,16451657373322),(597,1007656318752479142023302),(598,12942391724161),(603,1797563733255189152696380),(604,17488625599060),(605,5984763572326273548),(607,25279158947),(610,1021961967539121978681489),(612,54631108),(615,24199113355),(618,11759152459977801),(619,11406963394220548),(620,2310319202811289102),(621,17555458440846),(622,11759150042745870),(624,2273262788112292355734),(626,16039743163045),(627,12117487966765),(628,4121528611399189),(629,14321487285390),(630,16383072353937),(631,16383207115918),(632,16383071587470),(641,11267810344335401),(653,14527779408516),(668,22292655802901),(671,24199063576),(675,8493749109600913),(677,11970670339854916),(678,2310319823034555981),(679,8988814572872866),(681,32935873173),(682,34291938975),(683,30644963373),(684,17418832654996),(685,16796599290004),(686,17418832677012),(688,595813447149213152348541572),(690,5318266220830557223),(691,4511792034520653),(693,3357094069209949736),(694,1197078190555085140475534),(696,11496591528580),(703,8178121091125289),(711,1966107457730124298),(724,47266868),(726,13449173378833975),(727,16588953952904),(736,15347303340580),(748,13449173378833982),(749,14680278366460442),(753,1163919770885736698555527),(754,14321487279775),(759,12393708111573072),(760,16662522611874),(766,8988952414484130),(768,4620674075600714914),(769,1081100529051486138389),(770,1737169482601117786637),(772,24199113351),(773,20487408211466),(774,4617887270462310925),(775,7173748923172946978),(781,4620674419600751778),(788,17418958221461),(802,12117622989448),(808,6626779440677436),(813,16588953952910),(814,6202225919533582),(818,12806297577109),(819,1040842787403603498312334),(826,9432784885258762),(839,1201699009592222800256154),(840,1921998404075052634672),(842,17273598334602),(843,11548249968366105),(845,1894364531653877769),(848,7330053745582125),(854,4511584128113225),(855,9021511193108497),(857,1145665436783329171469),(858,3680011623722160656),(861,4618312797858592813),(865,8882981849841692),(869,16592452526734),(871,34291966671),(875,14113845879433),(876,8950874268270111),(878,17556010027170),(879,15902035250318),(900,4620075867450696254),(903,3396511158398374418992),(904,66976469),(907,28643008205),(910,3699312110344713),(922,9023170124243468),(924,17556413734078),(929,17212950832818),(931,4403550145197713540),(933,6849983777409636924),(934,3356247166220516368),(937,605636317064995111988764),(938,34011716298),(940,3826243861036153884),(941,4370911999584277),(950,8918856801299132),(953,66970292),(955,15191794204),(956,9018903611103277),(962,34289608370),(984,9020693538708028),(985,32258727981),(986,17479759330844),(987,8847113526539938),(988,1201699009486669683989658),(992,32265789516),(993,27432884296),(995,5931248489339068464),(1004,34426185916),(1008,20493313791503),(1011,34290114207),(1012,93840),(1013,13449243308645438),(1014,13449243307596862),(1016,8458285418062412),(1017,4205462543059741863),(1018,17626477227246),(1019,17626477227198),(1020,9024754715016846),(1021,17626476174526),(1022,17557085609150),(1038,7009925527627107332),(1039,12886359923020351),(1040,7081983121665035268),(1041,7154040715702963204),(1043,7732335187937758230),(1044,7298155903778819076),(1045,204661),(1046,208749),(1047,12990603201387078),(1050,207625),(1054,27420301340),(1056,199439),(1059,207631),(1060,10381453501928454),(1062,203541),(1063,204565),(1064,12674084645129765),(1065,215833),(1071,201509),(1072,5316783586016496644),(1078,34274623129),(1079,13378805574973493),(1082,22076165223991),(1083,8918513877615778),(1085,1206430491254081044169881),(1088,1034856863838970322959),(1089,17548748612767),(1090,41496720),(1091,199475),(1092,1894366523040995850),(1093,23123247660),(1094,17688741360273),(1100,16524813635749),(1102,215863),(1103,13079560617005),(1104,26268053304887),(1105,923798907984941421577),(1108,10529006993068607),(1114,222017),(1117,7225763712521),(1118,7755433902168229),(1120,2337338838533113451652),(1121,208709),(1124,4402949244878872597),(1126,3699934615313933),(1127,213837),(1129,211791),(1131,217935),(1132,213845),(1133,1182753896725522791618731),(1136,310085905487173550395648532),(1137,2273154701721233337481),(1139,8458294943588881),(1140,16039743152777),(1142,17624585298065),(1144,8916307591383705),(1147,208745),(1152,220001),(1153,39487557129),(1155,2292127782259433527),(1156,49114783),(1157,8527011621721739),(1158,8174891275718697),(1159,7335878853892539431),(1160,34291955900),(1161,7297273896444549),(1164,17418436594352),(1166,7755433908474021),(1169,22280833894933),(1170,7711229236749),(1175,3948149373163021),(1177,21380014731),(1178,217969),(1179,2759754239826828990986),(1180,66976415),(1184,2337917169771341776034),(1185,3970782161138690185),(1186,14251734431699974),(1187,11760322838567497),(1188,213885),(1189,14252498304657),(1191,34290114235),(1193,31320004773),(1200,51196001),(1201,15833180736585),(1204,4402949392941738532),(1205,9466659827618822),(1206,8918166380054672),(1207,25415997093),(1214,3391922261548370492),(1216,67239611),(1221,15970754441873),(1222,4548228627228100756),(1223,66970299),(1228,1145030521620650342810140),(1230,3283766948358286364),(1236,10281332988987913),(1238,1173569987810915810359),(1246,27567425681),(1252,49102488),(1253,153353),(1254,15145852572305),(1256,22279223282185),(1258,34426682548),(1261,34426713278),(1263,12806027040421),(1264,8811238468959898),(1268,9291426235685385),(1269,2365585662922591349296),(1270,4295601049061874729),(1271,4620282292405036565),(1274,17419646114492),(1276,17418830575277),(1280,17614231331373),(1284,14312722932233),(1285,77968),(1286,34426185951),(1296,28491950096),(1304,4566279586922726562),(1305,4582212391654686224),(1306,4617890172271352356),(1308,28501420683),(1309,215881),(1324,8988608281543842),(1328,45173397),(1329,14320675136133),(1345,5769118896031034921),(1346,12114503947796),(1349,8597104265026090),(1354,3176525666048037908),(1356,6838846670840964),(1358,64313509),(1377,26268053337143),(1381,28501420679),(1389,8948671639214108),(1390,6345304732672654),(1391,13766081188486),(1393,25279157293),(1395,4185544329386807820),(1396,8174200024224268),(1414,32260022326),(1429,4547101556921633308),(1432,28507678796),(1442,16521150620188),(1452,31320526470),(1454,9024618215069861),(1455,32932976805),(1456,8811378326978195),(1458,17479759379519),(1460,8954174696112712),(1462,15146913442949),(1464,34423820487),(1466,2365748637763852392074),(1472,17349561877022),(1473,17281662946454),(1475,2898338761752727808538),(1481,29706755211),(1482,8914590545564826),(1488,529875304121149771747844),(1490,16524813650120),(1491,4620600608031853188),(1492,32932973188),(1493,8597233365953036),(1494,21381065873),(1495,21381067409),(1496,2253715536025596480021),(1497,2273100658112838574729),(1498,7755226541011593),(1499,21917385244),(1500,6838846670840452),(1501,4620603775844448418),(1502,620133976649548905773083782),(1504,17488603824156),(1505,25543127697),(1506,1182883429430837669417),(1507,9020141366966317),(1509,7049264363803268),(1511,6626364143720980),(1516,2355930439971834525343),(1527,15968194580525),(1531,17626477224607),(1533,34291178686),(1535,2338025218498879374481),(1536,31590539437),(1543,16860746704530),(1552,64309897),(1556,34267280017),(1557,8493546446346897),(1560,16039736072329),(1564,4348696190426886801),(1565,2365748992358908262562),(1567,8389716693832866),(1568,8918238724710545),(1569,29979920429),(1570,14588955633692),(1572,14114516710033),(1573,4331843912636899470),(1574,2198898680772144748689),(1575,32400839825),(1578,13449243309403679),(1580,49098897),(1582,66970265),(1584,17211874720426),(1589,66952863),(1590,29975140901),(1593,12428896518069310),(1597,51304528439),(1598,24206461151824),(1601,34268069508),(1604,34006194847),(1607,66970271),(1611,48053914),(1612,95896),(1613,17413864523921),(1616,17205151226527),(1621,22280832846357),(1629,26349670917),(1631,34426157211),(1639,34010928324),(1641,32530856627),(1643,21043878585877),(1648,4295603936884478032),(1650,34426157237),(1654,26130208037435),(1662,21231581209),(1666,2291811122908271675),(1670,8987299652668566),(1675,34276720281),(1678,25140472974),(1689,4403689086428172319),(1691,1182631054339324796969),(1693,7444458926604590623),(1699,32928516757),(1701,34273574554),(1705,32125832838),(1711,9021723539210290),(1714,24204364425),(1728,7297240422642094598),(1732,2021310365301481487),(1767,17626208770748),(1774,211839),(1777,4401293662086260232),(1786,17626203261628),(1791,14311925762056),(1794,19334705680),(1798,17416687291012),(1799,4185614698131509797),(1803,4638654459590064316),(1804,23376050819604),(1806,26749511816),(1812,181057),(1818,3396510735979475933744),(1823,14311925769224),(1839,2364612322455541808169),(1840,8670227180917398),(1841,8176261622962696),(1844,2143575159334322085929),(1845,3429362618889694773),(1846,13378874294442555),(1849,13833995626641),(1850,48053902),(1855,2365586928871181183017),(1861,3753197108367465481),(1927,17620154777677),(1967,8597929985124405),(1968,81040),(2020,6363594053566636080),(2027,17479191262748),(2031,12254926890029),(2032,8389851442373180),(2045,8742555643437),(2049,66976463),(2069,14320000879184),(2077,14252096430734),(2091,27836125841),(2113,17626478013599),(2128,13081978108973),(2149,1921674144555460225584),(2163,21381067406),(2165,3898195767496872068),(2166,17557487977634),(2186,7296999017226894),(2226,4403903085052748348),(2237,7191375158485576),(2244,49102486),(2255,9023998781350505),(2258,26488166565),(2259,16654588274325),(2260,6561611423455139883),(2261,16797136956100),(2262,15697218472580),(2264,10915272179083798),(2266,25009635389),(2267,25543124622),(2269,17418834507963),(2270,16383207117454),(2272,27836912273),(2273,4370911592200213),(2274,32936921749),(2275,16039743163012),(2276,4331843775197945998),(2277,4185966406041653301),(2279,32805067465),(2284,17414668774036),(2285,15696548432516),(2286,16797136956052),(2287,27295045803),(2288,276136600307031751799606276),(2291,51730597),(2292,199467),(2293,203589),(2295,32805062804),(2296,207629),(2299,28506688165),(2300,27432946341),(2302,201515),(2303,23932512403),(2304,16796599294612),(2305,203559),(2306,14252096437905),(2307,51734693),(2308,10281058111080964),(2309,66976446),(2311,4974933674745406477),(2312,3838674943876621),(2313,199463),(2317,33746428109),(2319,25543128217),(2320,3898336713567707784),(2324,49102489),(2325,17005177570466),(2326,13484350219510806),(2327,66431636),(2328,49102478),(2330,6838640511356036),(2332,9024618095294652),(2333,12393710260369481),(2334,34013014681),(2335,32400839313),(2336,13483184410630726),(2337,6556824359488132),(2338,8989020060222626),(2339,10947106513543),(2341,1163919969537734050679446),(2342,16862759955090),(2343,213819),(2344,15146920532133),(2345,3500503712831706249),(2346,29581740187),(2347,17419637979317),(2348,64317079),(2349,16797136153241),(2350,4829585862192536068),(2351,6626080277690406),(2352,49102481),(2353,25550470809),(2354,17418436583600),(2356,6836922120737924),(2357,17626208790733),(2360,2253931787644254579248),(2361,17624998465240),(2362,34291966623),(2364,21314999447078),(2366,9024618894555317),(2369,5912387943879447048),(2370,15691842144905),(2375,605636479971047367548990),(2376,14595962014345),(2377,34021144731),(2378,8918925657080994),(2379,26336755742768),(2383,9021509712790093),(2384,25145982616),(2385,4439684908055106198),(2386,13558175830662),(2387,28628559496),(2388,11757088458445326),(2389,3771846210603000457),(2390,11407790846519817),(2394,17350251357876),(2396,3534680502528812543513),(2397,34426682555),(2399,34426680991),(2400,33746426564),(2401,1182883608859946290238),(2402,12392616458780),(2403,28642208404),(2404,2217796243169519673480),(2405,181071),(2406,28507736741),(2407,16383072373902),(2408,34426713326),(2409,66976494),(2410,8918443272538300),(2412,22967089928777),(2414,29582531227),(2415,9023791840977041),(2416,33191962760),(2417,33618519730),(2418,16383207118025),(2419,17556546616507),(2420,4402421487757451276),(2423,4602202692574348450),(2425,14521834166797),(2428,9024618094762641),(2429,15696548432521),(2433,2254040225876890908720),(2434,17626476176062),(2436,4512334934207001),(2437,2365369278208000687145),(2439,20486200251919),(2440,4620604874010220709),(2442,17626204326588),(2443,2365749098051476748450),(2446,12252776573075),(2447,12942928594989),(2448,6908254392179213),(2451,8914728121099418),(2452,1025254872427242722310),(2453,17418833472196),(2454,4512334934207005),(2456,16588417872529),(2457,10915891057026070),(2458,49888915),(2460,15969947823752),(2461,25550470798),(2462,605636407174237379394619),(2463,185125),(2465,32932979365),(2468,8388202041261710),(2469,8493823476189841),(2471,15147331832453),(2472,9024610562562213),(2473,9023791841501327),(2474,12393708110518857),(2475,63267486),(2477,2254473557982238286980),(2479,9019315927931428),(2480,2365583970761425308180),(2481,17626208783061),(2483,32930617509),(2484,3428939450392531495),(2485,28494080651),(2486,3753615057547974157),(2487,20438914697),(2488,28501420681),(2490,31326309001),(2491,25279154221),(2494,1182883430601354145311),(2495,3534861210083680886346),(2496,28360124552),(2497,8495820101737105),(2498,12393711870980176),(2499,12393711870976073),(2500,12393708111568457),(2501,31328406153),(2502,66431684),(2503,26883205769),(2505,2254688814729420373045),(2506,3898195630326878342),(2507,17557085577895),(2508,14389802781321),(2509,10280714513697293),(2512,3842321375579657),(2514,20218434833929),(2516,20218434833935),(2518,20493313791498),(2520,34157429361),(2522,9504111942439942),(2523,4829408358172988420),(2524,10501660),(2525,80936),(2527,41439262),(2531,30646815369),(2533,31317904009),(2534,73759),(2535,14167104066076),(2536,51199004),(2537,3101056443290811899919),(2538,16520780027977),(2539,33872500795),(2541,20493045356042),(2543,51191836),(2547,6633810031202572845),(2549,6697973893879867),(2551,605636534014242895994942),(2553,16383071558791),(2554,32930613892),(2555,2226459900286328967209),(2556,605380804738976608546262148),(2557,27971641489),(2558,17626474052791),(2559,10464725373572),(2560,5047132829430066196),(2561,4620286965348356157),(2562,16655125145237),(2563,64309909),(2564,59853461),(2565,8458639104877199),(2567,4006810749037784198),(2568,16383071298190),(2572,15146924716692),(2573,34291965111),(2574,6697964469775903),(2575,3753903960814033468),(2577,2364612251259747990581),(2578,11267803498699305),(2580,4617888244367908881),(2581,4510297531466984083),(2583,25144941220),(2586,77855),(2591,29582269073),(2594,32400312465),(2596,3753832774567010948),(2598,17626477227249),(2601,32400837777),(2603,3718156499722466332),(2605,4620602260527085700),(2606,25550747299),(2607,9023792646283409),(2608,26862435868),(2609,26205005852),(2610,23257750664),(2613,24204364437),(2614,34011454097),(2615,23660403793),(2616,14592731589266),(2617,8600133716494996),(2619,185157),(2620,28368792755),(2621,7009926146103710212),(2622,31998188177),(2623,9018903611071012),(2625,6849983639568040508),(2626,2364359765720039447053),(2627,14110350187659),(2630,32805067412),(2631,3507191623459506518061),(2632,16383072345223),(2634,13449243309431870),(2636,605507099821734301556745),(2637,28367743155),(2639,57776835),(2640,34006194833),(2641,16861284100275),(2642,8883330574543013),(2644,34290130107),(2646,2253678104809418547208),(2647,17626208790741),(2650,12531150966405),(2651,25543127694),(2655,2365551221281361844898),(2656,10915891057019926),(2659,21053289293333),(2662,64309892),(2663,4830008073718340106),(2664,25146769041),(2666,28367202948),(2667,31320001156),(2668,31320001161),(2669,28507685469),(2671,3897666902407590536),(2673,4331632806402793608),(2674,8178677567555720),(2676,4618312934497517621),(2677,2217796243513519710344),(2678,4617889892538796553),(2679,26268053331003),(2680,22014022679612),(2681,13378805572876348),(2683,5378642594998538279),(2691,11267811954944560),(2692,34426678943),(2696,25140474510),(2698,23795670665),(2699,13012186778249),(2701,21380013195),(2703,4439367835569164935),(2705,12112894108175),(2711,13689750181400079),(2712,17548748608671),(2714,17418830579900),(2715,14114511200901),(2717,17626196965037),(2720,48053905),(2723,4620286977173972626),(2727,20304695940),(2728,16797136160921),(2731,8670639495393941)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32707,get4 s32707 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32707 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x496418777f85463939e8e8a881f21728e4e8f3818626485ce0509439052c1321528132196814a2358e420508bc1052c5ce0528e420b58c62037813215189590b5c1321968c6217580c202483de15182d6202882211545d717584b6052813215085463024c6317285d7175814a1ec8132196a3ce3388d923288eea2339ec215085462fc870e31886ca0e14c63308841e1a08fb23188ca5328c9ca1b89ac9052c65a04c85460b5814a17288d70f78cbe32485460b588d6115a62e94a98c25dd414b1968c9204c85460f787b28f3a796150814a3ba85d639381862648ed252790125294c0b7129c9e3289ca67248d12454457b15e8c093fbe14a9b69df53f8c3c242a4f7f2308a6d3badb921379c49256c95a3834ed33b49df60799e853b4c21207f9d0d383c142512413304c8183050818102fc0be0314deb024a7e913acf1e3ceaa9e47184e9370e63a92949eb02c89e9337e3d6491413304c8011256c95a74381f66e448233378fb105bc82205b8ed1251cb6e90d48f73bfa5a21548fed0a3cb6e96041330a388f604c87460a3c28e0f681323ec8c9a3b38c829a8a40e109850a00d80921718945345c14253d49473458a6638390ee94a8945345cf2a37a81863e0428f04c828e1d188f7050882b40690225a6474705084e10a3c1321d1828e05095a640895a90a3cfb20a38bd63ee8b923aa823e412428f3ec8eca3ca848608f8d1637a8fe20a347473ec865a0f881321758eea129853a1d1853e0b588f63b28ec65dda45620a48f72f59b9e2e48eaa26689020258f7e049482b23d814220a48f729b91d223d8cd120acdc2345966904cc13220a85ce14d853a14f8ff27b0482b20a8fc9368cb7296e482b04c8fb220a850a5ae4d170618d166faa5f520ac1321728829345cda292f8d16118a0322599d51345dca22599b9120ac7b214d882a3454e570bb838904cc5ce172865a0f69ec20bc90c615385560768132024a66a073413319683da7b082f28f390b63f297ee04c83b62db8b922ba8b0a324899a2498a6239550b742d8659431dec21c3865a3f290b75ae8fb142cc14256a50af1b8878542ac1425a5504b3ca84853bac746121904a3c78f2a15385563ec8ff611547473f790663ba8745419e5a6154a415412c4863c78f2a3ec84567b088123fb90072e683813f9c6e25054fdf0508d0d004c1420044fcb05088693dfca6aa488a6d3bad01a40897353b4d836609900260c4e637129ca21379b91390cdde38de2ae374a2b1377cdde37da2bd383ca6e33da9c5368cda27264e0328ba2f537acdea8a88df68a74deb3808e0e8ab4dc3370a2a6374a2a1370cdea380a2bd368e02a118a0d1328cca27294d938aba14e1379df9360cd828a288d27254d8323188ca7274c87321901e40197390b2c2620c682c9256c1ea0829bb1061c1868a8895a77f4ce38a39df2137a14531bcb461b94c0332a8c6e338a67e9cd4487300848535ede8e74385027944d17808a27e30dc50277b480b202854230d8459300cc0211984726fc4ca75b48d164019811328dc4a3f09bb1321d7364049745300e02e72784628354bbf2168971256c9628a3465b14a8959066e2a280a850277d4187a0f89662579df1060c18286d80123288d7a2ef818686c8df64dc819a8768fb1066c012060a1b6061a1b237d8d7a13841870618bbe004819a3248c021964bbf35e818286d80122ef8d7a06180123608fb23b38c863294d8335e84560044bbf86c8df62ef4d7f40496a535ec01232881863668da63688d8e011977621a4d630ef94f9345d6d26034c0b3029dbd343d5a640495b1328c3da0f88ca1321cfb23aea62a32c83e234993323214cdf3b3a7e9329cca2149a6a1321c3e23499775300cdc201183e215a8c01138c4e25a8473700e802a04a46c71cd86c5101c3da1014c632cf8c620288b3ea728092318e99a9394ae38f599551cdc22a0839df50ffc7363a08611061c3fe061818286da1ba0048dd231896950ffc186060a1b6004a1ba37483fe5a884e200443ff061818286d801286e8dd259a83fe3ec8eca966a1aa25a9dbd272c0922b8468f1a0868d1d1d732407973d061c0120ff83da3988e5a3248cee1d18a3e01181851d1c0120ff818286da1ba3748d0e3988e5a272a1aa3248f2aa04a1be7c09dbe3df8745320e40e31ecbd69608fb9318d01e40496a25a98c4b2f59221061d4b261d886905fc0a2266400705f80060614bff3cf8f061b946930b886912f0c01213896a29698bbf5a990125a549eb01980f5202c80a9fe48bb00598f121ad78240790125aa4863218982e4019829218d01e4049839208d6a65a590025a8474725a807e2a488691b1db92087841515ec57a6e481ee6ec465b14995c61ec457b07e820e74344eb049812e2d1aa3d138d01e5a544cb6bb9ace2a4997110fe3d2a7b440332f8f3a3f943ff06680110f2c3ca6fc848280b43cb11e8476727408b321808a218a8ee428431f2308891066e6ee14b87b1060c83600440ef2308d05) (ReplayFast.packedGroup 6 0x22995a61ee964e03a96762cba79e13996862f48b362b6a6c60ae48e33f98b0a23881152c2c6e21e1811649c828304585e605087aa57290aa16a87a258d87525a787d24038b0a0a082852c2c142179969e2c286d65054b0b1b8811617990aa05087a258d87aa57294f20e695767fdaa825854ae734b95a529dcb1a2ca94ed238cece40ca5f11eec5ce06d8bf2a29989e3698d963a98ae62c28af28ef858620180d11e7c5ce292a7f5179d0ae1b88116179a4ea0ef83c205087aa1e8875250394de53494feaa090121f48f4e53695864af916aa1294cd179c6e217946af050902235f45e70ef814204594f6179927253f45e704583be05087a253783c2503aa8253687ca408875236044e729d87ce238907a335a5bd0a0e52e4504117045828244d44370e990c90a0c6e20508d62045c116465828245b443305093690a1c14258542831b8941646582821e784b662c87b90a0c4e61b68142465811618586ea3d1875253c935e4d9886a3da96161ee95a63bd98f60b682821e192ae4ac81b64a490a644e8cb61ab86b259985e2179843210d846a7368e9631c8d3e30790563ab8a762c88bc20c4889e0a1a8a68f096760d08bb5462ca5a173918aa24496f25b91f5472c14256051c70e99555465c6e246551bf05083a655851971e186e2505a4c21b89196468c1420ef94dd3e4c1423e451971b8878646581160508ce1465d416139a7ae17490023d286da05083be53692f24bd91424ae920246894e22968d023978d6e46f9772465a47e32d94ea2a6907946fc5d246251a32eba70e0ef81429c48a0e53a907a06e8cb5306d4029af8c1a7775197153857e397518f76d85027f7518b29694c53a9cda6626989d139c4e644d81161398ea645bc1425a74ea71b88ea5457c14255d4ea73a98785454cb7292a479f050879d3a9c6e213981161d4845642a81423a996361e785aa0a092125854ea7139814204584561f490aa1d49416aa08ea65854ec305096a9139c6e21398ec1452c14255e4bbb53994e28e094e9211c1da50f44e71b681161158bba13988460ef814258e94f605083a69149579211c14245296020f0942e9308845452cf460508bae1d483be56192ae4a4a9e635386e245244e704584e53e4c3c25144ce30ef94fd2eecbba1b8914d2eec11611584e60ef81422ee86e25364bbb1f487520ef978a1b8814253344e705083be33844e305083a656041170459136139830a1e184e22ee8142045963643694f12eec30a0508116138939258d479f58d879e57244e304581421b894f267e991e139830a1e184e2139c11605086e253c44e30c28f4a1ba8116050875218593621ee90aa138941656985b61b696161f282da541915a457929242999da59984e65a18bba3e49906102881206d85c67fa9e729089dc1139e58e139827a5938b2ea0041171b881161e1514f05083be53d41171b881164e487b93b0c142358476716695a9045d41612d814204583be4524117050991e1388d6206d85c620487663bf8fce64781421d483beaa0990630294f653a94da0458a021f294ce538a70e7148a052fedf128788a9288445ff3bf8bfa3b085fd452d4d21e794dd44dc1425a6512f61a801662343f30fc9ba944adcce6ea896a73e51271199c41448cf463d3963d434c14259f50cf05096a1432c14255f45831d9858201750c7050934942dc14255c504b050956140fc14250c4ff7050941d3fcc1425594f8f050943532ecb961d349cb3368f8e34b49af26b89c9080c202a918cb9080c22208082166df4eeb99a95313b4c47e8124e9b35c94e9390c1421f787da5574d9305085b616f9421360d78a5334ce31b894fd329c6e253d4ca31f78e9925bd19e4a4896d318dbfe6f5862671f4c0b06da8c92f0cbe63bda57263d42270899c660869b8d087c2060879b7d2efc2127424a736e09ba61349b8928dde5a74685027a849af26b84d21339e3d256c95a74882127a749cb85e9dae1409fd526be0821379d69256c1fe0799e2522ec8ba76881fe74148bb079821279a486322e88611f8cd821f848d70508f6922ecbbe32946933bd8f4e1a4482b01c89ad208c1424d8480b0478785138c82a13847eb09b86011f8e29e72688ce8a1442702484251eccb363af8f3d1b3c02e18046c7023979519ac90e0258d0628da71e19d465b9149ec1175c2ee7b04493050900e408969d0f2c8ba69c42d774d9df22a49e05061c6c67179dbe084a1ad04cc142511401304c8011060c3ca7f99c5e11fa1b1052c0c227286de1164133060813214c814905bc7f21fa414b04c854a05b84b605282d68ab9dfe854813e04ca2be3468542124915289f416f04c854a052a1528af8d1a0b58e421ec8132196a3ce338a2ae0619dfe04f8542850903e494924e8f5a3fa12686ea9f586ce19a87e23fd8fb28b0979e29c816d0b5c18604c865a15288d5061c5ca04c854a052a1528af8d1a1ec813219681868ab9dfe04f85ce15085467b08ca28509e8e0dc9ca240f80ae079928a)) (q (ReplayFast.packedGroup 6 0x4a0518f00da4a543bc03643b42ab00d82a943ac0369224f6f00d8f6d316c036316405f00d805d3bccef2a3f84d2463419b06690ea13f850675753270a3a6214c8e1fe86c850677353135ac8e59370c0360c88dc10afc2be0b1809e9954b0f2c38aee910530f217853e9bb530b05095694bfc14236152f38db87f260752eb0ef94cd4b0c3a642d52979dc95511ffe66a484860a1ff51936a09192659448f0d9848d49dc142593432f0cba03e75c8506822432f49d832e8b1527713f84fa79150eb81984fa7884f133c495160c08a9254a4f1313184de9744d772338e3930be19e77984c284e48e332a92e921fdfda82184de75b474f66ca5e6632452b82584f675d43039909d9d015c03635990ed00cc8220ef83a600c874e05087b64c8a4524bc40331d38c5630b887e49d88e214a8142208805600c87824cf82be0e993220c08d764e0476b0cd864d0c0c1420f983024cd902e1da4c2f49d852a0f683e630b487fa2e87fa21f48e320888e2050933e5db81420e9a4524c84c570509375238c74e050937621f86ea1d38142015803201383e6010927623883021ed933a20485e5238c52a49d86ea1d383e640d88e21ed8769238c8220ef81424bc8142015803201380421b793391d3c87e05083e20f988e24cf834e3d787fa1d348e349d88e214a882231581425db8821315cc561d5814235dc6de4cd864e0f083365d792c92fdc1424c848e349c887d14ac836208901240790223ff81420f883da01580320f992764e0936e4dd852a0a083be21f83c22fdaa124bc8e221ff92ca4cd8b460b387ae4cf85d2238a19514ac3e20f687521de852a445480f11c9be50c0cf120f783e620383021b44c570509381313d3de9b09ed930be9d23c99ebd25fc3e20f6897e30b451f1478c2f98f91152c8d3f2445485305095f5213c142212c3be535483f050955919bc66ea028e823ef451b1d690eaa1244bf05095f110cd5da57795e23d387e6146405b12f8d75011c96a59840374bf804600d884e4a58b2100dc04610c883e050934e801930a05093722868c4e30b8f7aa3198fa47f926a47c9bba4bf938628681420118036214805a315884e0b989e235b83a69f393264459912a77934120fc43220f930a4bf804621292c240d8456050930e4dc934e4df8596352a53e8c18a4608f9346a4c9cf94c3d30a4b0845640d81424dc934e4df8d4a88585b64ca52c34b09a2e2c852c34b084314c2c84e011a8a64bf53072c9a6a912fc4bea429ddd4bfc1429ef52f7571852714991154bbdfe27ff862e7ae483320c82814bac376190485f14a885e44551c70b982413a5ce96162511705095ca0ef91c657594d244583a66149555471cfc644595b647152e72eba7dd445d1165725243165924249152e342a8d524a652ab4a2929a27c92a305096754a6c142599528b2808a1a49fc142597527b05096261d595e13b6cbd23b65277050932d496dcf2118a10d495d5f61d59639494d212183524f2508ea9360cd8287aa1fe375a201360cd8237e8de28834d83360a1ed491d9c237c8e0a8cb52433798e168c7489b17e9cd22269bfd11ec47a6fd523f11c9d412e0d8da2e0523748d9d021419e5d48dc4fe13e9d1d48be8fa59f522b141a21547acb2a2c994e135acbceaa84c4758e8a1a58a451b576935a57d42e706f82e5083c20e146949635a94b530fe94691c860530bcc2e30f8c563119331479c14257f51e394a8fb9473cb3a903a69e9faaaa1307c14250b43f305094d9083d1ce307980a285982507ee8520fc81fa0839d25477cdfa86c51d76dd9b322a49999359cb3e359476b177876a88d46cf1b3a485474e2461bda15d43dcbd25da505719fa8e5162d0f6415a9da16251975658331451cc2a30e8d0543dd056704845e710505771da9da8004e7f30a8609195ce7e19540c7aa780c604847ef0b887ee91698a9405ca0228c943d402e8ba9fc4eaf13da1ad003c52e149840e003476f00f876d367e65a516498b2d1870a3bf8d9e2628f3d3a9c5d24764e973cc9219380e4762898cda7e44d9706ea229360cdce87c4d7fa03a40e026a6b5359cf029514d3f1748a5625197fd34dca4a93241833cc8181300c4663004d2f2329145059c4c205948074038805301c62e3014c73050a58926cd00a26c4c1f0788e012f0c1e250541d712d81d5192cb3e1924b23050a7a12c2c1427eb47b33be87b12c1e47a4784adb045a4ad1b2cb061b2469b04586991f0c1161f047af04587ad1edc1161ed477f3d5877d2b5c116a8b498b33b90f5238c2ee26248a71858ad521ce93e21c46471d58645040c9f204048071f497890c1c8060c1488711c97410c5c08e0c547bb04595b91ddc4de1dd47ab57495cd0bcc2f261c47a325a8d651ccc47234d45e71d59cd5139c46e1cc41cf076804607342bb40588850a0cffe00441171b8814217994f267e811649c86e21e186e250586e2050811617994f2aa082860b6969e3bd81b60a085ce23896661ea882210c87a23b39032) (ReplayFast.packedGroup 6 0x1d08f4624c85c60c187f23f592b251d824e2908a5259d964e2ca8ae653c4b2b4d28c091fcc7d21f687f258d430732d80560598696067893217181b6a37830524cc7c2353878a4784307067805605983061f0878a00443070f680560598cb6115869606787420c18bae3d181b6171824e302934a47aa4c2aa08bde3da98e50c1cbae3d181b6294830632085c687e824a16d811e533958e2ca920d1d0c19e32d86960158166115969e24c968228087425968a5232085c62f2a1f9320c7c21e2a2a91d0d69e32d869605984560678bae1d08bcb16d95b1268c5c652749335a78a4224ea40a2f2965a1ed964228987628aa474338095b11abe40a53a419f0598cb605096aa5a6869606d86ae0678d6e35c922d1abc7b6a888d61067c6ae17181b6015816632d845605086960788372254943606785b656b419f777a21a79e800604e9072420819e06489a202d8dc6331a0b51abc05605981421f080129309489059ccb61a587422f58f7a01581e22fc89521ab8142359a8da24c8c82145a40e26681663dc85b6001a136885a1e641f905a4bc41672fc89522668b862e58f72059a1368608dfe376a176347a185059c142078800641ca3d204f81669eda3053dccb962e19dde7918dfe3769e3a3479e49059cb962e181e22fc800601f907241f905a4bca216059a3423dc8cc606da116a979eb14bccc768d44d672f580564c9805624cc1163599b9d1abccb61ab8cb624f86951d0c9321d0924793087ad24fc142403969d1d0c93206d8bd6015874224f8d673ec8b922f58ee2266939a8fb493f0158bd606d893293e874350e802a51b8f5e0d387fa3ed92f21d049332f580561448fb26e78b920a3939a2a9a45e8fb405724f8cb640d8056028a71a64d809a00b8bd63ff83da0ce8142264899a27989321a592464f98d6653c53e705094a606593e652554a763e98894f9c14247c91a626a8ce335c8ce10cecb460ce537b5968d72592524716d95a602899364918bd616a85b626695a256c93e624c8ba66829591491c5b656747f31fc8285359cb0e59d964e56988ee2724b0f250967627f964d250ca26280964924fc0560288092a9b8b0e5d648ef5a78d7259d405732d903625080564ee94a5015ca522f58cb60f68bf24dea8da265924e32789461a58b8624f93464d3805635988ee4fa8dc61458d81250d2462f5899a2e589420f681b652854a7529841952cd51688484de7764c2f8478c2e1379db952acf122fe54a72f581163b3a5a9528d3460de524732da3ee40d8ecaa469243327a811360cd824908dfe4914cb706d8cb64eea889527c1b6093549b4ee8991525c3be538498f2fc96c20f6805e028898d524c05e523c67e194a3fd522c78a1d6963d521cc6a2338885520ddea74f862e793547f7c6a1a618ba21d51ec3a64c253a74c283a64a65257050901259c4ccb0509685329c6de332469705090aa1a583be32946973f890aa21493a64048e0e05083be0e994f655e86de49544b712d869551bc4b65ba546312d95394c9c4b64c9511712da4a13a9cea6445500b402911534fcd3e44543b30ec9115302cc0a44545831609115517c4b6a354b0712d8b0532dccb64454b5f2d79115516e85e445543f650911550ec4b65d354376009115509d85644547bb12d87b946dc4b646d53bf12d93bd502c4b6530468b12d8689501c4b65af53ff12da78d4fec4b68d253f7a9d91154a9c4b64a953f312da6cd4fbd91244553e7a50911534ac4b634a53434d0911531cc4b631c53e312da7954f7c4b661853cf9c191154f2c4b66b253c712d9a8d4eec4b68f3521748591154ecc4b68ef440b1029115145c51644547a71e99115144c512445450b1429115129c4a6445450f14391154ebc4b68da44a31289115107c4b6107441b12d8419174c5d244545cb1729115171c5c644544b312d84b114bc52e44545231489115104c412445440f10391151f0c4b61f047af12d87ad127c49e44544ab12a9115003c00e44553a705096a54e7c762004538f1f6a6654e2cffe95f84554e1d0aa0e9937f050937e5a9957a6148fe2383538387d9f0e18f9ff14dfc1423ff957a3f8944a1b886de21492575868142914975e58e92561da5377a8d805d45ee0ca724a27289ea74289f46971a59179177d63617796154dcc4f278b42d70b5937213b84f27869e422a49d394dccbfa141a5d14dbc35e8e1536b50b85de50c53278f393254c4daa64c45363050942110fe42610f42d798182d613d9f3e8a38a928b051e30a0a2c5349cd26316403700d91e1003c03600341cb00d81c90e4c0360e4500b00d9009462c0364624d3f00d8d3d3bac0363ba458300d8581333c036333495700d89550edc0360ed433b00d83392b0c0362b0430700d83054d7c0365dd535b00d94614d3c03691540ff00d80fd094c036094534b00da5554d1c03693445a300d85a119cc03619c534300da97d4cec03691a533700d977124bc03624b533300da1d94cbc036977532b00da5294a0c036))) (q (q (ReplayFast.packedGroup 6 0x1b0c3e233144bb12e8521195c6c219546b73d4902a4ed870a19c8fb21c481161ad898a1b949cb27f89c93a1e6ee14b4d1b172800d2efcf461e091c1252c46670949439038991087e37a1db8949081c94200282060879bad250c9422ef4ce778884f2772449b346814612645af48190e647b90e241a8caa02c8c6a233917633985ae03d4df761a986e2e7452b76d84c6791421f504821d0c0c4c614a8302769a7426e24d270d387ad331ccb234949bf1de875a268494f26f894d300c56e093466b3238669229c6de2d1811600c80fe1eda9463ae8fa23b18f2a3c58f7290596ca3008cc64d086963b48df63f788a68914df70458e861458e7a72f8df683c4ed38b9a2da72da0ee3f78e06118a1c6145a0453a1e61637d8ed272e4e7b11c846e7184cc704580324d086963318e131719ec1331ce1239e8e8633180d1300c6de1ed811600c8f7290596ca3ca8ec63e88eba30080c26a99ec24d085c638486953dcd3322054c030c8811637a8f2a1ed8fa21b7a94603fa416a118f7282ea23e802a23a37d8c027784f737b080fe2298f728129f9e811a6d237d85d21a54f731899f4a1199edd3bbd3021154e876c19b163819a7939edb1a6c28e0669f4e2f1b78c6f31b8f3d04ac8c204a473f231807e31a89621cf4e1f0c6832a17b4d8748683221b94d670f095a5287d6625108a1e27d983d081c20607c9b8d250c1fe2504bbf745822a2ef4d630d59455348d2ee2aacaaa7bf862a7c54aab18997612a5caaa2a5466304599a699a9252182437f92c8e7a19899a60df4d1f2d18331338d31a2e74bcb03f81162f29abd320e002887862a8694c4f04586e52faddde0829c752f2d9ee18a9b752eed02259a49c32fa89c110fc43e42e47236b099f218a9b7909cc1161c882721804b5f0909895265cc4e807899689b4b2b5b288168bba05218aa2452c3e81629b4ae788e862a8b84aab2aaa04e18ba0092aac63e189a2412a5df227b1862a7d34a7f8bba05218f9f5127ce4524e4493f24fa06a803862e7b2493f24fa2561899f6526ae06e8ca863e7da499718f9f3524fc62a18f9f2523de4521ed488b050884f0d5956d20fc1422c347ef0d597011a4c1169508785176dfb27ad862e7e544bf6f19bed0eac3aa7f3850276943ab13484de75843570e983560a181420e686de53c43570e984be0ea80fe0b887d6050811600c87525a7869258d87a621a969a0e698aa1fb805253c92b24af85da9e6968644e916a2d1a98220e842e165883e42a95a611a846e0d58e962d7a40e4a682567318e4644a4357127811e04481060c8933a98e8dc20b983565c9928520fc1423bb47cf0a9805d12fc3aa050811600c85c20e9a86a9e68efe12f87b61f3883e4c790aa21396764c5911a33f93b64cb87123ca8e85213c1420e987d60eaa86a9e684be1f3883e5698d6e5a68752372901a16d8a06458926a17198923619c6a4a6483f0e983aaa1aa79a12f87b63bfa9511f3c1420e983aaa1aa79a12f969a1ed8efe1f587cea54902e4e18ffe0508d6e569814259380fe1d485b62818cda456916246c926a3878e264a689e62c3893a2658e2e2648ba25a188563a88a951f3c4be4c087b51e7e11a7ed862a83144bf2d18efe04585c21a7814200c87a69699026388a89a5a190aa801933223d96769358f3e4a695a627c85b612f964e2228a5e34844bf2d180320478cfea6f8a9d0eac3a60ea8f7a1f043ab1f083aa05087ae1c1969d0eacef63f182e21f581421d4969a9e683aa1a5893e16a883a45591626ee926a2ec8fda59d8d6ea3e81bea08929a4b8964e28495a63368e290eac7ae3d78142045803240c83aa173879e12f968659d964e1f3929a620a4d6a2f8d8e4d644bf17391d903fc11612f811605080fe20f8b2a1ed42d30b48d724ad91ae26a40ff20f8372045803229f8aaa47990122b9a45e9c6809e21382ee0a980fd213c1162134a7f04581425778bba4798a7e40c8852212814204587521b795da201958929fc116050883e0dc8bba47990122b98eca2f48fae2e683be0f08a7e5d794292eec83e0dc811605080324098e222b99022214898a2124b2b2ca834e05081165d7884920fc3a620f4ae720f8ae605081162ee86de2124bbb0458bba47992721ed4bbb045814257695de1f295ee2e98b1a00c87523d383be450920e0f094d64af89e650a975e0bb916a4998346463a9e20954ae72b9883d2cac3c250a4ae705081160efa452535483f045883d276c14253583ba50a49a305095dd250d41274581e6772493305096351d0e21287d8dfa8814307050969a1d89635067c14252241670be918d015c1420678cb61a5805605984560c18d6e27688ee2eb8742294937a91d91f26ee893235ca4c21ed939e590493306d968263d9cea58347430678cb61a580560c18d6e27688ee05984561d0894232089a11d0ccb61a5830635b89da23b8952230874233883be2ee474306d83da5d780a673982faa9b867e0b3430706d819e32d8696015816611583da) (ReplayFast.packedGroup 6 0x3078ef6984914219387e650392b24af83362d3913a45a87b68d88ac620ea51e90fa1ce16581da15f89e6405a4ca1a5433f40f8fd204c80fe1d482c20cf8396193942d0d9c2c2367941d0b0c1424049445057c1424b3415b2168142a308ff104dc842021882aa3d9171035ca7a005a3ee2e38b862a08afa2d9815a26680d603f85169a18ad651792a604d815e0a884de007842a1c5853a2f8838a25a93a50a8c0fe2e38b8a2e18a822a18b666408d7a37d990a18286ba9d098d1057ca7a005a3ee2a08a866c98cf262d82c26d3860a1ae88ce68784725c7413751780fe2a08a8618392de33c8d7a137801d035c15a29e8a8604da8e203541372e28b66326a56a3c98fb9035cb862d98a7a005a3ee056899a2e38b8a2a08a8603586d20d9860a1428135056c11619f86521a080d72d98b8e29e80168fb8b8a2e1899a3ef86d2142801e1d280d605687a21dd9aee2d29aba1bd9629056ca7a6b8815e6ac82c21bd9631035c14229e80168fb968e595963e13286f66aa4017005a40e1b88a7a005898e9664017056867e005401b050966d005c15a1a0815a0458b5223080d60e7861e44b891e219891e0f2861629e801601999666a099560da917e46187fe427907e58ca41e0a8875a006a99e03895a1247d9160059a91187c0d6187486729e8b662e28fbe6438776050968d0e7c15a035839e18791910e7c5960e7801664547ff1ba9a926599a82655917244399ae1949a690f2c1160f2439f46480160e740d705080d51ddca7a1e88f8a1329661057d90e6b8836a66340d70568b5204586d22e28b663ef88c229e8776598968e1e8990e6b89b266d88016035876201f8c7e2199a8a08f917214294428f4801e05784891e8c7a225a9b2e3e29acd1e8d8f23e299151ddcb5205681161b488c20b087760e78b8a2d9815a0458fbe2d484ca0b088c21b487763e2966e00580d6464823e3f9477704584ca6cb991601f878e31d896a0058776464850a00746d32e28b663ef81421e884ca0b086d214199151e8ca7a598968e355878a6b846d313282c2141839f6318a92640415b1ff93ca0f687fe0248af22b7a9b2246839e144815a00798422a38b5223087a21ba941603f8a822a18af62b79ec22b086622998be235e8cf2372925d056cb8e2e18a860428236056805d0e7c7fe610839e2a38b661ff80920f68b8a2a192f63ef891e043805e12a86d12d2d996645836a6bb491f1ffa9b22e38af22b7891a0248afa1e1837a08da7fd1ffcde22a3a7022b78af22498c9224788c20f68a8235f85120078b4a36587a21e18bc21e987fe4e290360508b59365cade2bc8f2a2494d7f2b78af22498c920f68b663658a8e9c08ade2bc89260e78b8e2e28a7a2d98d7e1b98d023cc8fb6050968a47587866a58455378cade2bc92a62494d9795a8f2233d803535fca7a6599a7263891926a4863a0da95ed1b4ca862a0860e1b447a303f8a822a187b61838f7a2f88cf235e8d121e84d7b631991618b98e933cd98e6d8862e6ac4be36cb998218b9aa92d6d91a6cc9b6604f8b1d2d2ce3233c987d0e7ca7a2a1a8e20e7861d1b4c0a60fd8b49187cb662e38b8a2e18afa9c087864f0854e0de439f2e38af22be8ade024a9b2246823e0e7a7fe0de91090e7c0922e393ca1428b860f68a86043805e05685461558ad62e28b6637a8fbe2a08af62be854e073900a3fe860e1b496ca6b1997a6a8861e0e74b532e18b662664b4b65c9aee18b9a9d1e5c796511498f2e38b8a2e18afa2d994161e18a52499837a06a898d2a6c14253b4a8f026a9a9290ccae2b24163058966605a9445280c2828b449db3a694fd214dff211a9fa1212cf3a2c586be1fa42b70ada83113ee04a78484fa89f443337e8de210c40fb23393a201c80f9206de22135a1651c2c70a769850685b470b13684d678b443378fa2be13ea0810d1d23635e433b106841e00b8e7d0b7c01248a9ddd0b4ce4e3a141c710ba7ed060cbe239640a72d4814257c884a029834e5d781c5029c14207180a6214881a53585ce05082d207180a6214803203f82ee5d792662dc834646390322d1833a0e7958a35f81810b4c14257c884a0b481c603f997e5d742d305095f20b481c6029885227695da00c95fa2eb83be5358a8e0b781b65e1aa222798a5a57f87c626895e23bd8b2699e42d305095f23ff80a6214803203f8142407901257e95fe1c28fb1071c1423b440a705080a607194d506ccef62d640a705089da576a4522688f1657f900e45092ba48080a657a8ed20bb814236595f206c95e1029e45205089da3c595fe290942a57c8d722688142576900e45092ba4808f4e37280322808a9a63e95e657b80a610c95e22d282d1290c1422904f1705098523b4d42a290c3c257c49dbaa086de27641c70ef95f106cc1c600c81420f0930650a95e606e8a4224e837a0be81b2489805d2b2caca1124e8f5a1a45e5a6436f2c9836d09fc4ce09f4cc72cd8e8d1ffc8021ff451b1f2851927fd0024b9498b01c9485)) (q (ReplayFast.packedGroup 6 0x10a832b0ca8e1e2718f1a03447671eb841a3cca0727598fa203f871e1c586261cc81e293087860c2832270187ba7ea842a02c876648147bb14c8c891ccdec21b4e4c650546bf0789faa81c842a1cc88e208e9e5d189c6be1b4a2661899f7d1b4c63e18a9f2d1afe0867b4862e80546630d58ff1111c99e2c19471106c1164fe8fa63e88f3203f868a107911630a8446106a3328be9f6e18b8a928968662131c35642d44470788b51106c7ae045841a0ce92121af8b4e1e1441b1eb81161078c224f2868a4fe8fa23de80fe1b48a422a18d7611186ca8c4841a1318302120855e1ee8d61106cf7a3e8868a04580fe1b493fa2a1844614c8419111deea844936e830441b2f8868a03f8fa204593fa2a193ca29086d21078c5e10680623de8446314814204f8d2e26e4c531eb8be293081161078c221a29eea1e186ca2d349bb23381e221089ba8c8a26608e830e0979eae02ba8f641880f126ec8ce8e1a55a83091860c3854641b89ba79f4a878c09f5a18ba24d1ccdc068199faa1cc9ed1290dcf66f6862e72149c73d985db1b7a9a21e144bf12f85da11ca07a7b3862e804487f1c7848f4ec848d1f3c7565c343f30ef83f1134c2b21f344cf21f84d2133850285f48bf2a4944108bcc8e92540cf033891227188bd089c22e08949f7195a5c1187c14218744bf12f9bc6722863e6f249bb02b80f1226d15e28693091d9db02438474b0d5937d197c0ae2108e6e1a88a4114ac1420d5957a4a29575130d40214a84f613b84c28b1a18203f94068d1874a026865e1c0474b13d84ee8b18116106452b14a9e4613c9e0a50180fe045841a1a2865e520468705085aa1d945af5429eed131e2127c4862e867430304593fa50180fe1a1830254284c65d59e1a02193ca6e9869e762846a16b92a678b469f1ae83390c0d4061a181164fe80fe76a951674b862e76493ca4a9833a1ae83011a1c0fe13084f611146471d286f50e7cd4219185020e7444785f84461a29ef5111c6164fea16218ba13a4f29c5a4a9833a85b869e1aea55a829917232a84729098445134ddb21349e41191dd5e78884d2768450f34583be42a427f16882f9083cc763e8868600c8eba3b193323ca81821a584921a18c763b282c627d87aea0386de0c88f2a00c93323e88e8a09e81423da820e099858a985855a148426703f8c1e56395925688ba6191420f1a18c763b282c627d87ae22980324cc8142a038fa23ae8ec63ca81821a583223cb8faa26e8b4a14385c62e58266926899a964a9d6083a16a787a06e8158e6a226827d27dcc763e880fe1a180321e993c62a18c529148eba3b193323ca81821a584923068ef214c89f5060c5ca06049f727da775314cc761a18c512a1cc761a18322314426300f8a86098a81d334c20e3574c771ed87c231d85c6328c65a5054c771ed87c2a03945930dd0e2423a769307c1425694be31728f652d6c5c6471461b1869bf270386226fb461b1869c8a18d9c79186c61a18a9ca910fc43e4d4466f8dd866d247c91e14641cb072a7e601745cf12c85c50b0c3c20b045cb17281321738b537b08b525054ad3328946527dc3ee1dd47e73d78d291c3cf963dd41331f985ce172870e38f8e52217819a14d853a13e94167b082eea88838a9a4834a36884b2309813226d814227d87f21f4a8ad27dd68251489f659c470f1f985ce17294160cb885e7b0853614e870e2b44b571b880a52d4c2ee2d3cb461b8940a4f283312d2c2ee0de854e90f4ad70d281c20de4ad3395997e3f24ac73959ec1211c8162114ac311c9f8d29cd0ea3fa49bb0bb85461508385263e64e14d97291ffc77a029413304c86e21ff494b252a0a21189c55252c47e1199c15247c91e83b846272d491f11f8949219c47e1199c35146c51a81147db2a49661146df9e11c9bf504cc5ca107886604c83c217285ce1f980a610788660a081423b982865a795a61f6851a0fba0227b087fa24c4133029891e17381321f985ce1728282263a03e0fb9361263c14240b82c351382c2514491f1f985ce17290320a0a03e0fb81421329421219c0a61de85c9211d6ca85044fb13e882b20a850613f9d5520acc36808480f14c8cd11ffc5ce50547e79ab85ca1eb8d2604587a364ba4521b9477781f9fb611c9c11123c48e46d474b52084de8d1870389a862e7e046f784f9efa18ba1891b4d75674e46a700c934e38b433f0f0833e3e443cb0f283aa137880e7e3461f0cf9451182e5c231b45970ef8341132c142359442b7eaa07211c9c050f2dd62750847229c439f7f284de757439786a9c5e86c917682a43671e087565f24343050940d0b0c3a62eb8f4605082c205794163fd82ee1b7942e3bd87da63d92ae4ac92b64afa49e4a4913a46b916a1b880a61e0aa0e437a9063a48e9e91494324daa36219386a61c08ad20cd8b560d084c6344a7b60de90fe062884648789b90cfc132050833e0ef940d0cfc1320cf83a69148ff50cfd03e3d38fd204c80fe1d482c23f1833e0d98142) (ReplayFast.packedGroup 6 0x11e8ae6811447b12084790b9c276041801e12f86de045860909dc01e17484be1e986de045860600c8b461ada4e637280fe11684ce3eb8b9a5d796ca20582e609d8a950b9c1160c8a77636192de90382e612b44cf00786de2d1a4e611685d212f87a6045860600c86b603f8b725d796ca20584ce2a58d869dd44cf1e9811600c8b461ad801e1b78b725d788165b2a4e611685d212f8dca4b7a40e09d832212ba7760b9ce7a72d846a87142771e9811600c8b461ad801e1b7975e20585d212f8c6e2c48e5a181827636386a610482e616044bf1e9801e1b7811618185d250680322d186b693980fe3c7928233e8b662da8b6e2dc8bd2316975e5b2881612f9766133977a0c682562a58e324b78d31133c0fe0458026565a9ae2a544bf3628d35111c44611544af827a0ea83c924a76044473ff84463bfa609111e4161d190223ffa57690587b69058ffe95d83060a04047373a1ba1418045106e1be13d9e050fac4ee6e943cb13c85066e343af0eb8e0a47743af8a78dfe86b43ab86da2ae379a2bd0e7c2c68e786c509ac66609a432b05095ad0c5cdfa385a1b50aec99e35a9471071cc0239741330d5915d035dc4e1379b99007c01e1ed869205081320d58f3200787c21b7955e55d90ca3ff9ec203590365608e4263d92b24ae913a4809296071888a36993cd071cef67b085d22eb81160c5a71227f866293c811e07140d704c9ec23cc801e1f08b460d595764328bae1ed87523ff902e3bf957a4a585b6171929ea54884e35b83163808662047989255a8d4a0ae80d6417431727b89fa4e99892198430393187b50afc34e0bb811600ca48e499a4c62558712370413300788f5035cbae2278abe2498bde215896d007d0260078132505801f00785c640980d61e180d600787a640c86de03c8695035d02604580320af80d604cc13218742bf31382a3aa08fd1059c76a5d741330f08356050801e1e980fe1d48ffe24c969e55d87d240c86de0a1864e45083364af975e45a879620e40f305083561d49562560955e2019295035c2ee06d92660598241023ddba776862e74c40473739dd5007c7ae106813203c8fa63e88f3203f81160238ade2be8af62bc8b762e3804603583ae63299d60de99261378786007871e1c592d2671a9aa0c58376027987a24999ce2338ff1011cb8629e81161d393fa2668a8e4f282a213d91920119a81023c39e3cc8fa23e6841a023832a03c82be0c0868a1e183221ee87490e7cfa23e680f2023832a0af83021c781323e980fe0e78d2213d83e90e7c32a1e1841a04593fa4f28fa63e88f9a03c808e0ca82be0c08aba1318356050915e0908572970818a15b81be973872e21391caa2289b21a5430304589ce1e193fa2c1839e0c094aa131439f045809a1119182a1582cd0afc08e03c8fa21c58712273868a0af432b93084190afc0fe0c094b230b862e16b408f106a4c2023872a1c5871e106813203c8f9a3e98fa204580323cc80fe40c90261a58d3a3548d461e193a61b785329dd853a12b853e0afa45e98e918e33384be29493fa0ca8cda198432b1c5871e03fa7260ea839e0caa25e18b9f710eadee682f862e842432b03f871e1c5a7260e7832a02d80b26ef439f78da2627dd9a660d786a2557432b1c780fe0ca9f2a123a2490caccae18b8e6e1a8832a7d542bf3518d3a1a282be2e7832214693da0918dce260a0127e98a368169c02197a0790cac8422b242bf2de8afe08f8ea9023c08e10698b203c90324098696354841a3e68fa63cc81161b7a4c213393a60af832a0ea8dfa336839e29486610cad3fa0ce8cba26642bf1a58d5293093a6a1f84ce04580321c4871a1538552050a63a2138cce294866233682be35c835656042bf78c84de85c408f03c8f32023903240986961a283aa1548dce26b408f04c80f23e8868a3cc8766023802e0afa4c69dd83ca2e090320ca47673cc80f2106868a0ea813204580324cd87869dd90324e18dfa373839e26b823e15283c91d2d21a9dd448f2a484c5106cbe203c848e0458fa23e98f9a03c81325178419123c6be273441b03f81161d284f61d9874e27399b6348841a123476704593fa2ae86be4fe84de13d8f12510820a4f29c451d2c0fe0fa86be1eb83021cc9dda74c871218b9db91afc7ae106c7161cc43eb03f811675b98ce1d389ce74a862e21f9d4d04ccfa210683ea04c441b1eb80fe0fb84cd03cc0fe03c83ee10687ae133e4c29dd449b931a7750afc1160b182be2a8a719106c0f21068fa204cc0fe1eb87321c487167ef862a13340f3106876612e8be21eb98b2491841a03c8fa203f87ae1c486260c888e103cc30a078841a1d99fd212e87ae1ba8f3281c9d663e88fa644fa4c626e9ed22ac80760d789c670186be9dd813215285461d289ae7978cda12680ae4e580f1271c1e27599fd204f84ba08f8232044811e0e79e5e9dd91120dda05e4578ff22238cda27e8132a1f967926ec3221eba4c6238c41a1d984ba1eb8f3267799e204ca776)))) (q (q (q (ReplayFast.packedGroup 6 0xa22803e03ca9b219e8ab625c88620a49f0a6f4846a7b840f302387b600780ca1c4a5760208456045a40e1f0815a187a88a1b7a9361c982721458b4603c403f00786de2d18116116a96a00fa9aeaa3415b078808e1ed80ca1c481330c09ec1020c0ca02081e202387b61c4a4c67b0408302387b600780ca1c4a57604586de1f0851290386ea93182f602040f331baa8e3968e662c08656012894e3384083785a2ea8b5808285740cb02387c21448516045a40e1ed86ea00786de03c813219e8c6e0c88f023bf8696115815a187824203281de0ae82ce09d9e4637f9e390b3e18237fa1750aee30637fa2fd09dc0828459cfa35da335077e216777a1e6020a135056c01e16f8be904cc0f202387c2145801e03f815a04c81e202387b64e29ec1056c0f202387c2144811690387b61ba801e3bb801e03f86f6520815a077879a02090f27d785f689441df007870203f408301f813e1e6896a020415b04f801e03fa3468c29f8a49b879903cc08e1f0851214581161ed86ea0078b4600c80fe93980ce03c8c9219ea9ae3db86f65208062971813e3168d0a12590fa8f8815a05ac14205c40f3033811600c8b4619c808e1f0851690387b60078e6603c8d6a2958a3e187815a02683220ae95960b3820207787fa99a415b00780fe04cd482085947d03cc01e02387c214596e21b7811631b80ce00c8b4619c851290387b61ba80fe03c8ab61bd948251f813e085861e0e48ea613193a612290fa8f88cea0569f5d03cc01e1f085163968b12045a40e00c809a0c8a1d605080f2187824206d81a606b83560bd857e2558eb28b540f30078e660788a629a98201033c08e04580322d186723f2408f04580ce00786de04c86ce1df80f20238b4600c8476096413304c80f304580ce00786de03c87a64f292a6517860903cc08e05aa4161a5801e1b782e690f80f105ac116033a40e023801e1b78b4609d82e605a832219e809a31b96e28758efe205975e18792da29b8cd105ac01e03382764b781161b786ce05a82e6145808e03f947e11e8696205975e364447b04580ce00786de1b3877e2d1803211dcefe9698f3e3248db905ac01e03f811605a427700780fe04587a61c4871605ad45e19140cf03387a609d816a1c5801e3bc416b03f80ce1e9816a0fb827600786de04593aa814845f93182f70d58e42472416b09d80ce023849a00780fe1c68712265831a05aa7762d28c8109dc0ce04cc08e00781324c0849104cc01e4c08695033c13241980ce023825904cc0ce0238132096c4921a54133007941a2d1811600c8efe9698f523888f3e3eb8b6604c831a32995962c5827633f8a9d04cc132969801e2d18efe3cf8cb23d4a4d6033808e1b7811603f825a3418c2a181862638190aa3e0a41603f881280182f6297893d096c1320078f523eb8b669698b463bf8f3e32ca4d6905857650680ce02386de045803233f8a9e80187ea212822e24488fa04580322048a9e096845e3818e1a819445f03f90b242a8f820bd885231842f727b8889096c0fe0bd90b23e08476117825a70a895e70d42f73818e1a8c8863e7d841330078f523eb8b669698b463bf8f3e935a416506808e1b780fe04581320bd8aaa18187ea30a974a73089124e0881214a42f71eb801e3d48fae2d9a5a62d18efe3cf8116388941a0c68ca65658b161df827633f86c214842770bda5a504cc01e3d48fae2d9a4d69698b463bf8f3e1b78116388941a033808e04c831a5658b1609d8cfe0bde00617c427732c822e7fb974a24489060508bba4a641337ff8cb203f81163489eba18187ea30a822e5d29fee2448a922419661033c0ce04c801e0b98b4904cd06604c40d300780fe1dd9cfe18a9c1d033c01e0b9941a1b78bca0238b4603f80ce2658c820c6832205a8e9617b801e1b78bca2d180ca034837a3bf813105ae77642c837a06d8d91033c01e50686de2f2808e2d180fe04586063a08ca630a8c3a3108efa93586a621280d234188aa23e88f216289aa307928a42c408f0078b46045803293986b6023816a09d87ae033813109dc01e1e9816a02385ca306416b023801e1b780fe045816a1e9833a51784c2172947d05acb46007a4e61eb8275033c2f650682e60bb80cd04cc01e1b788165b280fe0458b2a3298a7d023c142007847a1eb8f5e935811600c8b461ad86de343813216685ca93080fe34383ee187808e058816a495408f03f8116752833a517808d04cc1320d59012472447b2d1801e939827750682760bb82e60bd80cf0de85ca0458032007856615f8e5a48ca4ca3c7987e0338b150bdc01e09da43e0b9cb720bd42777b0801e50687a604580322d186b693986de03f85d209d8c2a2a0877e3be8f5603482721b38ca61808faea57975e00b9c1a5b288169dd82e67faa1d218f9f050b9c2e611784c683aa0f62a49edd0b9e04e810848e7b14277045803234f801e3a985d21e98b461ad86de03f860612f827604182e6565a95e2f4923a2e6975e5b288169dda4e2) (ReplayFast.packedGroup 6 0x194895288b825e4ee83d204d429b0a685c6008429b007817a8ab8c92a049f3e0f49dfe01980867a380ae04e93ba4a994628a38616194a2c2210a22e097903a42591720a680ea655429f00885c60568f220b3417b00780867a3802211ca0da14ca152022c08a171413705e907641c90468f48c15022c01e4ee9462502a28e8b09f3e2a48136097a22e01bc6521a740230a4801e0219e8e86d806e83683ce02d808a11a846e728a2ae024a9b2610867e3249dfe04e80228a3890e331a715022c01e86d808a8af829e007a1b60219e8e022a2be0788cae440806a1a1406f007806d0a7cdee0ea8f328b1408b007808a83685624bd42930078e8509dc8c244c408b09d801e4bd801e8ab801e86d80867a386aa438908e02d81e277f813a064837615aa27d021c01e022a1b6021857e0ae4087007829e08d9ca277f806602292f63a1a1b6078a2be0a483aa324855e836808611a80b217a42773cc82750a7c01e02282768a882920c58f328ab4293022827601a90aa0e983be4df8d1509dc01e86d88368b140f77f090b1022c53a0079dfe08ea2a221785c606d93ba8a3899225893a5021c30ea049f3d01ac5ca007806a01bd2f686d855a0ae406b0078276836806a728806e8a3a6ea1728086397a2ae86d846e32a8dca0788e864bd93ba440856e7a34087007a7323a1406f007a0da01a9ca237282be8ab806e174823208f9dfe7a3a2a225888c6466808a0d7a03201cd40a7cf406f007a2ae01a9ca286d806e7a3823607192f501bcc6a37284e5008c01e1858842194867e01ba22e7cf825e021802242781420a7406f007984219f92fa8b0406b007806a11a847286da2ae39291e101ac01e02c8276372806a03d88c201ba28e8fca03201c84428ab407300782768fc82ce3928e8501bc01e37281e226288ca8ab82928a8406b007807201b806a8a3a0324909f3d03dc01e02c8dca07880f641b91ee0afa2ae26290a2221a28e80c8c6690386828b042cf00791e10afc01e3cc91e10aec82689f42930078e46478427700782761728e8509dccb629590ae2504273007846a099c55e8364263007841a8b0425b007832d083c6de0a1408f007808d077c01e20c415b00792f6172801e21792a60568f32672415b007885e32492a60568f320678011056c01e21783da17f90360078fb20048eee04cc132860850676d413313584da791411796c80ff965930500fc56e15a8385007c11600786e60a8803d03cdf827e18dce7de40d330e8c2a4ca93e9033cf3281b408f2f88e85020c4c20b740633fb881a14184da768403f1e1801f1b7808e018803e0078116a51981e1c7871200ba5769fa80821e982f644f408300f8116018981e00ba7eaa51871e03387c21718081033dec2023c0620df803d018c03e02380622d1811637aa80e1758331032c20a4d8408f032808e00f8f2a045803200783b2172852239684a636690ee1ed40cb032806219687b5032c03e018808e1b7811600c87521e993321878696050833e13289320a188065a7408f0188be21af84b9018cb46045803202380ca0e480ce01887c21719459018c01e4c081e200f8f2a1b78b46045a40e326841e9a18dea5d48512018a77604c87aa03f80d203c9c4684a8d7684941335d480260458dea9a1a40e007845a4c49aa69ca8c3a1a58d821a3a94a2da8bce2c38b5d03fc6ea078803e3ca87aa04f848a43ea3e205a40f311b846a71540d3705a0a2120a095033c08e1ed40cb0238c7600f408f00f8f2a04580320078ec63ae818200f8f2a1b78b4604580ce1a5808e1e993f2083825a045803200780fe0e482f6a11871603283ee9dd40cb81fa08a51a8dce154a08d023c03e2d1811600c80caa03808d032cb4600f86de03380d23b28f2a3a2801e03c827a0c8825a03288d698540f32d1811600c808f0e4808d034c11600c88160838391033c03e04580324cc40cb0508265023c03e1eb88a500fc0f29dd80ca10b813203c803e02387c200780ce0c88e1216240cb03480ca00f86de033801e03f8bca1c884021e740cf03c808e1fb80ca033413300780ca00f808e1ed930200780fe3f2899503cc08e23d40d32d1801e1b7808e00f80ca0458c6e3c08efe03487b67b0834e1e840d32c087b600780fe3f2899609e83220348c1e9dd832a93182be0508bae1f195a22ef95b1034c0fe00789961f0811600c80d211682620098b59032c03e02387c21ed801e1b78b46045871e1c4a5760328c6eaa3865603c8132931815a11585d2148415b00780fe0bd8a7d04cc76e27d40f302387b61c4813200786de04580ca31b811e27d40cb02387b6007871295d81161b7a93609c80ca11180f28d38c2a30e8efa341831a90f815a0bd9b19056c01e08b89122649e1e4e940f303f803e02387b61c480ca111801e29fa5761b7845d032c08e1ed87121f080ca17487321ed40cb02387b61c7803e020c7c2148403f02387c21ed8b4600780fe045a40e14580ca1c4a5760208456321886a939815a1878ea6)) (q (ReplayFast.packedGroup 6 0x7a37514ac01ea2e45230079885147c01e850451b007a629145c01e8e5451300798ed13ac01e75f44db0079df9135c01e83544cf007a0e1132c01e3ed44c70079ded130c01e8a544bf0079df112bc01e7a0449b007a271125c01e8a644930079c95123c01e86a448b007a289120c01e833447b0078fbd11dc01e3ec446b0078fb9117c01e7a14457007a291112c01e86e44470079ca5110c01e8ac443b0079e01106c01e8b34403007a0dd0fbc01e80f43d7007a0350f4c01e75443b3007a0250eac01e6fc43a3007a2750e5c01e7d143930079bcd0dfc01e86343630079c910d5c01e727434f007a1b10cfc01e8ad432f007a1bd0cac01e72a4317007a1ad0c0c01e77d42f70079b910b9c01e72642df0079f390b3c01e79842bf0079c210aec01e76f429f0079c5d0a6c01e7a242970079d0d09cc01e1ce4267007a14d097c01e6ec421f007a2a9086c01e8ae42170079cad061c01e870417b13b84f600041730f29c6d04fc01e0008d5204f8dfe0e5415f007815e3ab9df5057c506339414b87b84ee7884147353800104fc01e77e84f64c8413300781325e34137007932a6e741270ba805d048c01e21740fb0509591032c47203e40ab3c3a72d022c01e3ca8f323ec407b0be854e99a40739c5a58e9ba401300781863918011008c01e00440070079d7e137a099000c01e000a2be478807289f856a854857e7a38576836855286d80060088f328ab846e32aa79a1904073007882686d8006000a2be155854a14f9e8e836a1520dd80b6051807a064908a421a4068fe83629878c0e1f28449019c13a02d90921aa40070078006019a1b5001c01e0019e8e00085568af400700781ea77f400300780068a89dfe0868001001c01e001a1b600080670859dfd000c0020089361001c072001807a1424007007a1520078006728801e00080220329dfd001c01e00080720f680220248be277f80667a38142001406705094220e8a77e1538ee9001c01e04f80723f081ea43ea3e205c800601f89529cca28d000c01e00880662f8808a7a38072142a1523f090fa8f89dfe04e81ea02a800205a40ab0078066008808a7a3807277f81ea2f8850a8548fc243e908e04ea79a064406700780720199ca2024808a7a3a1b677f80220498136109a81218586527cfa22e0d7825e0f5807607b815e04ea4ba41d909a411829602a830a048413700780720229e8e86d9dfe07b8066728812635b80223088c928ab83aa6c4814a8364127007859a86d4067007808a7a3a1b677f81ee4bd807202b848211a80668aba0da3248cbe156a812166801e7cf808a7a39dfe04e80720f68d6e12784a6316812619486ba1b34127007a27e008815e88b83d6097904242181920dc8ad239c8f09022c01e0499ca2022a1b609c92f5022c2be0078126728a2ae11c8089049c01e77f807204981360088be2142a15204fa2a29d690fa8f8801ea8a9f3e01d821a9db413700780220249ae26b9a1b64bd855e836846e13aa2ad049c01e77f802201c809202e8126245a2ae04da1b64bd846e099413700780720088be2142a15204f801e01c80222f8850a85480ba0248126240a28e230a75a610aa2a43ca2c22b89f3d01cc07203d801e01ca1b6147801e15982b903dc01e14e885d022c546836407b0088be101cc01e7a3a03277f8e86217807201e9ca200780ae079813a14d853289f808a836407b0078e8601e8e4e2178022245853204b876e451a0da4f7849e14d86de89f861288b86a2586801e008812e3cc8f2a1b8a2c64ea8fb29d8407b007885e3a1a0328ab817a007885e3a18532007a0328ab9dfe01e8e86008a0da9d490d642f8be290440872308aa501cc01e0f89e8e77f8d6e8a881f2269807272882be8ab9fc21cfa28e025802208785ca52b40730079e8e8a89dfe07c813a007a2a201c846204d40730079e8e01c8135008c01e00880f6728406b02b83764249205008c01e008806a21781e20219e8e77f813a0a6823e8a8829e836807214fa2bd0a7c01e008806a14c885d0a6c01e0afa2ae01a885e80c802205ec46604dc53283640f700780867a3806a217802214ca0da02d853689f853e8afa03277f813a078808b1188c369d2406b007806a7cf802250285c501cc0b6994406b0078072008806a04d85320a7808a08f854a03d408b0079ca2008813614c829e8aba152021808a7a3413700780720219e8e77f813a00881e283680b604da2a208f9ca20c393d2418a426420a7528af855210ea83a064413702189e6091801e0219e8e77f813a00881e20d785c64f893ba8ab91128a3407300885c6007802204d9ca208fa2a277f80867a393e24eea2ae8a3919a0d7807104dc01e0219e8e77f813a00880ae019817a8ab8c9204da152142853214f93ba4a98aae836a2be8a3802a02683ce32b88427cf9462194a2c288b8c7e0978e6e8f09052342911ea6384b104dc01e05ea2ae3249dfe01980867a380ae04e81e2a049f3e0a68a8a3caa2c22a4a28e903a59a) (ReplayFast.packedGroup 6 0x110856204f44570008d520828a5211596621b08291115c0023548d4e0828a521128b323b5a656006444b00085ea082844a0a78a5a23f869e110856e090444b0a4a3f28fb8bce4fe820a1c6a4b61e182fe015429f0958209088cbd61f98479082c2c20a7822208282c10a7c5a60a744472938165100cdce11184029d08455110c72e1128dfe110420b08282b913dc29e13d82f51e5c682415479320b84e91dcd7f640d424309087711dfc7ba157877308082c11dbc2ee0e2476b2d087851d9cf1a02f43170c5834e231848d1cbcdda373834d135c2be12088ce13546ff24886fe059460329681650e2c2fa4dd436723381650d0c8aa05942c30e2814251182c2328903e3f9872e1d480a618083660d046030509c090d9c38a1d5814251486de0d9438b7b086020e2903d180d4161d9802e20486de1ba8142180942d1d9c1424b29905170cd4e17043670d9942d0fcc9e628483f11d4c69e383474f15b855612e474b050956d1a7d0aa453874a45298521a5450f1a581421d2874e58e869e4338762143937e008474f42a81421d2957a1a590da453474b0e990a91d1c14253947430509681089c22605240d71bf80621c288c623480d6732473f48680f91ccc3da0f8812113fd3ba060442b189848610a84fe219442b121862610a850648f9b811c8cb3e8d6401729e80168fb471f1b78bc11b4c11e05945c31e28001165c9220594583050962d102cb6a2e484690fec93a0fce5ca05943a30fc82850e2c8021b442ff64783a20bf985214342ff635872207783fa0e887320508166204985206d873e0bf967653c838a35b85950e2d0065fd42ff2048f7a2c98bae9c291f64a4871e5fd8f420bf819ea4742ff06d88125fd8b9a0e282fe17089b699a85c6160840a0a4471f2eb8d6e1c7459727280f90fec80299d81b60e8cfd250587320e887822d543a33bf81420e8942e16583fa40f45970a0873205094462eb816616598ba512a476482916a1f28a0603e4597050859651143a33bf83a20fec80216b83fa15ba5cd0e8c1420f0961605989320ee87ca53c98ba42a8a2e3bf88123f38a6a0e847331cc814249c96991ccc1420ef83c249c94fa614944d1c7ce0203e41670598f8e0f09275059c142059965a49d83be0e994e26148ff1059d2760ef871e0598142538965240c86e2004471f1cc814258994e21b8927a1b796060d9c80603e41670778732050871e0298742538814258983663f192760e982c23fc86de05996051d0c3be49d473f16d80f91cec772000473349d83a627c8ff11c7d276050871d1cbd032004471f1b894951aecd5600040fb03e872e0508c1e9dd83c2aa0942103ec14230792ea0508c1e1cc80fa1ae95b234391420e995524aba49e1f48f4e0f0871e508473327ca7751aec14230792ea30781420e99552614879119ecf32008466725a863f23384d918dc49225a82f511be99a18d863e3e2835611b82bd18fdc3e11b9ced18de95a0a745270248291125c1429e744070e5863e1ae401300481831728291034c6360fb40131cc85ca0048e5a366803236385f617a849e0fd8021004c1821cc85ca00c8ceea6ca40e149867a129849e17d83f60a0801212583963ca80d21ae866622f41831cc85ca00c8b360608cfa33b8526903867a1298ab63af8c59060c0322cd87321728e5a39987b2369818210188821048c9e2ad96e22ff82a60c8a1d62d68a611ccc5ca1ff8282020463718d86327e243ef82483ee18e9ed91c5cf321c5472f050958d057c4f6141802239186560a48a5a8fc848e057864e4a6814259188ce0a7907a0e9934a4c2415f0a4895225987129a5814b057814a000472b2868a263e147274b893ae000472320f8142594967a27e90a9180c6e2179c0a618085e51c7d75e1b883361f380a5032c0b2032471b51882911c5c51a3ca8cf64ca84c91c4c96a14184f612342637909dda13c8261106c41a00046c34ee940a51882d5106c21a37384191afc6be1b047031d0a31637fa3211bdddda7748f8a0ae40d31ae84960e586f61f6401f00780d11bfc01e1f846f70078f610ebc01e0eb40830078081011c01e01146e70078e611b1c01e20a46c30078e351afc01e37746bb0078a01121c01e121461b0078619018c01e01846b700788451aac01ea2d466f007866d1a9c01e31e46a3007898d0b4c01e0b4469f0078c490d1c01e0d144fb00784f910cc01e10c46930078d191a3c01e65f468b0079b9d1a1c01e45e42d700782d519cc01e50f46670079425198c01ea9a465f00793e9196c01e4c3419b0078199195c01e4c8464f007897d191c01e3b646430078c3d00dc01e00d400f007800d14bc01e14b4283007828115ec01e15e462f007a60518ac01e949405b0078059149c01e149462700797dd187c01e5e7460b007943517dc01e4d745f30079221179c01e17945ef00786fd17ac01e4bd45d70079105174c01e70b45bf007a2c916bc01ea98458b0079ebd15fc01e7f04577007a9d115cc01e5ec456b))) (q (q (ReplayFast.packedGroup 6 0x94c04608887e63c88469089c75a001417b8fb8ee24fe408f2f8808e089817a22b864a33d8f024ee812214f880d089c0463d58eba11e417b279808e1cc804621c408f2f885ca1a792aa279808e81da37a2e585520e0880a091408f172869e06f92a9011cb6a2f58046089808e172869e4aaa0ae097409b099809a05e848d071c65605e9372136408f2f5804602382262da85ea27981c609382521a74283004869d05cc1720f283e9026c26605e8506878408f02393e20018c922f48bd696680460778f7a03e8aae020809a3e782d60a59662099859a2579dd1089cbd22f5808e01189e60b08be20a093e208942830b0828205989e69668be25058b4224688aa1b08a1d0a0ca2a2859299023c2920118bd62da808e27985ca1a792aa097865a972425f059872a2849299094d2aa15b81ba0fc93a5011c1de2f58b6a0a080460968292048825208f800602ac53602a4253394825d011d46202280460a084763948be208e869e0a080462f8826a001825219489be1768339094cb722f58bd209480460a0826a001850611d8e522e8817a96680fa50281de1a8872669b816699c837a1e1876a0cc426b08f8be1011cbd22f5825205e82820778b723de8082004829a3e785264f881621a7823617aa59a0f6865609a871201193a659880ae873a6d60b5426b966826a000429b09481de0208f9e2f48bd69668f7a00184ee141826b884829609aa19e188867e029429713b8506884a1e27c4836a18ea386029865286741630b083c205842830948bd22f58f7a0528062066a59a0a093ca94293e218580fa2f88ede172869e14f857e141a2f28c3a322336867e3ad9f610a0cbd22f58252066a59a0018416141a2f202289220d9a30d099ddc678684f212f42530778bd22f582520b085a609982ba777877a3e780a60a49dd25059dda966830a7718273194867e76e8c0674c42670948be1097ca6614e853e8e4425300482520978bd627c8725097c2522f592e21e180021b88c71094c69e2f4825e09492c1097c69e2dc975e05081de2f48bd62e88b6a29d8bde47d919e0ef907a2a68d5225d897a05989361ab42531e181de63e91fe49a91f646785aa2f58ba20e993a6354897625e8e2a059893633593161d24217050969a08583a643283c20b083be53e82ee4998c56614a45206d82fa46383020678c09085c3c20b083a643283be53e8c560bc83a64328c560ef94fa0f082c21728252434966e2ea89ee08581660bf8b263b0aa82914961e448920d085c3be53e83c20b085ca998419712984b9034c1de0fb80d2101401340c81923b38011064d03211d41770789ec1057cb42059413f16280a504cc14255740d705094c902cc2fa1e140af4d1803d02ac81e13e407f050819501bc922035816501ac142580401b1af8419001c07e0b9800665d813e0008122006806a06688ca02a853a0a5834602b806d02ac00204880aa14e834502ac2121d7a3d646e88ca257a7a614f83d501bc3d2048800214c853e13a83d611890c29d2406b19e82e6001862601f800200688ce048813e14c80a9006c4be14083b1001c01a01f82e604f8002001867a1bf80aa13580b201a88ce1998be213681e208e829a04e85361a18376064940a518908a0b78cde0cf406b01f801a0b9867a04f800200186fe02a84d612f848a01a806d02ac0aa12f8482122806e0788e3902acbe2078823a02a878e461906e04c829a0b3847227a413304e81422c740ab136a74213a406f0b081e614e84ad01ac1e208e84ae04e806a14d8499001c67a000801a001807e057847203e401b0f6813e14c8be205d813215080aa15280261138eea01b82721ada416006415f09984de13640ab04f85322f8817604c823a02a8c221169cea326854a150851e00082e601b82721a7801a354a8361988db24c240ab04f854a14c8be205d813208e80020f6807e1078aae026861e0c3806e1a085421a78272354801a18a838205786b61168f5202a415f11486d60578745006c0021a78d5235382e6006828e5fd830104cce520a0813105dc2e61bf8c924a98aae009842101fc6e604f82160b982f6000863601f86fe394835614c8be214f84021a7407f04f85020ea85320af82e6124807e3248be22ab853614e81e20268362097839202d813a0d783764b58175085c28208542e704f84362f8429707f82120a5429f0b9829e117443704f85ca10d843a4ee8476048813e14c80fa3cc842910ec0021a78d4e354801a04f83024ee812210e823a29483460bf90ca0dd85361b1443b000819a375843910dc0021a793ba10d843b19683d510dcdce37486263c882590f5c43a14083d50c0d036008429f07f81e60c0420b2498165057d32a197413f082800213d844a04f81660a782820208436a22815e391863e12f44370a080821128002082869e35384420a3871a197903644d8002353813e0bf8435110c002082869e354829e04f8a5e4b8824206e947904fc20a095820a296869e112829217a800211592a6) (ReplayFast.packedGroup 6 0xcf9f7618ca0790e2c11a0e2400f3088c2a00343ab0b3839306d824d073c07a0bb8ad63ba805e073854204381f2036438b043805d0e1cc2230a86910dec49e01442832da8b9211e408b0a08051020c08a020437733092c50dac1e6059407319a80710d9c0be04a42bb0ae82fd0d8c76201443573608e5e0bf409b077a92a026434324e82f5014c9320ef805105cc1b673a40530148171092c24a9c6406b0b782fd001c19e001405301486de01a433b04181120bb81b60e242b30688389072cc96099405324c83c20d8817201481ca1b883f5072c93246889320e9904a04783563c9868d04bceca047c62a0d5405324c80520ce836604783c20d586e22dc91ce060411f0d9833a24c80520f083420bf811e2ce82ee2fc8a7a07780fa28191564599bba48081ca0858bae63da47604b82d63bf83322c582b207c876e06884d1072c2ee0478bd2388a45e5b6812e0d582a63bd8bb23f68b960d2858235b81c90d9c1720d8c3be24c435f62e82fd0ced1be24c405324c91be24c83c224c80520ef81720bb8339014c14258c893204b83be05c835e08580521b889a10d7c9320ef817203e83562e6814258c83422e98b1a07780120bf8a0645992020d78bde1978c450d7cf2600843570bb81b60de433b20483390d1c2d601543431f189320ef81720bb83c20cec1b60e1430f0d089dd0bfcfe21d442f70d089d5078c1e20f142f30788f7d09ac1e209a42e70788a65063c1e206342c30788be1095c2560b0424709182c1093c24e0b0422b08a82c1088c2220b042df18082c10b5c6d20b042cf17182c10afca560b042bb29282c108ec23a0b0423708d82c108fc23e0b041bf06f82c106dc1b60b041ab06a82c106bc1ae0b041bb06e82c1068c1a20b0410704182c1044c1120b041a706982c1033c0ce17e40af0f880ad0aac7ca1f341ef14c877d019c1ee01941371cc81350a6ce761c3427f00b827d0a5c0462c8428301193ed09cc0464fd419f011819d09ac8c229a42672308895059c92a059426328e8165097c8fe05942532408165092c86e059423321d816508aca5205942232918165084c8ea0594203340816507fccf605941fb2438165043c10e059411b046816507cc8b205941e722b8165066cb3e059417b050960905cc142537416b05094e9058c142583415b050967104fc14253f413b050962104bc142590411f050933d003c64e003410b1e28005031c8b636f40b702d83ce04e903a41c816902cc776496847e449409b0048215022c08a6e581f26ed408b07f821274440837a59e0e0799cb1018c0a2327a59a7068796903405b0eb8001015c24a0b0404302580420158c9e9669c1a91e91cd015c096015a38a325a45e8ed4057010804618a805614b8122047853614e8ac5015c04243da521010c0960118056010805a8ed888e30a8c9601882c6048921604f40635058032042805e0a4823202c405b01580620118059018c0429528c1291740430158096010889294886463d780962248c261cd812e04885ce0a44043015809624280422d98bd21aa80463c682920e385c60314043242838e015809601180428ed86aa3b7847a2e28f1a031805b1718291010cada8ec887a29e890a0e38056011804204281220f884a20aa40433d68096010934e0314043010a549015c0963279c1a96687961094047018805a0a4804632793fd011c0620a4805a1498046015828e11e8c9a2ab405701680620a493fe01885ea0118292326847a1f9809a01680560b0808a03ea6de167830a020816209c9dd1022c06201693ca0a44083098832e141a211016c0620a4805a0f6805601880461c6808211e94163d6828e2518b060bb8b46327a3ee23a934e5c140830159ec1016c01200180560b0806217a8172020856e022805a052821208a9dd27758dd61a5405b022804601885ea020814e1f9847a016801201585d23b393faa71408b01185f1020c0560b08062080405b01680560b0806201181de1c681fa132814e1f9405b01881de01640570188046015871a11e40570568062077808217a808a19380462e68f523d787e63e5975e01581b600e804a499824e0908aee9cc84b69b582d62a6817a46295bd05ec3be1c9415b01885ea022864e0118786518847a1f9802a01291c64f8811e03e81c60598cda0a0408b018829101bc77e1cf4063172815a0668166022806e018826a001870a05e8be1056c08a3358159066cbe2022806e0188222022823e001812208e80464eea672419819a18a856a0de89be1b686b5088c08a04883da0118715033c0ce1188f32840408b022853a14d8046066862a15a838242b93bd066cece4fc408b14c806e0668be208f80fa0228429056c06e018812209a815a1c2800505ec69e023ccda03e406f023816601b82c228b8a2a17290a901bc06e172808e097869d056d2a63b3815901bc5ca094806e14f817a1898432143417b279924e01b8222023817a264406f09489e604893ba36b806d094c9e649382525268121)) (q (ReplayFast.packedGroup 6 0x353812202a800102fc0460428215018c08201884fe26440630208046085878a0bf806201640a31558341018c062020c2ce01cc1aa2644063011821626484fe4ee81461488072042402702e81e1002c062002854e00982ce05d809e3ba400b01882ce002817500fe06e84084668c6400b01885ca0bf82ce007808201882ce009800a17280a200f801e005806f2fc81de17282fe03e8bc2027876e0738cda04da0623cd806d028cbf232381fa9c580ee0638a7a0bb8675002c03e01882ce0078016028800a02f81f67999e567a79e9a79a846210f40bf009806207282cd028c06217282fe0b3801e020ca2e2828a320c392a101bc06e6cd876501bc466684876500fc06214c803d009c01e01882ce01b85320258546150808200985ca0bf80fa028800a0a780e2039895a22e830e1bc805202f96b21b787f605040bf066836a05b845901bc09601885ca0bf82ce007801607780fa01b80a328b8a2228c82324a6406f0338009018c01e0d581de00580fa007806e02880d20308e96007806e0288016065864e4d384ba128872207781fa9c58a7a0368c5a33b80620d980be0498675018c2fe3cc8061036cc3a06080ed030c016065864e12e84a21c8801e32f855e316808e03081fa9c5805e04a82a63afa401034c0a2007806e0778016065a3b60c78a7a07f820203483de4d382fe3cc86ca018822d034e6ea07780fa0058e95028c1de03e801e00580963a5809612e855e023c206015406f323835500ad21a121891e14f86f200a401f00780f900ac94a6f98ac27f3401f028802a0978252005806e486808e03d80d2007853604840d315480b3a5b8bc1007c02a0978252005806e486808e07780b23948212164a36e0f884a200782e608c805e4d180d9007c9e2635801e40d406f023802a0f7806e1728546152854202882120e08eea2e5823227882e5028c176023406f005802a094806d027c3c2208408f00a825e094801602382ce1cf408f00a825200582ce01bc1ee12e404b7aa81ea78e402b00a803f005812100ac49e00a827e38481a900ac01600a809600f82d2172806d00fc02a025809e06a82ce0bc826a14e853e9679c3a2f0402b0058292172802a01289820bc82cd00ac02a17283e2017835a4d1803e0b382f209a81d2a48404b027801602880a601282de02383ed012c1de03487be15d402b02781de005802a01281a20bf814e0a4812208e815612a815203e8cda0b780220d28c8e8e382663caa9190d2de3a7aa9f7a8cda07e18c839d0b7c0a202982de323a38e3c8a91a09940a30e380a21a686daa3c83fe1848b9e30a89860c742df3c983ad053c016048814e013c04e00a803a2f0876e05d41a317281a9027c09e00581a206a8122072c3e214d853a24b817506ac0160a441a300582c9028ced607240636d29a9a37c9b71005e40e1b88bc21e18016018821632780a20c783b206882fe35280fa16d81de0b381aa0058062085865217580521d8800107cc80201441ab40da215068c7860b783a9005c6e21e18426142842202883da00593460d281a2a43401710881aa0f680a210a838e0288c9e00583daa04948e1c8a58e0178b1609981f106ac0a20f68b1210a840606a9491101c3da0288b1210a8aea32794a2368840608a442b00e82b1109c6e21e184220e380a232780160f687221098432068934610a443309382420d9822910ac0160e380a2327872210a83da0ac949110ac0be06a8241109c60a4d344231b88bc1107c8de2af88e5106e1fe0d38f8a881441715385e9101c266a66a812900440328c8a0a4a843f317282fd0fbce520bf403300c8035050c14227643eb0508e8d0f9c14223b43d705085dd0f4c1421fc43cf05096890ecc14241e439f050a4210a6c1425844297050935509cc14253c426f0509691092c1424d941930f983e214a805217b81921bc86ee84f41930f983e214a805247485ed05fcc920b441470bf801208587fe05141373368a2e8c640870c8839d004c01202189461a240870048eaa007cf260a0401305f80120a58086007817e3b28ec60b18f261a281362e28b7e3c08192aab826a079419322daaad021c01e05f822a0218271007c17e00780a60778f2615d417f05fa40e198417f0a4819211d824a06680a6197817e0078046142866216282320848f1a09b419303e847605f801e01183ca06482fe0a6866290382cb0b382910a6c0fa02980e616e829a142858a1868322063429b3cc834e8818622866429790382733c986a509bc2ca5c1417f05f8282048a40e667417f3c981222f58476102817e9fa401f007829609c87be09b868a3d68bd6190829a00c83b23c185f607997050ecc29a08a815e2f0429b00783b23d78f5a3d4829a1a983b23d7801e1ef802e3258eca09943b31a282973c9801f11d8f3600c801e0a586060ec871e08a43b32f5866e8ee80320078296183802e0ec826619843b311d8f320ec8c9e19843cb33683c700482fd0ecc0a601183ae14b85ca02382fd0ebc516) (ReplayFast.packedGroup 6 0xfc801600386de1b88b5603b80fa04685b2021837d005c3c2003c016003835e1e14017024800f00687860018016013802a00f88224a6800e06281be06981ae4a8805e0d482ea95391aa33291b270c827a3474017001804e00a803e208929a003818a0fc80de08d80ba01581be06992a2125805e1b88326052811a332801637a82a68f740570068785013c01a030800600a803e45b801a457929a003818a01382ba4a8835246b92b60e682720f1821663d820d013c3f2095402b01a801a0fc806e1e1401b06d800f00f916e001803e0fc8be6077929a092882200383d201e92a224d9cea01382864508ef64ac92b64ae92be51d90a644e91ae45a805a279806a95488a2006802a037833a09c82da2cba98220e938e413831203985e2637807602d402b0fc8241006c06a73a807a4a883d20fc824222889e60a18ef60dc88222f980de0ce82720b68b2ea60904e941806620b8511003c0060fc81de00f915ea1a807a4a8929a00a84961f788a20158d6e00686e2003401b0f182161b7915e0a182e262a92b244ea98210b8586163801a0de4057920809900fc00600f93a6001803e0ec8172001803e056807e0bb803a3d3a1ce0cd8b7200a8b2601c927e27e90c607783f205e833a450920e01582264aba9b6007a49e0ad82aa029407f06d800600f947901cc00600f807a06e93a5016c3f2093403f01c84e201c803e0ae81de0fc83a61e1806e4c191f26ee805900fc07200f83a61d2407300f8baa06d9cea013807e1d080720588f4e2838b26483407f06d807b0fc82ba093407300a807d00fc03e01c818a0fc8242037824e01a8b26077930647e947623689ee9419cea0138b0a31a81de06283f2093806a4c191f64a483c60858f4a1d89cdaa418e8a25a85ea1bd84c615684e61e4403f00f878501cc03e27b81de0fc800a01a878606d9e7620b845d00fc1de0fc803e062800a01a806f0b5825500fc9ee07783f200a930647c91fa6ee947600f405b0f186de08598f604c403f1938b2609080de044810694180fa1db83ca0e9821647298f61b7813100ac3f201a8345003c0461ff86ba085400b03f8351001c10a01c805a0558082001800e00f809e005800a1d3808e14f854a15480fa00998d601e840200a809601b408f016809e00280161d3800612e808e128809602b407301680060fc8071027c006264403f001805a02a805a001803e002899100fc1de055800600380a20fc854a03e813600f809e10040a3016800601c409f00180a20fe405b00382c205b800601681260558596034810e00380be02781761db949a168812105bc16e0168126055800605f878a0c5417f075800d05bc082085405b055808200182161e28059055c156034415f88781863e2a215055c0820858f322d581531e08021020c00602040d32f0800d014c0d2014409b02682fd053c7060144147372a7a9050cdca0c0412b1ba85e5049c4fe0bf411b06082fd03dc9f201440f364c805103bc6ea0f540e71ba819d038c6ea0c140db37292fd031cdca0f340b33728bc5024d91e0bf40871ba86cd01ec5ae014406315c8051013e462014404b8c4805100eda3a01440273729035006c6ea20540132fb9a19001c006003804a30c8062006844605f80fa039838617280120a485ea0858412127855e0fd8002009846d006c062006856e15585e9006c006007801a00e80620a397f61598415006c00600786a608582fe018804a3098c2207780fa01e8c921038c9a029804e33682625b8819a3cf820a3bf808637180f2006863a8cf407b03d8291018c00600791520038bc28738175013e806086404b001801e03681de0038092172804a153855601381762f0806290f8b9a1dc404f024804a15385ca077800e40d8192013826a05d8bc203481c201e8eea0bb8119013c04a038800d012c09203e85ca0bf81de00380b240d804e098893a0318cda03b8049013c09217280b2003826a05d85ca91882fa2f0809e01382ee073811b057838a0cc83020ab83f502cc00e042881202c410b05d800d038c1da05d40930038176024829102fc11a2f040931938006007800e02f828e45485ea19c84a20fd80e20248bc215e856690f40e316894a102fc42200340630ed8812064403b0369035001c0620018046085800e034805202f82fe111829214980d217a80e200e81e1038c4b230993fd001c00e00180d327c817502fcd4e1ce40630b0800f018800e01180e1003c062003823e02f82cd003c10a193806208a82be0bf80fa336821603481de16d834e1e0a20a1d880a640d805200385fd042c06208a82be0bf80fa33681c6034c0d20b38292042821604980620af827608a412703482ce182864e018801e0af828e0a485ea324849e0498f3229c41273de82ce40d836207780fa0bf85b6061410b01880d2038c01e036c6623b38011034c0d24f880bd034c292018823e02f40cf4ee8015030c1121e140ab0058991020ceaa0048ece0a04063018808226493ba011821617282fe))))) (q (q (ReplayFast.packedGroup 5 0xa409700090264cc847500dc0020038032007802e088a71a07783a60b38cca01580fa01a80368778f328794013000a5a64098daa36d85f5002c00a004402700983e9024c36e00440874c18011020c092004407b2ed801101dc08600440732b3801101bc116004406301e8011017cd5a004405b01c8011015c85a004405324d8011013cbaa004403f014801100cc02e00c403b9c690b500cc1be093800e0b3401b0048baa24d8075005c1660078209004c02e03481b6034801a037803e01582ee026800e0098216077a1ce00e8b722e38b962e6804e00c91f26ee9142038805a1db8112091801e2d18efe409a5a200489c20dd8015016c1062d186e2465404f034803e015802604b8215006c03e006403302a81de01680a263e806e279803100fc3be02a40273de8001006c6de0154003000800e03d400303b821607780023cc80fe0574003003800203d80ce0a440030008216006802e0b24003085801a00b80ee0f6803e104840e0298782000805e009805a02b8b3602ca3560ef8b6201583220c686fe0368efe02584d20ac80d1009c216006803e10380a61e0800201780fa01a80ee2a280263a8a6e20b18082130832a0cb833e0c2854a03284cd00fc102a0480272a2802e077821603b80fa01a810e1068bfa46493d618b803601387821d88f8a2d580c2088803e1e18062009410f00b801a0b3410308580eea0480af006802e8f7805a01780021e080a619480fa02b82ce87fa212867a1e20409f11042c3be332410300d89d103fc06a03e40ef07780ee1a08f260a4825a03dc02e0b340ef3c980a6054821500cc2f60314017005820a5b881e63b38ec600c40e7390813900bc3c200b40470a08f22102402f2f08b561b786e20a180fa208817603d8756023916e641881200b8129003c0460068215001c00e0018145038c00605640430018041037c00605e40db050800d034c0064e940c700380064aa40c31c0800d02fc00e001889902ec1b200340b70f9800d02cc006036800d02bc0c600340ab0019299028c006a6d409f380800d026c0064314097003800602c4093040800d023c80600340879be800d020c5be0034063001806101fda76003407b961800d01dda0a00340734a3800d01be476003406b16d800d019cd72003405f352800d016c00659840570018745014ca12003404f37e800d00fc0062f64037336800d00ace260034027009800d006c5c2003401714681fe00d400f00380162f080520f180e2) (ReplayFast.packedGroup 4 0x7a71a2a682ce00d400b00080060059272035400700580020778006002915e0088bf600e8012969874a35b806d00ec00200381de0088006002915e02191f246991ca016874a00c801e9c690b600b82ce06f803700d80f9008c006002915e01380be077802e00a874a014802247280669bf80723f680ba1b780e5008c14e000400b0bb8049001c022002803a01180064a8800200f81de1b880fa029806a0f28756020821e409916d011c00e00b803a0b3800e00c801e000a71a1b880fa33280a601a80561d5848d00ec00e000803a00c8046007a71a03e82961b8801202986de09b8756023829900ec00e00b82ce00b80060e4400b0038022077802e457803a001874a002818a0b3824d00ec00e00080224578032007803a011c00e000803200781de02191fa51d804e00b80560178e8a03e806a0f2809e0248d6e2278282278823a12387562d54037003800200c801e01581de02191fa51d804e01a83ca02780928778d6e227804627840231b8800200b80a61d5802200a9026018803645740630008f260474037472801a1d2402b0888031005c036a1a83a6083800e2d192a220880c600b81de1f5809645b80b601d8ef601f82d60189262227801633580fe)) (q (ReplayFast.packedGroup 3 0x680120078b0a0ef81de0e882da9848ef6450808e02992b244e938e1ac86fa10b802a0098cca19fa71a0108e9500ac006000800a077801e008801a0e891424ac94764ab8f4e0ef807a4a8802a0f280ea015841d008c00a0ef801245b401f00180f1006c2a20064017279803203140130058011006c0061e140170008efe409a10642b401300080060028e220b180a640981de00483960a28109004c00200180a6905875607c8785002c002001802e002802a05a827200580d6022801a49c813d002c00e000800609c81de00580d600b808647c91a6002813e016816a00c81ba) (ReplayFast.packedGroup 0 0x283ba00382ce0058006002800203e8022))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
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
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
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
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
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
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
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
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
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
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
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
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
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
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2171:=zu 41 0 [43,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2738:=zu 53 0 [52,55,21] (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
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
  have Z2840:=m.sepC 55 (by decide)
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
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  intro h16 h32 h70 h78 h84 h87 h92 h96 h112 h118 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32707 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 63 0 [62,61,47] (by decide)),(zp false [17,23,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z907,(R (zp true [47,62] [32] 0 0 (by decide)) u112 112),Z907,Z907⟩,⟨Z1614,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1614,Z1614⟩,⟨bk49.1.1.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z167,(zb 23 0 (by decide)),(zp false [18,39,63] [] 0 0 (by decide)),Z167⟩,⟨Z1114,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z1114,Z1114⟩,⟨Z1876,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z1876,Z1876⟩,⟨(R u124 Z2671 124),(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z361 16),(zb 47 4 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),(R u16 Z361 16)⟩,⟨Z1301,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨Z2057,(zp false [18,29] [40] 1 0 (by decide)),Z2057,Z2057⟩,⟨Z2854,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z2854,Z2854⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [33,53,57] [] 0 0 (by decide)) u118 118),bk107.1.1.1.2.2.1⟩,⟨Z1487,(zp true [14,55,61] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk107.2.1.1.2.1.1,(zp false [30,51] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [9,23,29] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 0 1 (by decide)),(zp false [17,30,33] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R Z959 u23 23),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [38,55,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.1,(zp false [3,18,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 28 1 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),bk1.2.2.1.2.1.1⟩,⟨(R u87 Z1179 87),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨bk109.1.1.2.1.2,(zp false [6,30] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2743,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z2743,Z2743⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zb 53 4 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1328 u28 28),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2079,(zp false [20,30] [46] 0 1 (by decide)),Z2079,Z2079⟩,⟨Z2876,(R (R (zp false [5,53,57] [] 0 0 (by decide)) u70 70) u118 118),Z2876,Z2876⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R (zp false [53,54,63] [] 0 0 (by decide)) u118 118),bk45.1.1.2.1.2.1⟩,⟨Z1515,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),Z1515,Z1515⟩,⟨bk107.2.1.1.2.2.1,(zp false [39,57] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3105,(zp false [9,29,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 6 0 (by decide)),(R (zp false [17,53,54] [] 0 0 (by decide)) u118 118),bk1.1.2.2.1.2.2⟩,⟨Z1008,(zp true [7,26,28] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1774,(zp false [3,18] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,24,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z272,(zb 33 4 (by decide)),(R (zp false [20,53,63] [] 0 0 (by decide)) u118 118),Z272⟩,⟨(R u87 Z1195 87),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1970,(zp false [9,33] [40] 1 0 (by decide)),Z1970,Z1970⟩,⟨(R Z2810 u23 23),(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z472,(m.conC 2 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),Z472⟩,⟨(R u92 Z1348 92),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [23,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.2.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u32 Z1532 32),(zp true [21,55,61] [] 0 0 (by decide)),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3171,(R (zp false [9,53,63] [] 0 0 (by decide)) u118 118),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 17 2 (by decide)),(R (zp false [18,24,53] [] 0 0 (by decide)) u118 118),bk65.2.1.2.1.1⟩,⟨Z1098,(zp true [7,55,61] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1837,(zp false [3,63] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u87 Z340 87),(zb 41 1 (by decide)),(zp false [23,29,63] [] 0 0 (by decide)),(R u87 Z340 87)⟩,⟨(R Z1224 u23 23),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2028,(zp false [17,29] [46] 0 1 (by decide)),Z2028,Z2028⟩,⟨(R u87 Z2833 87),(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [11] [16,32] 0 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u118 118),(R Z507 u78 78)⟩,⟨(R u92 Z1390 92),(zp true [14,21,61] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.2.1.1.1.1,(zp false [24,63] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u124 Z2976 124),(zp false [9,17,29] [] 0 0 (by decide)),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(zp true [26,62] [32] 0 1 (by decide)),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,6,63] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R Z3210 u118 118),(zp false [17,20,29] [] 0 0 (by decide)),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u32 (zu 63 0 [62,47,31] (by decide)) 32),(zp false [17,24,51] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z928,(zp true [7,11,14] [] 0 0 (by decide)),Z928,Z928⟩,⟨(R u87 Z1618 87),(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk49.1.1.2.1.1,(zp false [3,17,63] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z178,(zb 24 1 (by decide)),(R (zp false [18,53,57] [] 0 0 (by decide)) u118 118),Z178⟩,⟨Z1126,(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),Z1126,Z1126⟩,⟨Z1880,(R (R (zp false [5,53] [46] 0 1 (by decide)) u70 70) u118 118),Z1880,Z1880⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z366,(zb 48 2 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u118 118),Z366⟩,⟨Z1306,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨Z2061,(zp false [18,39] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨Z2858,(R (R (zp false [5,30,53] [] 0 0 (by decide)) u70 70) u118 118),Z2858,Z2858⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(zp false [39,51,54] [] 0 0 (by decide)),(R Z589 u28 28)⟩,⟨Z1493,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u112 112),Z1493,Z1493⟩,⟨bk107.2.1.1.2.1.2,(zp false [30,57] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [9,23,53] [] 0 0 (by decide)) u118 118),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 0 4 (by decide)),(zp false [17,30,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R u87 Z980 87),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [41,61,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 5 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u118 118),bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1183 87),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1943,(zp false [6,57] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2750,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z404 u80 80),(zb 54 2 (by decide)),(zp false [24,33,63] [] 0 0 (by decide)),(R Z404 u80 80)⟩,⟨(R u92 Z1335 92),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2088,(R (zp false [20,53] [40] 1 0 (by decide)) u118 118),Z2088,Z2088⟩,⟨Z2886,(zp false [6,17,29] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1519,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1519,Z1519⟩,⟨bk45.1.2.1.2.2.1,(zp false [51,54] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk109.2.2.2.1.2.2,(zp false [9,30,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 6 5 (by decide)),(zp false [17,57,63] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R Z1065 u23 23),(zp true [7,35,37] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1780,(zp false [3,24] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z321 u23 23),(zb 35 2 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),(R Z321 u23 23)⟩,⟨(R u87 Z1200 87),(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R (R Z1992 u70 70) u118 118),(zp false [9,54] [40] 1 0 (by decide)),(R (R Z1992 u70 70) u118 118),(R (R Z1992 u70 70) u118 118)⟩,⟨Z2818,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2818,Z2818⟩⟩,⟨⟨Z478,(zb 61 1 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z478⟩,⟨Z1352,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1352,Z1352⟩,⟨Z2175,(zp false [23,57] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2953,(zp false [6,29,63] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R (R (zp true [19,47] [16] 1 0 (by decide)) u84 84) u112 112),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1536,(R (zp true [25,28,47] [] 0 0 (by decide)) u112 112),Z1536,Z1536⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3182,(zp false [17,18,23] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 18 0 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1102,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1856,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z1856,Z1856⟩,⟨Z2626,(zp false [3,39,51] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z344,(zb 41 5 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),Z344⟩,⟨Z1243,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z1243,Z1243⟩,⟨Z2043,(zp false [17,39] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2842,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u118 118),Z2842,Z2842⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(zp false [29,57,63] [] 0 0 (by decide)),(R Z511 u78 78)⟩,⟨Z1412,(zp true [14,26,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.1.2.1.2.2.1,(zp false [29,33] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u124 Z2986 124),(R (zp false [9,17,53] [] 0 0 (by decide)) u118 118),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [35,38] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u32 Z1576 32),(zp true [28,37,62] [] 0 0 (by decide)),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,9,33] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3234,(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u32 (zu 63 0 [55,47,31] (by decide)) 32),(zp false [17,29,30] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z932 u84 84),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u32 Z1629 32),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨bk113.1.1.1.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z188 u84 84),(zb 25 0 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),(R Z188 u84 84)⟩,⟨(R (R Z1144 u70 70) u118 118),(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),(R (R Z1144 u70 70) u118 118),(R (R Z1144 u70 70) u118 118)⟩,⟨Z1886,(zp false [6,9] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z370 16),(zb 51 0 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),(R u16 Z370 16)⟩,⟨Z1314,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨Z2065,(zp false [18,54] [40] 1 0 (by decide)),Z2065,Z2065⟩,⟨Z2864,(R (R (zp false [5,39,53] [] 0 0 (by decide)) u70 70) u118 118),Z2864,Z2864⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R (zp false [39,53,57] [] 0 0 (by decide)) u118 118),(R u92 Z605 92)⟩,⟨Z1498,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1498,Z1498⟩,⟨bk43.2.1.2.1.1,(zp false [33,51] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u124 Z3089 124),(zp false [9,24,30] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨Z35,(zb 3 0 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),Z35⟩,⟨Z992,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z992,Z992⟩,⟨Z1754,(zp true [55,61,62] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,23,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z261,(zb 31 3 (by decide)),(R (zp false [20,33,53] [] 0 0 (by decide)) u118 118),Z261⟩,⟨(R u87 Z1187 87),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1956,(zp false [9,20] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨Z2757,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z2757,Z2757⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 55 0 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1340,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1340,Z1340⟩,⟨(R Z2097 u112 112),(zp false [20,63] [40] 1 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z2890 u118 118),(zp false [6,18,29] [] 0 0 (by decide)),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u16 Z683 16),(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u32 Z1523 32),(zp true [21,35,37] [] 0 0 (by decide)),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [53,57] [40] 1 0 (by decide)) u118 118),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [9,39,53] [] 0 0 (by decide)) u118 118),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 9 4 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R u87 Z1071 87),(zp true [7,37,55] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,33] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2575,(R (zp false [3,29,53] [] 0 0 (by decide)) u118 118),Z2575,Z2575⟩⟩,⟨⟨Z328,(zb 37 3 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z328⟩,⟨Z1214,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z1214,Z1214⟩,⟨Z1996,(zp false [17,18] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u87 Z2822 87),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z485,(zb 61 4 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u118 118),Z485⟩,⟨Z1371,(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨Z2196,(zp false [24,30] [40] 1 0 (by decide)),Z2196,Z2196⟩,⟨Z2965,(R (zp false [6,51,53] [] 0 0 (by decide)) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1552,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z1552,Z1552⟩,⟨Z2329,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),Z2329,Z2329⟩,⟨Z3197,(zp false [17,18,39] [] 0 0 (by decide)),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z158,(zb 18 4 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),Z158⟩,⟨Z1106,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1106,Z1106⟩,⟨Z1862,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z1862,Z1862⟩,⟨(R Z2650 u60 60),(zp false [3,39,63] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z353,(zb 42 4 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u118 118),Z353⟩,⟨Z1266,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1266,Z1266⟩,⟨Z2048,(R (zp false [17,53] [46] 0 1 (by decide)) u118 118),Z2048,Z2048⟩,⟨Z2846,(R (zp false [5,24,30] [] 0 0 (by decide)) u70 70),Z2846,Z2846⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,47] [16] 0 0 (by decide)) u112 112),(zp false [30,51,57] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨(R u124 (R u92 Z1455 92) 124),(zp true [14,35,55] [] 0 0 (by decide)),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u118 118),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2991,(zp false [9,18,33] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1584,(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,17,18] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3241,(zp false [17,23,24] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u124 (zu 63 1 [61,59,55] (by decide)) 124),(R (zp false [17,29,53] [] 0 0 (by decide)) u118 118),bk65.1.1.1.1.1⟩,⟨Z944,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z944,Z944⟩,⟨(R u32 (R u16 Z1641 16) 32),(zp true [37,55,61] [] 0 0 (by decide)),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 26 0 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R Z193 u84 84)⟩,⟨(R u87 Z1175 87),(zp true [11,37,41] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1890,(zp false [6,23] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨(R Z2731 u118 118),(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z385,(zb 51 5 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z385⟩,⟨Z1324,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨Z2069,(zp false [20,24] [40] 1 0 (by decide)),Z2069,Z2069⟩,⟨Z2872,(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),Z2872,Z2872⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R (zp false [51,53,57] [] 0 0 (by decide)) u118 118),(R Z613 u80 80)⟩,⟨Z1503,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112),Z1503,Z1503⟩,⟨bk107.2.1.2.1.2.1,(zp false [33,63] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [9,24,57] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 5 0 (by decide)),(R (zp false [17,51,53] [] 0 0 (by decide)) u118 118),bk1.1.2.1.2.1.1⟩,⟨Z999,(zp true [7,21,37] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1769,(zp false [3,6] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk49.1.2.2.2.1,(zp false [3,23,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z268,(zb 33 0 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),Z268⟩,⟨(R u87 Z1191 87),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1965,(zp false [9,29] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨Z2795,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),Z2795,Z2795⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 55 4 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨(R u92 Z1344 92),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2102,(zp false [23,29] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨bk113.2.2.2.1.2.2,(zp false [6,23,30] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z724,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),Z724,Z724⟩,⟨Z1528,(zp true [21,41,55] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk109.1.2.2.1.2,(zp false [54,63] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk109.2.2.1.2.1,(zp false [9,51,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 13 5 (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1093,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z1093,Z1093⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,51] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z333,(zb 38 4 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),Z333⟩,⟨(R u32 Z1218 32),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2020,(zp false [17,23] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R u87 Z2829 87),(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z500,(zb 62 2 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z500⟩,⟨(R Z1385 u28 28),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2204,(R (zp false [24,53] [40] 1 0 (by decide)) u118 118),Z2204,Z2204⟩,⟨Z2971,(R (zp false [6,53,63] [] 0 0 (by decide)) u118 118),Z2971,Z2971⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R Z1567 u96 96),(zp true [26,28,62] [] 0 0 (by decide)),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨(R Z3206 u118 118),(zp false [17,18,57] [] 0 0 (by decide)),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z163,(zb 20 2 (by decide)),(R (zp false [18,30,53] [] 0 0 (by decide)) u118 118),Z163⟩,⟨Z1110,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z1110,Z1110⟩,⟨Z1869,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),Z1869,Z1869⟩,⟨Z2660,(zp false [3,51,63] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z357,(zb 47 0 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),Z357⟩,⟨Z1278,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),Z1278,Z1278⟩,⟨Z2052,(zp false [17,63] [46] 0 1 (by decide)),Z2052,Z2052⟩,⟨Z2850,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z2850,Z2850⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(R (zp false [33,39,53] [] 0 0 (by decide)) u118 118),bk107.1.1.1.1.2.1⟩,⟨Z1468,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1468,Z1468⟩,⟨bk107.1.2.2.1.2.1,(zp false [29,57] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk43.2.2.2.2.2.2,(zp false [9,20,29] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨Z897,(R (zp true [47,55] [32] 0 0 (by decide)) u112 112),Z897,Z897⟩,⟨Z1610,(zp true [35,37,41] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,17,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3261,(zp false [17,23,39] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u32 (zu 63 0 [62,61,31] (by decide)) 32),(zp false [17,24,29] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z908,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z908,Z908⟩,⟨(R u87 Z1615 87),(zp true [35,38,55] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,17,53] [] 0 0 (by decide)) u118 118),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z172,(zb 23 1 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),Z172⟩,⟨Z1115,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z1115,Z1115⟩,⟨Z1877,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),Z1877,Z1877⟩,⟨(R Z2677 u84 84),(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z363,(m.conC 10 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),Z363⟩,⟨Z1302,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1302,Z1302⟩,⟨Z2058,(zp false [18,30] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨Z2855,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),Z2855,Z2855⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,47] [16] 0 0 (by decide)) u112 112),(R (zp false [33,53,63] [] 0 0 (by decide)) u118 118),bk107.1.1.1.2.2.2⟩,⟨Z1488,(zp true [14,55,62] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [30,53] [40] 1 0 (by decide)) u118 118),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [9,23,30] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 0 2 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z960,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z960,Z960⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 28 2 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u87 Z1180 87),(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,33] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2747,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z2747,Z2747⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zb 53 5 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),(R (R Z401 u70 70) u80 80)⟩,⟨(R Z1330 u28 28),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2082,(zp false [20,33] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨Z2883,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u70 70) u118 118),Z2883,Z2883⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R (zp false [53,57,63] [] 0 0 (by decide)) u118 118),bk109.1.1.1.2.1⟩,⟨Z1516,(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),Z1516,Z1516⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [39,63] [40] 1 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨bk45.2.2.2.2.1.1,(zp false [9,29,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 6 1 (by decide)),(R (zp false [17,53,57] [] 0 0 (by decide)) u118 118),bk1.1.2.2.2.1.1⟩,⟨Z1042,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z1042,Z1042⟩,⟨Z1775,(zp false [3,18] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,24,53] [] 0 0 (by decide)) u118 118),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z273,(zb 33 5 (by decide)),(zp false [20,54,63] [] 0 0 (by decide)),Z273⟩,⟨(R u87 Z1197 87),(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1980,(zp false [9,39] [40] 1 0 (by decide)),Z1980,Z1980⟩,⟨Z2815,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z2815,Z2815⟩⟩,⟨⟨Z474,(m.conC 8 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z474⟩,⟨(R u92 Z1349 92),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [23,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2942,(zp false [6,29,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1533 32),(zp true [21,61,62] [] 0 0 (by decide)),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3173,(zp false [9,54,63] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 17 3 (by decide)),(zp false [18,24,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1099,(zp true [7,55,62] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1849,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z1849,Z1849⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,33,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z341,(zb 41 2 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),Z341⟩,⟨(R u87 Z1230 87),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2029,(zp false [17,30] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨Z2834,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),Z2834,Z2834⟩⟩,⟨⟨(R Z508 u78 78),(zp true [7,11] [32] 0 1 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u118 118),(R Z508 u78 78)⟩,⟨(R u92 Z1391 92),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [29,30] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u124 Z2983 124),(zp false [9,17,30] [] 0 0 (by decide)),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z799 16),(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),(R u16 Z799 16),(R u16 Z799 16)⟩,⟨Z1572,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1572,Z1572⟩,⟨bk45.2.1.2.1.1,(zp false [3,9,17] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3211,(zp false [17,20,30] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zu 63 0 [61,55,47] (by decide)),(R (zp false [17,24,53] [] 0 0 (by decide)) u118 118),bk1.1.1.2.1.2.2⟩,⟨Z929,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z929,Z929⟩,⟨(R Z1621 u96 96),(zp true [35,61,62] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,18,20] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z180,(zb 24 2 (by decide)),(R (zp false [18,53,63] [] 0 0 (by decide)) u118 118),Z180⟩,⟨Z1132,(zp true [11,21,55] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1882,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z1882,Z1882⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z367 16),(zb 48 3 (by decide)),(R (zp false [23,53,63] [] 0 0 (by decide)) u118 118),(R u16 Z367 16)⟩,⟨Z1307,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1307,Z1307⟩,⟨Z2062,(zp false [18,51] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨Z2859,(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),Z2859,Z2859⟩⟩,⟨⟨Z593,(zp true [11,55] [32] 0 1 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),Z593⟩,⟨Z1494,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),Z1494,Z1494⟩,⟨(R u107 Z2241 107),(zp false [30,63] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [9,23,57] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 4 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R u87 Z981 87),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1731,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),Z1731,Z1731⟩,⟨bk113.1.1.1.1.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 31 0 (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R u87 Z1184 87),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1950,(zp false [6,63] [46] 0 1 (by decide)),Z1950,Z1950⟩,⟨Z2754,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z2754,Z2754⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(m.conC 3 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),(R (R Z405 u70 70) u80 80)⟩,⟨(R u92 Z1336 92),(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2091,(R (zp false [20,53] [46] 0 1 (by decide)) u118 118),Z2091,Z2091⟩,⟨(R Z2887 u118 118),(zp false [6,17,39] [] 0 0 (by decide)),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u32 Z1520 32),(zp true [21,28,37] [] 0 0 (by decide)),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨bk45.1.2.1.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [9,33,51] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 9 0 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1067,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z1067,Z1067⟩,⟨Z1781,(zp false [3,29] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z322,(zb 35 3 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),Z322⟩,⟨Z1201,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1201,Z1201⟩,⟨(R (R Z1993 u70 70) u118 118),(zp false [9,57] [40] 1 0 (by decide)),(R (R Z1993 u70 70) u118 118),(R (R Z1993 u70 70) u118 118)⟩,⟨Z2819,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2819,Z2819⟩⟩,⟨⟨Z480,(m.conC 7 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),Z480⟩,⟨Z1353,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),Z1353,Z1353⟩,⟨Z2176,(zp false [23,57] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2956,(zp false [6,30,39] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨(R u16 Z781 16),(R (R (zp true [19,47] [32] 0 1 (by decide)) u84 84) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1538,(zp true [25,28,61] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3185,(zp false [17,18,24] [] 0 0 (by decide)),Z3185,Z3185⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 18 1 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1103,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨Z1858,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z1858,Z1858⟩,⟨Z2628,(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z345 87),(zb 42 0 (by decide)),(zp false [23,30,63] [] 0 0 (by decide)),(R u87 Z345 87)⟩,⟨(R (R Z1253 u84 84) u96 96),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2044,(zp false [17,51] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨Z2843,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),Z2843,Z2843⟩⟩,⟨⟨Z512,(zp true [7,14] [32] 0 1 (by decide)),(zp false [30,33,63] [] 0 0 (by decide)),Z512⟩,⟨(R u92 Z1442 92),(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [29,39] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u124 Z2988 124),(zp false [9,17,57] [] 0 0 (by decide)),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [35,61] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u32 Z1578 32),(R (zp true [28,38,47] [] 0 0 (by decide)) u112 112),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk109.2.1.2.1.2,(zp false [3,9,39] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3235,(zp false [17,20,54] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u124 (zu 63 1 [62,61,59] (by decide)) 124),(zp false [17,29,33] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z933 u84 84),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u32 (R u16 Z1633 16) 32),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 25 1 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),(R Z190 u84 84)⟩,⟨(R (R Z1145 u70 70) u118 118),(zp true [11,28,61] [] 0 0 (by decide)),(R (R Z1145 u70 70) u118 118),(R (R Z1145 u70 70) u118 118)⟩,⟨Z1887,(zp false [6,17] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z371 16),(zb 51 1 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),(R u16 Z371 16)⟩,⟨Z1315,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2066,(zp false [18,57] [40] 1 0 (by decide)),Z2066,Z2066⟩,⟨Z2865,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),Z2865,Z2865⟩⟩,⟨⟨Z606,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [39,53,63] [] 0 0 (by decide)) u118 118),Z606⟩,⟨Z1499,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),Z1499,Z1499⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [33,53] [40] 1 0 (by decide)) u118 118),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [9,24,39] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 3 2 (by decide)),(R (zp false [17,39,53] [] 0 0 (by decide)) u118 118),bk1.1.2.1.2.1.2⟩,⟨Z993,(zp true [7,14,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1755,(zp false [20] [40,46] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z262,(zb 31 4 (by decide)),(R (zp false [20,39,53] [] 0 0 (by decide)) u118 118),Z262⟩,⟨(R u87 Z1188 87),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1959,(zp false [9,23] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨Z2759,(R (R (zp false [5,17,53] [] 0 0 (by decide)) u70 70) u118 118),Z2759,Z2759⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 55 2 (by decide)),(R (zp false [24,53,57] [] 0 0 (by decide)) u118 118),bk65.2.2.2.2.2.2⟩,⟨Z1341,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z1341,Z1341⟩,⟨(R Z2099 u112 112),(zp false [20,63] [46] 0 1 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2892 u118 118),(zp false [6,18,39] [] 0 0 (by decide)),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [13,47] [32] 0 0 (by decide)) u78 78) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1525,(zp true [21,37,41] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [53,63] [40] 1 0 (by decide)) u118 118),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 11 2 (by decide)),(R (zp false [18,20,53] [] 0 0 (by decide)) u118 118),(R Z87 u70 70)⟩,⟨(R u87 Z1072 87),(zp true [7,37,62] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨bk43.1.2.1.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u87 Z329 87),(zb 38 0 (by decide)),(zp false [23,24,63] [] 0 0 (by decide)),(R u87 Z329 87)⟩,⟨(R u32 Z1215 32),(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84) u112 112),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2006,(zp false [17,18] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨(R u87 Z2823 87),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z489,(zb 62 0 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z489⟩,⟨(R Z1381 u28 28),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2201,(zp false [24,30] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z2966,(zp false [6,51,57] [] 0 0 (by decide)),Z2966,Z2966⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1554,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1554,Z1554⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [3,5,53] [] 0 0 (by decide)) u70 70) u118 118),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3200,(zp false [17,18,51] [] 0 0 (by decide)),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z160,(zb 18 5 (by decide)),(zp false [18,29,63] [] 0 0 (by decide)),Z160⟩,⟨Z1107,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨Z1863,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z1863,Z1863⟩,⟨Z2651,(R (zp false [3,51,53] [] 0 0 (by decide)) u118 118),Z2651,Z2651⟩⟩,⟨⟨Z354,(zb 44 1 (by decide)),(zp false [23,33,63] [] 0 0 (by decide)),Z354⟩,⟨Z1267,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1267,Z1267⟩,⟨Z2049,(zp false [17,54] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2847,(R (R (zp false [5,24,53] [] 0 0 (by decide)) u70 70) u118 118),Z2847,Z2847⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),(zp false [30,51,63] [] 0 0 (by decide)),bk43.1.1.1.2.2.2⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [29,53] [46] 0 1 (by decide)) u118 118),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2997,(zp false [9,18,51] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1585,(R (zp true [28,47,61] [] 0 0 (by decide)) u112 112),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,17,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3246,(zp false [17,23,29] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96) u112 112),(zp false [17,29,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z945,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z945,Z945⟩,⟨(R u32 (R u16 Z1645 16) 32),(zp true [37,55,62] [] 0 0 (by decide)),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,18,53] [] 0 0 (by decide)) u118 118),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z194,(zb 26 1 (by decide)),(zp false [20,23,63] [] 0 0 (by decide)),Z194⟩,⟨(R u87 Z1176 87),(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨bk45.1.1.2.2.1,(zp false [6,24] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2736,(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),Z2736,Z2736⟩⟩,⟨⟨Z386,(zb 53 0 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),Z386⟩,⟨Z1325,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),Z1325,Z1325⟩,⟨Z2072,(zp false [20,29] [40] 1 0 (by decide)),Z2072,Z2072⟩,⟨Z2873,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),Z2873,Z2873⟩⟩,⟨⟨Z618,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (zp false [51,53,63] [] 0 0 (by decide)) u118 118),Z618⟩,⟨Z1510,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112),Z1510,Z1510⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [39,51] [40] 1 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨(R u124 (R u92 Z3097 92) 124),(zp false [9,24,63] [] 0 0 (by decide)),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 5 2 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1001,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z1001,Z1001⟩,⟨Z1770,(zp false [3,9] [40] 1 0 (by decide)),Z1770,Z1770⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,23,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z269,(zb 33 1 (by decide)),(zp false [20,51,63] [] 0 0 (by decide)),Z269⟩,⟨(R u87 Z1192 87),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1966,(zp false [9,29] [46] 0 1 (by decide)),Z1966,Z1966⟩,⟨Z2801,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),Z2801,Z2801⟩⟩,⟨⟨Z455,(zb 57 0 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),Z455⟩,⟨(R u92 Z1345 92),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [23,29] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.2.1.1,(zp false [6,23,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1529,(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),Z1529,Z1529⟩,⟨bk109.2.1.1.2.2.1,(zp false [57,63] [40] 1 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3153,(zp false [9,51,57] [] 0 0 (by decide)),Z3153,Z3153⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 15 0 (by decide)),(zp false [18,23,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1095,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z1095,Z1095⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [3,53] [40] 1 0 (by decide)) u118 118),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z334 87),(zb 39 1 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u118 118),(R u87 Z334 87)⟩,⟨(R u32 Z1219 32),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,(zp false [17,23] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2830,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z2830,Z2830⟩⟩,⟨⟨Z501,(zb 62 3 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),Z501⟩,⟨(R u92 Z1387 92),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2205,(zp false [24,54] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨(R Z2972 u60 60),(zp false [9,17,18] [] 0 0 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R (zp true [26,47] [32] 0 0 (by decide)) u112 112),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨bk45.2.1.2.2.1,(zp false [3,6,30] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3207,(zp false [17,18,63] [] 0 0 (by decide)),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z164,(zb 20 3 (by decide)),(zp false [18,30,57] [] 0 0 (by decide)),Z164⟩,⟨Z1111,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨Z1870,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),Z1870,Z1870⟩,⟨(R u124 Z2662 124),(R (zp false [3,53,57] [] 0 0 (by decide)) u118 118),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z358 16),(zb 47 1 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨Z1279,(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨Z2053,(zp false [18,20] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨Z2851,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z2851,Z2851⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(zp false [33,39,63] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1471,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1471,Z1471⟩,⟨bk107.1.2.2.1.2.2,(zp false [29,63] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [9,20,53] [] 0 0 (by decide)) u118 118),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z904,(R (zp true [47,61] [16] 1 0 (by decide)) u112 112),Z904,Z904⟩,⟨Z1611,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1611,Z1611⟩,⟨(R u16 Z2455 16),(zp false [3,17,30] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3262,(zp false [17,23,51] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 63 0 [62,55,47] (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z926,(zp true [61,62] [32] 0 1 (by decide)),Z926,Z926⟩,⟨(R u87 Z1616 87),(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk49.1.1.1.1.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z174,(zb 23 5 (by decide)),(zp false [18,51,57] [] 0 0 (by decide)),Z174⟩,⟨Z1122,(zp true [11,14,61] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1878,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),Z1878,Z1878⟩,⟨Z2681,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z364 16),(zb 47 5 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),(R u16 Z364 16)⟩,⟨Z1304,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨Z2059,(zp false [18,30] [46] 0 1 (by decide)),Z2059,Z2059⟩,⟨Z2856,(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),Z2856,Z2856⟩⟩,⟨⟨Z565,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),(zp false [33,57,63] [] 0 0 (by decide)),Z565⟩,⟨Z1489,(R (zp true [19,21,37] [] 0 0 (by decide)) u84 84),Z1489,Z1489⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [30,53] [46] 0 1 (by decide)) u118 118),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.2.1.1,(zp false [9,23,33] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 2 (by decide)),(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),bk65.1.1.2.2.2.1⟩,⟨(R Z962 u23 23),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 28 4 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨(R u87 Z1181 87),(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,51] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2748,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),Z2748,Z2748⟩⟩,⟨⟨(R Z402 u70 70),(zb 54 0 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),(R Z402 u70 70)⟩,⟨(R Z1333 u28 28),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2085,(zp false [20,39] [40] 1 0 (by decide)),Z2085,Z2085⟩,⟨Z2884,(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),Z2884,Z2884⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),(zp false [54,57,63] [] 0 0 (by decide)),bk109.1.1.1.1.2⟩,⟨Z1517,(zp true [21,25,37] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk45.1.2.2.2.1,(zp false [39,63] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [9,30,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 6 2 (by decide)),(R (zp false [17,53,63] [] 0 0 (by decide)) u118 118),bk1.1.2.1.1.2.1⟩,⟨(R Z1063 u23 23),(R (zp true [7,28,47] [] 0 0 (by decide)) u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1778,(zp false [3,20] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z300,(zb 35 0 (by decide)),(zp false [20,57,63] [] 0 0 (by decide)),Z300⟩,⟨(R u87 Z1198 87),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z1990 u118 118),(zp false [9,51] [40] 1 0 (by decide)),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2816,(R (R (zp false [5,18,53] [] 0 0 (by decide)) u70 70) u118 118),Z2816,Z2816⟩⟩,⟨⟨Z475,(m.conC 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z475⟩,⟨Z1350,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1350,Z1350⟩,⟨Z2155,(R (zp false [23,53] [40] 1 0 (by decide)) u118 118),Z2155,Z2155⟩,⟨Z2946,(zp false [6,29,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z776,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),Z776,Z776⟩,⟨(R u32 Z1534 32),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3176,(zp false [9,57,63] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 17 4 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1100,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨Z1850,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1850,Z1850⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,33,53] [] 0 0 (by decide)) u118 118),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u87 Z342 87),(zb 41 3 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u118 118),(R u87 Z342 87)⟩,⟨(R u87 Z1231 87),(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2032,(zp false [17,30] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2840,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),Z2840,Z2840⟩⟩,⟨⟨Z509,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(zp false [29,54,57] [] 0 0 (by decide)),Z509⟩,⟨(R u92 Z1394 92),(zp true [14,26,28] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.1.2.2.1.1,(zp false [29,30] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u124 Z2984 124),(zp false [9,17,39] [] 0 0 (by decide)),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u32 Z1573 32),(zp true [28,35,61] [] 0 0 (by decide)),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨bk45.2.2.1.2.1,(zp false [3,9,24] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3220,(zp false [17,20,39] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R u32 (zu 63 0 [61,55,31] (by decide)) 32),(zp false [17,24,57] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R Z930 u84 84),(zp true [7,11,55] [] 0 0 (by decide)),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u32 Z1627 32),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨bk49.1.1.2.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z182,(zb 24 3 (by decide)),(zp false [18,57,63] [] 0 0 (by decide)),Z182⟩,⟨(R Z1142 u70 70),(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1884,(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),Z1884,Z1884⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z368 16),(zb 48 4 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),(R u16 Z368 16)⟩,⟨Z1312,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨Z2063,(zp false [18,51] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨Z2860,(R (R (zp false [5,33,53] [] 0 0 (by decide)) u70 70) u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u92 Z594 92),(zp true [11,61] [32] 0 1 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),(R u92 Z594 92)⟩,⟨Z1495,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u112 112),Z1495,Z1495⟩,⟨bk43.2.1.2.1.2.2,(zp false [30,63] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u124 (R u92 Z3085 92) 124),(zp false [9,23,63] [] 0 0 (by decide)),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 5 (by decide)),(zp false [17,33,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R Z986 u84 84),(zp true [7,14,26] [] 0 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1742,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R (zp false [3,20,53] [] 0 0 (by decide)) u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z244 u70 70),(zb 31 1 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),(R Z244 u70 70)⟩,⟨(R u87 Z1185 87),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1953,(zp false [9,17] [40] 1 0 (by decide)),Z1953,Z1953⟩,⟨Z2755,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z2755,Z2755⟩⟩,⟨⟨Z406,(zb 54 4 (by decide)),(R (zp false [24,51,53] [] 0 0 (by decide)) u118 118),Z406⟩,⟨(R u92 Z1337 92),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2094,(zp false [20,54] [40] 1 0 (by decide)),Z2094,Z2094⟩,⟨(R Z2888 u118 118),(zp false [6,17,51] [] 0 0 (by decide)),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u32 Z1521 32),(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨bk45.2.1.1.2.2.2,(zp false [51,63] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [9,33,53] [] 0 0 (by decide)) u118 118),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 9 2 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R Z1068 u23 23),(zp true [7,35,55] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1782,(zp false [3,30] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z323 u23 23),(zb 37 0 (by decide)),(zp false [23,24,51] [] 0 0 (by decide)),(R Z323 u23 23)⟩,⟨(R u32 Z1212 32),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z1994 u70 70) u118 118),(zp false [9,63] [40] 1 0 (by decide)),(R (R Z1994 u70 70) u118 118),(R (R Z1994 u70 70) u118 118)⟩,⟨(R u87 Z2820 87),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z483,(zb 61 2 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),Z483⟩,⟨Z1358,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1358,Z1358⟩,⟨Z2177,(zp false [23,63] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z2963,(R (zp false [6,39,53] [] 0 0 (by decide)) u118 118),Z2963,Z2963⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1544,(zp true [25,37,41] [] 0 0 (by decide)),Z1544,Z1544⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3188,(zp false [17,18,29] [] 0 0 (by decide)),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z139,(zb 18 2 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u118 118),Z139⟩,⟨Z1104,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨Z1859,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z1859,Z1859⟩,⟨Z2647,(zp false [3,39,54] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z346 87),(zb 42 2 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),(R u87 Z346 87)⟩,⟨Z1254,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z2046,(zp false [17,51] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2844,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),Z2844,Z2844⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),(R (zp false [30,51,53] [] 0 0 (by decide)) u118 118),bk43.1.1.1.1.2.2⟩,⟨(R u124 (R u92 Z1443 92) 124),(zp true [14,28,62] [] 0 0 (by decide)),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u43 Z2225 43),(zp false [29,51] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2989,(zp false [9,17,63] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [37,38] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u32 Z1579 32),(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [3,9,53] [] 0 0 (by decide)) u118 118),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3236,(zp false [17,20,57] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 63 1 [62,61,55] (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z934,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z934,Z934⟩,⟨(R u32 (R u16 Z1635 16) 32),(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,18,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R Z191 u84 84),(zb 25 2 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨(R (R Z1146 u70 70) u118 118),(zp true [11,35,41] [] 0 0 (by decide)),(R (R Z1146 u70 70) u118 118),(R (R Z1146 u70 70) u118 118)⟩,⟨Z1888,(zp false [6,18] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z372,(zb 51 2 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),Z372⟩,⟨Z1316,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨Z2067,(zp false [20,23] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨Z2866,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),Z2866,Z2866⟩⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [13,19] [32] 0 1 (by decide)) u78 78) u84 84),(zp false [39,57,63] [] 0 0 (by decide)),(R u92 Z607 92)⟩,⟨Z1500,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1500,Z1500⟩,⟨bk43.2.1.2.2.1.2,(zp false [33,54] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [9,24,51] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 3 4 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z995,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z995,Z995⟩,⟨Z1756,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z1756,Z1756⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z263,(zb 31 5 (by decide)),(zp false [20,39,63] [] 0 0 (by decide)),Z263⟩,⟨(R u87 Z1189 87),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1962,(zp false [9,23] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨Z2760,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z2760,Z2760⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 55 3 (by decide)),(R (zp false [24,53,63] [] 0 0 (by decide)) u118 118),bk65.2.2.2.2.1.2⟩,⟨Z1342,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨(R Z2100 u112 112),(zp false [23,24] [40] 1 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2893,(zp false [6,20,39] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z688,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z688,Z688⟩,⟨Z1526,(zp true [21,37,55] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk109.1.2.2.2.1,(zp false [54,57] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [9,39,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z88,(zb 13 1 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),Z88⟩,⟨Z1076,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z1076,Z1076⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,29,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z331,(zb 38 1 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),Z331⟩,⟨(R u32 Z1216 32),(R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2017,(zp false [17,20] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2827,(R (R (zp false [5,20,53] [] 0 0 (by decide)) u70 70) u118 118),Z2827,Z2827⟩⟩,⟨⟨Z495,(m.conC 6 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),Z495⟩,⟨(R Z1382 u28 28),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2202,(zp false [24,33] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R Z2968 u60 60),(zp false [6,51,63] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R (zp true [25,47] [32] 0 0 (by decide)) u112 112),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1563,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1563,Z1563⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3203,(R (zp false [17,18,53] [] 0 0 (by decide)) u118 118),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z161,(zb 20 0 (by decide)),(zp false [18,30,33] [] 0 0 (by decide)),Z161⟩,⟨Z1108,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨Z1864,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1864,Z1864⟩,⟨(R Z2652 u60 60),(zp false [3,51,54] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u16 Z355 16),(zb 44 4 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),(R u16 Z355 16)⟩,⟨Z1275,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨Z2050,(zp false [17,57] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2848,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),Z2848,Z2848⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,47] [32] 0 0 (by decide)) u112 112),(R (zp false [30,53,63] [] 0 0 (by decide)) u118 118),bk107.1.1.1.2.1.1⟩,⟨Z1466,(zp true [14,37,55] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.1.1.1,(zp false [29,54] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2999,(R (zp false [9,18,53] [] 0 0 (by decide)) u118 118),Z2999,Z2999⟩⟩,⟨⟨Z883,(R (zp true [41,47] [32] 0 0 (by decide)) u112 112),Z883,Z883⟩,⟨Z1588,(R (zp true [28,47,62] [] 0 0 (by decide)) u112 112),Z1588,Z1588⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,17,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3258,(zp false [17,23,30] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 0 0 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R Z957 u23 23),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u32 (R Z1647 u28 28) 32),(zp true [37,61,62] [] 0 0 (by decide)),(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨bk113.1.1.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 26 2 (by decide)),(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),bk1.2.2.1.2.1.2⟩,⟨(R u87 Z1177 87),(zp true [11,37,55] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨bk109.1.1.2.1.1,(zp false [6,29] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2738,(R (R (zp false [5,9,53] [] 0 0 (by decide)) u70 70) u118 118),Z2738,Z2738⟩⟩,⟨⟨Z389,(zb 53 1 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),Z389⟩,⟨Z1326,(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨Z2076,(zp false [20,29] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2874,(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),Z2874,Z2874⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(zp false [51,57,63] [] 0 0 (by decide)),bk45.1.1.1.1.2.1⟩,⟨Z1513,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u112 112),Z1513,Z1513⟩,⟨bk107.2.1.2.1.1,(R (zp false [39,53] [40] 1 0 (by decide)) u118 118),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u124 (R u92 Z3098 92) 124),(zp false [9,29,51] [] 0 0 (by decide)),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 5 4 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1002,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z1002,Z1002⟩,⟨Z1771,(zp false [3,17] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z270,(zb 33 2 (by decide)),(R (zp false [20,53,54] [] 0 0 (by decide)) u118 118),Z270⟩,⟨(R u87 Z1193 87),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1967,(zp false [9,30] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨Z2804,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),Z2804,Z2804⟩⟩,⟨⟨Z459,(zb 57 3 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),Z459⟩,⟨(R u92 Z1346 92),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [23,30] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.1.2.1,(zp false [6,23,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [13,61] [32] 0 0 (by decide)) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u32 Z1530 32),(R (zp true [21,47,61] [] 0 0 (by decide)) u112 112),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨bk109.2.1.1.2.1,(zp false [57,63] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3158,(zp false [9,51,63] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 17 0 (by decide)),(zp false [18,24,30] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1096,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z1096,Z1096⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,54] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,30,53] [] 0 0 (by decide)) u118 118),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z335,(zb 39 2 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),Z335⟩,⟨Z1220,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1220,Z1220⟩,⟨Z2022,(zp false [17,24] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨(R u87 Z2831 87),(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z505,(zb 62 4 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),Z505⟩,⟨(R u92 Z1388 92),(zp true [14,21,37] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2206,(zp false [24,57] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨(R u124 Z2973 124),(zp false [9,17,23] [] 0 0 (by decide)),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R (R Z1569 u78 78) u96 96),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R Z3208 u118 118),(zp false [17,20,23] [] 0 0 (by decide)),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z165,(zb 20 4 (by decide)),(zp false [18,30,63] [] 0 0 (by decide)),Z165⟩,⟨Z1112,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z1112,Z1112⟩,⟨Z1873,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),Z1873,Z1873⟩,⟨(R u124 Z2665 124),(R (zp false [3,53,63] [] 0 0 (by decide)) u118 118),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z359,(zb 47 2 (by decide)),(zp false [23,39,63] [] 0 0 (by decide)),Z359⟩,⟨Z1286,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1286,Z1286⟩,⟨Z2054,(zp false [18,23] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨Z2852,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),Z2852,Z2852⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,26] [32] 0 1 (by decide)),(R (zp false [33,51,53] [] 0 0 (by decide)) u118 118),bk107.1.1.2.1.1⟩,⟨Z1472,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1472,Z1472⟩,⟨bk107.1.2.2.1.1,(zp false [29,63] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [9,20,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z905,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z905,Z905⟩,⟨(R u87 Z1612 87),(zp true [35,37,55] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2456,(zp false [3,17,33] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3263,(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(R u32 (zu 63 0 [62,55,31] (by decide)) 32),(zp false [17,24,39] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z927,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z927,Z927⟩,⟨Z1617,(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),Z1617,Z1617⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,17,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z176,(zb 24 0 (by decide)),(zp false [18,51,63] [] 0 0 (by decide)),Z176⟩,⟨Z1123,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z1123,Z1123⟩,⟨Z1879,(R (R (zp false [5,53] [40] 1 0 (by decide)) u70 70) u118 118),Z1879,Z1879⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z365,(zb 48 0 (by decide)),(R (zp false [23,53,54] [] 0 0 (by decide)) u118 118),Z365⟩,⟨Z1305,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1305,Z1305⟩,⟨Z2060,(zp false [18,33] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z2857,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),Z2857,Z2857⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [11,47] [32] 0 0 (by decide)) u112 112),(R (zp false [39,51,53] [] 0 0 (by decide)) u118 118),(R u16 Z576 16)⟩,⟨Z1490,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u84 84) u112 112),Z1490,Z1490⟩,⟨bk107.1.2.1.2.2.1,(zp false [30,57] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [9,23,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 0 3 (by decide)),(zp false [17,30,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u87 Z979 87),(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 29 2 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R u87 Z1182 87),(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1939,(zp false [6,54] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2749,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z2749,Z2749⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(zb 54 1 (by decide)),(R (zp false [24,33,53] [] 0 0 (by decide)) u118 118),(R (R Z403 u70 70) u80 80)⟩,⟨(R u92 Z1334 92),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2087,(zp false [20,51] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2885,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),Z2885,Z2885⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1518,(R (zp true [21,25,47] [] 0 0 (by decide)) u112 112),Z1518,Z1518⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [51,53] [40] 1 0 (by decide)) u118 118),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [9,30,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 6 4 (by decide)),(zp false [17,54,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R Z1064 u23 23),(zp true [7,28,62] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1779,(zp false [3,23] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,24,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z309,(zb 35 1 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),Z309⟩,⟨(R u87 Z1199 87),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z1991 u70 70),(R (zp false [9,53] [40] 1 0 (by decide)) u118 118),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u87 Z2817 87),(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z477,(m.conC 1 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u118 118),Z477⟩,⟨Z1351,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1351,Z1351⟩,⟨Z2171,(R (zp false [23,53] [46] 0 1 (by decide)) u118 118),Z2171,Z2171⟩,⟨Z2952,(R (zp false [6,29,53] [] 0 0 (by decide)) u118 118),Z2952,Z2952⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u32 Z1535 32),(zp true [25,28,37] [] 0 0 (by decide)),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3181,(zp false [17,18,20] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 17 5 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1101,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z1101,Z1101⟩,⟨Z1853,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1853,Z1853⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,33,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u87 Z343 87),(zb 41 4 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),(R u87 Z343 87)⟩,⟨(R u87 Z1237 87),(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2041,(zp false [17,33] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨Z2841,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),(zp false [29,54,63] [] 0 0 (by decide)),(R Z510 u78 78)⟩,⟨Z1401,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1401,Z1401⟩,⟨bk43.1.2.1.2.2.2,(zp false [29,33] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u124 Z2985 124),(zp false [9,17,51] [] 0 0 (by decide)),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [35,37] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u32 Z1575 32),(R (zp true [28,37,47] [] 0 0 (by decide)) u112 112),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨bk109.2.1.2.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3232,(zp false [17,20,51] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R u32 (zu 63 0 [61,47,31] (by decide)) 32),(zp false [17,24,63] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R Z931 u84 84),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u32 (R u16 Z1628 16) 32),(zp true [37,38,55] [] 0 0 (by decide)),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u49 Z2505 49),(zp false [3,18,24] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,(zb 24 4 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),Z185⟩,⟨(R Z1143 u118 118),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1885,(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),Z1885,Z1885⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [5,6,53] [] 0 0 (by decide)) u70 70) u118 118),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z369,(zb 48 5 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),Z369⟩,⟨Z1313,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨Z2064,(R (zp false [18,53] [40] 1 0 (by decide)) u118 118),Z2064,Z2064⟩,⟨Z2862,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),Z2862,Z2862⟩⟩,⟨⟨(R u92 Z599 92),(zp true [11,62] [32] 0 1 (by decide)),(R (zp false [39,53,54] [] 0 0 (by decide)) u118 118),(R u92 Z599 92)⟩,⟨Z1497,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1497,Z1497⟩,⟨bk43.2.1.2.1.2.1,(zp false [33,39] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [9,24,29] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 10 (by decide)),(R (zp false [17,33,53] [] 0 0 (by decide)) u118 118),(R u65 Z34 65)⟩,⟨Z990,(zp true [7,14,28] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1745,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z1745,Z1745⟩,⟨Z2522,(zp false [3,23,29] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z251,(zb 31 2 (by decide)),(zp false [20,30,63] [] 0 0 (by decide)),Z251⟩,⟨(R u87 Z1186 87),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1955,(zp false [9,18] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨Z2756,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z2756,Z2756⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 54 5 (by decide)),(zp false [24,51,54] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1338,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1338,Z1338⟩,⟨(R Z2096 u112 112),(zp false [20,57] [40] 1 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2889 u118 118),(R (zp false [6,17,53] [] 0 0 (by decide)) u118 118),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R u16 Z682 16),(R (R (zp true [13,47] [16] 0 0 (by decide)) u78 78) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u32 Z1522 32),(zp true [21,28,61] [] 0 0 (by decide)),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u45 Z2312 45),(R (zp false [53,54] [40] 1 0 (by decide)) u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk109.2.2.1.2.2.2,(zp false [9,33,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 9 3 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R u87 Z1070 87),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1784,(zp false [3,30] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z324 u23 23),(zb 37 1 (by decide)),(R (zp false [23,24,53] [] 0 0 (by decide)) u118 118),(R Z324 u23 23)⟩,⟨Z1213,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1213,Z1213⟩,⟨(R (R Z1995 u70 70) u118 118),(zp false [9,63] [46] 0 1 (by decide)),(R (R Z1995 u70 70) u118 118),(R (R Z1995 u70 70) u118 118)⟩,⟨Z2821,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z2821,Z2821⟩⟩,⟨⟨Z484,(zb 61 3 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z484⟩,⟨Z1360,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1360,Z1360⟩,⟨Z2178,(zp false [24,29] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2964,(zp false [6,39,54] [] 0 0 (by decide)),Z2964,Z2964⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [21,47] [32] 0 0 (by decide)) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1550,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1550,Z1550⟩,⟨(R u109 Z2328 109),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3196,(zp false [17,18,30] [] 0 0 (by decide)),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z141,(zb 18 3 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),Z141⟩,⟨Z1105,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z1860,(R (zp false [5,23] [40] 0 0 (by decide)) u70 70),Z1860,Z1860⟩,⟨(R Z2649 u60 60),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z348,(zb 42 3 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),Z348⟩,⟨Z1255,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨Z2047,(R (zp false [17,53] [40] 1 0 (by decide)) u118 118),Z2047,Z2047⟩,⟨Z2845,(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),Z2845,Z2845⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,28] [32] 0 1 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),bk43.1.1.2.1.2.1⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨bk107.1.2.2.2.2.1,(zp false [29,51] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2990,(zp false [9,18,30] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u32 Z1582 32),(zp true [28,41,61] [] 0 0 (by decide)),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,9,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3237,(zp false [17,20,63] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u124 (zu 63 1 [62,59,55] (by decide)) 124),(zp false [17,29,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z936,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨(R u32 (R u16 Z1639 16) 32),(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z192 u84 84),(zb 25 4 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),(R Z192 u84 84)⟩,⟨(R (R Z1147 u70 70) u118 118),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1889,(zp false [6,20] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z373 16),(zb 51 4 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u118 118),(R u16 Z373 16)⟩,⟨Z1317,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨Z2068,(zp false [20,23] [46] 0 1 (by decide)),Z2068,Z2068⟩,⟨Z2871,(R (R (zp false [5,51,53] [] 0 0 (by decide)) u70 70) u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R (zp false [51,53,54] [] 0 0 (by decide)) u118 118),(R u92 Z611 92)⟩,⟨Z1501,(R (R (zp true [19,41,47] [] 0 0 (by decide)) u84 84) u112 112),Z1501,Z1501⟩,⟨bk43.2.1.1.2.2.1,(zp false [33,57] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u124 (R u92 Z3094 92) 124),(R (zp false [9,24,53] [] 0 0 (by decide)) u118 118),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 3 5 (by decide)),(zp false [17,39,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z996,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z996,Z996⟩,⟨Z1768,(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),Z1768,Z1768⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,23,53] [] 0 0 (by decide)) u118 118),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z267,(m.conC 11 (by decide)),(R (zp false [20,51,53] [] 0 0 (by decide)) u118 118),Z267⟩,⟨(R u87 Z1190 87),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1964,(zp false [9,24] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨Z2787,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 9 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1343,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨(R Z2101 u112 112),(zp false [23,24] [46] 0 1 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨bk49.2.2.2.1.1,(zp false [6,23,29] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z696,(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),Z696,Z696⟩,⟨Z1527,(zp true [21,37,62] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk109.2.1.1.1.1,(zp false [54,63] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [9,51,53] [] 0 0 (by decide)) u118 118),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 13 4 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R u87 Z1082 87),(zp true [7,38,55] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,51] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,29,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u87 Z332 87),(zb 38 3 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),(R u87 Z332 87)⟩,⟨Z1217,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z1217,Z1217⟩,⟨Z2018,(zp false [17,20] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R u87 Z2828 87),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z499,(zb 62 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u118 118),Z499⟩,⟨(R Z1383 u28 28),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2203,(zp false [24,51] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨(R Z2970 u60 60),(R (zp false [6,53,57] [] 0 0 (by decide)) u118 118),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z790 16),(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,6,23] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R Z3205 u118 118),(zp false [17,18,54] [] 0 0 (by decide)),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨Z162,(zb 20 1 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),Z162⟩,⟨Z1109,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1109,Z1109⟩,⟨Z1866,(R (zp false [5,29] [40] 0 0 (by decide)) u70 70),Z1866,Z1866⟩,⟨(R u124 Z2659 124),(zp false [3,51,57] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z356,(m.conC 4 (by decide)),(R (zp false [23,39,53] [] 0 0 (by decide)) u118 118),Z356⟩,⟨Z1276,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨Z2051,(zp false [17,63] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨Z2849,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2849,Z2849⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(zp false [30,57,63] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1467,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1467,Z1467⟩,⟨bk107.1.2.2.2.1.1,(zp false [29,57] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk43.2.2.2.1.1,(zp false [9,20,23] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z894,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z894,Z894⟩,⟨Z1591,(zp true [35,37,38] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,17,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3260,(zp false [17,23,33] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 0 (by decide)),(zp false [17,29,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R Z958 u23 23),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1678,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1678,Z1678⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,18,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 28 0 (by decide)),(zp false [20,24,63] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨(R u87 Z1178 87),(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨bk109.1.1.2.2.1,(zp false [6,29] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2742,(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),Z2742,Z2742⟩⟩,⟨⟨Z398,(zb 53 2 (by decide)),(R (zp false [24,30,53] [] 0 0 (by decide)) u118 118),Z398⟩,⟨Z1327,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨Z2078,(zp false [20,30] [40] 1 0 (by decide)),Z2078,Z2078⟩,⟨Z2875,(R (R (zp false [5,53,54] [] 0 0 (by decide)) u70 70) u118 118),Z2875,Z2875⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R (zp false [53,54,57] [] 0 0 (by decide)) u118 118),bk45.1.1.1.2.2.1⟩,⟨Z1514,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z1514,Z1514⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [39,54] [40] 1 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R u124 Z3099 124),(R (zp false [9,29,53] [] 0 0 (by decide)) u118 118),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 5 5 (by decide)),(zp false [17,51,63] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1005,(zp true [7,25,55] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1772,(zp false [3,17] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z271,(zb 33 3 (by decide)),(R (zp false [20,53,57] [] 0 0 (by decide)) u118 118),Z271⟩,⟨(R u87 Z1194 87),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1969,(zp false [9,30] [46] 0 1 (by decide)),Z1969,Z1969⟩,⟨(R Z2809 u23 23),(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z471,(zb 57 4 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u118 118),Z471⟩,⟨(R u92 Z1347 92),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [23,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [6,24,53] [] 0 0 (by decide)) u118 118),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u32 Z1531 32),(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3169,(R (zp false [9,53,57] [] 0 0 (by decide)) u118 118),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 17 1 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1097,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z1097,Z1097⟩,⟨Z1833,(zp false [3,57] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.2.1.1,(zp false [3,30,63] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u87 Z336 87),(zb 41 0 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),(R u87 Z336 87)⟩,⟨(R u32 Z1221 32),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2025,(zp false [17,29] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R u87 Z2832 87),(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z506 u78 78),(zb 62 5 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u118 118),(R Z506 u78 78)⟩,⟨(R u92 Z1389 92),(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [24,63] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u124 Z2975 124),(zp false [9,17,24] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(zp true [26,61] [32] 0 1 (by decide)),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R Z1570 u78 78),(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,6,51] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨(R Z3209 u118 118),(zp false [17,20,24] [] 0 0 (by decide)),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨Z166,(zb 20 5 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),Z166⟩,⟨Z1113,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1113,Z1113⟩,⟨Z1875,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z1875,Z1875⟩,⟨(R u124 Z2668 124),(zp false [3,57,63] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z360,(zb 47 3 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u118 118),Z360⟩,⟨Z1287,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1287,Z1287⟩,⟨Z2055,(zp false [18,24] [40] 1 0 (by decide)),Z2055,Z2055⟩,⟨Z2853,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u118 118),Z2853,Z2853⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,35] [32] 0 1 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1477,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1477,Z1477⟩,⟨bk107.2.1.1.1.2.2,(zp false [30,51] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [9,23,24] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨Z906,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),Z906,Z906⟩,⟨(R u87 Z1613 87),(zp true [35,37,61] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3264,(zp false [17,23,57] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
