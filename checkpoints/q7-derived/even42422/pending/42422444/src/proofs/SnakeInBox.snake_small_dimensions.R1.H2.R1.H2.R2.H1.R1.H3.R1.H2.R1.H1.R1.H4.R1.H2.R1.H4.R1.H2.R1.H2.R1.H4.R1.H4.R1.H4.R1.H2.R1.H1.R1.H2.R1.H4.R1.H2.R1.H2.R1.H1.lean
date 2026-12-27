import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s40516 : Store4 := (node (node (node (node (node (node (lf 106505) (lf 3440925) (lf 882783600209592334) (lf 106505)) (node (lf 26941189349391) (lf 9371765728147973521432) (lf 882803391418892338) (lf 26941189349391)) (node (lf 181425459003467) (lf 7822320309438543102010) (lf 181425459003467) (lf 181425459003467)) (node (lf 1827037) (lf 1062947377252237362) (lf 1827037) (lf 1827037))) (node (node (lf 82209907356971112272592904) (lf 3539277) (lf 945837293527777300) (lf 82209907356971112272592904)) (node (lf 134702322573461) (lf 1144014369366392860) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465229) (lf 88520752545800) (lf 5436465229) (lf 5436465229)) (node (lf 132507057873101) (lf 738668406630367240) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 50031738740763) (lf 3539325) (lf 7231925402294775332890) (lf 50031738740763)) (node (lf 67623924949019) (lf 8855256897381701435422) (lf 67623924949019) (lf 67623924949019)) (node (lf 48934106587207) (lf 891801246435426318) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664461525) (lf 1062940778772611080) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1368103) (lf 8043708236831480463376) (lf 9224137740059081523238) (lf 1368103)) (node (lf 17114325151) (lf 7896026213243641315372) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 1157540563290570778) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067245805) (lf 6567734521552385032204) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 108862792450190) (lf 3195179) (lf 675621315885056020) (lf 108862792450190)) (node (lf 11745419407) (lf 9150512885654113337368) (lf 9224317890641246437426) (lf 11745419407)) (node (lf 59928551710733) (lf 9298276008120105762874) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990885) (lf 909835987185123398) (lf 1990885) (lf 1990885))) (node (node (lf 5704458261) (lf 3391835) (lf 6567788570245471715350) (lf 5704458261)) (node (lf 34638307680295) (lf 1144026463994478620) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948497) (lf 17247944712) (lf 16174948497) (lf 16174948497)) (node (lf 9298240007368015970476) (lf 765693303332175880) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 85835946946058649289785356) (lf 810727101253779472) (lf 6567788577942053109796) (lf 85835946946058649289785356)) (node (lf 138001528610971) (lf 9150485867354883948574) (lf 138001528610971) (lf 138001528610971)) (node (lf 122609976631447) (lf 1157515274120101908) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800631) (lf 1062947375842476040) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879653543) (lf 954846689523630104) (lf 7748524314949199642662) (lf 11879653543)) (node (lf 2105535) (lf 9150548925446248644652) (lf 2105535) (lf 2105535)) (node (lf 6241869901) (lf 891802894830452772) (lf 6241869901) (lf 6241869901)) (node (lf 17114587327) (lf 7453232280287582666764) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 13691388045) (lf 3309875) (lf 6567788569145960087572) (lf 13691388045)) (node (lf 11879653521) (lf 927828389891653660) (lf 9002920943954426413126) (lf 11879653521)) (node (lf 130306155323533) (lf 9372062995410194464846) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175112393) (lf 1126010968322555978) (lf 16175112393) (lf 16175112393))) (node (node (lf 1252030385236410391) (lf 3375473) (lf 9002893895968383074326) (lf 1252030385236410391)) (node (lf 855784546461073558) (lf 6862945487022662680606) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 64327403610195) (lf 1157516373094875148) (lf 64327403610195) (lf 64327403610195)) (node (lf 1974385) (lf 891795194289242120) (lf 1974385) (lf 1974385))) (node (node (lf 86441664369572614550798350) (lf 8043492064049366286352) (lf 7305712384087305895972) (lf 86441664369572614550798350)) (node (lf 4094074909) (lf 9371927861033094037534) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 1125988427461771284) (lf 14564384969) (lf 14564384969)) (node (lf 68727731871803) (lf 1126008766681628680) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 128655344107691) (lf 9297870665461944008728) (lf 9224471006431507546150) (lf 128655344107691)) (node (lf 117111747322053) (lf 9298140893534214635566) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 882796795087323174) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 7748524300655548481548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 96217938927759) (lf 3178821) (lf 7305712375291212873748) (lf 96217938927759)) (node (lf 133053390700723) (lf 837764092583575580) (lf 1062964968700084306) (lf 133053390700723)) (node (lf 100948774286038799349235726) (lf 9372063014101892137072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2056427) (lf 666609712007053320) (lf 2056427) (lf 2056427))) (node (node (lf 48929945346057) (lf 3506553) (lf 7748371185964799000602) (lf 48929945346057)) (node (lf 16711622837) (lf 8043564129339985739806) (lf 16711622837) (lf 16711622837)) (node (lf 117112149942421) (lf 1098966829160628236) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 747687700647411720) (lf 2007157) (lf 2007157))) (node (node (lf 270361) (lf 6862999522521609830416) (lf 7748542328248197529636) (lf 270361)) (node (lf 8523341883) (lf 9371765736944066543656) (lf 8523341883) (lf 8523341883)) (node (lf 52232909840411) (lf 88520753332246) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372081034555501002938) (lf 7305550241306580729868) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 130303739125925) (lf 7895981166252251250712) (lf 7748542331546732412970) (lf 130303739125925)) (node (lf 117661570236615) (lf 9371783759039157452854) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038111) (lf 891806195512819754) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 7231862345302922264590) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 172045) (lf 3359007) (lf 9224263827654508593166) (lf 172045)) (node (lf 97318524510375) (lf 8043618169236979400728) (lf 8707755013380910923826) (lf 97318524510375)) (node (lf 129207314784459) (lf 9298059835337991585850) (lf 129207314784459) (lf 129207314784459)) (node (lf 1826977) (lf 1125997774183022642) (lf 1826977) (lf 1826977))) (node (node (lf 97316511015053) (lf 3539279) (lf 6125012669280108625942) (lf 97316511015053)) (node (lf 103915996881045) (lf 954865381221548060) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448785) (lf 141298384551944) (lf 5436448785) (lf 5436448785)) (node (lf 130307900154029) (lf 882783596853706760) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 120409073901723) (lf 3473791) (lf 7305793443383040573466) (lf 120409073901723)) (node (lf 94905178124558541550600218) (lf 7600896314765679738910) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232641470535) (lf 1157554856136638478) (lf 52232641470535) (lf 52232641470535)) (node (lf 9298276040563618513108) (lf 801734195516096520) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 100617059377319) (lf 9298140877041540218896) (lf 8707664934791293583398) (lf 100617059377319)) (node (lf 516145) (lf 7896044227642150830124) (lf 516145) (lf 516145)) (node (lf 138003676356763) (lf 1157559254988521498) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445872513900345000124) (lf 6567779557548658819084) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 22541666230281) (lf 3326251) (lf 7231817312605183361044) (lf 22541666230281)) (node (lf 7583703087) (lf 9298140881439586730008) (lf 7453376426261984362564) (lf 7583703087)) (node (lf 100344827939109294114897932) (lf 9372026963314640552008) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007269) (lf 1098987171535028294) (lf 2007269) (lf 2007269))) (node (node (lf 5704687637) (lf 3375457) (lf 7748380190965030502422) (lf 5704687637)) (node (lf 65424633258007) (lf 981902372551442460) (lf 65424633258007) (lf 65424633258007)) (node (lf 185823505580115) (lf 725160913262510092) (lf 185823505580115) (lf 185823505580115)) (node (lf 16175161551) (lf 909808493555515400) (lf 16175161551) (lf 16175161551))) (node (node (lf 85837127663781805736230924) (lf 927820693310242832) (lf 7748380198661611896868) (lf 85837127663781805736230924)) (node (lf 138001260044443) (lf 9371864810638310735902) (lf 138001260044443) (lf 138001260044443)) (node (lf 972895731106496662) (lf 1157518572655034388) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66528440393817) (lf 891820483057057800) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 828759099802173604) (lf 6420178589958019465240) (lf 9224263840848648126502) (lf 828759099802173604)) (node (lf 2105533) (lf 9372026947921477763116) (lf 2105533) (lf 2105533)) (node (lf 8389369941) (lf 1157536165915082788) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 747674511876603916) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1171471) (lf 3359035) (lf 7748380189865518874644) (lf 1171471)) (node (lf 32439284441139) (lf 1116979577059786780) (lf 9002956972751445442630) (lf 32439284441139)) (node (lf 130306960629901) (lf 9371927890719907987540) (lf 130306960629901) (lf 130306960629901)) (node (lf 16174882985) (lf 115459526410322) (lf 16174882985) (lf 16174882985))) (node (node (lf 10671562903) (lf 3482023) (lf 7748524306153106620438) (lf 10671562903)) (node (lf 8120639543) (lf 8043537107742221467678) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158293) (lf 801717708143345676) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132188794928) (lf 1098960780235292680) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 122606218076311) (lf 6641602564839673528336) (lf 7305793448880598712356) (lf 122606218076311)) (node (lf 8389107741) (lf 9372062969021915398174) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 1157516373765963798) (lf 16711885013) (lf 16711885013)) (node (lf 1702428837122097210) (lf 1126010965704917000) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 24741897609229) (lf 6862945483724127797272) (lf 7453286339975785627690) (lf 24741897609229)) (node (lf 1026937276964864197) (lf 8855256909476329340980) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6376054863) (lf 1157536166049300518) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 909804098462236684) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13892968591) (lf 3457353) (lf 7453367392674450538516) (lf 13892968591)) (node (lf 64324987412517) (lf 1135001672419213340) (lf 1126029657402949740) (lf 64324987412517)) (node (lf 114912858300559) (lf 88520216551438) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 747674506507681800) (lf 16846250155) (lf 16846250155))) (node (node (lf 101715094462613) (lf 3195259) (lf 6567788572444494970906) (lf 101715094462613)) (node (lf 1531963) (lf 6862999530218191224862) (lf 1531963) (lf 1531963)) (node (lf 134704738771093) (lf 141296640376844) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 891802890870751240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1319057) (lf 7527109330774125920272) (lf 945846089620799524) (lf 1319057)) (node (lf 4228243487) (lf 9150485872852442087464) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 1157515274522755098) (lf 67626072694811) (lf 67626072694811)) (node (lf 2072701) (lf 6272559594774731063308) (lf 2072701) (lf 2072701))) (node (node (lf 130304007577765) (lf 7379481339386699038744) (lf 8707809052178392956970) (lf 130304007577765)) (node (lf 114912455614661) (lf 8043699250522946633782) (lf 114912455614661) (lf 114912455614661)) (node (lf 9371950412022486253726) (lf 1062942979205726250) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3408153) (lf 7231871352502177021966) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 565269) (lf 3178789) (lf 909805197973864462) (lf 565269)) (node (lf 11879702671) (lf 9150485864056349065240) (lf 7748542335944778924082) (lf 11879702671)) (node (lf 128656686547147) (lf 9371900854828492554298) (lf 128656686547147) (lf 128656686547147)) (node (lf 1810593) (lf 909834885526011972) (lf 1810593) (lf 1810593))) (node (node (lf 7674638256168252850316) (lf 3277139) (lf 7231862349700968775702) (lf 7674638256168252850316)) (node (lf 9002857885867424759956) (lf 1135009369000722460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448525) (lf 141300532297736) (lf 14027448525) (lf 14027448525)) (node (lf 132507057627309) (lf 1062927584632881160) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14631256219) (lf 5829855753602429288464) (lf 7748524308352129875994) (lf 14631256219)) (node (lf 103916399583387) (lf 8855274911780210950174) (lf 103916399583387) (lf 103916399583387)) (node (lf 65426781003799) (lf 141296774594574) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298276040562678857908) (lf 945849385739436040) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 100067236446375) (lf 9372080975723843518480) (lf 7305793449980110340134) (lf 100067236446375)) (node (lf 466993) (lf 9150485875051465343020) (lf 466993) (lf 466993)) (node (lf 138003407790235) (lf 1157562553523453978) (lf 138003407790235) (lf 138003407790235)) (node (lf 69827243728991) (lf 8707601870102859120652) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 1946296333) (lf 3506477) (lf 7231862348601457147924) (lf 1946296333)) (node (lf 7583703081) (lf 9372080980121890029592) (lf 891820486278299716) (lf 7583703081)) (node (lf 121509793849541) (lf 8855419052257054507084) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676933) (lf 108860309160006) (lf 15906676933) (lf 15906676933))) (node (node (lf 116560313385109) (lf 3490145) (lf 7231889371298733047830) (lf 116560313385109)) (node (lf 101717107957911) (lf 1144034160575987740) (lf 101717107957911) (lf 101717107957911)) (node (lf 133605361361107) (lf 1157507577001721868) (lf 133605361361107) (lf 133605361361107)) (node (lf 16174932143) (lf 81371779465224) (lf 16174932143) (lf 16174932143))) (node (node (lf 52228882915351) (lf 1134986279256293392) (lf 9224119724561060380708) (lf 52228882915351)) (node (lf 9224227824150619963546) (lf 9298086841542593069086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973401685) (lf 1157532866306408468) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950812216) (lf 1098986069003108360) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 163830319906859) (lf 7379409281792660979736) (lf 9224281855247157641254) (lf 163830319906859)) (node (lf 1450145) (lf 8043618181331607306286) (lf 1450145) (lf 1450145)) (node (lf 8389369885) (lf 141298250989604) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 7231925394598193938444) (lf 2105597) (lf 2105597)))) (node (node (node (lf 43433863667727) (lf 3350935) (lf 9224119715764967358484) (lf 43433863667727)) (node (lf 102816619602099) (lf 819747494782369820) (lf 1098987168649347142) (lf 102816619602099)) (node (lf 8707854109071898132620) (lf 9372026971011221946454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131956697792680) (lf 1157559260491448428) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 14429659287) (lf 3277173) (lf 909809596020375574) (lf 14429659287)) (node (lf 8120639529) (lf 7379472335485979164702) (lf 8120639529) (lf 8120639529)) (node (lf 102762974726248130400518164) (lf 1157532865769537548) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1974449) (lf 801725399422943240) (lf 1974449) (lf 1974449))) (node (node (lf 7010483411371519295630) (lf 7895981161854204739600) (lf 882795694837497892) (lf 7010483411371519295630)) (node (lf 12685058221) (lf 7379508369780556333096) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 891801246972297238) (lf 16711884953) (lf 16711884953)) (node (lf 139105067229371) (lf 1126015363751493640) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 90671650296583557193433100) (lf 7895963151853741735960) (lf 8707746001783609655338) (lf 90671650296583557193433100)) (node (lf 125358554316997) (lf 8043618184630142189620) (lf 125358554316997) (lf 125358554316997)) (node (lf 6375989279) (lf 91270270599206) (lf 6375989279) (lf 6375989279)) (node (lf 3211535) (lf 6124985643284297842702) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9346855575561) (lf 3244363) (lf 7453376399873705295892) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 927837185984806940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13893198023) (lf 134151224172660) (lf 13893198023) (lf 13893198023)) (node (lf 68727060930605) (lf 909804095508938760) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 972865490711134356) (lf 3309947) (lf 7748380193164053757978) (lf 972865490711134356)) (node (lf 67624059232299) (lf 7896017198347805163550) (lf 67624059232299) (lf 67624059232299)) (node (lf 134704470204565) (lf 1157507577135939598) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028083) (lf 90167872618504) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99517413531813) (lf 9297996761853464100880) (lf 6567806593440074252326) (lf 99517413531813)) (node (lf 12819325103) (lf 9150512894450206359592) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357895706) (lf 1157518573057687578) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727731888189) (lf 8707529812508821061644) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 130303739076749) (lf 9297942723055982067736) (lf 9224434979833511772202) (lf 130303739076749)) (node (lf 14564270279) (lf 8855401025763917086774) (lf 14564270279) (lf 14564270279)) (node (lf 1056863) (lf 141298653642794) (lf 1056863) (lf 1056863)) (node (lf 3522841) (lf 747675611388231694) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1630351) (lf 3457321) (lf 6051207677487115059220) (lf 1630351)) (node (lf 105015105904783) (lf 9298077831044803428376) (lf 9224281861844227407922) (lf 105015105904783)) (node (lf 59928820162635) (lf 9298140900131284402234) (lf 59928820162635) (lf 59928820162635)) (node (lf 2105553) (lf 1157554859760517188) (lf 2105553) (lf 2105553))) (node (node (lf 1946361877) (lf 3424597) (lf 8707601875600417259542) (lf 1946361877)) (node (lf 1499191) (lf 1117002666804314140) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 141303082745864) (lf 16174948557) (lf 16174948557)) (node (lf 139104127393965) (lf 675621309442588680) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 51129237069845) (lf 8043465042451602014224) (lf 909811795043631130) (lf 51129237069845)) (node (lf 105015911276699) (lf 7600959365160463040542) (lf 105015911276699) (lf 105015911276699)) (node (lf 103366625961301253300994070) (lf 725164212334313492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147479) (lf 882803388063301640) (lf 8121147479) (lf 8121147479))) (node (node (lf 10920724719606218129416) (lf 837753097467166744) (lf 9002893904764476096550) (lf 10920724719606218129416)) (node (lf 1564861) (lf 9371864818334892130348) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029609626) (lf 882795697723179044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093889002893308837950) (lf 6272640659568023879692) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 5167620109) (lf 3162419) (lf 8707601874500905631764) (lf 5167620109)) (node (lf 11879702673) (lf 810734797835190300) (lf 1062957272118689860) (lf 11879702673)) (node (lf 121509793849485) (lf 9298276018015710412876) (lf 121509793849485) (lf 121509793849485)) (node (lf 15369543845) (lf 1157554860163170378) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650343447) (lf 3244397) (lf 7305712376390724501526) (lf 30238650343447)) (node (lf 855785096552530086) (lf 6346436652957855711262) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 133055269994707) (lf 738678858970333196) (lf 133055269994707) (lf 133055269994707)) (node (lf 139654084772014) (lf 747680004065902600) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 34636696838159) (lf 6862900443329807499280) (lf 7453250307880231714852) (lf 34636696838159)) (node (lf 4094124077) (lf 9371909846634584522782) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 945844442366623764) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410180837560) (lf 945864778902454280) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 129205167038635) (lf 7895918115857467949080) (lf 9224317884044176670758) (lf 129205167038635)) (node (lf 1613893) (lf 7822320302841473335342) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 1157518573862993958) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 7305793435686459179020) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1216014783430770703) (lf 3473729) (lf 7748398204264028389396) (lf 1216014783430770703)) (node (lf 102266796671155) (lf 963862685005709340) (lf 9224317903835385970762) (lf 102266796671155)) (node (lf 44535523139599) (lf 9372026973210245202010) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941739) (lf 141303619698804) (lf 1941739) (lf 1941739))) (node (node (lf 118209782210711) (lf 3408249) (lf 6125057707475405668378) (lf 118209782210711)) (node (lf 12416639129) (lf 6641611579735509680158) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 1157536164304470028) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315731) (lf 945840589646282760) (lf 16846315731) (lf 16846315731))) (node (node (lf 8191210140627843072142) (lf 6715398548333900709904) (lf 8707755005684329529380) (lf 8191210140627843072142)) (node (lf 1564735) (lf 9150395800859894513704) (lf 1564735) (lf 1564735)) (node (lf 67626206978075) (lf 1157540563022135318) (lf 67626206978075) (lf 67626206978075)) (node (lf 138005018534075) (lf 1126034055449444360) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 97318390292621) (lf 9371702677753190219800) (lf 7748524317148222898218) (lf 97318390292621)) (node (lf 118211393167559) (lf 9371900851529957670964) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587355) (lf 801734200817762346) (lf 17114587355) (lf 17114587355)) (node (lf 3457297) (lf 6124994650483552600078) (lf 3457297) (lf 3457297)))) (node (node (node (lf 44531361898505) (lf 3375437) (lf 891794097999233044) (lf 44531361898505)) (node (lf 103915996995749) (lf 837769590141796380) (lf 103915996995749) (lf 103915996995749)) (node (lf 14966972615) (lf 141296639508488) (lf 14966972615) (lf 14966972615)) (node (lf 1639378441600868396) (lf 76973732888584) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1269787) (lf 3416479) (lf 9224119719063502241818) (lf 1269787)) (node (lf 67624193450027) (lf 9297969747952281223198) (lf 67624193450027) (lf 67624193450027)) (node (lf 9002984002601856041108) (lf 1157516373229092878) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706483601589) (lf 882796790993436680) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 98967590600869) (lf 8043699229632225706000) (lf 7748398214159633039398) (lf 98967590600869)) (node (lf 12819292319) (lf 9372080988917983051816) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139083) (lf 1157532866709061658) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 6124994649384040972300) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8707709976289488486540) (lf 7379517368183718068248) (lf 7453367409167124955186) (lf 8707709976289488486540)) (node (lf 1663051) (lf 9371927874227233570870) (lf 1663051) (lf 1663051)) (node (lf 729169) (lf 1157532868319674418) (lf 729169) (lf 729169)) (node (lf 3277083) (lf 7231925395697705566222) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 172041) (lf 3473693) (lf 7453376396575170412558) (lf 172041)) (node (lf 25841409253391) (lf 7379535382582227583000) (lf 9224254840246463135794) (lf 25841409253391)) (node (lf 181425459019851) (lf 7896107285733515526202) (lf 181425459019851) (lf 181425459019851)) (node (lf 1827033) (lf 1157554858552557618) (lf 1827033) (lf 1827033))) (node (node (lf 82209907429036952849072140) (lf 3359055) (lf 9224317874148572020756) (lf 82209907429036952849072140)) (node (lf 101716973625493) (lf 900822184887795740) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965263) (lf 88521021014024) (lf 7583965263) (lf 7583965263)) (node (lf 132507057873069) (lf 747675606019325960) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1270064574955225115) (lf 3359103) (lf 7305712378589747757082) (lf 1270064574955225115)) (node (lf 67623924883483) (lf 9371765731446508404766) (lf 67623924883483) (lf 67623924883483)) (node (lf 65426915254355) (lf 1157533965415399438) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664461493) (lf 1098969576328445960) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691323431) (lf 8043735258429244735504) (lf 7231925408891845099558) (lf 3691323431)) (node (lf 9371806279240076607646) (lf 9371765739143089799212) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066907) (lf 1062938033081122842) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067180221) (lf 7231817308207136849932) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1677860873) (lf 3244331) (lf 6051225691885624573972) (lf 1677860873)) (node (lf 12819226767) (lf 9371873814539030609944) (lf 1062947376514039858) (lf 12819226767)) (node (lf 59928551661581) (lf 9372062984415078187066) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990891) (lf 945864784204152902) (lf 1990891) (lf 1990891))) (node (node (lf 46732801155093) (lf 3490139) (lf 7231871356900223533078) (lf 46732801155093)) (node (lf 34638307680279) (lf 981897974504865820) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728595) (lf 137449758998536) (lf 1728595) (lf 1728595)) (node (lf 9298226494919463764140) (lf 801722100888010760) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85837127537679366701088780) (lf 819734300642738192) (lf 7231871364596804927524) (lf 85837127537679366701088780)) (node (lf 102816351084699) (lf 9298059819944828796958) (lf 102816351084699) (lf 102816351084699)) (node (lf 999917878962176198) (lf 747686058761961492) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69826975031351) (lf 1098976173398310920) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12416524455) (lf 981868287690506264) (lf 8707755006783841157158) (lf 12416524455)) (node (lf 1548473) (lf 9298122878036193493036) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 1157533966891794468) (lf 8389369947) (lf 8389369947)) (node (lf 1153061709118423230) (lf 7748380185467472363532) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 112161729937549) (lf 3326259) (lf 7231871355800711905300) (lf 112161729937549)) (node (lf 16174686377) (lf 954849988058529820) (lf 909835984299442246) (lf 16174686377)) (node (lf 130306960629957) (lf 9372081009808703979598) (lf 130306960629957) (lf 130306960629957)) (node (lf 15369576617) (lf 1157562556744679498) (lf 15369576617) (lf 15369576617))) (node (node (lf 1252047977422454807) (lf 3408241) (lf 882787998256103446) (lf 1252047977422454807)) (node (lf 1515577) (lf 7379454321087469649950) (lf 1515577) (lf 1515577)) (node (lf 64327672045651) (lf 765700456734605324) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657395039200706640) (lf 909809593067159560) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 86441664369572614550765582) (lf 8855148803294062952464) (lf 7453286336677250744356) (lf 86441664369572614550765582)) (node (lf 8389107765) (lf 9150666011339979096094) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 725164212468531222) (lf 16711885015) (lf 16711885015)) (node (lf 69827243499579) (lf 1062960569982205960) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 128655344124075) (lf 6420223625954293252120) (lf 1125991174495977510) (lf 128655344124075)) (node (lf 125907840344261) (lf 9298239972726016966702) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087631) (lf 891803996489564198) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 9002902897670079692812) (lf 3416479) (lf 3416479)))) (node (node (node (lf 113811198713999) (lf 3211591) (lf 7453286327881157722132) (lf 113811198713999)) (node (lf 1482805) (lf 900814488306286620) (lf 9224435001823744327762) (lf 1482805)) (node (lf 12322848423588720590862) (lf 9372081028500401651824) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1925323) (lf 675616911396012040) (lf 1925323) (lf 1925323))) (node (node (lf 84628054252200188107210772) (lf 3539321) (lf 738675009203240986) (lf 84628054252200188107210772)) (node (lf 12416524441) (lf 8855220868584682405918) (lf 12416524441) (lf 12416524441)) (node (lf 134704470319253) (lf 1157559254048997388) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 765702099425329160) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 270353) (lf 7527091316375616405520) (lf 8707773020082839044132) (lf 270353)) (node (lf 4228309039) (lf 7379535391378320605224) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195803) (lf 141297311465494) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372081034554964132026) (lf 5682263784414951669772) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103915460059277) (lf 6641611576436974796824) (lf 8707773023381373927466) (lf 103915460059277)) (node (lf 1646665) (lf 7896107283534492270646) (lf 1646665) (lf 1646665)) (node (lf 17114587343) (lf 1157533967294447658) (lf 17114587343) (lf 17114587343)) (node (lf 3227927) (lf 7305649321597894688782) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 303117) (lf 3408159) (lf 7748542316153569624078) (lf 303117)) (node (lf 97318524510351) (lf 9297996766251510611992) (lf 9002902918560800620594) (lf 97318524510351)) (node (lf 129207314800843) (lf 8043699252721969889338) (lf 129207314800843) (lf 129207314800843)) (node (lf 1810649) (lf 1157562555134066738) (lf 1810649) (lf 1810649))) (node (node (lf 114908697059469) (lf 3162451) (lf 7305604289999667413014) (lf 114908697059469)) (node (lf 134702322458773) (lf 981886979388424220) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965257) (lf 97867339808776) (lf 7583965257) (lf 7583965257)) (node (lf 132507057823917) (lf 891790796242665480) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12483543195) (lf 3506559) (lf 882790197279359002) (lf 12483543195)) (node (lf 103916399648939) (lf 7822257243650597011486) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232641470487) (lf 1098966829294845966) (lf 52232641470487) (lf 52232641470487)) (node (lf 9298276040563618513076) (lf 882798990016725000) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11745435815) (lf 9371927853336512643088) (lf 9002812839971183280166) (lf 11745435815)) (node (lf 499769) (lf 8043618180232095678508) (lf 499769) (lf 499769)) (node (lf 138003407855819) (lf 88521021767706) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513899808129212) (lf 7231862344203410636812) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 40133852274697) (lf 3391789) (lf 6125057704176870785044) (lf 40133852274697)) (node (lf 3288702993) (lf 9371927857734559154200) (lf 7748524331441874059332) (lf 3288702993)) (node (lf 114912724082885) (lf 9371900864724097204300) (lf 114912724082885) (lf 114912724082885)) (node (lf 1876165) (lf 1157559257941311558) (lf 1876165) (lf 1876165))) (node (node (lf 117110136316053) (lf 3408225) (lf 9002758787979561713686) (lf 117110136316053)) (node (lf 34638307581975) (lf 1080983764853276700) (lf 34638307581975) (lf 34638307581975)) (node (lf 185823505596499) (lf 666609719321985036) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175161519) (lf 945837291111350280) (lf 16175161519) (lf 16175161519))) (node (node (lf 1302559) (lf 954842291477118992) (lf 8707610890496253411364) (lf 1302559)) (node (lf 7010609527555859234970) (lf 8043708244528061857822) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 999917878962077846) (lf 801729254290505748) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 66528440393785) (lf 909834881834975240) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1400875) (lf 6641539518842936737816) (lf 7748542329347709157414) (lf 1400875)) (node (lf 1515697) (lf 9298276000423524368428) (lf 1515697) (lf 1515697)) (node (lf 6241820701) (lf 1062939680670842916) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 9224119711366920847372) (lf 1056889) (lf 1056889)))) (node (node (node (lf 25840603766799) (lf 3391803) (lf 8707610881700160389140) (lf 25840603766799)) (node (lf 168228903354419) (lf 1134993975837704220) (lf 945864781318471750) (lf 168228903354419)) (node (lf 8707854109071898132676) (lf 9372026969911710318676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16711753897) (lf 141301337997394) (lf 16711753897) (lf 16711753897))) (node (node (lf 100615985504407) (lf 3506545) (lf 891795197510860822) (lf 100615985504407)) (node (lf 3825639449) (lf 9150341752166807830558) (lf 3825639449) (lf 3825639449)) (node (lf 64327135043605) (lf 1157522970164740108) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974509) (lf 82471291109384) (lf 1974509) (lf 1974509))) (node (node (lf 105014032031887) (lf 6862963493724590800912) (lf 7453367401470543560740) (lf 105014032031887)) (node (lf 12685107381) (lf 9372080983420424912926) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 765700457405693974) (lf 14564368537) (lf 14564368537)) (node (lf 1702429936633724986) (lf 1062964968028782600) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 59926403964965) (lf 7379454317788934766616) (lf 8707664936990316838954) (lf 59926403964965)) (node (lf 116561924391109) (lf 9297978767246163886132) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523604055) (lf 945847192018108454) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 1098955282812141580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 113811198828687) (lf 3539273) (lf 7748515297854340235284) (lf 113811198828687)) (node (lf 64324987412501) (lf 1144008871808172060) (lf 1126034055449460852) (lf 64324987412501)) (node (lf 14027448519) (lf 88521021857818) (lf 14027448519) (lf 14027448519)) (node (lf 15772246187) (lf 801717702841434120) (lf 15772246187) (lf 15772246187))) (node (node (lf 119307280507029) (lf 3219847) (lf 7231871359099246788634) (lf 119307280507029)) (node (lf 33539064487979) (lf 7527082316872943042590) (lf 33539064487979) (lf 33539064487979)) (node (lf 134705007206597) (lf 1125988426924900364) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675407239156768820) (lf 909817289648668680) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1351717) (lf 7822257235954015617040) (lf 9224317882944665042980) (lf 1351717)) (node (lf 8523341871) (lf 9298059825442386935848) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 747686059164614682) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084845) (lf 6567707499954620760076) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 130304007577741) (lf 7600842268271616311320) (lf 945849388155682858) (lf 130304007577741)) (node (lf 119310502125765) (lf 9298077847537477845046) (lf 119310502125765) (lf 119310502125765)) (node (lf 778333) (lf 1157554858015686698) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 7305658328797149446158) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 565285) (lf 3211559) (lf 8707809036785230168078) (lf 565285)) (node (lf 105015105904807) (lf 9298059816646293913624) (lf 8707773027779420438578) (lf 105015105904807)) (node (lf 128657491853515) (lf 9298122885732774887482) (lf 128657491853515) (lf 128657491853515)) (node (lf 1777873) (lf 1157536168062566468) (lf 1777873) (lf 1777873))) (node (node (lf 936845490254913678) (lf 3293523) (lf 7305649325995941199894) (lf 936845490254913678)) (node (lf 9002839869819446395028) (lf 1144016568389681180) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027448521) (lf 141300800765960) (lf 14027448521) (lf 14027448521)) (node (lf 139104127590605) (lf 1098956382188716040) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 119859250970779) (lf 6346364587667236257808) (lf 9002902905366661087258) (lf 119859250970779)) (node (lf 138001394393259) (lf 9150422816960100646942) (lf 138001394393259) (lf 138001394393259)) (node (lf 65427317907479) (lf 1125988427059118094) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523817079) (lf 1062942977795899400) (lf 8523817079) (lf 8523817079))) (node (node (lf 1384489) (lf 711652306021744664) (lf 7453367402570055188518) (lf 1384489)) (node (lf 1056825) (lf 7896125292435443646508) (lf 1056825) (lf 1056825)) (node (lf 9224371956933029675210) (lf 765702107411333156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243728959) (lf 9002749775282748817420) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 24740957921293) (lf 3522861) (lf 7305649324896429572116) (lf 24740957921293)) (node (lf 7583703057) (lf 756691601501437980) (lf 9224263857341322543172) (lf 7583703057)) (node (lf 130305886871749) (lf 9298140910026889052236) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676901) (lf 141300532691014) (lf 15906676901) (lf 15906676901))) (node (node (lf 14228553877) (lf 3514795) (lf 7305676347593705472022) (lf 14228553877)) (node (lf 105015642841255) (lf 1144046255204073500) (lf 105015642841255) (lf 105015642841255)) (node (lf 133605361377491) (lf 725164211797442572) (lf 133605361377491) (lf 133605361377491)) (node (lf 17114685615) (lf 1125981278890524680) (lf 17114685615) (lf 17114685615))) (node (node (lf 34636696870927) (lf 1143993478645252112) (lf 6567806592340562624548) (lf 34636696870927)) (node (lf 9224218816401005428890) (lf 8043735266125826129950) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901719) (lf 891801246838079508) (lf 8120901719) (lf 8120901719)) (node (lf 13872528070710259286072) (lf 107760058925064) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 163831125213227) (lf 7526983234382605828120) (lf 8707809049979369701414) (lf 163831125213227)) (node (lf 2105521) (lf 9297996778346138517550) (lf 2105521) (lf 2105521)) (node (lf 14832853205) (lf 1125990077601628196) (lf 14832853205) (lf 14832853205)) (node (lf 2105593) (lf 7305712370893166362636) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1215997190170869775) (lf 3375425) (lf 7231889370199221420052) (lf 1215997190170869775)) (node (lf 133602945179827) (lf 837761893560287260) (lf 9224471024023693590598) (lf 133602945179827)) (node (lf 8707854107422429315212) (lf 9372062999808240975958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136354744303784) (lf 141303082827884) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 118209782161559) (lf 3309941) (lf 8707809041183276679190) (lf 118209782161559)) (node (lf 8120639513) (lf 7527046288075924013086) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530437) (lf 891801246301208588) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846332147) (lf 882790193923571720) (lf 16846332147) (lf 16846332147))) (node (node (lf 8191075032088930599054) (lf 8043555114444149587984) (lf 9224254832549881741348) (lf 8191075032088930599054)) (node (lf 16980091061) (lf 7600869298665473605672) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 1157533965952270358) (lf 1794139) (lf 1794139)) (node (lf 139105067032763) (lf 129750291808264) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 90673421238059478307651596) (lf 8043537104443686584344) (lf 882798993372381226) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 9371783757939645825076) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 141298385207334) (lf 8523603999) (lf 8523603999)) (node (lf 3244303) (lf 7231790287708884205582) (lf 3244303) (lf 3244303)))) (node (node (node (lf 26939175854093) (lf 3260747) (lf 7748524305053594992660) (lf 26939175854093)) (node (lf 93091568025198314593222676) (lf 981880382318559260) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14966972619) (lf 17247944737) (lf 14966972619) (lf 14966972619)) (node (lf 62129722466349) (lf 945832893064773640) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7969822190145161576596) (lf 3342715) (lf 8707610884998695272474) (lf 7969822190145161576596)) (node (lf 67624059232283) (lf 8043591150937750011934) (lf 67624059232283) (lf 67624059232283)) (node (lf 9003002018649834406084) (lf 725164211931660302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641320629) (lf 1125990074983677960) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 125905692598437) (lf 9371783738148436525072) (lf 7231889380094826070054) (lf 125905692598437)) (node (lf 12819325087) (lf 9298140890235679752232) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439179) (lf 801729254693158938) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 9002677717688710758412) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 130304812884109) (lf 9371729699350954491928) (lf 9224471008630530801706) (lf 130304812884109)) (node (lf 14027399365) (lf 9298122883533751631926) (lf 14027399365) (lf 14027399365)) (node (lf 761945) (lf 1125993376136511530) (lf 761945) (lf 761945)) (node (lf 3162395) (lf 9224119712466432475150) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1368215) (lf 3506473) (lf 6124994653782087483412) (lf 1368215)) (node (lf 12819226795) (lf 9371864807339775852568) (lf 8707809056576439468082) (lf 12819226795)) (node (lf 59928551710789) (lf 9371927876426256826426) (lf 59928551710789) (lf 59928551710789)) (node (lf 1712289) (lf 1098986072023400516) (lf 1712289) (lf 1712289))) (node (node (lf 29139004497941) (lf 3539285) (lf 738672810179985430) (lf 29139004497941)) (node (lf 31339772796951) (lf 1144024264971190300) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432081) (lf 134151224066056) (lf 14027432081) (lf 14027432081)) (node (lf 9298240007368016167116) (lf 693635708220506120) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 33537051025421) (lf 711647907975233552) (lf 945840592062660634) (lf 33537051025421)) (node (lf 138001528610995) (lf 7822320294045380313118) (lf 138001528610995) (lf 138001528610995)) (node (lf 119311441748167) (lf 1157509776561881108) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 891810587452260360) (lf 8121147447) (lf 8121147447))) (node (node (lf 97318121824421) (lf 900803493189877784) (lf 882796794349125670) (lf 97318121824421)) (node (lf 1564857) (lf 7896161321232462676012) (lf 1564857) (lf 1564857)) (node (lf 9224362949183415074970) (lf 882795695575695396) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114816735) (lf 6567788564747913576460) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 42334217805837) (lf 3195187) (lf 738671710668357652) (lf 42334217805837)) (node (lf 11879686313) (lf 837756396002066460) (lf 1098986069137719364) (lf 11879686313)) (node (lf 130305886871693) (lf 9372062994310682837068) (lf 130305886871693) (lf 130305886871693)) (node (lf 974919) (lf 1157559258209747018) (lf 974919) (lf 974919))) (node (node (lf 47830836387863) (lf 3260781) (lf 7748434234160559046678) (lf 47830836387863)) (node (lf 855785096552530070) (lf 6420223629252828135454) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 133055538430163) (lf 738667313360044044) (lf 133055538430163) (lf 133055538430163)) (node (lf 131957100495022) (lf 765694402843820040) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 52228882882575) (lf 7379409277394614468624) (lf 7748398213060121411620) (lf 52228882882575)) (node (lf 4094124061) (lf 8855419026968287068190) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 1157540562887917588) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 1062958370958917640) (lf 2056315) (lf 2056315))) (node (node (lf 102266259734699) (lf 8043492068447412797464) (lf 9003074048749571244070) (lf 102266259734699)) (node (lf 46734412161093) (lf 9150485876150976970798) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 801732003941990438) (lf 16980353237) (lf 16980353237)) (node (lf 3252619) (lf 7453367388276404027404) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10671497359) (lf 3506497) (lf 765693308432629780) (lf 10671497359)) (node (lf 1089973376620331187) (lf 981877083783626780) (lf 1062960570653573194) (lf 1089973376620331187)) (node (lf 43435743043599) (lf 9298276025712291807322) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 1157562559563251828) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429905047) (lf 3424633) (lf 7231862351899992031258) (lf 14429905047)) (node (lf 16711622839) (lf 6862972508620426952734) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 945844441829752844) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315699) (lf 1098962979258581000) (lf 16846315699) (lf 16846315699))) (node (node (lf 1318945) (lf 7379481334988652527632) (lf 9002902910864219226148) (lf 1318945)) (node (lf 4228341815) (lf 9371756729744811786280) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905995) (lf 1062938032812687382) (lf 52232909905995) (lf 52232909905995)) (node (lf 138004481663163) (lf 137447141720072) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 130304007577771) (lf 6420241640352802766872) (lf 9002902914162754109482) (lf 130304007577771)) (node (lf 13893181639) (lf 9372026952319524274228) (lf 13893181639) (lf 13893181639)) (node (lf 14967070879) (lf 1157522972178006058) (lf 14967070879) (lf 14967070879)) (node (lf 3490065) (lf 6125012664882062114830) (lf 3490065) (lf 3490065)))) (node (node (node (lf 44531361882121) (lf 3391821) (lf 9224263830953043476500) (lf 44531361882121)) (node (lf 103915996995733) (lf 900819985864507420) (lf 103915996995733) (lf 103915996995733)) (node (lf 13893165199) (lf 141296773742600) (lf 13893165199) (lf 13893165199)) (node (lf 1639371844329504812) (lf 1125976880843948040) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 32437673631771) (lf 3441021) (lf 7231889373497756303386) (lf 32437673631771)) (node (lf 67624193450011) (lf 6863008537417445982238) (lf 67624193450011) (lf 67624193450011)) (node (lf 9003002017000365523092) (lf 765700456868823054) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028053) (lf 891803990382395400) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 125355869667493) (lf 9298077826646756917264) (lf 8707628905994274553894) (lf 125355869667493)) (node (lf 17114325175) (lf 8855220876281263800364) (lf 17114325175) (lf 17114325175)) (node (lf 121510733373595) (lf 891801247240732698) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 7305586270103599759372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8707709976289488437388) (lf 7600878297068635340824) (lf 7748515314347014651954) (lf 8707709976289488437388)) (node (lf 50033081294923) (lf 9372026953419035902006) (lf 50033081294923) (lf 50033081294923)) (node (lf 1056857) (lf 891810593559330866) (lf 1056857) (lf 1056857)) (node (lf 3293467) (lf 7305712371992677990414) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 303113) (lf 3490077) (lf 9002902898769591320590) (lf 303113)) (node (lf 34637770711055) (lf 7527109335172172431384) (lf 7453376416366379712562) (lf 34637770711055)) (node (lf 120410416455883) (lf 8043681238323460374586) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827025) (lf 1157559256599134258) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849072136) (lf 3408207) (lf 1062930883839623188) (lf 82209907429036952849072136)) (node (lf 134702591025317) (lf 918836583665713180) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465169) (lf 90170758299656) (lf 5436465169) (lf 5436465169)) (node (lf 139104127639757) (lf 765690004797243400) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1270064576834273307) (lf 3383707) (lf 801725403986542618) (lf 1270064576834273307)) (node (lf 94905178124558541550665770) (lf 7379535385880762466334) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48934106587159) (lf 909815644944941070) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664330421) (lf 91267384262664) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3691372583) (lf 9371900831738748370960) (lf 7305712385186817523750) (lf 3691372583)) (node (lf 516157) (lf 7379535393577343860780) (lf 516157) (lf 516157)) (node (lf 138003676356811) (lf 1157554856941944858) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513900345131228) (lf 6125057699778824273932) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2751602697) (lf 3260715) (lf 6125012668180596998164) (lf 2751602697)) (node (lf 7010555477762724118670) (lf 9371900836136794882072) (lf 9224434984231558283314) (lf 7010555477762724118670)) (node (lf 100344237589254090412032012) (lf 9372080998813587701818) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16242262244) (lf 1157540566243360838) (lf 16242262244) (lf 16242262244))) (node (node (lf 3557007381) (lf 3539291) (lf 7305658333195195957270) (lf 3557007381)) (node (lf 30239992635415) (lf 981901273039798300) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033618231379) (lf 725157614727577612) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298240007367613317292) (lf 882786895388639240) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 85837127663781805736280084) (lf 837748699420655632) (lf 7305658340891777351716) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 8043699237328807100446) (lf 138001260109995) (lf 138001260109995)) (node (lf 8191327264458147414166) (lf 1157516373631746068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 97864454127624) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879653541) (lf 6198817661073102192664) (lf 9002902911963730853926) (lf 11879653541)) (node (lf 1548465) (lf 9371909854331165917228) (lf 1548465) (lf 1548465)) (node (lf 6241869853) (lf 909817295487451172) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 8707610877302113878028) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13691617421) (lf 3391797) (lf 7305658332095684329492) (lf 13691617421)) (node (lf 16174686353) (lf 981871586225405980) (lf 9224281872839343685702) (lf 16174686353)) (node (lf 121509793800333) (lf 9298122900026426048596) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712081609) (lf 1157554860700041298) (lf 16712081609) (lf 16712081609))) (node (node (lf 1252047979033067543) (lf 3441009) (lf 9224254824853300346902) (lf 1252047979033067543)) (node (lf 3825655861) (lf 7527028273677414498334) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158341) (lf 1157518572118163468) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132188794928) (lf 945838390622994440) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 87421577519247) (lf 9150296708473952649232) (lf 8707664933691781955620) (lf 87421577519247)) (node (lf 4094009373) (lf 9298239963929923944478) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 738672804677034006) (lf 14564384921) (lf 14564384921)) (node (lf 1702429936701104218) (lf 1098989367538040840) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1417261) (lf 6641584554839210524696) (lf 7231925411090868355114) (lf 1417261)) (node (lf 125908377215173) (lf 9372026949020989390894) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604059) (lf 1157533967026012198) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 891789699952721932) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11745353871) (lf 3408201) (lf 801722105451659284) (lf 11745353871)) (node (lf 64325255864371) (lf 918828887084204060) (lf 1126015363751788626) (lf 64325255864371)) (node (lf 114912858300615) (lf 9372081032898448162936) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925291) (lf 693631310173929480) (lf 1925291) (lf 1925291))) (node (node (lf 84628054252200188107210760) (lf 3162491) (lf 9224110711864247484442) (lf 84628054252200188107210760)) (node (lf 16711622825) (lf 9150368773764572102686) (lf 16711622825) (lf 16711622825)) (node (lf 134704738771141) (lf 88520082243596) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867061) (lf 801730896981164040) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1319071) (lf 7896026197850478526480) (lf 909817292601770020) (lf 1319071)) (node (lf 4228309023) (lf 8043618178033072422952) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 1157562553255018518) (lf 67626072694859) (lf 67626072694859)) (node (lf 9298289549712696230074) (lf 6051198665889813790732) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 130303739125901) (lf 6715398552731947221016) (lf 909820591136653354) (lf 130303739125901)) (node (lf 12101460473106039095364) (lf 9150485880549023481910) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 14966972575) (lf 909820594022334506) (lf 14966972575) (lf 14966972575)) (node (lf 3277079) (lf 738668412133474318) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 565261) (lf 3490079) (lf 8707773007988211138574) (lf 565261)) (node (lf 11879702699) (lf 7600959361861928157208) (lf 891810590673649714) (lf 11879702699)) (node (lf 1053962173398221003) (lf 8043708259921224646714) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1810641) (lf 891820489163980868) (lf 1810641) (lf 1810641))) (node (node (lf 792721505079378060) (lf 3195219) (lf 6125057705276382412822) (lf 792721505079378060)) (node (lf 6936804533563976614036) (lf 1080966172666970140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436416017) (lf 107762944606216) (lf 5436416017) (lf 5436416017)) (node (lf 139104396091597) (lf 909805195020582920) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14631026843) (lf 3539327) (lf 9224254827052323602458) (lf 14631026843)) (node (lf 103916399648923) (lf 7896044219945569435678) (lf 103916399648923) (lf 103916399648923)) (node (lf 65426781003847) (lf 1157559254183215118) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618382004) (lf 891806189405683720) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12282306727) (lf 9372026932528314974224) (lf 801732001056309286) (lf 12282306727)) (node (lf 499761) (lf 7822320301741961707564) (lf 499761) (lf 499761)) (node (lf 120410684874907) (lf 141297579900954) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872510601273245884) (lf 7305649320498383061004) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 40134926082057) (lf 3440941) (lf 6272631656766815633428) (lf 40134926082057)) (node (lf 7583703085) (lf 9372026936926361485336) (lf 8707755023276515573828) (lf 7583703085)) (node (lf 130306155323595) (lf 9298122895628379537484) (lf 130306155323595) (lf 130306155323595)) (node (lf 1876133) (lf 108859570569249) (lf 1876133) (lf 1876133))) (node (node (lf 12080840853) (lf 3440993) (lf 747680009434742806) (lf 12080840853)) (node (lf 65424633159703) (lf 1117012562409111580) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410953392339) (lf 1157506477490077708) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114734799) (lf 1062930883167813640) (lf 17114734799) (lf 17114734799))) (node (node (lf 17044242358287) (lf 963849490866077712) (lf 9002758795676143108132) (lf 17044242358287)) (node (lf 9224227824150620029098) (lf 8855364983772758523934) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 999917328870719638) (lf 1157522970701611028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305946681) (lf 945863679390810120) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 32438747504683) (lf 6715326495137909162008) (lf 8707773021182350671910) (lf 32438747504683)) (node (lf 1515681) (lf 9372080991117006307372) (lf 1515681) (lf 1515681)) (node (lf 8389369933) (lf 1157554857613033508) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 7305676342096147333132) (lf 1056881) (lf 1056881)))) (node (node (node (lf 43432789811215) (lf 3506491) (lf 9002758786880050085908) (lf 43432789811215)) (node (lf 168229171789875) (lf 1144001175226662940) (lf 9224317901636362715206) (lf 168229171789875)) (node (lf 8117504253868195217548) (lf 9372062998708729348180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136355549839560) (lf 1126015366369067090) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 118208171548823) (lf 3539313) (lf 9224263832052555104278) (lf 118208171548823)) (node (lf 8120639541) (lf 9297915704756752678942) (lf 8120639541) (lf 8120639541)) (node (lf 102762089264516544363790356) (lf 882794047046451212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175177905) (lf 738675003700232200) (lf 16175177905) (lf 16175177905))) (node (node (lf 122606218076303) (lf 7527046280379342618640) (lf 8707745998485074772004) (lf 122606218076303)) (node (lf 12685107373) (lf 9297942731852075089960) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 1157518572789252118) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140467) (lf 1098993765584617480) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 59926403964941) (lf 7600815246673852039192) (lf 7305793452179133595690) (lf 59926403964941)) (node (lf 125358017413317) (lf 9371765743541136310324) (lf 125358017413317) (lf 125358017413317)) (node (lf 6376054815) (lf 1157554857747251238) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 1125976880844816396) (lf 3383707) (lf 3383707)))) (node (node (node (lf 927837191354318991) (lf 3162443) (lf 882786898744475668) (lf 927837191354318991)) (node (lf 64324987297813) (lf 837765192095219740) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448463) (lf 91270270689318) (lf 14027448463) (lf 14027448463)) (node (lf 1941613) (lf 882782497342062600) (lf 1941613) (lf 1941613))) (node (node (lf 119309428007061) (lf 3244411) (lf 7305658335394219212826) (lf 119309428007061)) (node (lf 33539064487963) (lf 7600869293167915466782) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510330671253) (lf 1157562552583929868) (lf 121510330671253) (lf 121510330671253)) (node (lf 1675405039931916340) (lf 945846087204503560) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 3557138469) (lf 8043618164838932889616) (lf 1062939679932645412) (lf 3557138469)) (node (lf 8523341855) (lf 9298077839840896450600) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961290) (lf 1157516374034399258) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727732019293) (lf 7231790286609372577804) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103915460010125) (lf 8043564126041450856472) (lf 9224317886243199926314) (lf 103915460010125)) (node (lf 13490512069) (lf 9371864823832450269238) (lf 13490512069) (lf 13490512069)) (node (lf 778329) (lf 1157559256062263338) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 7453232281387094294542) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1237135) (lf 3260711) (lf 9002956941965119864846) (lf 1237135)) (node (lf 96218744414351) (lf 9371846792941266337816) (lf 9002920932959310135346) (lf 96218744414351)) (node (lf 128657491869899) (lf 8855419042361449857082) (lf 128657491869899) (lf 128657491869899)) (node (lf 2105561) (lf 945863684692525124) (lf 2105561) (lf 2105561))) (node (node (lf 936845490254913676) (lf 3342675) (lf 7453223278585886048278) (lf 936845490254913676)) (node (lf 9002857884217955877012) (lf 963880277192015900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027448465) (lf 115459526115336) (lf 14027448465) (lf 14027448465)) (node (lf 139104127590573) (lf 78073244532744) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15944730714125) (lf 6862873421732043227152) (lf 891797396534116378) (lf 15944730714125)) (node (lf 138001394393243) (lf 9297996769550045495326) (lf 138001394393243) (lf 138001394393243)) (node (lf 65426780905495) (lf 1157562552718147598) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511255) (lf 1098971775351734280) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 22542605918217) (lf 756688302966538264) (lf 7748515307749944885286) (lf 22542605918217)) (node (lf 1056817) (lf 8043699245025388494892) (lf 1056817) (lf 1056817)) (node (lf 8191345281055680184474) (lf 1157518573728776228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186634616894) (lf 738667312621846540) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 42333143965709) (lf 3359023) (lf 7453223277486374420500) (lf 42333143965709)) (node (lf 11879702701) (lf 774706000279355420) (lf 909834884787814468) (lf 11879702701)) (node (lf 112713566560397) (lf 9298239989218691383372) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443547845) (lf 1157562556476244038) (lf 16443547845) (lf 16443547845))) (node (node (lf 116560313385109) (lf 3539297) (lf 765694407944257558) (lf 116560313385109)) (node (lf 105015642841239) (lf 1144050653250650140) (lf 105015642841239) (lf 105015642841239)) (node (lf 1089990970954121427) (lf 693631317086257164) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 17114456239) (lf 693636807732150280) (lf 17114456239) (lf 17114456239))) (node (node (lf 52228882915343) (lf 6420178585559972954128) (lf 7231889378995314442276) (lf 52228882915343)) (node (lf 9224227823600260169882) (lf 9371900839435329765406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901717) (lf 909815645347594260) (lf 8120901717) (lf 8120901717)) (node (lf 13872528070710125068344) (lf 1126007667169984520) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 163831125229611) (lf 7600770210677578252312) (lf 9002956955159259398182) (lf 163831125229611)) (node (lf 2105505) (lf 9371783754641110941742) (lf 2105505) (lf 2105505)) (node (lf 14832853197) (lf 1157562554194542628) (lf 14832853197) (lf 14832853197)) (node (lf 2105585) (lf 801717707405148172) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1216014782356914191) (lf 3408193) (lf 7305676346494193844244) (lf 1216014782356914191)) (node (lf 133603213615283) (lf 900812289282998300) (lf 1126008766682021958) (lf 133603213615283)) (node (lf 8707854109071898083468) (lf 9372081014206750490710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136355549610152) (lf 1126029660020228204) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 12282224791) (lf 3252619) (lf 9002956946363166375958) (lf 12282224791)) (node (lf 12416639157) (lf 7895981169550786134046) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771155) (lf 1157533965281181708) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662547) (lf 891797393312530440) (lf 16443662547) (lf 16443662547))) (node (node (lf 8191210140627843104918) (lf 9297933711458680799248) (lf 7453376408669798318116) (lf 8191210140627843104918)) (node (lf 16980091053) (lf 7896017203845363302440) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278219) (lf 909815645481811990) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578857179) (lf 1126029657402867720) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 90673421238059478307602444) (lf 9150341748868272947224) (lf 9224254835848416624682) (lf 90673421238059478307602444)) (node (lf 5839118407) (lf 9298077846437966217268) (lf 5839118407) (lf 5839118407)) (node (lf 14967070935) (lf 1125991177113255974) (lf 14967070935) (lf 14967070935)) (node (lf 3408145) (lf 7305577264003856629774) (lf 3408145) (lf 3408145)))) (node (node (node (lf 44531361898509) (lf 3293515) (lf 8707754996888236507156) (lf 44531361898509)) (node (lf 101716973740197) (lf 837768490630152220) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609439694991) (lf 137449759055994) (lf 122609439694991) (lf 122609439694991)) (node (lf 68726792233005) (lf 1062926485121237000) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878685320454294) (lf 3375485) (lf 9002758790178584969242) (lf 972878685320454294)) (node (lf 34638576115755) (lf 8855247890182446678046) (lf 34638576115755) (lf 34638576115755)) (node (lf 8117540287063797563540) (lf 1157509776159227918) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 765703198936973320) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125906229469349) (lf 7600959357463881646096) (lf 7305676356389798494246) (lf 125906229469349)) (node (lf 17114325179) (lf 9372026945722454507560) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139091) (lf 1157522971104264218) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 666609718583787532) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6936768500368374268044) (lf 7379508360984463310872) (lf 1125993373519233066) (lf 6936768500368374268044)) (node (lf 14564270277) (lf 9371909859828724056118) (lf 14564270277) (lf 14564270277)) (node (lf 761937) (lf 1157562554597195818) (lf 761937) (lf 761937)) (node (lf 3195163) (lf 7231889366900686536718) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1630359) (lf 3522857) (lf 7231799298206673846292) (lf 1630359)) (node (lf 11745452175) (lf 7896134288639582126104) (lf 9002956961756329164850) (lf 11745452175)) (node (lf 42336231399437) (lf 9298239979323086733370) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445732885817342951584) (lf 1157559257807093828) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 46731190542357) (lf 3359063) (lf 9224110709665224228886) (lf 46731190542357)) (node (lf 31339772698647) (lf 981896874993221660) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948553) (lf 141303619682312) (lf 16174948553) (lf 16174948553)) (node (lf 9298240007368016167084) (lf 738671705165299720) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 51129237069837) (lf 774698303697944592) (lf 1125984577426210842) (lf 51129237069837)) (node (lf 105015911211163) (lf 7896107270340352737310) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441748119) (lf 738678859507204116) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440148023) (lf 909824986230177800) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 101716168335525) (lf 918817891967795224) (lf 9224254833649393369126) (lf 101716168335525)) (node (lf 1564849) (lf 8043744281021662281772) (lf 1564849) (lf 1564849)) (node (lf 9224371956382669815962) (lf 1157532867380150308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114816703) (lf 7231871351402665394188) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 112711552868493) (lf 3227955) (lf 9224110708565712601108) (lf 112711552868493)) (node (lf 11879686289) (lf 900806791724777500) (lf 1126007667170394180) (lf 11879686289)) (node (lf 130306155323589) (lf 9372081008709192351820) (lf 130306155323589) (lf 130306155323589)) (node (lf 974887) (lf 111061479899210) (lf 974887) (lf 974887))) (node (node (lf 47832447000599) (lf 3309933) (lf 7305793441184017317910) (lf 47832447000599)) (node (lf 828762948696850582) (lf 6641584558137745408030) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 133055538446547) (lf 1157515273583230988) (lf 133055538446547) (lf 133055538446547)) (node (lf 139654084542638) (lf 801723200399654920) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 52231030431767) (lf 7600770206279531741200) (lf 9224137738959569895460) (lf 52231030431767)) (node (lf 8389107771) (lf 9150566932148176764958) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 1157559254585868308) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979483) (lf 1098987168514752520) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1053944579064430763) (lf 8855148807692109463576) (lf 1062940779444273190) (lf 1053944579064430763)) (node (lf 5704884293) (lf 9298059828740921819182) (lf 5704884293) (lf 5704884293)) (node (lf 16980353229) (lf 1157522971909570598) (lf 16980353229) (lf 16980353229)) (node (lf 3285391) (lf 882782500697964556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11745239183) (lf 3522881) (lf 9224137730163476873236) (lf 11745239183)) (node (lf 133053122248883) (lf 1116985074618007580) (lf 1098989367672602698) (lf 133053122248883)) (node (lf 52232104534031) (lf 9372063002007264231514) (lf 52232104534031) (lf 52232104534031)) (node (lf 15906726091) (lf 141304022384758) (lf 15906726091) (lf 15906726091))) (node (node (lf 963870386419859607) (lf 3449251) (lf 7305649328194964455450) (lf 963870386419859607)) (node (lf 12416622761) (lf 7379481342685233922078) (lf 12416622761) (lf 12416622761)) (node (lf 121510330785941) (lf 1157540562351046668) (lf 121510330785941) (lf 121510330785941)) (node (lf 16309182643) (lf 84670314397704) (lf 16309182643) (lf 16309182643))) (node (node (lf 270367) (lf 7600842263873569800208) (lf 891802894092255268) (lf 270367)) (node (lf 4228341807) (lf 7379517376979811090472) (lf 4228341807) (lf 4228341807)) (node (lf 67626341195859) (lf 1157554856673509398) (lf 67626341195859) (lf 67626341195859)) (node (lf 9372081034555501134042) (lf 6051171644292049518604) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 103915460059301) (lf 7379472332187444281368) (lf 891806192627138602) (lf 103915460059301)) (node (lf 14430052551) (lf 8043618185729653817398) (lf 14430052551) (lf 14430052551)) (node (lf 14967038159) (lf 882798996258062378) (lf 14967038159) (lf 14967038159)) (node (lf 3522833) (lf 7231817309306648477710) (lf 3522833) (lf 3522833)))) (node (node (node (lf 44533509398537) (lf 3457357) (lf 909808496508747796) (lf 44533509398537)) (node (lf 99517816152213) (lf 963870381587218460) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966972559) (lf 88520618311688) (lf 14966972559) (lf 14966972559)) (node (lf 13429788193594314162220) (lf 666610811518697480) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 50029859676187) (lf 3473789) (lf 7305676349792728727578) (lf 50029859676187)) (node (lf 32439015923739) (lf 7896026205547059920926) (lf 32439015923739) (lf 32439015923739)) (node (lf 9003002018649834291348) (lf 1157518572252381198) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104933028021) (lf 909818389160312840) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 125356406538405) (lf 9371864802941729341456) (lf 9002776811174164250662) (lf 125356406538405)) (node (lf 12819226783) (lf 9297942734051098345516) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139035) (lf 909815645750247450) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672121417788) (lf 6051225687487578062860) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1433647) (lf 7896026202248525037592) (lf 8707746006181656166450) (lf 1433647)) (node (lf 1486237360290627659) (lf 9372062982216054931510) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1056849) (lf 909824992068845618) (lf 1056849) (lf 1056849)) (node (lf 3375389) (lf 7305793436785970806798) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 565257) (lf 3522845) (lf 891790799464349710) (lf 565257)) (node (lf 11142112670088899641358) (lf 7600896311467144855576) (lf 7748524321546269409330) (lf 11142112670088899641358)) (node (lf 129206509478091) (lf 9150485882748046737466) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105567) (lf 141299190513714) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849055752) (lf 3457359) (lf 1125981278891327508) (lf 82209907429036952849055752)) (node (lf 134702591025301) (lf 927843783054671900) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965261) (lf 91270269943816) (lf 7583965261) (lf 7583965261)) (node (lf 139104127639725) (lf 801718802353078280) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1270064576834289691) (lf 3441023) (lf 9224173762259030786074) (lf 1270064576834289691)) (node (lf 94905178124558541550665754) (lf 7527109338470707314718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106488855) (lf 1062938032275816462) (lf 48934106488855) (lf 48934106488855)) (node (lf 134705544077493) (lf 1125991174495322120) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1324087980348211239) (lf 8043744265628499492880) (lf 7453286337776762372134) (lf 1324087980348211239)) (node (lf 516153) (lf 7527109346167288709164) (lf 516153) (lf 516153)) (node (lf 122610245001371) (lf 1098966830100152346) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445872513900345131196) (lf 6272631652368769122316) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4899086345) (lf 3309867) (lf 6272586620770541846548) (lf 4899086345)) (node (lf 3288719377) (lf 9150548914451132366872) (lf 1125997771565744178) (lf 3288719377)) (node (lf 100344827939109294114947084) (lf 9150548940839411433544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941733) (lf 1157554859894734918) (lf 1941733) (lf 1941733))) (node (node (lf 46732801187861) (lf 3318163) (lf 7453232285785140805654) (lf 46732801187861)) (node (lf 65424633258023) (lf 1144030862041055260) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823237144659) (lf 1157503178955145228) (lf 185823237144659) (lf 185823237144659)) (node (lf 17114734827) (lf 891794094777597960) (lf 17114734827) (lf 17114734827))) (node (node (lf 85837127663781805736280076) (lf 918813493921284112) (lf 7453232293481722200100) (lf 85837127663781805736280076)) (node (lf 138001260109979) (lf 9298077834343338311710) (lf 138001260109979) (lf 138001260109979)) (node (lf 999917878962176150) (lf 765700457271476244) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2039929) (lf 1125997771565187080) (lf 2039929) (lf 2039929))) (node (node (lf 12416524453) (lf 6346391613663047041048) (lf 891803993603883046) (lf 12416524453)) (node (lf 1548449) (lf 9298239971626505338924) (lf 1548449) (lf 1548449)) (node (lf 6241820749) (lf 909817293339967524) (lf 6241820749) (lf 6241820749)) (node (lf 1056895) (lf 9002758782482003574796) (lf 1056895) (lf 1056895)))) (node (node (node (lf 112161729937549) (lf 3424565) (lf 7453232284685629177876) (lf 112161729937549)) (node (lf 1466419) (lf 1080950779503951900) (lf 8707809067571555745862) (lf 1466419)) (node (lf 130305886822541) (lf 9371909876321398472788) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712081577) (lf 1157559258746617938) (lf 16712081577) (lf 16712081577))) (node (node (lf 1252047979033116695) (lf 3457393) (lf 7453376400973216923670) (lf 1252047979033116695)) (node (lf 3825655833) (lf 7600815249972386922526) (lf 3825655833) (lf 3825655833)) (node (lf 46734814781461) (lf 801729253753634828) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657395039200477232) (lf 1062931982679457800) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 105014032031895) (lf 9297870661063897497616) (lf 801730901544681508) (lf 105014032031895)) (node (lf 8389107757) (lf 9372026940224896368670) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 738678859641421846) (lf 14564368585) (lf 14564368585)) (node (lf 1702429936701104186) (lf 111058593857544) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 59926672416811) (lf 6715371531134182948888) (lf 7305712387385840779306) (lf 59926672416811)) (node (lf 125908377247941) (lf 7527091336166825705524) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376087583) (lf 909818394999078950) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 9224263826554996965388) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13892837519) (lf 3424585) (lf 7305793440084505690132) (lf 13892837519)) (node (lf 29140480991253) (lf 981879282806915100) (lf 1099008059370274924) (lf 29140480991253)) (node (lf 14027448523) (lf 88520082333708) (lf 14027448523) (lf 14027448523)) (node (lf 16846250187) (lf 738667307118723080) (lf 16846250187) (lf 16846250187))) (node (node (lf 84628054252200188107194376) (lf 3187075) (lf 6272640667264605274138) (lf 84628054252200188107194376)) (node (lf 16711622809) (lf 9297942726354516951070) (lf 16711622809) (lf 16711622809)) (node (lf 119311307415701) (lf 76974471954444) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528305913909) (lf 882795691481792520) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1319065) (lf 9371765723749927010320) (lf 9224281854147646013476) (lf 1319065)) (node (lf 8523341879) (lf 7822320299542938452008) (lf 8523341879) (lf 8523341879)) (node (lf 50033349713947) (lf 738678859909857306) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372076526007534436538) (lf 6124985642184786214924) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 97318390243469) (lf 6862972505321892069400) (lf 9224281857446180896810) (lf 97318390243469)) (node (lf 12101460473106039078920) (lf 9371846809433940754486) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114587295) (lf 1157536166317735978) (lf 17114587295) (lf 17114587295)) (node (lf 3375385) (lf 6567788565847425204238) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 303125) (lf 3522847) (lf 9002920913168100835342) (lf 303125)) (node (lf 11879702695) (lf 8043681219631762702360) (lf 9224263847445717893170) (lf 11879702695)) (node (lf 119860593524939) (lf 8043735281518988918842) (lf 119860593524939) (lf 119860593524939)) (node (lf 2105565) (lf 1157533969039278148) (lf 2105565) (lf 2105565))) (node (node (lf 936836693155233932) (lf 3227987) (lf 6272631657866327261206) (lf 936836693155233932)) (node (lf 9002857885867424759972) (lf 1116994970222805020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965201) (lf 108862456250376) (lf 7583965201) (lf 7583965201)) (node (lf 139104396091565) (lf 945833992576417800) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 119859250970779) (lf 684626310076760080) (lf 7453376403172240179226) (lf 119859250970779)) (node (lf 138001394393267) (lf 8043618172535514284062) (lf 138001394393267) (lf 138001394393267)) (node (lf 47834326425623) (lf 88520216461326) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150688575524852891828) (lf 909820588183601160) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12282355879) (lf 9372062961325334003728) (lf 9224173768856100552742) (lf 12282355879)) (node (lf 1056829) (lf 7896107278036934131756) (lf 1056829) (lf 1056829)) (node (lf 138003407855771) (lf 1125988427864424474) (lf 138003407855771) (lf 138003407855771)) (node (lf 2089087) (lf 7453223273088327909388) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155085) (lf 3457325) (lf 6567779561946705330196) (lf 1155085)) (node (lf 3288670225) (lf 9372062965723380514840) (lf 9002902928456405270596) (lf 3288670225)) (node (lf 114912724082829) (lf 9371909871923351961676) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443613413) (lf 108862456643654) (lf 16443613413) (lf 16443613413))) (node (node (lf 14228324501) (lf 3473761) (lf 9224119716864478986262) (lf 14228324501)) (node (lf 101717107957927) (lf 1135026961187029020) (lf 101717107957927) (lf 101717107957927)) (node (lf 133605092925651) (lf 725162012774154252) (lf 133605092925651) (lf 133605092925651)) (node (lf 17114734767) (lf 1098959680723648520) (lf 17114734767) (lf 17114734767))) (node (node (lf 34636696870935) (lf 981863889643995152) (lf 747687706016137252) (lf 34636696870935)) (node (lf 9224227824150620029082) (lf 9150512888952648220702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 882794047583322132) (lf 1777753) (lf 1777753)) (node (lf 13872528070710259515480) (lf 1062957271447273480) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1342104577880981547) (lf 6862900447727854010392) (lf 909818392113397798) (lf 1342104577880981547)) (node (lf 2105529) (lf 9297978763947629002798) (lf 2105529) (lf 2105529)) (node (lf 6241755165) (lf 1157559255659610148) (lf 6241755165) (lf 6241755165)) (node (lf 2105599) (lf 765688910386118668) (lf 2105599) (lf 2105599)))) (node (node (node (lf 43433863553039) (lf 3522875) (lf 747678909923115028) (lf 43433863553039)) (node (lf 168229171806259) (lf 810740295393411100) (lf 1062958371630317638) (lf 168229171806259)) (node (lf 8707800064226900869260) (lf 9150666042126304673878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136355549839528) (lf 1157562557281550418) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 12282175639) (lf 3178869) (lf 7748542320551616135190) (lf 12282175639)) (node (lf 3825541145) (lf 6862963501421172195358) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400632852) (lf 882782501436162060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974481) (lf 747682203089190920) (lf 1974481) (lf 1974481))) (node (node (lf 122608365592731) (lf 7822194185559232315408) (lf 9002893903664964468772) (lf 122608365592731)) (node (lf 16980091067) (lf 6715425583125804515368) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 882794047717539862) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140459) (lf 115456640434184) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 59926403915789) (lf 7822176175558769311768) (lf 7453367404769078444074) (lf 59926403915789)) (node (lf 125358554284229) (lf 7822257255745224917044) (lf 125358554284229) (lf 125358554284229)) (node (lf 8523604047) (lf 1098969579348983846) (lf 8523604047) (lf 8523604047)) (node (lf 3162383) (lf 6051198666989325418510) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187857) (lf 3195211) (lf 9224254823753788719124) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 900815587817930780) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609439695047) (lf 141303619682337) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727060930637) (lf 891789696731021320) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 828750302635278484) (lf 3277179) (lf 7453232287984164061210) (lf 828750302635278484)) (node (lf 33539064422427) (lf 7822230222052832739358) (lf 33539064422427) (lf 33539064422427)) (node (lf 134705007206549) (lf 1157506477624295438) (lf 134705007206549) (lf 134705007206549)) (node (lf 1675407238955171892) (lf 1062939679260966920) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1315079681447624741) (lf 8855274904083629555728) (lf 1125990074984349732) (lf 1315079681447624741)) (node (lf 12819325111) (lf 9371864816135868874792) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961242) (lf 765700457674129434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 7305577262904345001996) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 130304812884133) (lf 9150368770466037219352) (lf 1062942978467528746) (lf 130304812884133)) (node (lf 14027399367) (lf 9371900852629469298742) (lf 14027399367) (lf 14027399367)) (node (lf 778321) (lf 93469293854762) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 7748380186566983991310) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1368207) (lf 3424553) (lf 1098956382323769358) (lf 1368207)) (node (lf 11745452199) (lf 8043699234030272217112) (lf 909824989183164466) (lf 11745452199)) (node (lf 1679437) (lf 9150566947541339553850) (lf 1679437) (lf 1679437)) (node (lf 1777825) (lf 1062957275004371012) (lf 1777825) (lf 1777825))) (node (node (lf 1220629) (lf 3391829) (lf 7748371183765775745046) (lf 1220629)) (node (lf 9002857885867424645268) (lf 981894675969933340) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 141301337702408) (lf 14027432137) (lf 14027432137)) (node (lf 130307497500845) (lf 1125977980355592200) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 33537051025429) (lf 7895891089861657165840) (lf 9224263834251578359834) (lf 33537051025429)) (node (lf 105015911276715) (lf 9371783745845017919518) (lf 105015911276715) (lf 105015911276715)) (node (lf 103367511432038939215151174) (lf 725162013311025172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827109511223) (lf 93466407550984) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10920724719606218145800) (lf 783709901133414424) (lf 8707745999584586399782) (lf 10920724719606218145800)) (node (lf 96718788214909369626001440) (lf 9298077842039919706156) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029675162) (lf 801730902282879012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889002893577273406) (lf 9224110704167666089996) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 42334217707533) (lf 3457327) (lf 7748371182666264117268) (lf 42334217707533)) (node (lf 11879702697) (lf 783713199668314140) (lf 945863681806843972) (lf 11879702697)) (node (lf 130306960629963) (lf 9372026965513663807564) (lf 130306960629963) (lf 130306960629963)) (node (lf 16443547813) (lf 1157540566511796298) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237015) (lf 3178861) (lf 7231925400095752077334) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1144052852273938460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119861130461395) (lf 1157509776025010188) (lf 119861130461395) (lf 119861130461395)) (node (lf 139654084772046) (lf 738672804676943880) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 52231030431771) (lf 6641539514444890226704) (lf 7305676355290286866468) (lf 52231030431771)) (node (lf 4094124085) (lf 9298122870339612098590) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 1157536164841340948) (lf 5973385241) (lf 5973385241)) (node (lf 16712114393) (lf 909835981346619400) (lf 16712114393) (lf 16712114393))) (node (node (lf 102816082665643) (lf 7822131139562495524888) (lf 945847189132427302) (lf 102816082665643)) (node (lf 9445588753034933305504) (lf 7600959373956556062766) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353243) (lf 765703206922960934) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 9224173754562449391628) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1216014783430656015) (lf 3440961) (lf 7453250299084138692628) (lf 1216014783430656015)) (node (lf 133603213631667) (lf 927833887449874460) (lf 945866980341727306) (lf 133603213631667)) (node (lf 1695823) (lf 9298239996915272777818) (lf 1695823) (lf 1695823)) (node (lf 1117024664285675688) (lf 1157562559026380908) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14429708439) (lf 3375481) (lf 1125982378402955286) (lf 14429708439)) (node (lf 12416639145) (lf 8043555122140730982430) (lf 12416639145) (lf 12416639145)) (node (lf 119311307530389) (lf 909815644810723340) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662515) (lf 909811792090447880) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140627843104910) (lf 9371720687753653223440) (lf 7748524313849688014884) (lf 8191210140627843104910)) (node (lf 1135011022429913260) (lf 8043591156435308150824) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 51133398278171) (lf 945844442500841494) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578660539) (lf 134148338384904) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 97318390292645) (lf 9297915701458217795608) (lf 7453376411968333201450) (lf 97318390292645)) (node (lf 1468220762757857351) (lf 9371864822732938641460) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070927) (lf 801734202965245994) (lf 14967070927) (lf 14967070927)) (node (lf 3440913) (lf 666610818095415310) (lf 3440913) (lf 3440913)))) (node (node (node (lf 26939175854089) (lf 3342667) (lf 9002902902068126203924) (lf 26939175854089)) (node (lf 101716973740181) (lf 981883680853491740) (lf 101716973740181) (lf 101716973740181)) (node (lf 13893197967) (lf 88520081375240) (lf 13893197967) (lf 13893197967)) (node (lf 1639378441600868428) (lf 1098955282677071880) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 972878685320454292) (lf 3391869) (lf 747682208457998362) (lf 972878685320454292)) (node (lf 34638576050203) (lf 9150395795362336374814) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002018649834406036) (lf 747686058359308302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 801731996492808200) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125906229502117) (lf 7822338300747308433424) (lf 7453250308979743342630) (lf 125906229502117)) (node (lf 12819292335) (lf 9372062974519473537064) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439131) (lf 882794047985975322) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 9224038646573628030988) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8707709976289488486564) (lf 7600869289869380583448) (lf 7305793456577180106802) (lf 8707709976289488486564)) (node (lf 972891882211819716) (lf 9298140897932261146678) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1056861) (lf 882803394304573490) (lf 1056861) (lf 1056861)) (node (lf 3244315) (lf 7305676343195658960910) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1630375) (lf 3162411) (lf 7305586274501646270484) (lf 1630375)) (node (lf 12819226791) (lf 8043708241229526974488) (lf 945853786202193970) (lf 12819226791)) (node (lf 59929625469003) (lf 9372026955618059157562) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925349) (lf 1126007669787672644) (lf 1925349) (lf 1925349))) (node (node (lf 3556974613) (lf 3359067) (lf 6272640665065582018582) (lf 3556974613)) (node (lf 65424767508503) (lf 1135019264605519900) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027399313) (lf 10805493768) (lf 14027399313) (lf 14027399313)) (node (lf 8855504637150434525356) (lf 747678904554258440) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 51131384569883) (lf 783705503086903312) (lf 6272640672762163413028) (lf 51131384569883)) (node (lf 138001528610987) (lf 8043681222930297585694) (lf 138001528610987) (lf 138001528610987)) (node (lf 122609976631495) (lf 738671711406555156) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800663) (lf 945853783786012680) (lf 8523800663) (lf 8523800663))) (node (node (lf 11342766245) (lf 927825091356753944) (lf 7453376409769309945894) (lf 11342766245)) (node (lf 1564833) (lf 8855401020266358947884) (lf 1564833) (lf 1564833)) (node (lf 6241869909) (lf 891802890870751265) (lf 6241869909) (lf 6241869909)) (node (lf 140204578693311) (lf 7305658327697637818380) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 11543904397) (lf 3277107) (lf 6272640663966070390804) (lf 11543904397)) (node (lf 16174686381) (lf 918821190502694940) (lf 7748542346939895201862) (lf 16174686381)) (node (lf 114912724033677) (lf 9372026966613175435342) (lf 114912724033677) (lf 114912724033677)) (node (lf 581671) (lf 141300801126474) (lf 581671) (lf 581671))) (node (node (lf 47832447049751) (lf 3285391) (lf 7748515298953851863062) (lf 47832447049751)) (node (lf 855785096552431766) (lf 6715371534432717832222) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1744981) (lf 747686058225090572) (lf 1744981) (lf 1744981)) (node (lf 139653681889454) (lf 882787994900283400) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 86441664369572614550798358) (lf 7895918111459421437968) (lf 7231925407792333471780) (lf 86441664369572614550798358)) (node (lf 4094074925) (lf 9298140884738121613342) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 88520619114516) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979451) (lf 108859570569224) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 128654538801323) (lf 9150296712871999160344) (lf 1098969576463302694) (lf 128654538801323)) (node (lf 1459212463857270853) (lf 9371864819434403758126) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826911) (lf 882796797234806822) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 7453376395475658784780) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13892722831) (lf 3547567) (lf 7231925398996240449556) (lf 13892722831)) (node (lf 133053390684339) (lf 1144006672784883740) (lf 1126010965705277514) (lf 133053390684339)) (node (lf 12322848423588720623686) (lf 9372081016405773746266) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 15906726059) (lf 639588113840177160) (lf 15906726059) (lf 15906726059))) (node (node (lf 13745439023113) (lf 3473785) (lf 7453223280784909303834) (lf 13745439023113)) (node (lf 12416622745) (lf 7600842271570151194654) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 1157554856002420748) (lf 134704470319301) (lf 134704470319301)) (node (lf 1126034063570387122) (lf 1125984577425457160) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 270365) (lf 7895990169053459496976) (lf 9224263839749136498724) (lf 270365)) (node (lf 4228341791) (lf 8043600163634562908200) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195851) (lf 1098966829831716886) (lf 67626341195851) (lf 67626341195851)) (node (lf 9372081034555501134010) (lf 6124958620587021942796) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 95119232770189) (lf 7600833261072361553944) (lf 9224263843047671382058) (lf 95119232770189)) (node (lf 14430101703) (lf 9297996782744185028662) (lf 14430101703) (lf 14430101703)) (node (lf 17114587351) (lf 882798994110578730) (lf 17114587351) (lf 17114587351)) (node (lf 3162391) (lf 6125057700878335901710) (lf 3162391) (lf 3162391)))) (node (node (node (lf 82208726765350394861289480) (lf 3490125) (lf 9224281845351552991252) (lf 82208726765350394861289480)) (node (lf 134702322573477) (lf 981884780365135900) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191291231262545068174) (lf 141297176444936) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639378441399271468) (lf 675618010907656200) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 50031738724379) (lf 3506557) (lf 9224137733462011756570) (lf 50031738724379)) (node (lf 67623924949035) (lf 8043600158137004769310) (lf 67623924949035) (lf 67623924949035)) (node (lf 1761367) (lf 882794047180668942) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 945847186716147720) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 125356406571173) (lf 7896134284241535614992) (lf 765703204037279782) (lf 125356406571173)) (node (lf 17114325167) (lf 9371729710346070769708) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 945844442769276954) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852675792886373586534460) (lf 6125012663782550487052) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 26941189349415) (lf 8043600154838469885976) (lf 9002893911361545863218) (lf 26941189349415)) (node (lf 181424653697099) (lf 9372080996614564446262) (lf 181424653697099) (lf 181424653697099)) (node (lf 106390194915959185433296928) (lf 1157536166854606898) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391773) (lf 7748515294555805351950) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p40516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e2667c02302c601bc6cb8349000a001c03791332286010420b83ff199e21b294ec4e10975472608387f90f7a21cc2015143807e01048a181df238a10d48e45143a27e10d48a14d97800a001c8998d97000600040c280c10fbe1f843db87b9116e21bc6649145a53a0ffa664c8ed0b6204a43ff88030f861f1c461887d0d8e109433d48ed8cfe19e42d784250d8e21ec47c88c290f3223c438c8d511d9047e09685f71f96008c012806f000a1f941528d9710e20cec1a4811f1992041c43c9133807e4a948a281e522654a960f881df239521e6037802500461f9415280790c7e21e402c87cf0f6e22dc94fc67f253b105c0204879800e000400284570b864a7427f80c30fbe1edc45b867f07f6109422f92a510f14a7601f929d238a37648e345078a1e141c2b685ff113e2414454529d83be44fc8a08dd987da0f82664c02500461f94152806f000e00143f987f50f6e1ee445b87d10fc20164061845707aa13fc01f80411992105c33f4d979bb2365c909c1df007d21c60128023025a1f9415682a51f9601dc03c816300de000c0038001000a32ec429885510b21f343e187c7113a1ffc46381290bd617cc2d285ab0b5e16c431f929d254e484c200886f10e21ee43dd87e1111e4a7c061529da53a19fc06188b711ce1f7a909d213007d3f2e0378f73838a00fa65dc29d05560e5a2fbc12d016e008c012807700f2058c02480030002001410187e505320a941568cbb0bee0e3c17783410692047c0d7881f104220943db87b90f7a22dc46787d10fc21fe402c80c3020e115c1ea85c909fe4aac95892b31f6a3dcc12e86d71f953dce7b98f6505023e4a7b9c27f04fa3dca95bc6370c494ace0c0806f000e001401f8041256600841f092b5088e454295ac3ed22994ace0f8802107c20fb491c52b18dd61bbc29984a50bfe145c454890511394aae951867907f61b1c22f92a991824a964828882999333241f08041254a07c4223913ea54b0fb48fe4cc9a41207c48a045f799760094011812d04061f9415682990006001495282e9060603fc2fb8e011991224e25488930dde1efc4694cc9804a008c10187e505560a74152807700f2058c001800119920e5c42988550f9a1f0c44187ff025217ac2d792aa8bef009401182030fca0ab414c8003000a17dc700c25904c21b6c8b7827d210d17de012802304061f94155829d054a01dc0b18003000200142fb92a902521ffc3e18855072e1ea43d68d9703e238040d88679255f207c956c8e7116d17de012802304061f94155829d00ee01e40b1806f0006000402384170bee04a43fe87ff0f9a1f0c4418855072e17c495545f7882e080c3f282ab053a17ac2fb839710a61f3444192ab840606c441088270f721efc3e887e110ea0164061840107aa117a954c06f000e00142d785b125464a9c90981b124ea1002953c041086a10ec8fe5213a42607c48a152a599760094011812d04061f94155829d055a01dc03c8163000600040d78821104a1ee445f87d10fc21fe402c80c3020e0f542e485a502521ff43ff87cd0f86220c44e885508be0e5c2b385fb0a2d4a8e0d88ce7903e333e3db88b70cfd32ee0128023025a080c3f282ab053a0a9403b81630006001c0008005038a0d1467381290ffe1f0c42a83972546333c65d8cc9195618e413e817ea54701bc01f52a1851605fa673c12d0046009410187e5055a0a741558ce701860d14002800102c601dc03c85eb0be617dc2d285ab0b5e16c41cb885310aa21643e687c30f8e227441588c7253a075294fc4a90a2d4a7631f86c70a2e19dc25488b711ce222a673c345000a000c000816300ee0714101807900de1f7c3f087e30f6e1ee43dd88b7104221bc3e980590c7e06d407f929d02521ffc40187c30f8e2154417839703aa1ea43d68677082e011c673529d8bd617dc2d783970802217422f87cb11114a6e42288470f861f1442a8801072e20562fb81288fcb061c0608815117e1f925e3c1810f6a1ec43d783b3074219845e386db0ebe0c9435b86b900d2089294cc20303691f063e08828a52f100c93a81b4978f18f45e3527f825a041c02c87f51b1b23ac3e84bc78c0e0e843d786610f6a363435c83a90f6218843af832b043a1d7435b8181075e0ae430c860f1c0e18fc71986290c5a189c31584711cb20a3c6d88e5308961654134929324fe2f1a949c6190c0e162c00e847e9b1b19843da87af0d6e4a4c1d086610f6a1ec43d783a908ae4a5c3b1875d05d20cac36986d90d7206dc31f863d1c9636347198e5908e238fc2b3840310e21eec41e824d24fa098c0bf8db0a52f4a5c238863f0c7a38ca94bc6610c1e181c2ca92958db21892949c63d1c0d4a46475888ca51f235443852858f6a1ec4942528d886a0f42943c7b50f624a1a945c24d250212a2944c8a71125224645f8890a50f078434e528588661a6a941c4ab049e4a0644988a7108149fe153927e979723ac41d4bc9814634f25e3c7b50f622f1c5e4866f179549fe1528d629023239c408527d84d2093293dc4e1016549e63d987b109c61c2293bc8bf107d2f0e3d987b104fe1c2a5bdc7b50f622f0c5bd5275904e49ce4538874a4e3106c200486191ce21825e1c7b50f6219cc33a8bc296f72df43378b7a90c723ac431482391aa208a937c63d1c7d204e4758812a4db1ed43d782170d71) (ReplayFast.packedGroup 6 0x497c28892589f1f09847c7825c9b4f449c6d3801f0a0e45527c7c34d03ce09f413a907f1a6e34d46eec31b076d0a7620b8003000e001425a8435053917de0b2837302a10a762a98003000e001414e861f0c4617dc2b38ddd003e3e3c22d87e323bd3e3e02c83ff0fa223ac4374ddda07e4a748bc45f78c46187c8bb913920ae09f412e850b831a05f214ec553053a159c28586db0dba47b2285c6250c72221225acddd22e6475489a90530db609f412e80b3015a0abc3e7429da3ce44e48e786db0a15047e25a829d023e0004011812d0bee18f47da4de98952377e2008815a51e223a3f9c8a711e117de1808dde896b0a7408f8025004617dc00084b50fe604b431e86231f6a0a946ef87e505d207f40e147f3825a17dc08f829d096a37a40128023025a001c00080050fe60a946ef80c10fca0ba43f081fd009e1ee40e1886f0cd6100c40a4de98046001c000800501fe1fcc6efc2a51b2f03043f087b91076093a3f9cf891f623edc31c87458cd2189225ac63d00023eba14ec0050002000c05b85f7004a008c096863d023e3ebc3a284b500ee058c6cb829d009e36ac000800703fa008c00288150cd6070c17481070fea1ee43f087f29b57100c8e4886f05d21ee413087e10532030214ec0050002000c05b863d053a365e3108ce51eea3e5413e80b3015a05f42a58ccf85c603d240acf8f102a3eea14ec00300021f9414c829d0556098417481070ff61efc478874919770d248e848158c721f4e33286248f9f152c07a44b5823e18f42fb80b70002154c3a2856b1f5e060402480011f9212d41c74745823e04b431e85f700023ebc0008003004a008c31e80051f9a0c942b68e0103fa0a643f2450b8c72189225ac47100410e3e3358414840b199c20a411f804604b431e85f700ee058c037811f071e07f4102804f0fa612d4285800300024724201833b10de21cc3dc87bd0fc223bc06180c1053a20548e887cd0e8a240c3d385cb0f31142e123802302c61f3c20145058a1614142ff47cf8006000443788730f721ef43f087f90f9d12d62a985670ad612d2442d13b253a40b225ac0230c7a01bc002803f0082221425a48ed8f7221bc1ff488583be15b48b744b5800e474c20b800507fe21bc3dc87e1018613fc8fa86db0fc60f1c31c84b522751f8e36d83fa8fa7001c002803f00821f4c0ef87e322a1220e27084b88fe7061406047e3886a45923e9d1e5086a474a3e7c10701820cec18288150f772414424467d8cc610522b6c665064a070a28bc63907f71984312438f8a2e0d241c780050002000c0b180770bee0094011812d0fca333c03c806f000e0fec02c87cf0fa21edc3dc88b710de45144768d9687f704b42fb83fb004a008c3f282ad00de001c002803f008215b40ef81e522d915b68e9844723dd0fee3f984570a2e0d241c785a501fe154c0128023025a1f9415582ad0532047c2fb807902c601bc0018007000a0fec45b87b70fbe239406184ff0c7e15b42b3856b007e19f40ef915d07c20fb4700832522a519f68ee8dd923aa1b6c3dd456d8b86117c4418885110e1f343e187c71152228448485ff0f3214143a3856c87f7145c1a4838f0fe60014000800302c601dc2fb8025004604b43f28ccf0cfa0fec33f47bb897a47aa33ec0050002000c0b18077004a008c3f28ccf00f2001c47645f1a39a10d48eb45178fe6169400280010006058c03b85f7004a008c09687e5199e0aac14e91d1102a04a43e687ff1006220c44e87c30f8e215443e8cbb0f5a17ec2f88025004604b43f282ad00de001c002867d00b21f3c3e987b70f7622dc3f180c30c7e19e428b85671b2d19f63d685fb0be20094011812d00f201bc0038001000a45348b187b7116e19f401f80411bbe077c0f28daa9bbf377c2238de8a2c71f9415687df018618fc28b856708bd45361fd84248fe70014000800302c601dc2fb8025004604b43f28ccf00f201bc00387f300b21f3c3e887b70f7222dc3fa886f020e100c19d8cc91b2f00fc02088e99b2e077c0f2914d086a458a3f9c457000a0004001816300ee17dc0128023025a1f94667806f000e23a419d8349020e1fcc3fa87f90f6e1ee43de88b70fc221cc06184ff0c7e4a7c01f8041082e10046cb81df03ca456495a83e091d30014000800302c601dc2fb8025004604b43f28ccf05560a7408f8079000e474440a87cd1092220c48192a511d2041c3fa87f90f721ef43f088730186172431f845f080216bc214812910fa4a9e464880291d30004001816300ee009401187e5102a1f34481888310920a7415591d1048e01e403783050fca0aac15692a70e8a23a447787b90f7a1f8443980c30b9218fc22f80412557105c20052a78f4e173c3cc52a58fca0aac14e92a5020e1fcc3db88b7226619e2952c7e50556091c18287e505560a7415691330cf222dc3db87df11ca030c3a285c923c71e9c3cc48158ffa214c40a51d18f5216c41cb812910aa450e47c87fea2671eb43638fcb872e231c4648858999f0d140e8882b105e1f0c3e388551006205640a8cba823f17dc096802300ee01e40b1806f0006001c00080051f96047c0fe804f199e0a9406087df0fc21edc3dc88b7107621bc12782e905da03fc2018cc9007e01046cb81df03ca070c33191629b2f365c0f8843b2271365e8f1843523a1332666487a90f5a)) (q (ReplayFast.packedGroup 6 0x199c31245f1a3060bf48b940c3809200940118027016e03e409681ed1c82047c0038f8f01860e6c1d6828310de06740a88639157a2afc12491f8818701240128023004e02dc07c812d03da39040378041096a05c408f8f8f067604b4011807700f2058c003801f018617c48e740c3838a04b417e920501861ee60fe81908187008c0d888210f721f443f0805907aa030a2f8c1c50006001c000800511d217c444180c30fbe1edc45b8cc8910713fc287888323c12d7e5b98b5f053647426f2cde505fa37fc6fe83b69bcb37946f383b69f1f45dc17e91869c8338447c7839b075a0a0c0a880ad05c62b02708c32b0bee0e6c25a81710a172b0c7d789a48a0f030403780410a0e142a700c28305b202b228bc36f0655142e2a981f103da04b407c80b7004e008c0128003000e380428b850b086a10e43338d310eca4adc3c6450b800e000c28590688a2f07b4024832b0bee0e6c1cf837101de06bc4d2804f0a1605cc4da9069080e1892283c06f008203fc0f680c1023e04b407c80b7004e008c0128049000e141c1998e411f1e06741cd83ad02a22b02283c06f008203fc2a981f103da030407c80b7004e008c0128507087210bc33384150a2e3e3c3b28767075a0ebc141878d0bc602cc274861c8a2f0cac1cd83a106ea12d43ae828b0f19141e2d280ff038a047c096802300f2058c0038517239e38448c981b310421ee43f080c30b82141c00f92289f1f12d40b889c91f5e2d8a437c283033a05f225ac0ad096a02ca0d7cadd1f5e26a2060c11f025a008c03781af007e01040ec81e503c6077c00280c10db645bc898801f0c76457a060c4170006001c0028f8f053203043f087b910de420c7dd84010aa6159c89c903d206e40c46908669064a1d9425d84df09b21e3289cd13922a64a748b551398cd20c943b2825f0f6216f4140878ca10710d48a99123031e15b27ddd1271b5236948a64f8f84c2097418b8325207a36cc6da8f8e9c0341bc21a907e853b415c21a9052835f0a7409680b70046000c00281af0c421b6c36e8fbb1b2645bc700916a9f77421c8418e018a22030c6eec4ab1b574a443f04d9384fa34a605680b302fa349e17184b48ff31fe43dec8bf104906be14e811f025a008c0248d271bba36ac07c80b7004600940378005035e0a6406087e10f721fd4410886f020e0ba412f8e0105aa07141a881b1223e364c6ca82b302a234a41db41af81f20094037826104ba0ba42fb81070ff21ef441288731c020d2c1748003000a071469481af227a40b46c98d9506363e3e13b83b69bbb349c14e811f025a008c0248ddd1b57013c6d54ddd816e008c03780031bba0a6406087e10f721fd4410886f020e0ba412f82d504f209f470081c503ce06c481f82b30f9d377607c802500de000c130825d05d217dc13e8275020e1fe43de882510e63774700d2ab008d37761a582e9038a079c0b881af15760dc43e74d29846a08ec55d4d279a4e0a7408f812d01f202dc011802500de01240038005007e01040e28ddd226a452c6cc9123003e452469481b1009e4514159818d02a22b242028ac69bbb071409680f9016e009c01180250092001c00284352272449c8b38da5003e455469481b1228a0acc0c681510cc22b0c1e186249a53000c0028821104a1ee43de87e10ff2030c06081070a2a0a641748e009a4f0a7408f812d009203e405b8027004600940378003000e00fc02081ed03ce37747c7829901821f843dc87f5020e0ba412f82d504fa34c48218d2f1f75142e21a863907f641fa14ec11f016e000c002850b0ace0a7431086db0dba45ac84191b904fa05f405680b3033a12d62a58da6853b142c2b3829d009e03fc2a9811f025a03e402484b4910b09f405647cf9a4e34a41db44b5816e01bc0018007000a00fc02081c5082e1f3c69c8885096934e61ff88eda4ea06ca3e7c06f0082105c01f80b70046009400187cf0532030447687e08f9f098412e85f71a71142e14e81fd023e02dc0378003000e001489d86db0082142c8b3843522a5142e36d8e410c421f3c129850a9c8346c421a919c8f9f390421a919d20de387c3e74e41a36241fc72087cf832209f40ce80ad0f9e02ca8b1c6310c4945361578fbaa2770a7407f811f025a008c0378007000a00fc02081c52276451414c80c10fc21ee4410914d036644d28a6c435036644e28a2c1fd04c20d348a6914b224610ec8a2514d83fa10d42239127228b07dc11d8190a27701bc01f81c5008203fc08f812d01f202dc0138023004a01240018007000a07b40f38ddd053203043f087b910423e3c0d984b49f1f10d47c782d504fa411c69b8d351f770acc1db4f8f8c7210d412f817d1f76063416b80ad0166371c3e74ddd84c209747c785f704fa05c413a8435158626946978ddc9f9b1b6c3124fbb886a18e4823907f1a6e34d40be831b033a0eda7dbc19b076d3ebe0b38ddd8a9e03d269cc2751a7205c425d84bd134a14fc6d3c16701e90a762d280ff023e04b405b802300f2058c0378003000e001401f8041038a0a740d788210f721f443f080590186030414c84ff0b86115c2a98faf1b4e159c22d8ddd0db61b748dc801f2499377625e826104ba34e48948d3b803e455a69cc34d03ce09f413a90831a7234ec6ee4faf886a1054311866704ba41bc13e91529b4f369c7c786db0dba) (q (ReplayFast.packedGroup 6 0x3e6a665cccb05fa33121e2cfbb078a32b47b28ca91ece09e47db43c5934e02bc13e827b197a32e47c58f97076e0f041e28243136626f43398f9120c7196c34f4fbb815a3db47b28f8f8c7205fa1fdc23b07f638440568cad1eca32a40ee83b69c2308ec1a88171197a32e41db43fb847603e472080ad1c223da47b582fd07f5390611d835102e207d2708c0ad1eee32b465486db076e38061a6825e93cf02dc6d389e70a5e152c2a785510a8a2b4458e8b1b16420d142d587ab1bcb04a43ff88010f861f1445588990a0a13326dcc3411bc936d60fb8447206136ce1e0819f208534b61e084f296bf36cc6da83b691d3059c6d38615076d22de22381f68f7304a413988010187237442340c1818204b407c80b7004e008c012807700de0124001800700020014061803f0082077c3dc839b16e622dc4d282dd05ae02b44d6902f055240ea45bc3ad02c60b7c1718df915822b0c0db854f092e2aec078804f01662b1c1e083db07ed1ee6037803f03be078c0f281d9008203e40b18049095e23a41ac839f07421ee44d289b10352190c325818d137e26b41648cbb116e27023dcc03f03c607940778da70f72182c2a5854f0aa202cc5618dff0c521c243a2878a91d323a40d489e71362190c325818d031626fc4d681af05920d8c65d89c10f6222de2de88b70f1627b6369874493cf059c69680ee895f03e4024816513ce0542061c0c1025a03e405b8023004a01dc0b180490006000400280c305860e6c1d18b730656220c19d8df9134a0b7416b89ab1bca26b2061c0c30182047c09680f9016e009c011802500ee058c03780490006001c0008005095e0e641cf87b913ce26944d889ed1b722d7c01f4db9873203e4817902d051a0bf44d58751135d2d7e07c817113561d445af89ae8ea30d041cc835906660dbc3a889ad13820b148e849ed815e02b437c85471bfe0a3c02385b9078213cc0cf86d92339279e07c89e701fe27b23dcc62101de369c301854b0a9e054c0598ac3079e00fc0b88dff0da6454a257c0f9016e2dcc6dc89a5136212bc01f80f907f608ec3dc81ed205e0bf481644af815e02b437c85471bfe011c2dc83c109e61b64257864b057648f44dc89bf0e3a26b26ffc1711bfb0d441474db982ce03bc696803e8187030409680f9016e008c012807702c601240018001000a030c6dc839b07462dcc19588831bf2269416e82d7015a26ac4d68249205d37e619d82c305be0b8c16c8abd157e3796124835b1baf4a6c1374db98186030409680f9016e009c011806f0006001c0028db9205e40b481e903105fa00fc02483fb07320e740fb865b22c536e606180c1025a02dc0138023004a01bc00380051b7200fa6dec65b1b77189c3124db981f201246dd8399073a07dc6de80af015a36e41474dbd9b4e152c2a880b3051e18bc38486870c4936ee5b98d2d015e02b44d2835104760a3c0fb8db98c4e13c4312865b22a534b60b38da70c2a152c2a780b3158634961a8823b076d0fee5b9850b069a0fea061c06f018600fa691c129100220143e287c9113223fc268877b0a6a270437e89be999318cc31c844a943f059c07749ed873e01240a9837d0c06176c2f28da713da013c50f4b7382ca05425b5c65b0c49279e1cf804902a60dcc1be86030bca369c3dfca07009e279a285c32b0a1605441fdc9af1f5e2c12061c0c1023e04b407c80b7004e008c0128049000607b406183fb07360eb4195815111061efc0ce89a51586153c078488395820b8c4d743fb8186079c0f6812d01f202dc011802500920fec0b8888311d203bc4d2815306e6176c4e480ff13a50fee06181e703da030409680f9016e008c01280490006001c1fd817d110623a431c80ef20be414c4d282fd06e627221fdc0c3023e0fea5afc19f0f7f410417e903e8f731f3c17e8d2b1a5a0eda3dbc805072e1f2442d43fb82e6067c1fd45f18cc2087c3ce86be87f7000c1fd90508a1705940b389ae8a0f348c69283b68187030c1fc81e703e207b409680f9016e009c011802500de012402085f1096a141c0b8850b11d117c61cd83ad0506054405680b305c616e40be8ac30c72125c225450780de010420b8049004a008c01380b701f204b406081ed1c8203fc19d80c303ce07c40e2807702c6000c00084b5051605c40bb850711d20d641d088b70be21edc20088750f7e209c3dc81b0916f16f43c645f1910602dc5af88b723a20a6c2f88abe916f275c7d78b6a8f6f0cec001800123960c1442484010f9a21b43fe87b7025222dc2d8867e91d3220c0a883b7134a18546d3488382ca059c4d247df9bb6375c1db450780de010420b80ff0182047c28387df05fa10048c7918910da21d43db87bf116e209c33d81b10d8207f4330879d0d711f7e1fd91808be3176c0a94507853a0bf46de8dbb076d0a766db8db9076d030e0e280c1025a01bc00180070a0e030c3ef8041053a10d42f8905e8fbf415c83185f185fa041c3fc81b2818701240128023004e02dc07c812d018207b472081e70be2030c70084b51bca05c4285c3790a1517c60378041009200940118027016e03e409680c103da390408f8007086a10e42f887df0c5a21ba3efc007018201240128023004e02dc07c812d03da390470881e703e212d414581770fbe0bf46fc8df724060edc3c686670f3a1d7a3efd1d50fa3) (ReplayFast.packedGroup 6 0xa2c25285ab099a13445c28ad103aa074433681ad0f1a2eec3718bbc95a32e3c5688b90970b300c6038ad18f561412252cb8d18022ee40d681d087f706a400f89b3229245446cd8515072e309c1648be2823f0e741cc838b06760d241a28c011806301c6048b850b56047c0b886e103520a3c568878882a3170425240c1804a008c09680c102a2012405b80f907362dcc1fd899284930d6c1244d1f836e062c11243fb85c628ca0a8c0c1025a03e4013802307f605444c94b238c520f42203c49708fe101c32486b8894b14c425285ff099a2c864558b1d91f2225a458c7c9116217fa562c56b23912aee1a38a2695730f6c0104a278b5a19d40ea8429106221fe459887e8e470b14391839723c6288e42989f3920a240a3fac7f511d723ac3f041518046009c07c812d01820fec05b804902ca05440a9837d0bca12ba4dbc9e9009e28324d3c7170e46289a1e2d16b0ace459a124c337058a09241cb83c504dd220e47c8844905b27cc0278a228fef279402789fa8dcf067c1f680208a17278c02789f6895f265c027899e87f702dc02481671b4e180c2a7815314790f1642288f910a9047e3d584d1112e1f0c45588d90bfe144c39840c1825a03e405b8023004a01dc0b180490006000400280c10e76047c161839b07462dcc1e289a505ba0b5c4d589ad068236e4441832f0662091c0d5826f108e4a6c3e28363105a26a40e881b7134d0f161d1839b05860b7c17182d91bf22b0455f8abd065e0cc41a08247035609bc423929b0f8a0d8c4168abb03a206dc55c411f8182047c09680b7004e008c012807700f2058c03780490006001c0008005095e142c4d286e7078a3d940cf8f66878b26c439d8003000e000400283fb0fee3e2c1e280ae8fef1cec05783c51f0d0fee00180070002001405683fb04f60d2c14489af06023e221fdce11134e26c41fd828104fa02bc65e8f911f151cbe083888f11aa1fda373c023016e12bc0968027000a0004003800300de058c03c80250182142c4d889a500ee1cbc1ac8399073a2c743738ac50352347c14b828d0c961b8415989bf135a0b245908cbb136e1c144e04ac580de058c09680b7095e142c56246e7800a0004001816300ee008c01289a5004e26c41d0839906b21cec4d583410c9626fc1668cbb253609cc4e086e10dce1e242dd89b6963b0e740568213163a06a2590c5350b56134444b88990f861f1446c88010e6a0e2c0944b1d8e7602bc2a383c50082125c3a8c01f07ed0f161d0839909da13c41e2878906922702397c023095e009c4d88025134a1cec0378003000e00143978ac5163a40c45908750963b2c74590c351007d2c7658e823b007d2c7658d8acd015d2c6e6ce8d99076d2b361e08040958b084c4d249e786024712397c023004a269439d806f0006001c00289e7015a40c43a8803f03c60d34397902c8ea3347469083b70476090c02389a7137a111422390390f161d424f3d213007e08ec0f680ad0e7603e43e783310e5f0c0c4d7450b8e7602dc0b380ef1b4e14bc30586150a96153c2a8854513ce02cc5618b1d16362c841cc850b0b561eac10989b3158a1b8426888970f8622ac46c85ff0a261cba562c789229e1b8c59149b38c560f3a109c171007d030608f812d01f202dc0138023004a01dc0b180490006001c00080050182084c1cd8b731366269416e80ad1eca06747b349b3875e0eb41d583a3016e0b7c17182d905ce37e45608ac315962af42a7834101e202cc4d9817915723e2c27683c109e22b147c985af0dca04a456688030f1a1f1c336882f03a926ce69181f513663e12691c17d0c6618e40fc8f9d136706dc0c847518ce227021e2c4ed078213c44d985af0252200c3e3887d085219b43c689c10cde19244de4213800a0004003800302c601e403b80250046009c08f80c1016e12bc1e28399025a142c4d289b10426269c7dd83450ea23da47bb8f6519560a443708db3136e16ac6914db39eda18e44d38db30e0a26cc4e086751ee2196c3514f699f7602bc7b48f8b09e20a3a7b4c175033e3da27c8c34509da0f044d985af0252200c3e3882f03aa19b433a878d13813da64d38f9d1f560f0432489b3137a19cc8318fa48ea31d4413e8f7715a23d9a3a8cf9715a23e12109c023016e12bc0968025000a0004003800302c601e401380c100ee047c1e2850b134a084c0b88f651f163e5c7c280af15a213c46ff4213804602dc257812d000a0004003800302c601e40128027018201dc08f83c50a1602b44d58f771eda3d947b3863915a21d441098de58cd2332e18f81c28ea33dac096839d073203e47b481f905fa196c4d787510c492b4618d82b30db60982285c39f016e03bc6d3852f0a96153c2a8854501662b0c58e8b1b164216ac3d5850b15a20d146f2450b873a0e640b88f8b03f60f3c34b83ca878b04b402483c487f70d144d8850b0356074441787c7100604a42d585af0b6226dc4d989c107821ec47c58ccd1f6e3e721e2c0b713ce26944d883fb134e0d147dd83c5199632b47b28f6b19523d9c0cd83b706960d4c4d789c105fa16c40e88129254e20ba665c345136202bc66581ab03a220bc3e38803025216bc4d983c11f163e1e0cf8f9c9997142c1a582891f0e26ba285c0f90a16332c7c89083076e066c7c3cf8705fa3e22841ccc705fa330a7c8cf9905fa)))) (q (q (ReplayFast.packedGroup 6 0x18722dfc0b700de02bc2df8cb3196e3df4144827d076e3e0411b819b1efe0adc15287f7935a012c4f245bf8b7e1fdc6b445bf8a0a16fc02349a79a32346c7b18d25007d1fde6bc81710782011a2dfc3c121b635dc14481a5076d14160b88d671a4905460568d192046346c7b1803f047607b41db40ef823e030405b802700de01240038001000a059c0778da70c06184c2a5854f0aa215142df8505073a054405987f7021a042c18c836f134e26cc7d88fbd05522f945f1871517cd269e01f804102e210140d48849803e11fa3fbc7b70f7f0dc4085429b896e12e436c859882a30a6c05b806f02a1141605b8da70a9e152c30a86130c16059c077811f0182009c03780070002001428280b31a4a00fc3df82370f6e04340038001000a06947c583cf079618c420284508f7f059c0778da70a9602cc3df88e88a0b369c2a7854b0c2a059c077806f0a0916fe05b806f0b7e0dd40858da70a9e152c14d8da70a9e152c0b380ef02a312d410981508b7f16fc6d386150c06043408587570f451efe1a5810a8f6f1edc027804d15b91ede58c804b176d16fe6d3854f0a9618540b380ef0a0b02cc692803f02a10a6e4d990da82a33df47c18175079d047e0608023004a01dc03c8003000e0004002811f02a20a6a203ca23072d054605b804902ca0e6c0ac85e70bc2176c30085bf075e0e8c0b18407132a27644e989d10f4e16940a88123139e1ff43ff87cd0f86227c45585ff0a0a14cc2b789d50e761cf452f89d6880f02dc0248165073605642f385e50bb62dcc161806f05ba0b5c1728b4f080e0b741d5839b0222347c3cc440782c620b4257850b0fee0d041b387b71bad0a6e4d3838106fa0de41b983a106b2047c0b280c1004e008c012807702c6000c0008407139626544ec89c9138e270c3d3833b009e04844e687fd0ffe179424987cd0f86212442a839705920a6c4ea83070a9a1d0c39f861d13a616dc4eb4407934e0e041be837906e60e841cc8359023e059406080b7004e008c03b81630092000c0008b57136e1efc2f2840702a51efe1c0837d06f20dcc1ac87be936f266c50a8a0313f21e9c19d81210ffa1ffc3e687c3109221541cb82c905362844183873b0e861cfc5078a130dfa16dc3c44407880e26da4edc511055227f2203c54700de000c0038001000a02bc08883db092611fc20384051eda276c7b249b78926187405b806f0006001c0008005149e04442d980ae8f7f058c3fb89b7105a1efc25787a7067604843ff87c310aa0e5c1648a218c96288402789ee96af269c1c0837d06f20dcc1d0811f004e008c03b81630092000c000800516ae29642f28b5894b3296450a4b59816e05940a98b8516b1101e2038040971b0fac23f4b858a8e02d4249806f0006001c000800502221e645bb83db08fd2dde20280411eca3db40b983d096b3124c05b806f0006001c000800516b218725b1c47f0cc61ae25aed04316b718f48364b59815a293e08885b50082293a5abc1630fee1efc257850b16ab0b146dc4a9b854a413a52ec18f057d293e7b686e71ec9269e05b804902ca05642f385e10bb6181c30085bf023e0304011802500f2058c00180070002293c4d3899513b2274c4e887a70b4a054409189cf0ffa1ffc3e687c3113e22ac2ff85050a6615bc4ea873b0e861cf437f89c913ae0d2c3c449a78002000c0118027016e030408f8a4f134e01245b9816514f605624edc17507a11ede0b1882d095e1fdc090836705361eda4d3c04902ca05642f385e50bc2181c2df816306960edc11d8237136e20b4257864b13b60d1409087fd0f9a240c4d387f713bf094415d49a786ce269c8f149db93b6013c4ef4a4f816e01240b281590bce17842ed85bf023e0304011802500f2058c00180070002001452e8b4f149e27144ca89d513a627441a08a9a969f1e9c3d58a2e95a30bfc1274a9b8b4a04842998a6295331f2c45a4a4f800a0004003800300de047c02480b716e605940ac8607149e29ee2ed811094bb02dc024816502b2179c2f085db0c0e18042df816314ba27144ca89d913a627441a081210f4e16943fe87ff02a21f343e189cf113e22ac282856f0e761d0c39e89c913ae0d3c52fc6fb0f112976024816502b2176c3038b7300de293c0884a598f4e0922528c189056d09264fc89f50492280a527c1650f3208ec1a683b68f3300fc7dd411f82ca04ac06080b7004e009403b807902c6012400180070002001408f82c307360b7c17182d905ce2dcc0ac85bf0bb617842f38025149e1e640884a4f8f4e1eac5bb479985d20304011802500ee01e40b1800300021e6452e812114be29645278a510e470d9c3914a5d800600143ff88010f861f1442a8847072e297413782a31b2d1f865e587e094bb2d6c1b38b4e8f330e1453d8a5f14b2294452e87170a661e644838733152b1f1446d4a7b86822d5c5ac8b550b4a14cc537c12314c717fc3ff88f91155047e0b280b701de369c29786030c1618542a5854f0aa215140ac837306f20df41c0811e82a3167c0a8411f86b2047c5b18b6916ba295419d87ab05920fee3db8120823f02cc1ac811f14de29ec54d8a9515322a0c38e87a705920fec0b88a63067206b41cb81d110aa129647c882a87f726cc8a8411f873a0e641ac811f02421ffc40088030f861f143e388551156226441783fb02e2) (q (ReplayFast.packedGroup 6 0x2da209dc2c305ba0b8c17289f51362266c1558a10824302fc161811f018202dc011802500ee058c00180070002001409d8121134a26540258139009a270c4e6817507f60d044e282d5035d05d63d386b513b104861d783ad058602dc0b1806f0092153c16f82d905ce03c40908139009a05d424982a307b604341fb862b139d0a8e1518f7d1f06102e31c817c8547010415190db078718b40be42a3878202ca137c6db04b905d65a98b71053e295a090ca33157a2b2c55f83410f5604843ff88010f861f1442a8847072e0a8c137413b817e0ebc1d683ab07360b0c08f80c1004601dc0b180490006001c000800505ba0b5c17182e5027605d420583c31eda3d9431c819d02fe08940db810f0a5e1e621e1c2e305ae0b741d783ad02c601bc024803f0082141490981b72062043c3cc83c30a5f01344e787ce8a0b0eac1d1839b044a06746da440b82c61fdc205804b06c6264c4d5829f137d102e4d4899713c627bc155c139053f0d043d583fa83a3013c02689a882eb0b8c16b82dd07560e6c161816300de01248118f63033a484c8129027044a080c3fb899713c60a9415583411bad04ee05f80ef85c60b7405640bf823e030405b80270046009403c81630006000407780bf13962b0c52a8da7027614bc2a5855116ce2da42d587ab14dd02fe077811f018202dc011802502c601bc0248003000e00040028faf134a012c09c813b009a270c4e6817503a202fc6568f6d1eca32a431c817d02f6273c1a88235021e0dc41db40bf800a001c00180b71f5e26944e681d10926010414f839f07420dc41bb810f138e175c2da80bf0c3a15044e8429f807e08d402085050215074605b8d192046346c814863902fa05ec11a8351076e0ddc0d7c9c7017e27442a085dd07b214aa0bac0b71f5e26540ba81d1035d092611a81f883a302bc2a38493134a02dc1ed810d1572063c1fb85d7138e138405f852513a106be6598cb71efa3e0c65a863902fa05ec4e7828904fa08d44e983b71f0216941bf837106ee048c4ec89c9138e1ff43a182a90f9a240c3ca4175816e3ebc057854709260f6c020815187820fda077c11f0182009c011807702c601bc024800300020014077815102ea26c44cd804b027204ec02689e9141a102c0d78cad19563d9465481d1073227520e8c23703a20a7c1db89dd03ba0d3411281890491102e4cd80ad035e0a7c1cc83a106fe0dc41bb89b6853f074470889dc835f08dc01f810b06e2347a0bac151023e01bc0248003000e0004002829f0dce0e7c1d0840b0fca3db47b28175035e273c08641af823e054437380ef016e009c01187bf035d1f961cc803f02e20a3418c810a88171b9c14f815101de047c05b8027004602bc024810b021a0dc420581ae8dcf0a7c077811f016e009c011806f0006000400286e713f220b401f8cad195206bc3f28237076d1f960118027016e047c07789f9035e07f414f80050dce0004001806f105a00fc7b2802504f23dac52887e503163d9a4fdc54709ed06be0d789d6905b08ec41649f98dce0a7c0a8811f00de01240018007000200144fc823b007e06947b249f9905a00fc6568f6d1eca32a40ba83b70696043c4e7c4930bae27944e7861d080a267e2a383d0905b05c41a8850a8dcf0a7c0a880ef023e009c011806f0092001c00280af105a267c0858237000202dc003834b13d608dc37389f7831606a24cfc0b7035e275c08580af016e01244cf49eb999a33441db49ad878216e4226499f821a102e2eb834b0926151c1ed847f07ee102c32184f10dce189412a828e905b00fc020823b02e20d441e08b1a8f9f267c4fb8a0716aa27ea3ccc993135a26bc5aa89aa8a0b105c0e28003000e0014174834d0a16484c3e78d390a0a0edc69b84351a61141669784351a6906be027804d035d0a7e0778151023e030401180770006001c0008005053e1efc1d0839f015a01bc024810d02161e641ba850509260f6c2eb847f0af62ddc2a3861c8a0b14143d3882c853f03bc0a8811f018202dc011806f0092000c0038001000a0a7c11b80ad02161e641a6850b0dce34c469783b693cb16cc2da83d0853f02b4037810d02161e641a6823b0a160a7c6568ca9076d142e6908d1d076d0a7e024806f0082142c1a6921303e20a7a285c49707b6175c257c40508fd0a7e2da8497016e058c02484af0a160d0409088010f8a211c14f8247065a1644373844a853f0a7c13749d7936a012c4f549a790aa0e5a0a8c0ef023e0304013802300ee058c0018001000a05441ac83990742269c4d8804b13d227561bf837106ee26dc52c49a7818201bc0018001000a269c4ea902304263d8a3f2c2a50fca01344fd49d581de269c06080b70092001c000800513aa3df43738f8293ab02bc0378acd0426436a4d3c0c10006001407780ad2046001c81480b700921b9a282c35902c612bc285834102421ffc3e18855072e0a7e1668a2082a303bc08f80c1004e008c03b81630092000c0038001000a05444d8899b009604e409d804d13d2283411b89a703a227740b88d690a09074611b834502421ff43ff88030f9a1f0c3e3890310aa20bc0e881ab044a062435a89f9142a1e9c8f1829f072d269e0568d192046346c8148f630c720edc2dfc1ed02fd0546077811f0182008c0378003000e000400281510b7e269a4e7c493171a) (ReplayFast.packedGroup 6 0xed41d78b830ce239443728bcd015603da4fec7b50f66274c4f149f58f5e1ecc5fe82d3150227be01787af0f6a2fec3d98bfd13a62f9c29c87b117fe1e944e889ef0cde259c01e8bec8777274c4d987b10f5e2ffc3d98bfd17de1b8c3da8bfb13a62f9c1f286190c2a183c1d783bb17da11540178a031ca219c45c1803d12ce2a044fe89f494071ed43d989e38c5219321ddc66f077638624e9c7af0f6a2fec4e98bed090e1ec45ff866f0b5a1e944f183b91406259c11986c911861f0c43d8429006a2a02501c7af0f6a27e630c83b50766024c02e805f0d7927a60b8829693c7186430a83f70f5e1ed45fd87b117fe274c5f6866f07ca181c1da83b3075e0ea41d08019003a0f740ac88e91aba2fd458180bb1401274e4e987af0c3218541da83b3075e0ea41d089e316c227a40a88019003a024c4748967005228024f4c7af0f6a2fec3d98bfd13c62d8416889d30f622ffc3d286190c2a0ed41d78bef0dc614d42d4873511b21f0c44b89f90ce22e0c4e589670052280407b8da7012e13441dc89e893f31ec43d78bff0f662ff45f786e307ca39443148a0693c7278c1f289f91ca2190c5018a0793a60f943d787b30f62185430387090daa394c72280071c320fb471385230a1a2fd2501c3e513c6274c1e080071c3127e61f287af0f662ff43d88bff0c32185430783b507660ebc37186e517de2f341e0815108aa006400f8093058600fa4f1c3e50f5e1ecc5fe87b517f61ec45ff86190c2a183c1d7867114062e0c4e5896713c611541fb802f150227e44f786e5179a007c16149f98f5e1ecc5fe853307ba2fd24f7c7b10f5e2ffc1a485b10f6a2fec247823302c61ecc5fe87a5076a27ba4fac7b10f5e2ffc1a485b10f6a2fec247823302c61ecc5fe87a5076a1b8c29a89ef8e6a236446d87c30f8a1ffc3eb88ad024e020c2ff80f9026a012409d8b0293c71ebc3d88bff14061ecc5fe87a50c2a0ed41d783b907822fbc37185350b521cd446c87c3112e134404b80f714020274540413d816e1ec43d78bff0f4a181c1da83a10b620d242ff8127072e04f407c81551605274e1f287af0f662ff43da8bfb0f622ffc30c860f13ea19c43378b8317da280c4fc89e308aa00bc01e89671502058c11985b1069226943ea87c30ffe049c09489d30a7a27bc5004a038f5e1ed45fd87b117fe19c45c187b317fa18541d789fd85a20b4c1668b6114022f34161801b1b4d27e63d787b317fa2fbc29a87b117fe1b8c3da8bfb13ea19bc5f6867117060f943d283b307521cd446d87c50fae272c64e89670c5208cc38889a503f605c432749a5805e00f44b38163134927d61f28c9893df186430a83af1b4e27a600e83f693c70f943d787b517f61ec45ff83c117da19bc64c49d387ca1ebc3d98bfd0f6a2fec3d88bff0f4a186430a860f012e13f43708a810e6a274408a88db0ce219bc3e28b8317da1f5c22a803d12ce08cc4d2c48f010d0f9631386590cda1ebc3d98bfd0f6a2fec3d88bff0f4a1854307869d0d3626941f285f30bf214d429c8bef17ce0f0427986e115020d243bf88f70f86272c461896704661b221f2c9a50f6a1ec432c869b0cda1ebc3d98bfd17fe1e9430a860f0c0e274c04b89e30dc21b8c3728bef179a13cc05583b908660f045008a8117ce05842d8834907ca1f0c3ff88f7024a1df407c859517f221962b4856b1c6d0f963d787b517f6122c3d98bfd05a605843d286150c0e1fa443288d901c60f9439980b70a2a149c5fa49e393a6025c33687af0f662ff43da8bfb0f622ffc3d28619076a0ecc540815f0b620d244e8877f072223dc47f87c30f92230c40286c90252123c01789dd812a259a4ecc233091e1b224eac3430efd274e4d287af13a62a0433687af0f662ff43d88bff0f4a18541da83af13a20b4c07b8a0093a71ebc3d98bfd0f622ffc30a860f0dc21b8c27b8bee93a30d242d887350efe23644e6c8f911ed272e30c83b5076600f404a49c98dc614d42d48735099e2c7446c49a5934a271e3d987b50c9d270e36e8624934b1ed43d886590d3a1ebc3d98bfd17fe0ebc1d483a11392189436e86d91bfe2f3437289a51386271a4d2c6590f6a1ec434e83b3075e4a1c0f28ce3134a005c0d449c98daa18923f8c7cb0fe1271e1968be0938b00546d349c39cb637b417f8e04936f37ac66f81c91b5926c636e8260935718541da83af01ed269668687af0c320ed41d98c9d012601c44b3499b87520e845e3832e932f1b6c1938260932b188413049038c6e1b5c5e1482d85fe4a0a373c5050f9e1b9c71c47cf8f6a1ec432c869a8dcf1b9c3da87af105a1af411080190f9d211e193810a905b1ed43d78d0908b6389c3f286bc8fef208c44747cf8f9e389a3f2c3b30742007c00c82248f9f18fc6e647bf87660e8400d801504491e662b284a88dcf1ed43d785c18cca1ada297c7b50f62197c34d45058f6a1ebc30f86b687f71ebc2f1861c858708ec0b881a885570aac19e833914d10aae530834715210a8e3d585330b8217fa14fc3970e662a5442b4151892e05420d7ca63025105d630387af16c504ee1d0860702ad04e6316817a824318ac1e8411f8bfe2c8426840c1908a09ca05fc7cd1206478a013c451089a18c41e74025823e03040138023004a01dc0b18003000202fc16181210276272c5618a5505be0b9c09c8b51053e))) (q (ReplayFast.packedGroup 6 0x1f0c3e288d911f61dfc1c5873493a718c41e849c981ce1a8409449c7894e4a0412546739c4e39142868e5284631ed43d887af046219cc63149a58f661ec436b82810e1520b62b2882c92cf188c3844903812a263246fc63702f91ee630c86150f7121163d987b10f5e319438e8c548ce719cc5d646c38d4a186430a83b3075e0ea41d086c3015e23a400e87b987ee280a383c7b50f620ecc1d483e50c5e14bc0fa46c38d4a1b0c38380ac84631ed43d782308e0f1ed43d986190c2a0ecc1d783a9074223a400e83f713c51b0e352828b0e0e1ee400f86c28f731ed43d983b3075e1d460d4864e89171ed43d98654846319bc33a8ba882731ed43d98139046218a424586a50c9e186430a83b3075e280c3a881a88d871ed43d986190c2a0fdc32646a589e22c8a245c7b904621b8409c87b30f5e30ec3da8c370f4a26ac50d853d0e6a236c3e288c50d4a122c4be8233091e1b1a352c6a5046304e43d787b5186e1ec461e86c3012e065401787b318761e9430c83b507662a84020815f0b620d2409487ff09161f0c5b788550462024c02e805b177e2ca41b482d1072d1b0e36181390f5e1ec461e87b31876185430783af07520a5c4d584f717ae286c61586e517911b0e361824702721ebc3d88c3d07521ecc61d87a5075e240c31583d109c226ac14b8a1b17ae14f416988df1089240e3da81950f66186430a83b50766240c32a8041012600641fb490382720654020848b8c320ed41d983af091606a2422c6e5068609c43eec735108a23e446c47b98f661ebc61d8615075e0b4c1648a1b005a033c6d346c38f5e1ec461e81390f6630ec3d283af07520a3c5eb86e5059a36bc70282671a7a1b0c25189c9185613843dc46c38f661ebc61d87b1187a04e41d783a9051e2f5c3728daf1c0a099c63782cd0686065401787a50c2a183c72386c3185e14cc39a88d90f861ffc3ee84f3185616a40948aa08fbb18ac1e683ed1c56143472c46c38d8604e41d786150c0e0ecc3ee862b079a0fb4292801b03511f763d987af18761ec461e8139075e0ea41478bd70dca36bc3dcc0131c391b0e3d987b50caa193c31586c30f5e04e41d783a9051e2f5c3d98c3b0f6230f43728c2f0e323962361c6190c2a0f741fb46a58c52271a0cac1390cae1ed43d78c370f6230f41d483b303f62e6433886a512fa337c6d683af193201c46848017035237340ca8b6e8d4b0ecc30c83b501290eee3e587dc82730eec09c86c307761ecc3da86a48d870f0c1ddc3bb0f5e1ecc61d87b1187a1b0c3728bd702e20112361c3bb005e05ac3d987af18761ec461e8615076a0ebc55080450b620d240b88bd7059a1ee404b809b0d851ee60af87b891bf026c5504869872e215c3e288db0e6920ae3d2881d91b21cd2388c66524d90eee3d7862d0f661ed455083bb0c9d1b0e07b8a1a87771ebc3618bd70cae1ec461e87b5186e18641da83b302e22e6404a83bb12f91c3631687b50f66067c32746c38c5a195c3d987af18761ec461e87b5075e0e8437286c31ca2240c701864f1ca6067c3868dcc8d871ecc3d78c3b059a1ec461e83430c5a1ed461b8619076a0ecc1d783a10d86240c327819f012a0ae44be802d02c608cc247871b1c0e374c15091328d870ea432b83b30f5e1ed461b87b1187a19c45cc81f90f6630ec37286c28e1b0ae4153802c8d87338c3da87af0c320ed41d98095193a25f40388d0d0cca087435c46a582ee193a350c7ff11f21fa232bc6270f9d14e63e388c68917005c04943e58d4a187c35043bb838a19c4019804719bd04f638886210e190306313864c805b1ed43d987b10f5e1e9430a860f17fe2fec5fe89d317ce122c29c83bb13fa0304500816105a600b45c1822d0ce21b2446287c50fd6219c09e80e711be0f9a09ec13d005e1ebc0608a0113a62f9c30c83b5076600ac4ee413d8f5e1ed45fd89d317ce122c3d98bfd0f622ffc0168b830ce21e9411686c9118e1f1c4578859118a1f143f588c30f8620ac3ff89fd07ca39443728bcd068e030450082d302c214e41d783a903aa05ac14b809701c604f4540402d8f5e030450087b317fa274c5f383e50f622ffc30c83b507660ebc1d488690dca2f3440e8bed0cae07ec3618041005a024c5b080170585195e3da87b302ee05c432b46c38f5e1ed45fd87b117fe19bc3d98bfd13a62f9c2d680c114020b4c4fe83bb0a72122c3d2802f0d86058430a860f118623143e187c510f61fac21480e711bf0ee4435c09709f920763d787b317fa030450082d302c2274c5f385390f6a2fec24589ef103a00bc01e8a8112ce08cc4d287d50fae1f643e187c50f8e1ffc3f58859115e04f4072481d93de1ebc3d98bfd0f622ffc43486e5179a030450082d30f6a2fec4e98be70a72122c1f286190c1e0ecc1d4845503f60ee40b5817107ce2d84435823103321f2c40e48698f5e1ecc5fe80c114020b4c4fe87b517f6274c5f3853909160f943d88bff0f4a18643078e510e6a19bc46f8bed0f8e21a44f783e713ea0ee422a49ef8f5e030450089d317ce00ac4e5896681830eec3d787b317fa274c5f3853907ca1ec45ff87a507660ea45038a0d1356025c0558bcd15020d0c166873513de23640fd87c302d60302506c3bb0f5e1ecc5fe87b117fe1b945e680ab1355281e4fe83bb0f5e1ed45fd87b317fa0f943d88bff0c2a) (q (ReplayFast.packedGroup 6 0x1ebc3da807d145a058401783af0742089c041834706c61f1615f802c80ff288400b8049032e1ebc3da807d145a26341ee87dd0f663184169853d02c200bc3d88c630f4a18540338069168e2f141b48227068e020c03f85ef0912037c09c814302a2202462587cd0dc6235c39a43478f5e1ecc3da8c6105a614f40b087b118c61e941d787d70fb21f143e388db10b21cd41cb86e5068e2f6c1618ba894431ebc3da807d145a26340cb83dd0c2a18641fb860707660ebc1d08a2108fe05d421a818b044a010c0ef81a89443065c3d787b5140f1af44c2c7b50f5e0ecc1d0818b0b8208921eec7b50f5e1ecc30383b507660ebc1d0801d0032007c0ac81a9168e18b41ee864d18a20f6c05d8c3f009a33c20cbc7af0f6a263403e8a2d02c200bc5ba8029045e122c0cb87c50fae021c03f8485009230fc1ed8984832f08bc01487af0f661ed463082d30a7a05843f5881701ca02dc4b381970302286a4b3c7b50f5e181c1da83a107b6006461f8c7b02b201345a347dd8f5e1ed44c68a0700fa28b43ee8a21091212142468139187e30a44b38b75005231fa4b3c7b50f5e0f6c50387b118c61ecc6308615130a0544321806918961b8c35c89671a791f7650387af0f6a01f4516822b17521f7463f4a218f5e1ed44c68a070f66318403e8a2d05a614f40178a11007e1f761d783b30f5e1ed40148b75144606a40b587b318c20b4c29e87b118c61e9451082c317b61b943ee827294471ed43d78607076a0e8400b801b031633bc0ac8bc500962d1a510c7b10f5e1ed463183491565281e3d787b50f62318c50385b1156528460b080e7010e28363f588dd0fad281e3d787b500fa28b45068a110032005c5038a1b8f6a1ebc30a8607075e0e8429582bf18a202f40164a158c32183c36192790c5e18d42254a138ad63162508c7af0f6a181c50683a1076a05645a3807d145a284462880bb140d28463d787b50c0e0e841da8159168e01f451686150a560f763da87af0c320ed41d983df07ba30fc0498c29131a00ac0268c7a941f198c2094a07812e1ebc3d987b518c201f451682d30a7a058401787b1140e318a506c0970f5e1ecc3da8c6100fa28b4169853d02c200bc3d88c63016e281e07187e90f861ffc3dc8ab2939706a4316864c930b1ebc3da861907660ed4049898d0c2a181c242848d091230fc614813908fe10d41fb407d805e1ec43d787b518c61ecc63087a50c320ed41d987ef1356226406780d1002a025c5a3802d18a2024c559815d05920d9429985cd0e3a26342d88349197606bc03e8ca0918f1ec43d787b518c61ecc63086e30dca312c0558bda8fdf0ecc1d783a9074223a23e7c5970e761dea396c66d08a91b262878c50854722cc3f740c18f6a1ecc30c861505460fdc06046578f6a1ebc11086b8899b196435b42a38c621ed43d9864d0c6213343d987af0c2a0a8c3e78c4c854713343da87af0f4a186430a83b507660ebc1518657088e054404a8c4b188e26140b1848f04661b2446188c5118e1f0c3e287c711ee1fac42c89cb0e5a281c16982c9144a00b40698da6940f025c3d787a50c2a181c29580b701c6281c512472d8f5e1e9430a83af0a7a1cb45128da7140f03340698aa7166a00b41a48365072d272e3d787a513961dfc1a48aa693971ebc2d88aa68f730d2409442a3899a1ee44e586310c2a0a8c3e7c1510f9d0a8e27f80970f6a1ebc3d286190c1e181c1da83b31896274c2198447012a26140b1848f04661b2446188c70f861f1c3ff88af0546312425c859501f22a9c2d883490249272e31887b50f661ec43d787a50c2a0ebc311864f0d361a7494281511396312c4c28163091e08cc36488c3118a231c3e187c50f8e23dc46d88af141a311c1518a0718921cec36d87591bfe30445ec83370dca1de2506c6150c0e148c3d787a5075e12cc36e8c491bfe168c5ec89d58dca2752503c7af0f4a183c30383af0a660a8c62485930dba37fc5ec86e5059a1cd2151c5a305451ee626687b50f661ec43d787a50c3218543078607076a0ecc361862f0f7213c421984471896313438480950da61b544c285230b26058c24782330d92311c62488c70b461f1c45782a2899b1334501c6150c320fdc3da87b3018128064ee88a893fb17fc4f7c7eb11ba22b24c7c7c70fb1226630a83af13e917e63e588a4899b195c3d987af0c320ed41d98447113213340b18095131d13363d987af1132195c2238615075e13342f685f90a6214dc6298a2f13fa03e46d387af0f661ed463087a50c320ed41d980b701a6033404a802d1692263c1b289ee93fb1ebc44c87b3099a14c46298537145e17e42f686310cae111c219860f0c0e2ad44fe85950b3212cc5b549fd8f661ebc30a860718ba14ac3d787b30f6a31843d28619076a0ecc05b80d3019a02540168b49131e0d9407e89ef84661b2409f88c113bb241440444cd8f661ebc44c87b518c2195c21983b90b521e9430c860713ba13344fe89ef0bfd27f632b8433113212fc3d987af0f6a186430389fd16921744620847f0cb201a435c49fd8c2a0ebc05789f58192369a4f7c483091e31044c7847f00c6278e32c86b8899b16a404b87b30f5e1e94307860711561f0c3ff889711ee13343be84a30e76164c62e8569024a2ad24eec7b30f5e0d2455a4899877216a404b87a50dc614d426888971132) (ReplayFast.packedGroup 6 0x1fa445580e70bfe01ec48140cd8f5e1ed41d0860700e602dc1da8155168e171c07e87b118c60d242d8815f00fa1e9430c86150c1e0ebc1d480f3012e231c0928d890ffa201436187cd0f92227c47f85710efe1cec3a0866d183e11541978635134901de03980b70f621ebc3da8c63069216c40af807d0f4a186430a860f076a0ebc06684d1145a03cc04b88c7024a362440286c30f9223fc3bf80770e59134606687af0f6a0e843038073016e0ed40aa8b470f62318c3d98c610c2a02ec05c8c51005a134409d8c4a89a31ecc3d883af074212fc371809d1b12346c09e8281057510963d787b50742181c03980b7076a05545a386150176314409dc4ad0a4d03363d787b50742181c03980b7076a05545a38073019a1ed43d780730c320ecc1da807d012226340968031194d033605b87b50f5e0ecc1d783a90742006400b88e90183286c5164077869216c43d2860f0c0e1b8431a87090f9d01ce3d887af0f6a318c1a485b102be1ecc63087a50c2a183c1d783a900e61f0c3ff88f700ee1094066866d13aa1dfc3be8bdb0dc21b8c14b8c4b012e231c0928a2d0a7a0b4c07187e70f9a22742688ba90d121a5c29a928509e6128c09d8405095a30fc62885c90a320f4c060413b884a1ec43d787b518c60d2403987c311ee16c43d280cd0cda1df41d780770f6631844ea8bdb07521dfc37082970dc6312c0af87ff012e049429a80f909a22ea434483b518b2105407e8b4700ce04ea29ac0f90e7601f43da87af0c32183c303844d0b3213844328c5889a31ec43d787b518c616c40af80730f861ffc1d780770f4a1ecc63088f7019a19b44ea8bdb07520d243bf86e1052e025c3dc807d0c320ed41d984d0819b109403987c30ffe01f43da87af0c32183c22a853500f2033462583c1185114d63d787b500fa0ea41d9807703f62ea430c83b509a300cc481442580ee01f43da87af07660ea409c842503f62ea4118803b19bd109609c807700e61f0c47b87ff0f621ebc3da8c630b62057c03e87b318c21e9430c83b507660ebc1d4866d0e0e27545ed8297012e1ee401a8902859318e41e840d38c720f3a03bc0730f861ffc3d887af0f6a318c2d8815f00fa1ecc6308619076a0ecc04a898d01a61b843728bdb05921ee40198ba902e2122c3d787b500e61f0c03c807718950b263da87af00f2312c30c83b3076a01f404a898d10f61ffc3d88c630b62185430783af012e0b2407b84fd145a0ee41e08139006a1224212842881a71ed43d780730f8601e462588f70ffe1ec463183490b621e943bd877f0cda034c03b82c8884b08c463c817100522dd2164c7af0f6a0ed41d78615012e03dc516809b17b618641d9807d012a2634614848b019a05c40198ba881a71cec3d787b50c320ecc1da807d012a26343d88c63069216c40af860f0c0e1ee4092803501f2065422a83c11852034c27884e10b2e391c2b48c5881a71ebc3da861907660ed403e8095131a18541d780f718fe00ac51640798f5e1ed430c83b3076a01f404a898d11ee225c3ff87b118c60d242d8815f0f6631843d2860f0dc614d43bf866d00f21ee42688035077211540ca40798f6a1ebc30a83b5075e025c04e8078819b1ebc3da861907660ed403e8095131a1ec463183490b62057c30a83af025231e404b802b00f303dc51640778e1a1ebc3da861907660ed403e8095131a01cc3e1887b0ffe1ec463183490b62057c307860700ee0ee41e08139006a12240938cc1084a03e45e383f919da166450940778c5a1ebc3da861907660ed403e8095131a01cc3e188f70f62318c2d887b318c21e9430a860f07ee193c03b8033006a2ea40ca817108aa2f6c33689d480ef007465840738f621ebc3da8c630692057c03e87b318c21e9430c86150c1e0ed41d987e911b201cc5ed8077145a14f416980e501c6025c04e809518962634014802b16ea30a4066816b02e22ea401980d300f213f2069c22b07720f0409c8489144d03363d283af07520a5c03cc6e10e6901de1d983af07520e84474807d0f5e1ed430c83b50766240c3d787b30f6a31840688c510a6622ac40587b118c616c40af807d0f4a01dc1c382c9005a032c5a385cd0bfe050c03c807518f101de46c87af0f6a1ecc63080d118a214cc3d289ab118e1cc438e80cf005901ce42a880b0fd21ec43d787b518c60d240af807d0f6631843d28619076a0ecc1668819145a20ac2f6853318a21fbc06680d3168e00b41b2839702860124048898d00ee1ed43d78615075e0e240398143168e03346d340778f5e1ed43d98c61105614cc62885ed0fd2206451682cd10aa202c3d88c630692057c03e87a5196203340698b47005a0d941cb814300ee31e2415c7af0f661ed463082cd0f62318c372882a90330b340af853d0136038a404c1610b62026c3dc47eb919220623eec16113911c263d987b109be1b5438447d9872e039442b87c791ba1faa031c619076a0ecc03180928f8b215c1cb43638c56193203ec7af0f6a27e403e43478c320ed41d98092832f1ed43d7861902ea1af203ec19700fa01fe3da87b30f5e0ecc1d7864d0c3e18b44fb86b880fb065c3ee87af0f6a263403e8a2d075e28840248015002e01fc61f848506c62f140328b47068e08ac5d482c317b6026c55943478f5e1ed403e8a2d02c200bc1d783a101060d1c1b287c486c7))))) (q (q (q (ReplayFast.packedGroup 6 0x58c36447c98b4a1f224ecc7ad13b105462a3815085870b7416149ad892e26b2510c2dd1bfd02560b48094811f05a4047408d82d20232049c169012502460b4809082b305940ac415582ca055207bc16701ed03c60b380f094371974942478d8f621e3239cc7b30e71054e0b2815282af05940ab47a38f5e1e8a3c5c7b10f151e263d887888f0f1ec43c347858f621e12415c169105528564e88de2902f237440b4a13849e1ef40d94a018d82115c35d485d872e17fc54c885c90a7214c1cb49f9872e217c42e49f7849e20fe0da87bd8f7a20fa41ac905106927be31d8e5c92eb19a44ba48758e961fce3f9887493d3197c0f281c093bf344428a8cf082df09a40b749d18e2226ae4d589cb9ba6272631f8e32935718f431d8dc492eb1ec43d786db12e9269657e804d12c926362c68414930b1ec43d7858b0eb923be45f88ee926738d44998e5c92eb0c943af49679b8a0ab46a949338a1a393a481c56b080523de47b89331c6523de48188f692af1ed43d98c4f0e2e2fc2499ce250a22354a481c50d0a2a356247bce4b0a1e358a474c74b10f212aa414c8290e96214447948db8e7e1cf494b48d7970e298401a894a918f33040e68dcc913b33b42108e56913301340278ae0912f09f4059487b986630c43388b9490cb1edc4ba485782be027416780e690ab00ac115803314211c0637a87010c49211611e8090905712841228092895f1244257481d892e16d430e46c78f5a1b1a40cc2290d89203e38285bb0f1120163d882e10dfa1ce23ffc3490ef91fbe31883cc8fb7180430284508f9f15042ee84930c391f3632c86be8f97057424080510bfe28040a147c982be0cec07f81248bf304fc2b785f9101d1f0e34c89d28e5b058c01a85af02511c760af8345006604a2245c7a90b521ba43bf43b58daa138c25d40f585a614f42ff89ef01c501fe07a807f0f6a1ecc30c861507660ebc00c801707ee272c32a40778c32183c1d983a903f2114403b40f5875e01fc00a801707420afc3d787b1076a0ebc03f80150c2a03d4518870917fe122c30a86070a55085610a81c28e131ed43d9836387da0d8a168c2d10331170621a8040868f02742d587dc80ff0d1c3da87b300fe19521a3c7b50f621ebc30c8607068e26442e083db08fe05d41a387b50f66186430a83b3075e0e841fb862b0c9e062c0d482250e121c74396863f191201c4660472d992201c466a471d83be10d402147099a0618fc67c45c18f5e1ed4384871d0b821efa38ec7af0f6a1af2384c7b10f5e310c1a389910f6a0ed430a8607075e0e8407a815914622d2c0268c7b00521af44c28b788e0f22cc3ed46c98466123c04146c38b1a104a2f6c4f1079d173631486248b931ed43d986190c0e11fc1ed864c8a6b18dc950452f8b621ee4289877e8a3318d4384448b8f621ebc422848b18a9144e47f84d191662012245c0bd1ac5109636b862487cb18d431240cd819a2ac45498101149903360668b1701fa306a1eec3c108a906560ca83dd06020c0c6ed43dd9bea0bf470542318f96203a0cacd711b220bfc6ba40f38c5e1a7203bc7b50f6204e41f2823100ed033607f80fb16810306180928280fb0c0c0d940798f6a1ebc35b40778f5e0ecc1d48cdf03f201ce03989330076255a039c035006e29aa016c7af0f6a2acc03e87b10f5e1ed463187b318c218641da83b3075e0ea41d08073016e0254474898d145a00b409c803518f2037c0158029195a30a45ba86c319c61b945ed807707ca08c466f407787660ea40b88e410c8614bc0fd402d8f5e1ecc3da8c6107660e841d483af00e602dc4748a2d05a614f430c83b500fa02544c6802d0f62318c1a485b10182033437186e518962f6c03c89ad1852122c0158c7900ee00cc04b89e91751033630c807d005a183c228866d0f5e1ecc3da8c6107660e841d483af00e602dc4748a2d05a614f43d88c630f4a2742060c61900fa00b4307844d08a218c433687af0f661ed463083b307420ea41d78073016e23a451682d30a7a0ed404a898d0f62318c1a485b102be1e9430a86070dc21c243bf88f70f8622ac46c87310a4e3144288851319ba325c03d85fe80ef057c03b4079805a01cc05b807d0f6a1ebc30c86150c1e181c1da83af074203e40aa8b4701f603f460f8c590b3216543ac8425145a03cc4638a1509c2338c70e8e3b089a107409c407781ce1a84092402d8f6a1ebc03b802d189501de3d787b30f6a31841d983a107520ebc03980b711d228b4169853d0f62318c3d286e300f21f0c40e402d8f5e1ed41d983a107520ebc03980b711d228b430c83b500fa02544c6802d018231642c686150c0e03340ca802916ea0f74292807718a202ec5a341958f5e1ed430c83b3076a01f404a898d00e602dc30a8c7912ce00d40a88194819b1ebc3da83b307420ea41d780b711d228b430c83b500fa02544c686150c0e30a4245802b07ba325c29286c9192103062a9802d021a01cc03bc607016e0e841da81590f6a1ebc44c8019002e0302016c3f900e602dc03e87b50f621ebc30383b5075e0e840aa8b4700ee316407e85c7196e033451680b9005a134404d8bdb0a32364433389df0ec514663d887af0f6a318c1d483a10e761d0460f8251065d13463d787b30f6a3184169853d0f62318c1a485b102be01f43d28619076a0ecc09287ff0f86) (ReplayFast.packedGroup 6 0x278c5014a1b85fe284a4f1c63114350d9e3da87af13c50d6632e841080d70d641b68367164e2fac03580d902b12f8e0b188ab1152263c3e380850722039a5edc5b30b312f6636d885097af151c29f83e0979b0fac1e74bcb8db2163c25d4bc982f605f40e2826305812bf617e8afc978b27344d34bc38a22129a5dfc64b0e1d214613e825e909b0c1c2b7885110992ef631c81c502fe098c20b8675059212fc3774bbb8c5a18925dcc58f03592ede0498042975b0d4411a83b697531d9c3af85b716cd2e6666e8cdb076d2e466c08d7f076d2e3e23192a90d8d2e3636987050ec92e16262904c970705f40bd8263038a092c3de81b096f307140d94b198a222c62203c4070f2d2dde94784008917126c2454b7595262dce413884112092dae00f80191fbd1d8e3b18876956b0bf44fb40e196d6038455a801f0cc21b6431d8ee91566001c8a44b7196e2001c001903096e33b9c0088e9c96df1b6425d84b90a3615d25b5c0e10db22ad433086250c56007c31d8b2096d31d9c3ae834f0f192d9e1a9878c85b70b6c39c4b638552093a070cab501c22d8c070863b1a752d8e31d801f16b3001479c42c183661ef412642bd85820e6c15e4ab58c7a2ad25a9c62b07da0f3255acb5316b22ad25b0c4dd09752d6633080e122521b645594b5396a618f45538b578db22d563308ab296a7038431e8b51800a3bfa5a7c2e50e71160631d863d234115d62ba85810c392d26007904291a3137c25c41ad8db212f2070c8d1035a007c070863b168f001c7744b35811200fa4eac111021a02bc0598315064205944ea4b239bbe12aa58dc6611541038607088d1035a007c31d914895970c9c0884a018806106640a84a881c306b400d801711a203840e6801f038a198456582f50c763e34022803f087e024a17ac39d0756083c0d0826585760642070cb2301c2105c46781ad00362c6c468863b212643743308a011596223c8a084ab0552154c08882e91425038631583d1097e18ec0d6801b002e2c6c59188d11b3e36847748b351fc6424c3308acb094e4504446888f112a0aa44758823251e210c509824b018e03140d882f505d6099402880e10402106259ad15b165319841f24b23835a234400f801b14492346468863b16362c8600980051e512c6e00f81ac95431b4c2e64a238ace288a468c1ad11a2198456583e5039618ec500883d003e006c0028f3d1e363b041548aa091a306b458d84170cc20f94565862b03960fe431d801f002e0f441e684bf07e62c8414c8b2303fa06c44688826964719840c886490d761ae43cd847e9643129c44a8843000a3cf45508f1a9637007c288850d003600147604b19855a031a3b1c7c103611d863b186230ec106b631e81ad15872a9c55acab522452afe02d80c902b12ad60038ee0835b18f43308acb156a448455f8ac3211a0aa40d689f705d20bf486c81110aa6042c255812b1607223447580c6835b19845658ab5224218ac561908d05522afc31d912507da26cc1e684bf082e129c44788951402210c0d6824e958700745614abf8a1a1444892801d21192ad6330862b03962c0c55f83ed15692c0e2868511157a00740028eb895fb0a9c4fb4add901a0e5a566c55308052b2e36d8ab2958718ec8924abf8c762af60028efa9573194432682e50a87150c39c4ab593660f3425f8417094e28044474ab38c561892558c01323212a9e00980051df12a86134824a9533080c0d84a93a51249cc540c567080212a4537c417097e0b22535c5390d8d297e18a8a5e850b0a140ce88de94d309ac1254a638936024a52fc321076d29662a880b094af0a240bf4a55891e44ca2adc74d0c4910661ff8403083e10642ad885c94a31e6c35b4a4f8f820ba40d948d991b227343bd4a4d915a20e2517c44507a128b61bc8158944f3adc0039090944b143428890929447100c40a88b89403208c94788af03620ffc33d81fd1401275e1aa878c93ab0b7c1db495785fa284a1f2c6d307c9241617e824d0366098c0e2817e91f3198446448e7869a07e23e5c3690f952376458890a91ab1b6c193825e91a34a2425348cf8ace377c45c48c98da64ada050c0a90142092c3f080c4917f210c43b48b98ace12aa2fcc6c50a7222aa0d7c15d0bf1057e0af81ae90ab123442a40f582c203d2297c15f0a5d1b9e22b86e6868f14dc1a341d183a2275a459c15f1975215e29b885690331eb440c48a792ae00b23ffc7a90ffd228e3d589d48f73057c3dc485f85ae294239ac7ab0e691cce3d58732824f057c093412582be0492091c15f024504a60af81288f2b1e9c3ca47978f4e1e5a040c16301011cc63d587308ef31ea43bc408782c6021a041c1630105039e0b080e681c7058407140e582c203923bdc7a90ef51dfe3d4877e8eef1ea43bb477d8f521df2362c7ad0d89213e42f884e9067217c419480790be201a428c8b311452036459880c9087214442147fb914e1fea443c8c9110d21f6464887c906f232441b482f919220ba433c8dd10cd228647c88a0909723e4425489f920a227a45ac8bf11a122be46a88b8915b239c46745ff916a17fa455c8af0bfd22a645685fe90b722ac2ff4859915217fa1cbc85b072d211642c8396827f057409f414182ba0502042c1630109050e0ae8142895f175c257480f8f62203a245c16910890d0e1a1848a8d93)) (q (ReplayFast.packedGroup 6 0x18e016806b01221c446f387af0f62187c31080630ebe390c1b38e390f660ecc1d486290c5a38ec6d481f70ed6072c03f871317550246016806b0c7a3722031c063045a0242031c62b00d600b470986190c1e0d9c2258e390c3e1ed43d786b90272108c66c8091036e010c30f87b50f5e1ae403186b6827301ac01686190c1e0d9c2258e391c861ecc3d881391c7e1c4c61c86290ed638ea282d26f1b9108b60d58329045901ae0358091005a187c30c860f0a1233240ef85050381142630f87b50f5e02444e886b70f660f6c05f86548a0b01ac048861f0f6a1ebc35c86b7036e018c02140918c3e1ed43d786b90d6e00b430c86070fca30a2035c61f0f6a1ebc35c81fd0d6e115c31087b100d61d7c3848091045a0ca466284210742187c3d787b50d6e115c31086b903fa01ac38483a9075e0ecc3d8875f045a0ca419387df0eba0ba42a9802d06ce1864307845102720ff44399277049e1c846f8422d8f5e1ec430f86210ebe0ba43ae85530f6a1ae40fe86b708ae00b4307860707660ebc1d483a1178e16541168d71053a195c67e927f184d08b630787af0f62188430f875d005a181c2ca8bc70ebe0ba42a987b50d7207f435b84570e2208746b68cf924fe4a4c6a4409186ce37ac38889750652266c6e6406b8c5a08b43078607005a01ac2cc83a906ce1864228861f0f6a1ebc35c83b3075e0e840fd80910a0a14cc5af8d9119da14240e7821d14ca055c07e8ad28a670d9c1d483b303f604e43d8856b0e7a35a45cb81cf196d14163da87b110f502461b383a9076607ec116860f0c0e00b403585990c32114430f87b50f5e1ae466f8d851cae15ac5ca8a9d136e00cc10e809112f101ae116806a859b1084671422d8c561412035c3a9076618b41d783a10ce601ac5af800b19d901ae370802d06ce186430784510272187c3da87af0d7207f435b845700d61dac46d8deb0e22373431e8e5280d700b41b386190c1e114409c83a9076607ec30f87b50f5e1ae435b87b30f621e9430383af186a2e5c61c822d136e087404881c112f60c8c0b1848f051e1b1c5ea88cd118a0b3419f89f9152a01ac3c987330a6630b2339c62d0c5236bc0058ce28a13187c3da87af0d7207f435b845706ce395c6fa8ced039a3022282c3b3075e0ea41d08505084227ac20d850586ce386420e8cde8a03071433d44058ace12a20bac8ed080100b630f8b89005902fe1d983af0ee100b63fa861f005a300c4e88a150c7637c202bc417008900b630f8c0302ea00b447b861f0f6a1ebc35c81ab0f7d00b6303861502ea00b429183671c4e1414307862b0c5218b470784f31c56368c26281cb173500b630f87b50f5e1ae41b38715005a072c31d862d1b6100b6303861502ea187c29181fd017e14141b387b50f5e1adc23b845711ae19cc286850f0a12140468881b11042209c40f8d8d0ff64ab402b8059080a00b433d84890ed910160ba83670ce6188430f87b10f5e19bc247876d027210143ae89330ed618a472c476d98e6188430f87b10f5e1e941b691e312162034458813f0b62168c3b6810517fe397246bc7af0c3e1ed435b86210f622e7c5d288d70cde2e4c202875d173a1cf44f748d786ce1c5631d8e52817f187c3da87af0d721ec43da88d7174e1ecc5d5807f02ea187c3d786150c0e07f42918ba30e2a1adc23b8d1108ae02fa46bc62d0c5618a4307861502ea13cc28283670f62181c46b8e191ca2131429186731889235e0e5863b1b611fd61b383b3075218b40fb40bf80fe06c44108d8d00b2015c31d836d0ba608cc24780bf0d8d14160ba861f1806389431d8e4a818315a40604195825a041c3fa80c682eb187c5c481750a0a2c341b383b3075218b40fb84770c320ecc5db41758a0a30dc2a9861f161a1b0c22b8175130a0ea41d089df009230ec1988471032e07f460388d7032a063c4ca48d787660ea41b381f90c3201240488c3d24fe361465b88d71ae130f61d983a906ce07e46ae8d4d1962235e0e688d69877187c5c449df8c3e277c5c4cc0313a1277e30f8b0d0d8614140ba898506ce185430383b307520e8419881f908ee11c467a8cfd1a06342468a8ca70a560c0c4ef81cd171130de30f8413161b18842828405097a05d430a860707be14aa05ecb0d15f602f44d74c338e7a2c5a0bac61f02ea01e2618c435082105d630f87b50c320074618801b13a2301c0ba4c318c3e27443da87af002e301c35c4c2f8eea21724f1c1df02f526de4db89e31b2a073465e49e38396073c66247098f621ebc3ae875f0aa60ba494b43678f6a1ec41d983a906ce18c438489d10cb21a7434d844703ea1c344f18c91000233524f1c63f1982000464443678f6a1ecc30c86150c4e19341fb83670fca278c3da87b10c32183c32f86270d3a1a6c615c1e5089930a6034847e984f4a4c6a64c1f865227a2608c6590c4930263b183fe964f2c9c3624c078f6a1ebc1d983a1044a11dc35b49e3980e278a4c2c6d91309301e32e8c038f6a1ebc23886b6905320a40da4c0191de20925ffc2e90ebd2ff632f81e5037d2fee319862497f3273442d4bf58a72200a5f8c56509552fbe19481c297db10142c948198646070a3b8c01f035102fe05f88c0845308a440c88c1119623344f989f911621dc43cb4be78aca2c8a5f2c63f05392c9e29c89089407197421d841093c7) (q (ReplayFast.packedGroup 6 0x31da5f9c1f102fd2f5613e83c2978f15a42554a0d8c9e19442a682e10de61ce2398c233091e1b1a296c2d30a7a039450680848a5314b430185288bef0b4c39841578bce056206cc6dd01b209842fb837302ae14845e340d98dba0de406c8157178f176c25e4bb78ad212a20f4c1ef03d20a4a5dac1e703da0a4a5d9c353101d2eb63c0875e8f871f0c09e4bab8cc611dc2084ba78a1e129a047c19f1056023c24f8650974b067c0bd882b03ce19445d1c49f01252e8621d81f100852e7e0ef81c0973b16dc3c54b9383ae2e4a5cdc19f0c5a0b840be4b9383ba067c31681b703220dbc0be82d50525114e31684528e13077c0df81c10e12281a5afc5bd16bd2e260ef81e108a91d5e2ec87570f452e063358b7f86fe0dd40e14b7d8a9a15240694b7b8cd60ddc1b781c296df1d843b386d30f19287631c866b13de05fc0bd81c1069628725afc7710f160d3e1a781c0961b178c3c94ad786ea1e8a56ac66b15a7104431c82c908260f342a385d70b66124c14a49958baa2652503c1df13c627ac503817e94bf2fe43bd4a15838206fc0bd817f13de0d2c50a4a078696281a52ec665037d293e1948110943b19ac4af81bf142b0dc4503c237052527be0bf82dd02f527ae0ef89e305ba05fa4f0c015035a12ec4efc53f0a5527562dc829493a30a2405649cf82f60d440be4453833e05ea227c4530c1a113a4e5c565130927262c581ac936f070c1a681be935719940e0499b8cca1afa4cac541075126162018815095525fe334821717dd0c4e18981c087d710c41f5829492eb0b5c49940d986f203642f0815892cf199410b896712ea0dcc00d815892eb19943f249678bca179c35f495f8cd60702499c23b069a0a4a48bc19f0ca523de0b288ed8646042a46dc167110913d6279853509e9235e196810a918f05a44bf8165127e01444af88a70172269405b83ad073e2972462c167015d229e0b4816502ce287448b804d1371227636e84b890f70d4c346880f0591207634e869f06a61fd62de87888fcb085c0e147df8bc2054a3e7c53f0f7f177414a47b58db6097a3d9c3730bb604240aa425b84fe096a3d8c667082504ee29f813a8f5f16c44e69143094a1df4093830303a51e962ef879386f61e8a1acc43306b11dc61aa86990f15190e32186248edf1e2c3b6c6610ea32a843c646a18d42038a399c6f706a61894330878a8e2f0fd432947158b16104a388c21717f91c3622383cc8e1306fc1b881c08dcf1b2c339837f0d6d19ce36586ba8caf182c300801f0a5518762da85b9097518660228041047a024a30ac60b09ba183e05980af05be369a303c6cb0d3d17263318439082100b60168bac8aeb00b44ea4533805a2dba282c02d0ae90ede0168a5e875300b440e4335805a1f3a199c02d139d0a56016861c852700b41db41db86660e6419a4139852a0e8c149406983b606fa016c0690a0a188c1d487b50f5e1ae460387b3005a04e21d4c3a913a114660318b3e8a1303f4548450580d200b41edc6630c490ece5d98bb50e7a2ec21d7c2630ddd0ea6034866318050e8636e84bc86cf07340d842cd86da1e5a14ec9f30f2d08b654e8b2501f6302a114c58f0219065e51a8ad701fe2b3a0c5c04d009630220aec5b1025102fe36e825e81230c0c0da4069805a1ed43d983b3075e0ea41d08069017e05744e8829d002e02420aec02d0f6a1ecc3278019005a1ed43d785c9140d02fe01687b50f661ebc327864d017e00641ed8a06817f01a431f8a1480ef0a94125406980d200640d587e500ed01e627083d080d326ac0d583a907660d9c034870d03ed01a60168079003e01a43da87b30123193c0c5819680f306ac03483b30742089403bc02d0f6a1ebc282406981221854303801700320054034852b139618ec1d783a1057e229c1b387b11c4e259c3388bf280d301a400c802d0f6a1ecc3268015002e13fc47b809106ce1ebc35c86bd0c46017c25c81510086231c31e83671ca607346744069802a006400b84ff11ee00b43da87b30c9a02440d5836700d2017403c86230972054402188c700ee1c7c4e44091812200b41b387b50f66186430a83af07520e8405f817b02fe064c11680170032005432683f702ba07f4034806500ba06c403c8821104e20943118661102649cc477822909fe0afc47b84b9097a146427081510aa60a4402184030802098444e82e90e921b9c3b582cc845318541d78da70f661ebc30382290a562b545d28ba113c22e0405c87171ac508a61d783a105320adc0c3827d0451057630c822d0032185401687b50f6602fc32683f7075e00546d3801702fe02443d785090d721af4311866108ae019c02f815c84530ecc1d783a907423224001850682bb185430383af07520e8429582bf02ba23dc25c84bd0a3213842a9829108060984527887682bb1ed43d987b10f5e1e9456a8951174a2e8c5d08b9f13c22e040ae836d0ba6123c119853d05a644cc05c82290ede3592284c0910f5e2dfc3d88b7d06ce1ed435c86bd0cc2115c60488db16f6395a116c02d03561ed43d7822d0fca14162e486bc817f00b43da87b307660ebc05f80170ea102fe01687b50f6608b405f864e845b06ac01687b50f660ecc1d08197044a04e60c5864e81231414649870d000a36a2035c66917dd018e60c80fb155d00b6016806b00c638fa03fc2ff13ed) (ReplayFast.packedGroup 6 0x123c3388087171600bc0fd4d11860a345468684631a2134560b28b0f06da0d9406686b317b934361828a8b02ca2c3c1d3861106820d245e88d0d00c534460b38a09151605a44b6815b072e33b43258c0499db0a8c383853b184d330637086fb00c616c43bd446382d225b4117823316ca191c60a4305810205a40b2815b0766118c07d833b12820c142fd85f30a6e14ec29e8b33163e2cf41ad88e318d227e411782331592192459d4c6982ca0b3c3258ac891c7185c1d6816512021ce437086fb11c52abe30b8609075a0e7c444ccc10e710d6e0b2835b06c22bfc3ebc6b301990c160b2846301f605a44a0833b076602041d6815b074e0c145648029045e0b3c68880cd18d22cec3d6848f11120d6c57f86b3167a2abc5088087012e026c3eb8af3152a205c39a82d10dc205ac14b4aaf859e08bc0148165074e0ec40178033022a065c07381fb0fda05ac3f582d091130b3c1178029072e22243838aae98d305a40b2894102b61ab43578b2b00da2b84242889906ba31a46764d1187660b3c0b4816501f6250411780290676056c3d38361111227e41cb8115121a1c1c04385ef0f2d0c160b2846301f60ecc0408305058e0b4c1658aff167a2bcc32385cf1675343637e878c8b9f059407d816912820cec30b880505b626ec59f86e10ef6173c47e46b38c2e18241cf8cc105b50c1623180fb02ca0c141ae835b06c22b8457f80cd0313062467e86b31a1318241d6839f0f460ae436d876499fb0e9c3088aad8ee61e3246ec6690ec9173e29c8730860b118c07d8aad02d205944a0808102b60e9c3088305044e08cc5708b3b0d56192435886af163e2cac0668b6f091a173c3c5879713762372182c46301f62ab40b4816512820cec1d9815b0f8a0e5c3e38707184e2c7c182864b1679238e3bd8b3e860b118c07d816511c62bcc1d981691282056c556833b0f8a1f1c1cb8707184e2c7c3248b3b10a61eec4fc8901074e1844182878d0e0a33dc59948e382b6118c07d8aad06761f143e383b30136238c0734cf7813a008c073430588c60cec07d808102ca0e9c1d889bb167e1ffc3bd86e50ce21b845798197144205c412381f703560c12613c02b091a2f8e0738aaf822a021a556c1650f5a1eac59d86471679238e231816501f60ecc0b4802312812226014822f184e039a231c463106a2aba3cac7130f2920d630883a70edd1dce304839f1981118e0b28a4506be05a449783b30ed20cf467b8aad05a614f43b9876108c6089c1198a730d5e2aaa231c7690ec20b4c3d48169125e0594522815b13f2214c44488cd106a2f8c8998aab0d5a1abc5518a730ba20134231863f040d1dce0b280810c120e7c72a87a3019a059452285d30f5205a4497815b19fa2aac119848f13f2217447187730e6933f60b28a450ba61ea40b4892f02b61e5c483890b121a2a544fc8735044e1dcc53988b10d6212145514cf78ed20ecc67b876119f9340e37f8aa499fb02040b4892f194600ac0148a970c96296a67cc029194533de3b486170c120eb41cf87a30e7219843698764810318241cf873b0f46020267ac16902ca24e41198b10951f059458980fd151d14260b28508933305940b3899901fa26ba678c6c9022a038a677caad01f62cf25f1c169125e1cc42428aab0d5a2a8a4ddc0fb0b622cfa1d9c16502ce26ec07d89a2810318441d3873b0f1605a40b2815b02ce03343d38ce919c62c3c4b68c19151628242e985b119de08cc1178227182a2d941d986470c921ac460b8c05181a14f4015848d009a22ac5f1898f022a0202677ca8b0c220e9c39d878b183216c41a48165161e174c1b68167141205a44b687a702b633bc4fc890d23c633c460a8713182e1914602848d0a762172678c15b13f223340b4873112d933be0b28b0f0ba6059c504816912da1e9c0ad82cf05a62d9460b8647182a123c32586c7180a232c29d88b099db02144c7884495bb02e41638add028533a60b287430e7e1462671c1650e7a14262848b1499bf05a41d383b1008207ea66ecd7d196610846c14cdb8db609843da837b19b30b5415f4cd5861a097a668c30b04bd03de16f80ab0a9603da662c6650d7510a600580130851330658d87a2997b19ac2084cbb847a025265bc54b09e513ae27284eb052932d621984129963199410e81c2995b08d40fa472f978e15a43974cab8826124420a4ca78cb61b4c3c08764994316d4228487b83e218cc5f984470d3e21ec3514c9d8daa2fea03cc63900f1326641e888f049a12a464bc263192712fc0594c918646257a644c98d0b1a086631184bc84170864105829298ff097c16a826098f710d42074a158cbe18cc50a4b698cce2da24bac36f02fe25d446f47cf89221b6430e86d9035a1f3c25d4c7989a626ca639c4d70a3a12da43cc4a910f21d22637c3590bae104a5f7c669043a2fba630c3ed0c56194262ac61b0c22112c61c4c5384fe237a628c63b1aa1313e2889282989b313400d82b8989b037400e8522989718fc624c63b1ba1311e1d383b103ee30ea622c76b1125310e0b283a7073e235a620c47700d930fe31f8cf6987b0ba40854c3b82d200fa61cc169008130de6b58c358c7e35ea5f2c3ad074e0ec41cf8be51bc130b631f8e209853049409f89dd0ff9309e3e387c48d430e141c386a10251301e1a4877a98071b5c12e4bff8052)))) (q (q (ReplayFast.packedGroup 6 0x29243728a3901032884327406382d205940408063022e040407f891b02ba291c119848f03120a8c06683610ea10a8e0c48063022e04040b4816501fe246c0ae8a47091e1eb40ad83a70c220a8c39888cb1162168c2cf8a4b14861e2c3c6874f0e010a8e0b28167132614f45578a488313018c08b80ff020205941d3861103120cf419b8a4b14721e340fdc7030e65062608b8063020203fc0b285c5019a170c52086b5146e0d740b38993155e2924169816912360574523848f0466056c899415d80c6045c07f810102ca05742e285c3019a1ab4520415d80c6045c08080ff031205740b2883514960cf42d187a902d2246c0b389930102185c1d6815b116217fc45488ff10361fc4433877b0dc207ec51e802b07ce0ee4151873914910a8e370816502ce264c30b861105a61b8c073886b148507ee370818902ca20d452581691236059c4c983ad074e19143248a4914660b4c3728029045e0b4451c80e702d6025c14b418982ca059c4c9853b0a7a28f43228a4882bb045c0b28063020203fc41a8a4b067a1ea40b4891b02ce264c040815b0bde12142468a41147a1ab43588645019a28dc5248361044e0b4c203411780c602040b4816502b60e9c3088999022e28ec49c877303122a3c169815d0bde123c2428b1116121ab4358876f019a2b6c284836b044e0d24203415d80c626640c48a8f0a7a0b4c3b98165022e28ec2d28169127202040ad81fb019a171445885ff12160eec3f8815d0f2e0e246138729160a00a43248ac083f71dcc031899903122a3c29e8165022e28ec2d2815b054617fc3f883bb116223841698169127207ec58486c70d5e20d456d87350a12089c02786e3184e020c58583dd16091b1e0b281170ee6018c4cc8189151e14f451d85a502b60a8c45888cb162233d436347298fe20eec5f146c98c2e18241d386110a461b643b286c909750a8e08b816500c6170c58481fb8d5a057608b8cf502ca2c44031899903122a3c29e82d3147616940b48939010220d439885091196230c1a4870709a2273415187ff0dc21b8c372866f0ce22c2c5748b0702ba065a0c4c77302ca045c0318729031207ec2e28aaf01991dce0b28117074e18443d387a9019a2ab458a418982ca045c03189990a6e14ec5858b0507ba191467a816516221ca40b489390c962b0401480870e0e06221eec16502d224e451d861b0c2200bc01a83dd160d1ca60b2816912720c16247848d1622191458241fb80c6059408b8a3b0b4a05a449c899902b622c442d85ff11fe206c8a183bb0fe207ec58886470c8a2b04582822f059e309a0fdc06302ca045c51d85a502d224e44cc8081074e186c30886c104660c14370878d0a121ffc3378671160e065c3948b0b02ba2ba41658809184e00bc1ee8b0482bb059451d834902d224e41d683a703f600bc0ae8087012e00a414b8171158107ee1d3861b0c220ec40fd84550c5a05c41e086508e5305940b4893914760e9c1d8809d0dd21ee4574802f03f605ac0b88ac100520b3c0cc430582ca05a449c8a3b074e18446038b150f1a1bec37e8b0b15d20b2c67b411782d2018c07e89250e522a34247823302ca0c1406681170b8e02043a8c79714d62422395c3a70c2219845b7472982ca0c1406687a7022e05a403180fd124a171c4cc8081106a1e5c2848761120e242c48685a31caa2a543948a8f0c8e33e4529472982d224940ad82d30a7a1cd44588775090a27e454382270d6229b2182c11702d2018c07e89250b8e020430b83ad02ca056c1828a8d0d5e1ab4353883514da2a1c03687510a12089c02584851a0e344c3d48b1b1a1e1ce46858a8f0e521cac617430580c6185c30483ad073e0c144448a8e860b05a407e8925091e08cc3d685c71332056c29e8305074e18442d18a910f161d3c3a8c3a70c22168c2cf8a9115121b26380878c860b22c40c4c8cb0d8d045e0b4806301fa24944cc816507120db4099812f06d20d940668a6d14f21abc3598a8d151e123c29680290312294a031c165060a2c3c08b8c1500c6118e1b68369019a1abc5d84063860a2a2c0b28b0f022e305441a8063069216c40b38a0908c6305c29e82d30ea205a44b6808102b61b2406685d30f2e242c48688b113f212141138745981a1ac45d846c982d225b40b28b0f02b61abc3568bb1181a089c2e8848510b90b362e982cc8547236439a411782ce0c145048463182e14f41698751151605a44b68165161e056c1d38611076208cc247881700c61e2c3c686d3054604641a08345022e046c5e88b8b14221c0c0148b6502e21d140fb42a382ca2c3c1b687730199046642b848f046621741cb8119023a1c1c15186c9025a038a42bc23310ad205e119853d05a60d2440b8857826e04d409883970e0e0a8c6784817869216c424782330a7a0b4c42e85ff026604bc1dd86c9022a03d2231c751060a059c504816912da059458780810c2e0eb46868463059e0b1c1658b6517ba2f4432386b3182a033424785d30e72059c5048a8b02ca2c3c0ad86e10dfe1bf460780630b5614dc52f4751860a05945878081074e18443d387a918ea0334031874f0ea1118e1828d151a1a118c0b38a09151605a44b68165161e02040ad83a70c220ec41cb89a70f8a1c1c1518ced139a205c6028d1116ca00a442b8c0f19821e3403186450b621ffc0cc8c1502d6) (q (ReplayFast.packedGroup 6 0x213c4038307024a091c04b809b013a25244a78b8d0521045e0b483a70c221e2c6c7874112a901d60318165021e01d408b8d7d082e283a08bc41702d20fe40208cdc80eb059408780631b0605cc6b78169022e018c0b2810f02e6013c03a8d7d1ade062c184407582ca043c031817302d20e9c1d8807503f217046bb8007190501d60b2810f00c630ec659814100ea00c45304141987632cc0188a6680eb013c2e3835f07f2059408780631b0605cc6b7807519e6050440588a1039e4a8c0b4816503fa31020e7c5a30e8215c203ac06302ca043c0b98d6f1966013c2e383f91b06012c03a81b1104e207c94492ad0cfe1d040e786671b1d073e0b2810f1b1e31ac1d6815b074e0ec41cf87690b461d942b886d30db2227c6c38b911b1621642608503094d05ce0b983af02ca043c03182a303f605a41d38611038a011c659829f00662a7454281cf0e761d043c58a9e853f05940878063075e05a415181fb12d225e40e78169074e184439d87410f1625ea0e7c165021e018c1d781691b0607140238cb3039e359c14f83a70c2219ba0b9c3af053e059408780631b060a8c6be81fb0356013c0b483dd1ace484c65981731b1e23743b4867f117a49cc20083ff0ce2249c4b480090b4a0d7c3634671809a0c2667980171ad6006461a41738cca05940878063054607ec14f83af07ba359c1848611074e1cec3c58671172e2db40b986248ce30a7c0b2810f00c6360c3b592b71b0d0c260318165021e05a49098cb300120c22337cd8f0cd22374464878c8613018c0b2810f054605a41d781fb0356013c30483a70c2219c4337892712d225e42d2833b024a0d7c2e387fd18521eec05c830912c61cec3a187410f261e2c4c84671875e05940878063054607ec0d5804f02ce281450b899d06be169433886c78676049418487bb0ff919c61d3861102ce1cec3a0878b143119be0148c8287bb0ebc14f8165021e018c6c182a303f60e9c308816b07ba1e346c388dd1b1e1dac66f8b9687bb05ac1d7829f02ca043c03182a303f60f7446e8d8f19be2e545cb8741170d0f760b2810f00c60e9c308878b07ba0f9e0098d7687bb19a41f243af8c220a8c30d844b075e18d414f87d2875f186c30882a308a205a401f81c502ca043c0318d832426359c14f81fb074e059c3c68d8711ba363c3b5867f117622d40078d19118a12fc1d780ac853f018c0b2810f1b16188c0b2810f00c60a7a151c66b03860e3c0b2810f00c611c410b8c3683f705a420b8cdd008e484c66f404f83f633f4027429f8386085c1ee415d882e30e208bc1c5039a00fc659408185a614f414f404f822e02040ae804f02ca043c0318d830c2e0eb43308d8b0eca188436d86d90da61ce46c3833b0d8205a40b281670c9e19341f382a3167a26fc57b89450b4a026c3988bf502490f9e1d683a7051e067c1eec63d1ad50a8e0b4816502ce0a8c59f894713822be4398809b119613443e442a38c2e0594308866f0dca1b8c5758d2d15dd02060ae804f0d82059408780631b06185c1d68661106a2c543b286710c421b6c3698acf0e72361c58986e501022ba20fdc72b02b906260c487410e7e2d020c4cc33161d05760b2810f00c6363c0ae8609073e07ec0b2810f00c6363c0ae8609073e0f9a0aec165021e018c6c78611074e1e2c304839f167e2c543a187a31695013e0318165021e05a41d38611009e1e2c6c7815d07ba2cfc58a89470e862d2c35786ad0546062457343dd82ca013c031810f1b1e18241cf83dd07cf2c3c39e87a3162d0f763048165073e07ee3a0873f0f462d020aecb1116761d045a2404f82ca013c395815d0d5e1ad4596415d8e56013c0b2815d15be1ab4571415d8e56013c08b806302ca043c1d3861102ce19840ae82a3137a2d140fd878c85a3027468c42a382ca1ab441a8b3082bb19840b2810f18d6185c1d6816902b60e9c0b387690b620d243b286db0da61ce46c382a30d5a2c244da893d165e0d7411382d30dca0e5c0ae8aec85470d242d883ad02d205940ad83a702ce26f4588894316860d7411382d30dca0e5c57a815d89a20b42027c11700c60594087815d0e56115c0b4816505461abc0368cf307ba251c0278ae687bb0e9c308876c854705945a2874f054506260368188854718441d38165168a1e340b389bd03f707ec3808af5016a026c68c415d8ed21d8422b873b00c605940878617075a05a43308d8b0eca1b6c3698d730e720574679806d0d5e08846b58d09054e2c020aec165021e018c6c3811718d605a4151815d12722c4402786af15b50a8e0b4816512822cec357889882bb0d242d883ad02ca056c1d381670b860574151848507ce1abc4d48ae50a7a1b9442d83dd15b10f9e1a485b1075a05940ad83a702ce26f45a1853d0dca216c57a83dda2860b46148809702490a8e0b48165126a1abc4a1415d86920eb40b4816502b60e9c0b3835d009e251448882d30dca24dc14880970f921ff426887bb072e0804184411780c6059408781691476291448d8117148e20d452587411b1e1d8435786ad0545045e0b28063021e045c0ae8a4a854728dc0368a410313013c679415d8c220e9c3c586610f1a05940b3899303f61c0451c8a43016a028c68c41178d8205945228a3b021e018c6c18617075a1da43a086711b1e28d433087650c421b6c36987391b0e) (ReplayFast.packedGroup 6 0x1d045158c5d05a61b2c62c823314a904960b2810f18d6013c0ad816718be28c455b8b4b18ca16942e3853d0cda1b2c0a08c6280e704940b2810f035e018c1d386110f12013c0398c251b0e185c1d68d8b0e72308c3728bd30e362f84129817280e705940878d8f035e018c1d386110f1200ec30b83ad1b161ce43c881cf0e7a01ca0fdc4770cf9073e0b2810f18d6013c336815b02ce30645488a0b1842169429e81410d9630720b9c6591b7504960b2810f1b1e35cc17f81af00c600ec0278165021e35cc0fe81ab07620e7c0928d6b044a20fc12782a5002a350a092c6591ae6361c0fe822119e606d44129277024a1884126927d04c6359c5f98cb300e2320a092cd871ae62fec93e8d6680e71c4c60b4063807605940878d8f009e19b40b386e100c6049431186d71ae60bfc5878a09183601cc1b685d3182a123c09386b9118207f44ee813f017227da093c2330d8901ce545804f0cda01cc5c5868f0d22306460585b1069200d409340739516013c3368165021e01cc1a280330d1a30642d881278efe144c09341418466123c2fc406382ca043c6c7803b00c6049602781238c5e304208bc65d00eb10ec2094073838a05a40238cb3006e00cc5424063809e059408783ad074e0ec41cf86230dae1b546b98b9105fe15946be8063082607141cf83a7075a0ec45c886170c2210ec2198cb31aee07240198d670a6a13d468c84c71511018e0b2810f1b16286c15482a71a86006c6b5403b82ca043c6c78169074e184403981cf00761e2403186f70dae01d46b9406382ca043c6c780730076018c03a825f1ae501d60b4816502ce0bfc49c8915124a25cc4b085c70b4a0db404d8341185202e45094063874e18440b2810f1b1e05a403981cf0f1200ec0d58c6b009e056c1d88167101e018c6b982ff1272252c48a892512d6171c34c868f0b4a14dc04e807512de3464243828b10b607d48a1802f0245018e02783a70c2205940878d8f02d201cc0e787890c5e0eb41d8839f00c62e442b28d7d0cba1892039c165021e363c0b483a70c22059c497891912da262c17f873f1ae626243c486d704be203c14082d1130500ee0e28165021e363c02783ad02d20e9c30883b1073e073c3c4803b1ace07246598047087635f42b28b910daa0ed468c80631ae60a3417f826712c1018e12f880f097500ee1d3861102ca043c6c78169039e1e240e28c3b1966018c03a803b00e61d0c492407592d21d0c4be406382ca043c29a8d1902d2073c02783ad074e0ec41cf868500c635f42198d7700ea1bd436b86d51ae62e4417f84c712d501d65fd804e80c7013c0b2810f075a0e9c1d8839f0aca32745c8404f824a05a47b9812502ba049461c8173074e0ec408b81f700ea018c0b2810f02d21844027878b1b1e05040d781cf839e1d0439e8972839f25c43a18990835f18241cf87a28283018c0b2810f1b1e18441d3878b00ea05cc6b78d8302d225b44c482ff0e7e1dac6b9898b1b0e1b5c31b827f04b61acc385404f822e05cc1d383b103ee05040278667082a199c03a816900c6059408783ad074e18441d8839f08e2362c6bd86c91192261c3c6850d0eca1b645c8404f82821cac03a816702d224640b98165021e018c6b7804f0c12186c6be840110ee1f040d881fd035e33cc0288a99130221246b541af8cc201d4027806302ca043c1d68169073e01b400a847b002e350c66d82bb0d9202ec05c89648283045c0928173074e0ec40fb802f00ea059408780631ade013c0a08169124a1cec6c181b3103e4ab40d783490cfd06be0b489250b4a059c48a85c70c2e184409387fd113e15bc25181af1ae6236c68c809b013a25844b5827f09ed06be0d9882524ee0934509809b06ca02e46144141809e171c39d8125005e01d40318165021e185c30483ad02d20e7c0b3835f0282243c2d2833b024e1ff44ee87bb113e04fc183856f016e091c2518d8b0a4e0aec4ed4141809e171c39d8117024a05cc1d383b103ee00bc03a806302ca043c6b78611028235f43338b6f035e169419d81270ae2227c3fe41af86be171c39d83ad02d20e7c0e781af0ae222944278231060e07ec09f41af82d20e9c30885a3155a24c20a0c173074e0ec408b81f700ea018c0b2810f1ade0eb40b4861b0c220e7c1fc844b0282073c0d785a30b3e1554498892b1722137c3c641cf82d20e9c30882eb067a0cdc6b98931124209fc3c641af8282013c1af85c70e7601d403183ad02d20e7c0e781af109a07ee05b80b9048e0aec49141cf809e0d7c39d8063094607ec405884b060e091c03a8165021e018c02786170c120eb41cf8167039e31346a141cf8c2e18240b481ce83f701d4031804f0c2e18240b4813f039f02dc05d852712590506027835f0b8e1cec092802f00ea018c30b8609075a05a41cf85a50676049c3fe89dd0f76227c09f83070ade02dc05d80b9048e128c29382bb12c9045e092802f00ea018c0b2810f009e185c304816902ce244c4a58953123a0d7c2e381170b4a0cec093873b0ffa277444f813f0ade02dc05d84a30a4e2542092c07500c6059408781731ade360c0b483a70c3618441d88cb303f20734092845119ba2532092c165021e018c03a817307620e9c0fc8d831ade32cc0e681691296254c08b873b123a0cec2d2804f0b8e0d7c0b38913075a0fe43338571114a))) (q (ReplayFast.packedGroup 6 0x196c3a6802900562d943218c0485a30594587803b08c604dc14687ab013a04a408d816912da013c336815b05a227e41a08901171600cc67080470d1a0a8c2d8877e85a3059c5048137051a14f43d58129023605a44b68165161e00ec027866d02b608ac1138b8b17620c2434886af0546302c06685b10efe12242e98bf8826f0274094811b02d225b40b38a090076013c336815b1a2a04dc6388221182a191c5b28029193504de01d8d15013a04a408d816912da059c5048165161e013c336815b194e06bc06687a7039e3054119811913f217cc29b8901181e1dfc37d8c18813b04a408d816912da059c5048165161e00ec027866d02b60e4c16382d30596043c1468bd10d6603342e981370dfa1bfc1518c0f0b6214dc04e877f0a5e23fc019803511622e2c116848f0d22305209bc16714120b4c14682c7021e185c16d412982ce282430b86e102520b1c169810f05b60a32094c04f074e1844370813718321e2432d81671412185c0948097013a303c27e84f70c624a52094c16912da04a45c5822b0236059c504803b02b60b442fd85f30a7a1c7414684d11a2a0e5a168c04f074e1844370813718321e2432d816912da04a45c580330456059c504803b0c2e059442a8c0505a217d42d785ab142208b4607802907822d9427986d90c850b460b4896d02ce28240948b8b10aa3014019822b02360594587803b02b61c743ee880109a200a43e38b6501c6192c097828d0f560e5a09bc16912da04a45c580330456059c5048165161e00ec2d882d1051a14f41698137012e22cc09786a0826f0b4414686e3181e1b945e8816714120b4c09b816912da04a45c5803304561b8408d803b009e19b430b83ad074e184414b84fd02d60f040ea8c0519da20c2168c16912da04a45c5822b05a230543d4811b02ce282401d815b1a2a191c3228b65180a0b3c6768396826f05a44b68129171608ac1688c150066059c5048c0b008e04dc146864717fe2d9209bc16912da12240948b8b006608ac370811b02ce28240b28b0f0076185c1d683a70c221b94371853d05a62f446078137012e0a5c27e816b07722aea09bc5b10f5222cc09b815e82531b8408d816912da059c5048165161e00ec02783ad074e0c2415187a90b620d041c8822f04662d9460a86470d220a3460586e50a7a122401a8bd102e20a5c04b812902be200409887c701c50d0618482a302d225b40b28b0f009e0b4460a86911816122401a8341131e020c025804d0e890d060b4896d009e0c2415182d1182a1a4460580350d061a2c08d81671412185c1d683a70c22200c3968809012e02745e88291181e270c27b42d18b621ea408d816912da059c5048165161e00ec027866d02b6205c247828d1a2a276446588cd0a721c1c4fc82d1058e2d94087864b0d663014066853b0ba622aa184c11b02d225b40b38a09009e0e9c308868f0d0e1a643c48695182a302c01a85af0612200c09480970682026c5e84341875a0e9c7e68290861305a44b6848f0466013c33683078a721b1208dc03b009e0e341a2811b06922e2c60c868f182a0c1c0b4896d091e013c33680870e0e232c362430782d225b40b3802314110be63bf848917f102d60b4892f151600ec027822b0466299c34782ea8147059c4d186d70dea1bdc5528a77016a028c69542f18d1a338a03ac1650076013c65382f100f603f40d780cd0b8a1e9c0b489390b4a2664370815b02ce1bec37e80b516162ba429b809d059601d203dc03b05e226640278ca70dc219b40b4816502b6059c4928a3b035e171c06687a705f21bec37e80b5151229d42cf85370596028c03acd410ad615a469a84cf0cba01d444d8b1d19521fc442d807b01cd0be60b28a3b06da171c2848ce30b460be43bb42f1809e329c370803b0cda059407f8101035e03343a185c506c20bc4525833d0ef20be614e88f485e305940b389930df61bf405a8a431472028c6a0427182ca00ec0278ca7035e0334522835f07661b840ad82f319d20c0437d86fd154a29dc16580a3134e220c13842eb82ca2aac07d8b3a85a300a41678087023627e2146c03b051a305a0ccc22f00520b3c42287eb03310a8e01d81650a310a7e30b83ad074e184404b809d01360a4427b8bce837b07840de428d82ca33ba087c03b02ca2f7457d80fd14f100ee0b2810f007632cc0278169007e01040f8844707ce359a092c6270d96193201dc165021e0494151803b053e0a3436c839f074e0eb41d88b911b160b4430b86090c36005c00f801b19e611fc2918d43190601c446342d18a22006c6a1429f82ca043c16886211b160a7c1e683ed0c7635ea14fc165021e0a7a168c03b1b7a013a151c04f0076196c2098165021e013c219829f801a35da146c04f0cb61d943b3825b8cb61a4c2ad42318c4e196c3658dbb00c61d3434d412582ca043c0928d6a80770594087803b046235aa01dc04f02ca043c01d8d6f0cbe1f92118c165021e049631e8d8a807700ec0278609073e01ce3d180638cb21b2c35c403b874e18440d780630f1201cc0b2810f1b1e00ec09287430e7e185c1d682310e72316a118c3a70c2206bc031878900e605940878d8f007604943a181670e7e28a417882f918d6013c336815b05a6073c62b82218466123c7e58126839f1b2c027412585e20be40278617075a056c0b38739024a) (q (ReplayFast.packedGroup 6 0x14f408d80e5016e02e40988a7f1162217c47f88a3028629da08dc09d010602d41518169125e08ac533804f00762a2c11982eb0d222a742d6838d0cda1fa44e681370ef9038e096813513fa0392051c169125e08bc52d8167134600ac3248a968107059404e8a4502ce268c0b4892f151600ec02783ad074e020c08e812d02660e2c19c82ed066e299c53b868702360a3429e818901ca038c014802b012e296c54b8171052e028c3214189813a04740b28a4502d224bc0258a73009a2a8c35a8a8b007603340ea813506be0a743f3413382ca00ec04e8083023a29140b4892f009629cc0268aa30d6a03343d3812d15160d7c0b389a30c2e0eb40ad8189039e0a3409987c50f8e039429b87390df62a920e7c53d05a61f620c4c1d5013a05945228169125e047401d813501062a2c1af81671346013c0ad80290056296c54b864b051a1eac16988530f8a27cc54a81890cb61e5c0e780cc83ab02740b28a450076020c545835f02ce268c0ad83a70c22075208ec083013a2a2c01d8165148a0d7c0b389a302b60e9c308811d03ab1cec17987890dc206bc06687a704e20a3429e82d310d1047604e8167134605a449780230239073e3a686428313059c04e89a314b62a5c325828d05a614f41d386110f121b8439a411d8106047404e8a8b02ca29141af8169125e013c30b83ad02b602143838189051a1ce40998805194e29dc63a8337072d06260b4809d125e0474042870701062a2c0b28a4506be059c4d1804f075a056c1cf87ab05a614b41cb80b701720ce419b8a7f14ce29dc15d86870d2a050e12986248267059c04e89a30596046c53b4083823a02740b4892f0106050c09980848287059c4d18169004624ba099c137013a2a2c151833d0f520594522835f02ce268c027866d0c2e0eb40ad87d50e0e27341cb877905a61b8439c828c810702740b28a4502d224bc0268aa3009629cc01d8083019a04dc08e8a8b009e19b435882cd164e0baa041c165013a29140b4892f01062a8c099804b0d6a29ca099c09d01062a8c15181330b522a940b2803b0b5a08b42f58a8b067a1ea408e8a4506be059c4d18169125e056c56e8a7f0d660a341698845072e263c4068085028600ac05d8a9715520f640a84083813a0a8c09985a9154a059401d85ad045a17ac545833d0f520474522835f02ce268c0b4892f02b6013456e8a7f0d660a341698845131e221c0428083005600bc54b89ad02a20fe41e9846082670a8c09981378e7618241cf816500760a8c04e8a8b0e7e1e8c0664133813a2a2c19e87a9023a0594522835f02ce268c01d804f0cda185c1d6815b0efa23fc48089f9058e0b4c1658a7f051a29dc35980cd0ba622c429b8d030e71047604e8a8b02ca29141af8167134605a4497803b009e19b40ad85fd0bea12242478485045a0bac55186910d1a0a8c155811d0efa24044fc82cf05a6296c094c6470519047601d81650e7e046635680cc813b00ec027866d02ca02741d980fb023a04a408c838705f60d6c146853d02660a8c4dd87ff11f61f1c09b809901cd04de01d809d01f605940b48941076604740948119070e013c33682fb026626ec15187ff11fe33b458f88fd0a7200a4564864913b20baa099c03b013a0ecc07d811d025204641ad828d0a7a05941b080cd06ba2b8417b816912820cec027866d02b61abc175848f0266065c34c8b25006a16bc09b88cb0e0e21fc4588083084e117435a8b2a826f05a40b289d9128104ce247803303a6129446186c4825305a40b2803b013a03ec4a0804f0f5a1ea41758b3f0d1a1a3c5928047006a319a08ec16902ca00ec04e80fb1282089c1198ae105d61abc0b481650076027407d894104660bac027822b032e1a4459280350d1e26ec151868b0d060cec1d9866d075a0e9c3b081890ffe33ac47f89e903e213446f9872d10120bf4312809715e6382436b82968233059401d809d01f60cec1d9815b074e184408c85f30a6e14f429d8b33051a2c7c5578c69019a27e4471873b19d21bec3c4411982ca00ec04e80fb0766046416382d305962bfc1468af30d66033408d8ce9039e173c175411b8c2e201208cc16902ca00ec04e80fb12820cec027866d02b621144fc89a7105e21f429c89010232046c08e885d137616bc116868d04420baa08ec03b013a03ec0b2816912820cec027866d0bd61b14175811d05461df40c486ad0d5e2264595411d82d2059401d809d01f6250419d804f0cda1a3c3468197164a00cc21481d48237056c04e833b134e04644228539131e05a40b2803b01f62504027866d010600cc01a8197045a1a4409382ea823305a40b2803b013a03ec4a0833b009e19b4244848f045a0bac34686910546065c01987ae813b00ec02783ad02d205940ad839f02ce2c3c504896d0236027409b828d0f5614f4099862f194e06bc066836d0ba6046460a8659023a30343588bb10c4a089c02586d7108a2b7441b810f040e060415c411d82b600ec0b28b0f02d225b40b38a09026e0a343d5853d013a046c0278133194e06bc066836d023230542e981290cda1214026811d04562e2c34782a30b6222c447f877e823b211442e898f023a020a099c167141204dc146853d0f56027408d816912da0594587803b009e056c1d3861105a2305440b8233091e046460c836d026604bc3c480cd0a5a) (ReplayFast.packedGroup 6 0xa407f81670202264c29e816912361eac027866d02b602141c2835d146e02740198a4b0efa23fc458848f0d5e291a019c04f00ea1eac01d8083005203fc080816502ce264c29e8085070a01ec066809d014620cc17b838902d2246c336815b006622ac29c80b5147e038c04d819681c700dc0e940b5806619b40b280b4813b05941d386110b4616842cf8a4b147e290c342825b0e021e22042c165007601d4041802901fe059c08089930a7a05a448d87ab009e19b404288cd013a065c19c822b014617d42d185a1149628fc05ac68d0d8a291a051c9010cda05940ad85ff0efa00cc525409d82d2059448d815b013a17fc244848f147e1a44523409d82ca0272042c0750076020c01480ff02ca059c080899305a605a448d87ab009e056c0438197010a02762d185a114961a6451f40858076059404180290202056c03a87ab01fe05a448d816713260b4c04381970a7a013c33680851496026e3478141148d021e19c822b13f1021603a803b010600a407f816502ce04044c982d30a7a05a448d87ab009e19b40ad833d0efa27e447f8233045622c4523819709121a4451f407b80ea00ec041802901fe05940b3810113260b4c29e816912361eac027866d02b61d0c2e2836100f6292c2d1833d0efa23fc48088b113f21224247822b147e291c348819680f700a41b080830b8a1d0c03a803b01fe05940b3810113260b4c0b4891b0f56013c0ad807b0b4228fc3468699148e065c1198339080d01ee027803b010600a407f810100660d842e2874300ea05940b389930a7a1eac0ad885913e61e52019c16902ca246c244848f147e1a34523402980ea1eac041803b009e19b40b4816502b6266429e82d300f61b84653808501fa169449c81af019a1714014802b091a02d404e88b1071a08ac47f877f032e1a3c28440298106059401d804f00f6329c04280fd035e03342e28169127216943708075133214f43d5815b0052122445888e1010d00a6041803b010a03f40b2804f00f618bc65381af019a17140b489390b4a01d44cc82d30a7a1eac3368b07005202743488681032e0d1401987dd01362ba41a386250df22c2a04ec16502d224e40ad8b1119ea123c051402982ca2c140b489390a7a1eac014809d1581021601d8083133205a449280230109021e38985f6810b059401d804f00f6329c0d780cd010628ec2e38169124a1b8403a899905a614f43d5866d02b602140438a8d01c60e341158a610d221a3c54282f90a11038e0ad899902d224940b28a3b0b8e021c546836d01c6122407a82f11509021e119848f01c5021601d804f00f6329c04189990b46167c2ac85570a122a247268705076a29d404f8d4080f7020c01d807b01fa2664073804f0076020c03d80fd02d224940438a8d091e08cc03a899905a614f43368085025a039418387ec81cf05a40118924810b05a4492848f0466021438388cb13b1021e0b48083007601ec07e89250b8e01d44cc82d30a7a1eac027816502b6047408c8a53021e17fc45883bb0fe223fc0738a610456021c542868d02361424155873d10ba03341b486af14d9039e08e8169124a2664169853d0cda0eb41d3868f0a12228c53a8171052e025c09480e6810f05a4492822b006e021c094c02b0c922a0a08dc11d0cda1a4434682ab0efa1422087c083007601ec07e8169124a01d44cc82d30f56013c0b28489090a2a14543869114c21ab411580cd06da043c07a4119809e00ec04180fd023a05a449285c700ea2664169853d0f5605940ad811b091212145428a870d1a1424094873d023104a607e8169124a056c4cc85c7023a046c2448a850d1a142434882ab005208bc33680f50efa04bc47d87c701c904762d185a10a121a34542411b805208bc071c0e30bfe0eec04240f582d22494336815b0bea122454286910d1a0aac28489f912021df203dc16502d224e401d804f00f633d41158227032e2b6c3488b0709121abc07a407b8106059451d85a502d224e403a803b13320b4c3d5804f0cda056c03d80cd021e03d4244848f090a2c1c5888b090d221a3435881970a122b6c1a2877d06d62f1207ac03b01060594066810f0b8a28ec2d28075133214f43d5804f0cda185c30483ad02b60e9c308839f02ce22c447f87ff0a121e2432d87670db61b6414f80f5016e0aec29380bc821f0e9c308873b0f12338a04ec16502d224e40ad8649013902d6015848d01471ca42ff407b8106059451d85a502d224e403a803b133214f43d5804f0cda056c03d86cb013b0504588407b8076020c02781650bde19b403d86c50d962c4203dc1650b862c242b18a3b0b4a19b41d38611118627343ff85090f12096c35a823080eb020c01d804f0cda05a40b2815b02ce01ec07e85a501fe24e44d78b1300ea192c3238b05060a2c4467a853b0f5a27644658ced11620b1c2e287d7021d01d6041803b00f603f40b280ff1626059c4d781691272013c5608029013a329c0d78075019a338c651409d8076020c03d80ff02ca03f45898617075a1ce203dc083007601ec0b28a8f0202292203dc0830c2e0eb403d8738810700ec0b4809d151624bc041822f0466296c1758129009e0274041803b151605a4497823305d6028c05a82a30456299c3488a9d0b5a12243458683045e296c1138a7307220e540b28a4502ce268c336815b073e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa406087048e2f3bc438b828b1d611c5679f85110552030458d8f408e1b03e412384a32302076c02791b105fa159c5ee47038cce2a8237ec6fd0e061314386800d0026001c38a871d067a0bf431e8ef48e3b131438e8723112a210c39282a5225e45fc316855a8e4b093c17e8f168e4712947a3471d9e0a1b8e1528f1705fa093c42092890dc51c5626286690e291c5e316817f03be39e238ac0190e26144415484a7111a23ac063812d0c7a3a0a389cef10e1239e2386c703098a1bf412380b7057a001c3868f3f067a0bf431e91748e1b004c00684a3016e14a4334870d0a220aa419e84a7111a23ac06380fb14f91c368ae8fc50e1318b42b14703800e3d5c31e8f028dfb001c37e84c50e061c12383c55b09491c167ad863d1e0d1c0e2b48301176e1a0444a8843049e1c061528f048dfb001c7ab85110552030436346fb84d20a8a37bc0071dd51bd61018ab48dcf098c05946e5802e4012371c4710952154c33e46c9800e3c1a363c0071eb11b160068f9e8d6b001c78146b3803e44da357c6690ac51ab620a87550d6d14e6333853888c3199c23046a18c76451a34cc2e906791a568ad8e290e123f0a349c63d24851a3e378869c8d1b18ec856468b82fa05fc0ce8bb48d0f159420d81748d0b0a2c0cf817c8bf31c9438f85f9049d1a0e31e920c8d030aa462746738cb21a8a338c569248919be31e863f20f1195e0f885348c8f09fc0bf4645825a1cba321c241012519066d584a68bff09fc05a45fd83fa02422fdc6cb0ca117e61f5874a8bef18f48f545f5800e3bc22f9c2a90a22271a2f7c6d31b79031606f80c48bdb165401445eb825a041a20cc56708320a7a2e9c56505fe4a5a0e9c39f0c220e9c19781d28b9f159c8d845c78aca115c50045c58cc24a522e1ce3d1f921c248f245b183ba295a207c60d0c0a125c2cb840e867b144419e8b628b5f2edc2adc88f0ab6225223dc47b202116b60ef85348ac315842b845ab8c7a47922d4c1df02fd169633481c28b47080c03f45a18ad610022cfc63d22d116763338fcc8b3718f483e45718cca1c222b7c12d2391158e384856183be30ea2adc823108624122acc8f9210d148e31685228aaf0d2c1484441a55e19ea1d9c441076515560e581b08a7b164408b44898912093a29dc39d03ed14e62c884128a6f1c0c3af4385882a0e14209452f86ee0892296c30123bd148e314915a8a3b072c21345198ace49c2289c4c90951133e20d84ce87ab22e41ea84028a13180c0ac45038a1e22e227dc1cb05fa109c3de927c89f3116c51144d185fe06d2267c5671bbe12962628404891f07340d94485825a1212246c4c5174d01566c680548913041c3fd884080ef09ac03b44858a2a031a231c013002240aa230c591082911268ea910d05fa480a214c3010e5d109e17e81b2880f1e3c07a43eb908623ca1f3c32503810f762878a2287b300140078ea48777188466843b388920a521d7c5d717b50e5e0ea829508ca10421cac60d0b7218621c9c23f048a010a1c8c3750d7d0e3625086548717188430f831704c20ddc0e1438986160d440e04387882a10442ea85b50b2d0e1623781d486db00fc531804486d70d440fb436985be15146d3436586a20c1c1d28351012600fa1b0c53f09f9068e0d1819086bf0b541a5828e86b715946224347851e0b7c05743458936112a1a0c76b0e910cf694084a686730ddc01643378c7e401a189c6130613112c30c4307808a126c01f430586de0a4a0eac42f03a90bee20a8cab0f7d0be6300860309f90bde306861309f90bce2ed815285a712e416984bc85e30df40ac42ed89ba02ca175c16701590b6e11c809285a716cc27e42d185fa06d2167c6cf092e1952166c5b70f090b2e0858598858f085c4db42b983e607ac14942ab949a1bba151c56705fa4a2a14fc56708010a766d580c4851b152c05642718b6616e4209425b8ace100a129c61f07e2190414a85d90d6d08ce233842f082108be28e84b8845b0c9405f422b8c763fc207fc58b01fe1f3c20a42278646097a110c4fb0c1613e2103c1c5008901d60f1807483ab10e414a41d38b2e00a20e7c3010ad24a2a0decbd709e506be6d38faf033315141f04197882e104a0c4c1d9041a06fa0b1c7a70e4505860b1819881030584040415b803227820abc63712e9023e5d2808e82870dc4503414187d20faa09dc6d511a100ce1a68032826f10cc63741358c561c5a099c01b0cad04c632f81bc825f197465a41298c6a17b2093c3f518f104760f08a148237196433941198baa04ea087c6590dcd0406316891681ff199c38a40f5842e266a073c6dd10a103960b38cce81c70ddc42f40cd8cd6104a01bc633006d02d63198bf281470e040ab409d8c621c3204dc3750ead021e2de8770810b19ac0e140838c720f3203dc6cb0c9d01d63348312809f1674300859a808f16dc3c4403b846a089201bc1f102f500ce3ad81b9065900a60b2804f0cda00ec041802901fe040403d80cd010a00cc2f585ef0b86290401b8a4b067a1df447e853902d2059448d86ad024e291a01bc165007601ec06680830052040407f804f010a00cc2b085ef0bd601d40b3899305a605a448d87ab0cda056c0d7865b0e9a096c3128a3f0d2a065c023803719ae109c4af888119860bdc04340858e7606ba019c165007601ec06680750106) (ReplayFast.packedGroup 6 0x1ae436e86d70d2213dc1e847e7838a05a40b283a7076207e4020810d0216105c2a982e90fce05d431e8e3c901f19645fd47ff874e0ec43ff480b8216202620b855305d205d23f4c809101619843f48800901718241d38611073e0cb42c980288bdb18241d38611073e17b23acc60902ca184408685930eb2200a404c165074e0e7c11488d6900f0cc42cc8028900b1b6c401c65b17f520063fe83a707622fec31281f90c7231523ffcc5503f10b2e3048165074e18441cf832d059600a23fec3b1074e07dc3f481728fdb18240b28611021a042c19485928bdb0cac2f647b78c361844615844a83eb07d41dc861b0c222e24003801319091a5e3d186b88d1305a40b287b683eb1f941d383b103f21a2434b869103ea1ff40b882eb0fd91ff60be872d17f51f963f287ec8fcf18f46f747e58fca07c41dc8c550fce1ff40b388db05d602bc3f58177096218923fec3b90fda1fc630b861102ce0bac057828b09e51fb6003801118f91f9e0b283a7073e102433387e68f6f1edc3f6895b00a224ea3f6c16902ca21923f2c7ed074e0ec40fb843b0fc91fb61dc861b0c220fe4225844d03ca1a2434b862507f21fa63f4860902ca0e9c308839f0fd61d6436c832d05951d6630481650c2216542c9875902151fae0b283a7073e00a4086832a8fd318240b283a70c220e7c36d86dd0b261f9e014810d06611f960098da48fbb03ac27480ae8fb31f5c5178bcd05291f5e27384ed05291f561ba83308f9f152c07847cb8b7213da3e3c19d04ea1f1c0be47c98c56194a3dec62d0f791f1e310825c8ef71b741b9877a8f8b152c06e47bd8f7a0f0a3dfc40b0f7b24cc0bf47bb8a921ce2169c52b05a505e60c6817887cf1e1c5ce83e70f151ed62a2854b09710c3e18787b48ce31eec8878671247d1eee3dd924d0ad644423ddc5670aca445a3dcc2390d7909ce1b782be818723ec06182728f5f18e40bd456d8c4e194a26dc1df03750f9e26d8772860b0b5418243bb833e237a19cc2d507ce0ce42b643898c3e0e241dd4441888206c23d6c6d704bd068610781a10321083610d820c878b0f1487290e10aca437a1e2c3c50ad615a48b047ab944a143c8ae436186c21ea22e7c5cf237243c42b591aa8b9f173c2b4856521dd173e2e790f88f531b7425d47a78cd606fa3cbc0f701b91dfe3bf804e8f2b26c466c80be8f2314446ee80c68f131e248ca91990992410a3c4c789170a41223c4c4cb098e46d23bfc5970b6a32f23bec10b0ef70de4130477983ba09e40e0861f02fd1dde36e825c82af1b5c13f825d02ae097a3bac6d5097218d43a647738daa12ea3b8c19f07851dbe0cf86ab03211db623c8a508ecb010424a805f0c3116ee31386cb0d3e1a6c1aa85bb0f111d762d9853f0baa0a523a6c74d079d1d6e52c870e8eaf0cb43aac37302191d4629191748e9f2654218833508291d361e8899509751d161e783cd0a7e275239ac63b22e9167621a83cc877f084c31e8745000e3c942388411082e10542a980070022004c05b84a307721cd407c874d098a12a44458861077e0f8c1f083870b3a18b4778474d884a3d5a39ac02f0e6a18b46c98eb0884b18a421247458c7a00340038e788427198c1098743800e18fc39ec63d1e7d15c617f928a8427001c060863d1dba003400880070e7a11c431e83b9094602dc2b88e791e2e08cc00c8461054a02dc3168e95040627dc5c182ff034a3acc04982131a5115c6238838f197a16d42b887418c5a15822b8cc770c5a04742b8473d8c7e001c009800d01820ee477484710e6b10542088b711cce3b346428587072e0752399c28b11bd1cc60598d27015915c62b884550c0a174630984970a4e0f822e5c5d10f95058e2e58162881f124c207472d8c4228320adc6d902b51cae00c836481ff199c07f408f8c5a023a163c665058d0f9e33483e680f7189c03d41378cba04da119c66304650fc616e81a8872f2f5c0cc80ae851b0a340594385872e161c1c241998a9e06621d4c3f107511ca631e915c8e4b0b7c14747238c7a3f121cbc3850af60e5a38ec59102211c5e10189f6841b083414946e5869a0caa371c7810eb9140e20e8f9e89f3078429a40c18182143c371800d0026001c37284f90a0618b40cf817d02f6098c00b81c5067a3a14787871588b60f72389c63b22c91b960038013001a1b8c06086e50dfa18b40cf817d02f6098c0e2833d0e23001c386c63b1e2d1bf631d8ef08dcb19ac31d87128a073bac511801708b63a0227cc50f0a0618b40cf89e3002e39c427c8e5e8a073bac7338503111e4a3c28c87111ddd1b8e06080070d2b18fc342c63b1e09148e31d917e884f18ec897433d85fa093441e8823084d085624e854107ed0306371801f000e0044009800d0dc63cfc06086291dd21a1475340c1867a144415480c11e8219a410a812d018e23ac44684a7098a148c34a433d9e7a3c3426282fd0679085637284c5067a3d041748669042a3a2a371c0b7048e0af437e86290026001c38a87170dc6144415480c10c7a1c7438688f91dc11c7678386d30fa11b8e0038247016e0af47828007048e0a943718f1705fa2c6c07c84a303b6013c5ee85690ace497a371c0070022004c31480f9016e128c3718ef1097e3ac4145847111f2198c058817d070e0f841718fae8e2f001c0088013001a18a44f687170a22)) (q (ReplayFast.packedGroup 6 0x40465f4023873e0eb4015803903a60e9c1d88031173202641f68cd30a1e013430486170a4a008c1f188db198e059c05680af04c612fc5d3863f111a225465f886310860f5c125801708ae02e44538ca4806300e446d802b03a6000464a8c8b0132013430b8609075a0e7c15d8527193e14441548030807300e40c5403182d229f4018896480470e7c1d683a707622e6404c804d0c2e18242928cd30a1e05a40b28167127e26e40118c768057141c01581f50c36184407c8c3b08a903e607c8507087600ac006800718ed03e6283802b0c22186c1f2844c8057141c30d861101f200ac0b487ff02c100ae015855300520e9c1cf82cb199a171c07d42cb8a0e10ec62382cb1bee236c3fe42cb8056154c01483a7073e091c07dc0fb065503e63db844c80570cec66687f11c2a141c0b4868919fe03e46bb82cb005600fa07cc0f9067633342838099025a1fac69787b706763334283843b1c2e01243f88e15013205a40b283a70c22059c05784e31c361e3464680251002251c2c5876b1c3d1a2600c8e0d002e1a223f8c33b0a0e33343f887b7987600ae3db802a8fe31fc4666480199fe02640b481651aee04b401289408fe305a43f887ffa42636640028c8c8fe3141c21d84a3188e1fc43fecd2f0fd7000c64646e18db605ca351c6d91b79191e36e81728b8f00240058d2f11b63662283c5070b8e001c1f28c768b8f0034283c1690082058619d8ccc82bb05842544099809a141c0ae804d0132141e4008cae884b085c52e4099809a02646aa81690b82353c1f2c7ff187102661fc8099005630ec2e383f9013200ac0b4804d0a0e357c21283e5129a32bc0188a6487cb186c3088451089a196c1f245c7809a32bc21280991a960fe401585071abe186c30881c9039a351c6ad86370cb61e0435183e5089910961fc809902ca171c086809907f2171c0b28553080221dc3e0810b009a141c6af802b1a960e9c1cf82e9065a06cc61d8caf0392351c31b8646813301342838d5f0dc227b402683f90a0e357c3328625084a1b543f680988dc3013428386291abd141e02683ad02d20e9c37087fd100632bc2839213008230ec1478297082e07d447b88c51a9e350c25f81d30b82355c20c8d548a0f01344018caf009a05a42838c3b0fd6353a401c04d1003000464040fb82ca03ec08647fd809a1ff46a782eb0022345a3ffc1f518750b2e2c682ca8f63162c21987b08ffb01341758d17001232bc3fe800f1a8d1ff60b485c10c7205fc909802a8fd7170401547e98db60c9413047e5864a26c205dc24f10824a242b388b9091202ec4ff47598cca2aca344c63f1b7d17b631687e281f716342c880fa8a0f30ec3f28c3886bb00ac61d404d80360d7400e8dc30c7a013227ec4ad01b90d7600d8c4a8677000464642cb82ca04320c5c18b18f9074e0b384e1015d074621987ee8317000465441618aa6043207ec3ed136503ee62180998c12074a026c01d1c5d00e6001800918ed00ae01580170071012e2c9810c807300ac00f802b003600e46288d6080731ff401c88db0056006c02586170c1214ac30d847f0132323c6808e2f1a66388c06f8511114d012e30b802b0072006c304852b0ffa236c0e28611113a013427e863901f6378471087e30096171a07dc7fd0072026646d863b193e000c69f404d80561ff4629827f031a1dda01cc02b003600ac00f82cb038a185c304861b08fe14ac04c81fd0cc200e402680fb0c76358207dc63b193e343c724850f004a231a026c6170c1214ac1cf83ad057605a40b28dfb1a0238bc6f08e211aa2388c1548511134a013204cc39f075a0aec3fe802b0103067c0c8404d942606c41748827005249cc5664035882e05d2015c02b002a141c01a8c491b8500d6283863f1aa200d42e38661009a1b6c400404d9af637840e28dfb054a255a01ac5070c7e354401a8de10ffa07140b2804b1bf60a9461e8a128097059446d8d3302160434174855302ea105c61c800919a500e636c8800805700ac01acdc70a0e30b2015c5ed0a0e182430d847f073e00ec3fe802b187e3402015c1c502d20594015845b1b862a64101882724e600d449a891f007210042a980fd009500e620b8c390072334a01aca99104e49cc101845b02ca059c0e8804d146e02042008417006a30e466940818aa6026469988db0fd5012e0868d7a8057071407d804b0eb234e4604818b06760d7410182011b8631b40b2816703a205ac01586890c7602040b08b2f0c962b1a015c02b190d1d661d383b10eb1012e0b28a710096290207dc1c502d205941d383b112ba24f4494820301f61d6620b8c39023607e207dc1651a720ba407d810b1ad517b65f285078ffa17b41d383b10eb207e428385c718aa18e43f145ed8a0e171c2f686d90cc220023acc5070b8e1ff43ac85ed0fcf1b6440147598ffa141c40285c78c120e9c308839f100d141e3fe83a707621fa428385c703f2203c36e87588b8f07140b4816500320104086810b19f6202468245078fd21ff40e2816902ca0e9c1d8839f009200ec3f38dc71b6e141c0fc804110160432283c39f11b60e9c1d883ad0a0e1824319880f0fc61b7436b87a31baa372c6e787cd0992171a3f3c01d073e012401d87e90c120eb415f89970f461f9c03187fe8fcf18241cf89970f461ff446d86170c2218e43f38659101e) (q (ReplayFast.packedGroup 6 0x9f40e288b30362092c0fe8299010122d600d8883091a1c44003862d0ee2114c437826304fa07140f3833b1d7a22a419e8eb4915718ec7a343a790de0e9a450c01b1d79227e3888883000e227c44d88a11156005c003862d0ee2114c2e28263038a1c9c74b48ab800e005c74748a1802e3a1a44fc883003e1234003889f1156228478d88b38c763c92450c27d114122ae4558770916304b458a47f388021fcc1a048ab91060a0c131848d0e22001c3168453038a079c19d872711520cf42e28ede91530a0c4528081114f0dbc1bc810a914b20241be810a913f0124441848d0e22001c44d8f1f0ee2098c1418453038a079c19d87271ea20cf476c818b0222042c2c480d506fa0202142c883050a227a451c0c11da9227e3b8889f000e3d344518049091a1c444418263050609f4791801f00363cf4764850f01823b6c229808f038a079c0208727082e3d640c581110e3a154c5918f449147001c45180171d250e9e1d3828901f5228e4418285850a0a2c00d84b4913f227c3b848a18cbe039c3bb836f067605e244fc8830e22098c145800704fa3c8c3168453038a17143938f58891b007c388801b091a220c003800d0c5a1dc4229826304fa071473587270b8a39ea393c2ff05811236003800d1cc639bc0d588831ce6226c735877108a6067c131828b051239dc24684c51116225445688430dda092c393829900f609240c8489b84fa1dc2388c007001a1c4444d801f1cdd226e003800d0e22222631d8e788e2322640038711003e3c32441c883000e0044758863b111122660ef84529113007c75348818cb22202441c011000e3a7c31e8eb0910318cc501843b03e22e8423b882b0d3d1f1e0d2817a8f231e44008800d000e39823c8c7911d4a00047b647918012000c73642bb85760e6414846e98dd23cb4001906a8dd300440038eaa8cbf0abc3e3434385521e42158c2b104ee0962013c54f0a96184c305802680d3197c034430586960c12061c5d709220582053c6e90686029c061454d83ae2dfc07d42eb8a9a1ce216bc36f02fe05f416b82ea90ff199c1ae83c10b0a104a43ec399074a08921d8c4e1253a188c310841307620f3a117c4d7045d21ae096850f0e5d1c3e2f085e519110ec61e084bb096e188c1d842e78dae18d438781290162097417380cf1f5d21a611b81a907360892433c2d5010a257c5bd802c90cb0ad418b825890c716c40be817f047603ea430c9ef041a297242fc3cd079e12441f2485d821a206c088485b8222006440d810c90b3127c1f048578d760dfc35b4855874a0eac14748538b22293a428c08b0081213e21f8044909b15dc5b0436986d202ba2a2c545015d212e2c584ba8a6f188430f82510a6d21262eb84af07960f44249862108fe12e42b98168908b097c63f802c844f1b6c4cb8339044d20fe11c8ba281ab0354516483785c606a23dfc0150aa1120e2418b8e8e9f1d3c3df901a869f1e1c1aa834e86ff0dfc3d1483589b20f4426c8621097520ce1a680fb063e07e2418c6d509c612e23dcc2450f7120be1fa89b28aa30b9c2a88da690370dcc0ac48178b72125c0b0409989360262405c55105ce1ce2404c34b06e203ea403d277112223bc12684a90dd21d22402c6cb0999200e1ac8631025e059c0e8480189a605823ffc61f15711ff633187f1886a0a4a3f6c4d30a9e1ed431083ce87af137c1eb47eb800e003473345fb8c4e17ea3ecc74b036a1e3c0fe87cc8faf124c0b047bf85522a6a3ded18d0c7646123dbc63d1e491dd677b8f0304d23b82380c2a90e011d76782863b1df51d3e15282a72041143685290ad0a1a42a23a6c2fd05fe4472235c46b02c11d161d283ab05211a2e16f8a1e8d1313840ab461b8b1e2b2a30bc5db0bc20e82308c32304c11826188810a8b8f0c0c41445959dae3d0c7878eeb1e8a13ec78e426d8b2a3c8c1368ea28b2b09a41338eae8a671244285c3f307990ebe25c83af0979141e877863d223114168b4863d225113ae05680af04c612fc4e3444d88b6272a0abc44d0971008e0118156889b008c3a6420d804608321fdc0230e890f9601187d687c7008c3ec42fb80460bea1ebc0230ee90ce60118338876f008c3ae430580460c121d9c0230f7d0ec6011874e875b008c3de43a980460ea21c2c02307090e9e011868a873f008c1d940ff804603fa0eac02303a9094e01182528573008c15c435d804613aa19dc023176907a601181e8823b008c08e420b8046082a19ac02313290cce0118b9285d7008c49941438046050a165c02314390a560118ad48283008c0a0429380462b4a016c023005907d6011853283a7008c282418b80460eda0b4c0230669059e011833282cb008c1fd416180460a5207dc023052503e62628de88173008c07c80b91bb103e6215841081731d7420a4099807a32ea026c7af0c5a020c34886508073116c1ff403184c63e3a015c4330cba1a6a014c5650801008e01c8023013230ec018802b02d2170430483ad074e18440b381d3009a165401481b905d602bc278828f04aa2aca04cc031004600ac61c8447188d013601581d30fd900e60188039190a003c63e403980620eb41d383b1073e0014001850a8063008c01581690b82484c1ae4023804600c40058001190900c60118cb9000a31da011c02b007200c401181290c2e0eb467287390c7a) (ReplayFast.packedGroup 6 0x11c4331862d0c4a23b438b86df12b60e1c1f086490e66220a4adc5790cc611c41298411077216d438b849908aa24341c24923a1a6498c80991b3243617448f448ed8cc615e423884110b6a1c5c24c88ed02c224360cc80af110523b638b84710af217541f0864917aa220a3e8c4710cc610442da801d0dd2031400c859710320bc44764717818a11c433186bb0d6e256c1bf44378afe248a216c437085a05822bcc5790dd311c4331841108e21ba41f0867d0afe0ea2374c0c508e2198c28f851b0cfa243424c885688931124374830305fe4402374c9e721f515e61ae85788ba30bfc38b4579803e25b2138c63d246d031623882050b0a198c20880c509fe25a2062c4710cc610444bc87d1018a000c0048e79086a220c79940c58fa2220c062897908e208142bc8585003a03fc33184110ba20584138801f0dd22f3431c863d001e4232374c01d00063afa062cb1b12f200444bc8471040a03fc2a984610032007c3e8835d12fa1ba415684ab111a23ac0628f311da63a24264864092fb000c77c497988e208142c28663082225e44b48471040a007407f8553003e1f44230801909fe0d74821901d20d63f4c814906d095604b41568b0292f718f484049798fa2220a4bac82b0d7525ce4b9800b00023b9a4b9cf8b000a39b24b8d0c30c7a428a4b7d0010c7a3fa24b6d2370c7a46524b0c9611ded1bd600380130c9a39fc75a8ecb1d6e1bd413e8ebc92d7001c788496987520f824b3c013000e3bb24b1d1c51ff2080c8c149619d723bfc0608ece8fa311c43e8801d035e09c405741af85be06ba4aec7c701f509c62388bd70cc609c23e8c4710cc602cc5eb827181fe02e41388b1b09e5094e238862702362014365895b06fe094c3e8495b88e2176433e435d87da18ac1ae83ce8e4309240fc823f0d750d7633184710171066e0cd819d01f5074621981d1025e0f444f2835d09ed17e62b282ff0bf21c82416c3eb049d1c8617f8565105a1c8447447ad85021eb23e2c53f0f89219e1e787cb079914de0bd817d038a098c393437b8c3e1b6c18d89b1017e0dec29b8ba886bf0d7c4334957847e1ae2391c9570c7e1c8a4abcfa90c763e7a4aac63b1f51254e2a4889c8deb0a9c37a42e785020b9a4a8c27b19a9253e096850f018d24b6134892c908b188430f838b1089253616e88089297078c4d5448b807a122a4a4c2df0059251e16c8da68c0f19643138606928b10ec5d5494383f62eac23b8cb1043a1ecc52e8941813201b249ec62105b20b7c12e4035807e01040e28034927702141c782e90aa617aa320c12d0c8111d623a81609273000c7704937886a2eaa49ac47302c124ce002800b1cd524c649892210ad64842498c5670ad24862497c4350a7124b60e587268fc31f845b1492b85fa17aa494c55303f5249e0028ebe8a4b0a9429249258c7a4542345c417083103de31c80f70d160a0c7d783ce86d30da405949238ae60582490c6d10c9d127611a8239007d0aae17f876b05550fde329849d07ed247627089b2914b216c08685e51bb11d6e1ce88a4869313a43ad40d981b21dda15dc2d50575029e1a480a68a9b07742a647ab816e1eaa2ddc6590b7523ce48e8f8e85cf13c4173477d86321df21d9c6390765212e47980c28fd71b64425477980261faa299c62b0a6500ae318802a8edb19843b6430b86161de2061c5b50185205e2a38816831319940c446ad802e259a129c6630d5908261f7825280d30824034491f893e190a48ec63913a62ecc339479781f60cec0d287ae81b3005444e80d90f2d1496154919a876f14941db491b8cd630c248cc63b2335245e31f91cc922b18fc489c63d23b917762ee85df0d7d151629f85448f0317742ef86b68e2f0a9438b470b8f021c2a28ac3990a7514362868515234e143c8db45158a2214548d049118c7e3a2a0d6c1d303590cae1b8887d0655243e1b8802c921b16d42ea8160920f43b431d90f685570aac126490189c21b740ab48d191a223fe2c181608fcb1754295860b0b3108b63f28339045921161918819108a070247ec57709ba12da47dc30d02150da61b484b8881b199c2c5840c91ef09a4155927c83a310cc318899f03a104de318843306b204dc249c3d1079a124c1f241438c6627a40a18bfc91eb106c07c464d800e3ae2231c4631692448a09ac44502c204d42a4882e88df0c8c12c446587da18ac326854901f90506237846507ca217c0a083d081e71e0407948f38c06182c5f648e386f203ea19ac3350baa10fc1fd45258c0a184c29248e18c5a171246ec42b02c121fe3338c310b3a4a34249887e84df2f6413e82d704dd236e329824303511b8e369865b0dc50d7609b835d08d20d6246cc62b0d110c3e13d830e91a312f425d88cd8a3e13640b048cb8c7209f416b825c91931dac45848c781a6125c22848c587360e8c13b832c91871b6434448c18bc2206a45ed28d086a187c20848bb879e22e631084b8916b1d9420848a9886a104a235c47908d5190628886411631228e2dc8160913f0a0460145718aca15c2388ca2103210f562b3927325120f5237ec365051d12360968ac4850b004c1428007003e1bf477442859106001c246889f116a0a1400f862d0ee2114c437827d03ce0cec78d88a911450a1644f88b5050a13145d388951086223c41187111106001c3b8845304c6)))) (q (q (ReplayFast.packedGroup 6 0x4a422086c106c526de00281f5067218f479f801d122226da4e0c3f30c3126fe92588c320f126f600e90ce93771b6446c49b99ea6027473c49b7800a3c5a488c329122201aa460c58f177208a408880d7118126d625f80ae936718fc91847b7936600143db49118222244408549b3933e2692488c58905e11a2e08585891459190605980ad088e32da1ecc63d1d2907d631f864103ea004c00286d911b2165a0fac96f0c82004c007800507b23a9c0d6c6d90c560fb40fa84df09a60d8c0d6849916a5190600286411d1e1904002896f1d1a244400980050d163a22320c005130e18fc320875f0d1626924d6c20d199603ea3afc0050e7916de3af85b70f191a2e5a9868b01f91906002801312de190479549a98c7a3d1a320cf3701fa00747a384bf0c823b0a4d3d27304b5269600280130b2d268e31e9234933f18ac3f1468b897e1a2a4cec4bf01f9266e3658362933340cc0089148932b199c0b34943802a250a4c9c0051d1526460008f2892df18fc4b7498f81361ae24b7c96f0c7a02f48ae498b91da399c0018f64931300047ca40b98c5602e407e49878c7a3d3a4c1c01307b1260631d920082db05b412649718bbe2da24b7c63f12dd050631e91d28173050405c496f817a0014005801312de39bc49b8f2892df004c0e8866702ce25a20e8c005001639ba0b3c4351862104c3158167079904de09b81d092d318f491849678c7a492a10ec21d14b924d60098934914719a455943878a222fc219cc8a306720e1a49fc4470c0d0ce649f8338870f0e1c871495b8a1e1132473c8e7221524fe31d80051da924d60028ed2921b1b542e648e78c76442243ac8750805228e00f88a291bb06cc468cc01068123360c480fa8fd3111c4e9438983120e241c580fa864b0c943f448a391463b3c451800521b11b0e31586c2917726cc09285fb09ce2d3a45cc41716a50d8e630836308ca2d3a451c8a30c7a0e1e0028edc83eb0e1c0fa48a38c7a438a19cc63b21b90c9636d83250672097a43dc063161a046a432c65910f51f0e145853509e21f0a431c27d10ca218a41fc3a30969085613e88348203067c32782150201141e283883f221d21fe32f8081121e114a283c01f0a0d20fe31d9118906b1ddc16b80be9003124445142a7854e0a9486847f98c7641123ebd21723ca174492f47d1873a0e94196478b86960cb23bfc63b1d951b0e2b283ed079a03f420b84bf080220543cc40f18f6a03c21e4c1f10c0d07860f088f284330864361416988ce24d209dc63509be04ec0b483c888eb0c0412640478ef613840b483ca805718c432e802b025e011c34f446988d211d21aac69f0d36011e1aa80468ef7138445c83d089ef180430184f68e8b09ac155473f8ae620d2397ccbd02ce03321d7c6230d7506b626c88cd035a23441d783e08e43187c1e647178c72278a382c4e111751bd62dc88008a5b16d42dc84b682ab01b400a877b02a90b6e24d82da86a7134c21b4087810e1e2c1a98f8e88e311c48e3852d21f911c637a84710606483a37ad10305fe445a2fec7450b930d440fc44158c4610522bcc4e1096d155e7c789ef0aad11c618082fd23bd115611d88e6877f058431583be881b10fc04143bf89b228ba1d4c60d0c2613dc1c3c3e9079d084e10984d9081a1f5c1e642538c6a21fa109c43111b9066618180910ff217aa062c6d5024502f600e8253033202f4238838f003e03142bc83870fa2003400383a90e8239ac1098e688753004c0038ee104263b921c3c0bd08e20e3c65e85b5018a0ee430284550e82007c009800706bb3b84156c63d1de106660628199001a001c7314199817a03143a08013000e3ada05ec663003e031405e8579000e3aec1df8ef4818b15e425180c508e2198c0cc82ad1862256a156c2ad017a11c4785819921f600647fa90b1025a15e406284a30cc619f41c382f30e2e474c4158511004a24fa156c1990af2128c06284710cc6006400f8cbd071e1dfc1c382f30bb20f8439086bf140630c441f8b5f12de25c43a082ad06ba001401290db025a24fa1aec7410a2200148a842ad9da63cd409682ad0a223cca156c72f166e1cfc59c419988e2198c33e84110af60d740cc825308aa126438b40bd875202f4156819988e2198c1c28bd7033202bc00f8c310b92000c5ae45c99df2165e31e8f328a5f3f4c0018e88855b11c4331838517ae243205ec4710cc60ea433e801f186217240d585790946031400c82f3070e165c1f085d90d7e1adc3688649107e14bc112839b06e23ebc15680bd000e1c1205ec6f5000e02f428885fd0c7a3b3a05ecedd1d2a0c0c09680bc8deb004c00388831d6e1bd41e142ad92ce25c44b48fdd221643ac7698511055a25e6012896492d30c0c2fe80bd0a2204b48004967a47a18f48ce43a988e219f42bc84a3018a11c433183a912b70e1c390c35d0e4123b6004800b00023a721d4c579094611c433185870af610441ae8253075211541f086130a4d23a631e9000835f02cc0d780ae8bfb15a42fe47218af2128c06284710cc60f84207867d082216d412984548bfb0c0c5e388e9111e1e3c41185fd0d7d15e623885790cf91ba60bd89cf0e4118a6130834b04b915e62bc86e9077211c4331801d082216d44768bd709e618a408c87170c4a0f8437c864902fa259a476c5790dd2259c06285790dd2) (q (ReplayFast.packedGroup 6 0x1b0c7ad45978c7a146e28d801f0a3f0014782451b800a146a0e4c1c90581146e24483fb003e007475c800f1d3e091c1f680fd025212fc3ba85f28913004c2cb89f687f70fec02984890b3d0fee02983fb091312240028053130d12260028053003e3bfa211c0011f4510362f7878887f7007c89443e98c7a49921bfc2a909110d3e009800d1f09014e00c805285ef072c03e426782360dfc40240b79472099c51d4053817a014c05b9011016e014c1f440b787f602dc314801d00a6434205bc51b05ee18b402980b7042a220c4d140b7816e146c20682f7003e18b4029851f057a186c3e986650ac21b5408e844f0c52497c90b8fc924ba496c152876b08460d3a314c63d0a35186e31e87d68a3f146c02989a28a37014c00f919308f7001c77e440d91c20bda1f7c28301f50fa600f863d1fd90bde1fd82f6871318f423d437b8c7a02f41aec0051e8d0bde02980bd05ee1bdc8a542f780a602f4156c013000a3caa14ec2eb0c9d06b631e916480a70fec02981ad055a08243c8422d87d21032029c3fb00a506be001901883330974314829707360cc2029c1af144a014c3a08a2a80a706bc0d6852f07f22894011801d145a007c0298a3114521b744078203033228d44e383ef113a146c17b861880a728a451286dd101e28b444187e30c3608b41bd8a3514561e54096820305d24a644108d8d00a618f449341af835a06bc104c62d042906be00f81ad003a185436e835d035e19943e98389127a09dc12e80b109ae11ac104851f0f4a058436786b6841311ac10483a0835f007c56181af002627b20d7c1ad003e270c00e835d1586185436e892511d228741018199067206bc3be836907421e5426b85530b060ba4235829d10b200d21aec35d158506be00e81ae93db18f42fa43d987b23a8c002902e87b3003c4f641ad87b2289c1fc81ac93173d9c0008e9e91db262c4768005001e398251dc26b225928e68158269209928de891800b1f39289e51388e107b1289e1ec835d13ed249e0128f32924b249c513435d86ba07d4492435d8026001c142835c946b220c7698003205128ce4418f190006417a518c8831e6a000c8374a2d91063afc001901c9457220c785800320a528a64418ef90006410a512c98316e128768a980051e6928665028ef900023e721ecc01d07b122ee45d8013000e3b92474cf0b000a44d245dd13f000a3c621ecc3fb1176007c50b88e9000e0f6250bce83000e3fa24e1ca1713863a0250bc005000e3f8250aca151d02003c73e4a15800a000c7e749b7936e3a040008f5c917722ec50a83fb0c7a430c0038eca942b22ec1fd801f0c9b193485149f99d7200047bc48bb87f627e445d863d240227f60038f2493f322ec1fd801f1dee001c8c148bb917627e41fd8a11000e27f2508c63d1eb527e645d82a513f217442448a1107f60fe450b863d1dba285478b4a17800e18f48e9910b142b050c0ef89c7008a0d1401f4a1191760fec507c63d141b2834799800d1cf1283600080071f79282e78380011f5522ee1fd88ba9413282473c80091d61282600080031ee922ee45d8a09003e4672504c007050a3c1a502c007140928068cd800d1f5122ee4fc88bb14023ccc1428f049403001c00f919a91770aa42448a01141a282c1fc828511060af47678615035e282441881f113ae3c0c780851b117528365028a0b803e3be2502c00d050a39a2500c00700062804502801f208528161fc8a0505fe284c0e28a09003e43aa504c1af008a00fc28d849b140f190c01b4a05803e45cc0c481df06d928060038001003e3e724ffcef1000640ea2fac5f522a127e61fd82ac833315ac0cc42ad93ee0ab44fc49fd8c7a48f24fcc9250b2f00142cb42ad93ee001c00982ac891304b4180848893ef27d400f8aa7224512262b5848893eb007c00380131dc127ce31c88c29177106c3b58bea81cf085436e827d01ce09741b782bf127a02b21a7c34f17d50f0e14183c287bf426c45d9098835f147c42d83df023206ba296c4e30165146e29689f287df146c28f83ee93e7112c24b849107c125ce31c85c48063210441382ff036609340e28030929b0074851494788ae240a45dc0e1211d082610483e08aaf18e42ab421389a6084a3adc12911751cbe39783cc805710cc01545bd87361d6a09bc631026d14be441852e810f16f404342198b1a086239fc4310e7d1de63bc8972895b033c4a340f38cb603ca1dbc4ad076d215e2a789f48deb08dc4a641f582d607d209ac43f02690fee1fd83d706c50fee1f6862b0d9e1bd428f83fa8deb37645a984790dea03f21f7c46b02c20fbc3678856917322e42d047ff8ffe1ae214ec29d02c1215e3ff88568613181418449c78c020a762bb885c8143144405089c7094e027c14e49ed80063b924f3c2871f5d2786405807a93bb003c0028ea893b7001479b49d98c7a3c5a0fac1f50c7e001431e80191e7d27563be82b9139b2cd407d49b98b12053408649a58d023cfa3dbc63f0d0507d60fa8339000a26944608e8f0c7e1eda452c09d088e27023dbc1f506721edc0078005134a26e44e68e7d1d160fb45a980fd003a04a421f84bf1cfe3a4c1f282a504d216244e384ff1149273600289c380263a224dcc9a5136f00140058e5e934b18fc00289a5136e080c31e8f3f16a6105c1f68005001e002c4dc8eb10396) (ReplayFast.packedGroup 6 0x2046002800b11da294c461816d1cf51c0e73b8eaf09c21fa22cac0050c763d5c27d8f5286bf0bf400280130b3a0d7c2ca8a49055a3cc4523927c8b2b111c4e984bf0b2a1bee31d8f4e8b2b18ec7a386fb1ead0d7e1af85950d673d2c38a801b1d8d167600d881086bf19b427d851d0b2a3d34413845b134d0656002800f0016004c1a382fd06be167426f898310620ed427f855300363afc4a3819489bf1bdc26f8e608b3b0d7c17e80130e062494207c6350b9a10d42ce840f0c311736002800b11110d7e002800f0016004c1e9835f120613ec35987791e5e10ec2e649039e6239dc7578429086a30c4270884908250d7e48182fd000a002c009835f0d6624965248a1d10d61c32359c00500161aca1afc66306bd240e33380050016004c1af82fd000a002c00986b30ef23cc4797811724fa154c42087fb12561c3600d89248d67200c2168e748b9b08cc30c435f89f61acc7984347800a1c32136c6630b9904e6034800502720f2a0b7c66b02cd04e6002801300d2119c09c816f0dee1384163834724f505be034835f067200140098139003605bc4928f2b0e2a3cb20b7c01b02de199410b82c704da070a408c005001624d4731416f800a240c3bf8665000a085c21281c3038a0ba493e883b107223ac408848502de064c0c88299129e3d3a49aca510e2a294a481cf4d1d921c547a2435f8cd60014005813906be24d40b38e6486bf0014009806906be119e31d8f3286bf0014005801b00d20d7c2788635251a22221afc46706be240a233c66b02ce398a1afc66b042e10940e181c505d249f442088390ff6204449d816f08ce11cc0c983e501660d7c0c849038cd61ace0b38e768853187c311868884db006c09484f116520cbc1cd8faf015d04e600d8069001e001450a89831d323a6c33286ad042e070c174813907ae3abc93e883b11d6121452a4139942a003c0028e99025a260c03483d3149a143c2148eb3165204e4136852915e10f2e31d8e9482db116c481406982da007c359915f22823ba4034913705fe006c0038001131245247c686fd085a279c8ab915514e20f2c1b68407904e2de2034c16d003e3ba40349157000e00044c491490dfa3e32034c16d003e1acc77489df22aa101c00d915f0aca001c000898922923e341e5806913ce23c48ac915b06820ba4356810a880f05b4359801f22be277c8aa91411fc64374180856b0036424c09685eb23921fec22b88f1080e1d2a4efc16d003e3ba44fb891b13bd29b6771800722691d563aa811094cb04341b98a3c8e4b02bc39280b2932700047d9416d803e05b44c949e789e204a405989e7015d05b60b6801f14b2074437e8b2093b7138494e862107a1269636a84e306d11bf61eb86fc840f105c1034043923e010a0b6c01f16b229b400f8a65134a003c4ed800516423c3475382ff00360f2c413884102da06ca1e5c56524e64a242008799082e12fc05980af07960b7c7d74a6d8d66007c53641c985fe07224d2c6b3003e29b453e8665042e070c00d82e9000a3ce47608565134929f600f8a6513b501a603481e506d929e6331890c89bf18d426f928c94ef07dc1b64a65803e29942168b2094eb29c41b68a7383ee0dac41f4a718756215425a491b886a1d9448d4a6d800a3d02535c58d0d5a0432533c0011e81297e0058fc68d67007c53386b313ee3ba445289de944f010424f86188d67299c00f86b314be289c8aa4a6794ca1acc52f801f1642276c45280051e76038479f4a65803e074252fc01f14be27dc4ca8a639f1a00047744a618026002c7dc4a5f803e2c843338a60937710cc29c4993800a3c6a359c6b3003e3c6c00291409147004c4dd46b393261acc00f88a313ef0a148a448a3803e27dc8ab86d9114527de00f89f722aa006c849821700d6169486e82e90ace1a048ae49f7803e3f8c07f885322ae437477489f70aa6006c849812d068645724c9c01f1326296600780051d4d26ee00790669327007c4c980051e19264e00f8a591376264c00d866914be29860b381d094bf276c0028f391d82244419c8567025a0d0c79f4a5b8b22118408685e510b9296600f8b20937726ec0298b2094ab003c0028eb08fb315ac3ec43bf824e0efa529c00b000a39c2524c01314911c2e143870a94a3002c0028e72949f000c79c4a4d801e00147554a4b839619fa524c0051e59251e1548f32840b16141024629888e18a23fbcbb70fee01f23ecc9470fb1291e1ea8840948b18ec7da4a438c76474a520c7ab139528fe0a68592947b0cb41a5883e947718ec82d4a398c7642d214ec29d0ca11a7e31981e90d3d289e8ae80e122b127de066843513bf00047c64989a066000c774498787d62b423bac7751de51bf627086fd24f506be0d78eb6927324e4815450b887e142a242c2a90909249e30586030b25238631d8fe490b31ea44ef83a084331634639810d0e1e035c0ea8218876f0edc29585e102191f5e4c48ef08f4b00fc02d810a8dfb02bc16f86fc8f13201c4394775800640f2102c46904091c8648e83b1824e0fcc21b83b08def18d436a86888c5313c44e9461b89c2274a2cbc63b22d106660cc8260885b10d43b285c10c3230c424f8720827710cc39f813a86b31b743da84d704ee02c209dc13b06b1104632e8469085a104228dc4450c3112262cb851b09120fec00281f50b3f))) (q (ReplayFast.packedGroup 6 0x6be22681d107da18ac00e8b5301fa219c20b84bf17ae115c1ff88731122129c4ff8511035d113622683df12de119e07e84ed16a60fb43ad83630d9e1142226c3df088700745a980fd082e12fc221891108320ce2221cb53088a03f4273843f02c212fc20b80510cc211ac3cd876d1bb21afc36884190baa089419c832102210f7e19f83df0e51103e468929887bf27b41ef863d0d8645ba1fac44309da0f421efc33f0c7a457405e916487bb1a3c03d43d98622252a1e5c5d910090f162158431070f0f94417816080571b2c01543478cd226b219fc05100d1074602881a380a601a4394912480d318fc213405183a2068c0e8806900a20cfc36e88d900a6262219fc1d100d2014436e863b11b227fa163d09700a6424a0e8c05103a20a148a841d18c76014400f89f6834701440d18fe5003e18ec7f141a380a2007c0d1859722ad068e00f805100d2068c8ae81d122ca116c4cf916f14820cfa0e8c051085a1f5a0d1c01f03a218ec0288069133e457c8aa856503463ba431587ab1646000420b8f8d13820f320e8c051003e10b431d8a628347006c31d909280a3068c37b81a300d207440284257802623a20e8c6dd0c76236452a41a380d2014436e8053001e0014590805311b23a9a0d0c2b3055e063449080fa80a3004c02840c78606095a028c00500a2031c23340f5834203ea063c051000a1bec00283cb018e01a4002899f0c763d1c7ad845b1396143c1a340c7800a002c3034051803e2c8400281d11e7203d479f842d1e6e01a431587e31e823c34745801b1d82229428883871e76068c4e5888d111e0a644758823018e01442aa42578a22191207ac0f500d1093e2ed8158834701a40d0836d03ee0d341a882588273176c2c940f5842e19943ac82c703860c5c12b81a1034501a603481390d4201a409c88e100d204e407a824e867f006c84d424f8c7617d2100c2fd0dce093207ac13907b203d403486fd0c7627fa0b1c6630b1a2634239885c81eb0f641ee8163085a006c09c8eed000640dc24280690272458422d82170cca006c0e1909701ea0ba419c83c50add058e00d813907ba0f7c1ec83f500d2103c001853908b6113484e8d45211e272c2b282ff0ba6100c43a820110e621dc93b87c1049e09340d9833f02c5113622d850f0e2a11344c283390eea154c53281108a7304e481a84858b2a1ab21fac0690272006c20780030c76121422d916f07ea426a242c665042e070c174801b22ce425481a886b01ea0ce21efc42d07b10f7629c801b00d20f6409c83dd0c7616544ff43dd87ba01a41ec899502721c4c1ef806902722ca41ec899507ba1c4c22d850f0c7627fc51189850672154c0888a71062a29da1eec06907b2265409c897f042e006c19c85a505d2121422d863b07ba426a242d165212a1f84242453980d204e42cb440f9de63bac4ad8eb687b301a409c863b0fad084e175865082db13642c589c912e2084a09cc139000a0f6474389b7142a270c37e842d1d1a006c4f385951d261acc07a816d1d090f6600280690a7222ec1ec8933085a1bf400d8f1d1e3e165422d86b3081d14e60028013027201a429c859d0ef2260c00d88c1143a26945388f3106da09a40e287271e16079453581e31e5e3cac392876b08b612fc37788f711a60ba49398acd0221167629c80690b9a1bf42ce453980d214e437bc0050026119a29cc539000a003c03485cd0036165431d8eb08a7301a42e6853907f204e4034801b0d661bdc07a86ad93ce29d207ac6ad058e279c08687250b66164c2ec85d701e91bde002800f149a3acc4ad8e988d6704e400d8b2912fe29d4002800f1d5a3a840708a548b2b111c04e862914e22e8c02045398a72200c4528a528a73001409c80690b2a14e435989dd1e863c3c7a4801b13ce24b47a246b3800a002c0348607885a22222cec63b14a914e600288ab000a002c29c843511111656002800b0c7639e448d8f4682df111c0b7451d8dbe05ca26fc6cb0cb2181c34e881d107e1fd2207cf271d7a0fd628789ca87ab1b7c3ac41a3834603ea0cbc553032e292a1afc3f510bd0d1e00d8eca84a7090401f416f8b76274a0b6ce91125a3a5a09cc069027222ec1ec8933000a3a1c768816d0c6a1bdc2788f1f251a094c78e416d827200147688e87117624cc1ec80691e4605bc784816d1e3a094c78f84e10fd23c840e58b571e4e15ac156c30311b905b61e9843502da0ab478f84e113b6212445e42ad90063c840b386671e4e0c0c2b488dc82df3b4474383d9117601a40b78f1d08b60ab421488a1025a085c0e182e92392154c2b5929d0db23c9a156cf1d1d0e3c7c129c71511410656219861a82db072c4018f20827301a409c8005067205b44db8a1513863a140ca8e8d04a63a4c31486f71d223a3c28e83d5104d094e17e84fb24fa3a4442087e907aa13847474195938626dc002800f0016200c74884fb1d26137c129840e82db004c09c8069032a0d1c17e816d06be0f5c4c182ad076a116c2a991c9025a1c321afc00500260d7c52482ad00361c5475f435f8b3a0014007835f0c523aa4526871500361dfa1afc00506be116c359863505fa072c28e8d39104e105c93983d104b613c4526435f800a22aa0b6c0050026119c1af82fd000a003c00585950c621c0c93e884124e6204422389d309c23aa40b685c51d65) (q (ReplayFast.packedGroup 6 0x2c391416f85ce266a071c2e702dd009e15b816b004e038a0e4c26903910ade15b8597059b18fc3af4273800a3cfa12fc25d04e6097a15bc2b70cc602e215bc18101fa13b427383ed02522d4c00c82a107560e8c0fb8363093220ac01f845085430fb431583630e72236a0b2c1650ca2061428e4187887a0fcc3f7416582ca061609487330c961f0a0b2c51d078618e413e817f03de07a415a825906e217343ea806282bb0f1404182c907e60f92071c0e30c7a18fc92740e3817a038a09fc27d027d047e31e91f481c706041f6812913360f841f6812916a6006431c827d0a0a0d8c348817e812b0ef4318811b00c611f4299835f02c9016600a81ac804f01642cb866d0532009c0c3866d0532009c08f866d0532006431f818502ba0f0c00a866d090e0a8400c82990c721dac15b90b3054a07ec49b8663175611dc16686e908560f140d280950b0e176c03681db08e2038c5ef42b7802a006417f82b7054a2b4441e887112520d0215bcec1000224dc7bd42a180323c6c49b8992830b18fc00c8f41126e19e20aecf3d000224dc7e1413f9196097a08fc1810cda18f431f8505200d02ee0bf840b08aa044203fc2ff091d009e013815d065e006431c863f1e72158403f4027890619b431c815d0b621e1c1e180270176047c197820b0c7e0a8402786710c7e06143b58f3d0ac204fa0c2c181178206145fb82b706de32c2150c3c30c7216c4150432f82ba047c19b40bb803a174a013c3c3090618e40ae85b10abe047c31f90cd2012491490782a50ac232c41508fc705d20cbc1b7804f0ce2445c21080bb17d2009c6d3411f878618e42d880fd09ce13b408f455f803a169a241c15d038f18e42d8827d02fe075c20580ef01f60c5c12c837704be188c0e1415d8bc216740ae86510c8a18fc91f924923b2481c864876b05fe00c4152927315a2284c41c883d038e4ab44568871177a1d241ff86770abe120a0aec5e10b3a194433f863f0b4a3fdc8ed91c723ae42cc3b58565054a0574238882d0e9105760ae86071e1916962ce85e10ca219fc31f85f50d0619c4238868f240a49042d290c68d1f1a3c287908b0b4a444a347d20b22060d0454988f08d070f0c3418f37240a431c152800102ba3efa341c5650d0600c4345d2732512100453787988d07482c25a826301ee26d41ad467f8b3a1784328863f219a402492291df241e0a9428791171e82057433cc0011f8d05761e184b504c60a2407b824b0f2e02bc420814b097e4a240ae46518786121a322c63f2499181e0008fac8beb18e40c090031fee40147458ffb0aca1dac17f8879000212fc29b8f610a720b0c05945e18b3a174e00a83378c7a0cda2e6c27d06320eb22d3c0150c7e40222d2c2a5130e0d022cec66d0302006428245978aba16560c0863d00d245722aec0190359146e0c28ad080b301240d6866d03020a64282851b030219b402480590a0b02f4282451b87aa18e41e188630041016602c89148a0b0a641e1863901fa2d4c00e836309da1264228836707c2121e13e84b488bf18fc920436793c6077c28d42a1841a199443081c30527075c0c9c31d01f5061e1e186390b620834332829505960f142a684730d7d059e31c8560823f1994106846b10c2153435f4059823e06ac336818102ce0a640c38193052618f402c429989e204a439986a5051604f632580870279064e0b381ab0cda06040c3863d0c7e49520c3c0bd07c1059e08f8203035618e4024866d04fa008c5ea817f0326071431e81b11042204c0c3829904ba096431182e908aa0eb40b3831924be497492b85070ad2103a02cc63f00b248fc3fe8f3900ff00047e0405984060bfc0da882524ee174431c824d00fe098c150817f038a01649208f3d0ffa04fe0008fc280b3080c0da882511de207c95688211b1a1dac20787470cfe19e42ae856923c6121c484890b110e203422f813f00b10a4e31f8203240a482c3b587fd0cc63ecc0e68367103e4ab433f84170525047e282863f07f206ac336818107c2259c31f8505030219b40d583f907c215bc10180970aca165431e82ff006238c4716840f24e64a2408f45958c7e14140c0866d03560fe41f086828adf18f492a453982f6146e0d2836c8a1f18e45ba45058c7e080c31c827d02fe102c0e281930c7a06c441088271026061c14c825924e609f41d683190a0a499492588b922351416549911d0d8644521f0c3c30c720fb407e8b53003a04a427384ed1b4e0af436f83630e72189424c86530d5611441f1824308d61a9c4e883e101f604642f08383021a076a253c6d30e15040631681008753014c1d441bd80a606f2244c60d0a3512160298858869f0d3c51b40a185520282226c05110d10eb61e183ac888724dc21643f582d612221efc33f22510f0e0d383c2811f023c028433f802e0142184c55310b607463008308835b07440d680510a0906b602881ad127206b4028833f224a0fd40d68051158606b4028833f224a0f7c770800108863e121efc1ad00a20cfc89283df07eb02f489343df835a0144561833f00a206b489286c322610ef631883f4835b0cfc0d68728823f15942e984010f322fc422e84590b4e14c41de811e835b27b40d683df0c7a27fa1efc3ed02510c9e00e80ad05b212d20d6c33f035a1ca20d7c327132e1a2c56541ad93da0f7c0d7896f0359) (ReplayFast.packedGroup 6 0x86c06a8429040a120405c81f10c7e12bc24183e924a512be0f883e9241d120e0f889ef006e05043838483008a00fc20b824101f203ec2a98754890707c41f491168173086c21480d509020814363863f040a120c912920f11ea133c00c8553220e1d5405c448382821c1c1028483000e3d52241c20511ea154c0c180071dbd120610280071e91086e06a821b090617dc214827d016a12bc2d5421b81aa25ac10d80d50852081424084af03e202d4131863f09a207c41f491da89a3159426280f91126105c3b48672895f159425780071e2912be47a80071e25120606a80071e1d11fe283840f8aa6060a10dc4290282035410291ed23ce47cc10d91f103e218fc1f491de843723d4267855321fe060e3ab811082830a242df40d58852081427c84810c7e18f423f8141004e035413e817f246e48e491d9231038a159446e82e9064e096206ac4810c7e11fc0a08429004e03548fd922b003200747ff85d1217d035631f8027040a00bc0b585650436098c14481ff0f0e47f48ff91f70032009c3b5820503023fe44b1840f05d2112408581110a7202e42de85db01aa05c45d781831699086e31f802702fe071425791f7003a086a257c5650c7e0bfc50981b3054a2094257922f003a4302240c63d004e081491e41ff8aca0bfc12682c1108220f4939882310e200a420184d10e9212040ff8aba89f307c423580b489bf02cc05683c30676052c25a80eb09e616cc08644af85fe201a247c3030ad605d2241c205023d11fe01389a288df0bfc2b28799100e225441288430a361342235c65908671b2c40e43e9803a137a102c62d0b8a08121a3c79d068d0816102843307d218f44fe446781f6062c22ac14b021510f62fd82eb00f510ce10280270c7a48041f4c62d04dd081610280270c7a48dc1f0c0071e9d0816102862d063d0c2600e90c2840b08141f483e1085210cc00c8309086318cc0f885388613001c00c83f9004e10f431e862d0cc223e4218842b003a0c2447a443d8c7a3d4a219c00713b110c67ab87071db910ae5508f5687c3081400c83e08283009c0a043e187c210a401381810c5a0f0c31e90c323a640041528203170614e416184b48853009c50743e9840a02f41f483f3800e26a21f4c02707610f8600e820487ab0cec0bd43b18c7a02f491a43ad8f8a13ca1a3c5b70ecd0c7e2d883c302360d1a10dc3c30969081631f802712d218f408cc0071e7d043e1e1862d06e20eb437a890f02f502e61e1862d067614e2013c027017207d42cb40b98c7e009c09b810f0232199c31e80b92419046608780270c7e04dc31e920d059a0464233413189ce2f32087c10f004e0b3408c81310cce02e208cc3c301fa139c00e8da716a60d8c24c83e509da0a644e8878d0f2e1984235879b1bb21afc08c83710ec104c60878027059a119a087c0270c720f0c10286690ac616c408d83b101f6043c18f821b041a04c210dc31f0cd21e7410d86b902421b3c23f860106bf175c5b74205804e18fc1af815d0c0208144ca83d486bf009c31c863f012e0d7c48a83dd079218f419b89bf0a1e44521eec63f07ab060431e872300023cfa1afc6390c7e009c04b8181122a18f419b89bf1e7e143c000911506be1c8a102c60304090f2e33387f0879300544dc83c507ca09ca1e2c43f10a1061e1de8187070e1e6c23e8804876316c41e1811b0416379407d435f8c720f0c29c802106bb079c19d818b065f051c08542cd8da618e427881290e660a2c5df4299888e0f2214ac1e912b904de36d813e8243083435f410f8c7216c433483c3052a10cc21882cb021e075c2a6858510662dba013c02709c204dc090801501ef49ec07b80ae84e702bc07b80b28243009c09b8079024218e4214856309c2034c24b8417042a014c0c083bf012a14842bc85530b0618fc2388273080221dc3e0863d122a4a648034273804e04dc03c8121086a014c19b4121804e138409b80d30532009c270813701a60ec40c0812104e6025406880ae8543168445f8474808f1cfc214804684e71c143bd849704e504de01382a1026d0a6627080af053200547d742a189c200540b7c29902dd011e21a804718610a6605782df016509ce3bd8ca10af1071e315890082df138405787ed1b4d05962ec86be824324741f983bd070e1384090842900a61b2c3c08579095e0f2a09bc02700a60b340d6409580a60082013c027012a04dc27c8298826f009c04a81c707a9046e0eb87c6821f18ac1e2872e812b02542cb863f000a02f439e40958c7e025427880fd0ebe165a031c11b0bc6018a071c187070d025604a85970c7a00147a74095804e1d642cb86df0c7e18f41ae863d030209cc07e8b53097e139c20b841905420ce413b832708dd009e04a8165004d025604a80e309e203f448a40e3804e038c28e4095812a009c09b8802812b038c0138187077a0e1c0b781810d96043c04a847d099a07f43c785e70bb20fa408683390b8e15ac4988afd24ad05be0b7801901c6009c0c383bd070e165c32c81730d96025423e86b703fa1e3c36f8629065e0cde31f8692865f0cbc2b288290c7a18fc17f920c865f18fc52f416f81c6009c0c0810f830e0ef41c386310cb205cc365851d0c52043c2f1806310fa113403d86f1195a1a72087c6cb0cb2043c08d803b089a0f72071c0270b2e038c0b78181056f))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c00e84f70f96408409a8bd708ca0a9432186b11fae3ac415e8203004a256203bc63d0052134407e8b53003a1f2c20b8bd70cc2115c1ff8873000649dc765807708551346043863d0997000c79244a9810e141401480fd16a61f2c5eb84650d521b7c55943f380220fca24ec0190a09117e283923487bb1344014879100a600a4283438b80220fa21bbc63f0c7a021c90642ab84d6132c15543478052146a18dc9931e350c5e00180091cdd0c2e07d86cd0d3d084e44182131e55027e36d809e810f17b404342139106000c83441a58c5a069449086d104250986020891f0799027e18d8661068d021e011809f017a021c335862d0ac60f7204fc09f010e00a40df863d04ce14142838fbd00023cca10dd24b0a0e48da0dfc1df0616098430f838b037e086c24e845e84c30c2c0ef856313d6278c311803f048203ec18b84db06ee0982214c3230c2231fc471427186460442043c087017a09c41c4c0290cdd09c6008808704e21ff41f4427189a202f4043416d857e096208fc3cd13f60f42052c18100121c8a043c023014a021c014863d002241f2052c4a9010f021c04fc0291105021e214816d04e2021c0148b5b071200a451882670052088400184c90c5a047c27c801d143e3cbc1ad809f014a268226fc0290b3512a60b68087076110a60438428871318f491d416d84e2021c0b6833700520e24008863f20ee41ec2b288f520ea0ff631984f8871300a41c4863f07e505b6043816c871318fc83342718052099c138801112f509c6043826704e1047e3168275034e05f2043c023010e18fc31c82670052047c8eb8389005e0fb407e886717ae1194354863d0b850e260148087023e099c31f850723ad047e254838904ce021c31c802907da03f45a98867097e105c5eb8457023e15943cc881507f912a6043863f1e1a00a400190548713021c13385f6810f008c043863f003a137a043c0290a0a1474254808720fe000c7a4408784ce00a431c886507da03f45a988670f9e021c5eb84650d620e242cd82030c7a26a4868925b24ba037c3b589f08953141425480290d862844001863d210d147601482670a371414283c63907520fb407e8b5310ce16e45be812508a1141631f84df80520c9e31e90790c7a0c9a268c63f005212be257800300023dba257ce6f00123a9a254c63d04ce00a42548003210112a61338f4e8907293c83944818606208c94788710fb111be4f2859288d709e466a445f84ea03ea0b6c0290c7e05b2214c0290f21103e10887b900d906ee4228323061627ac30884db03760ddc07d43f787ee193a1f9c0031e510be63d482f909090b4e02982d286c30d841d0434986762732133c0290c7a18fc1338053064f000c79f426780a641e20ffc31904c105b60b68f6f00223ee20b6c00d0012419a054c00903fe159405484a882730f5c36c87b102da1faa05dc58d017617f42ab8110823311dc13340e58c6e0c9c07240d582720352072c4e305161ccc36a834901ca02c2014c02900a6009c08c83e98c7a26ca08cc63f0c7a00a4029811887c3014c865432789c60a2c41880d10161081647e80d7021900a61028029040f18b411b42058c5a081c01480ef096a0a2c10283098dbe1f4a103c207003a18fc01480271e521d040008fb8840f0074103429384fa08dc310832704b908de13e80ef10c612d20ddc1d702f608dc0dd421b8c5a16a2103c029030218b42b0800d0e4503be14180ef02f904e60ee83111355035610681c3052606fa014c02901aa02f431f863d004e48c206ac029017a1d0a014c0290046035431e921f004e081401480d50c7a48dc09c8535085207c431b8141038a499492b926105fe117c20d911b081e05d209cc5f701ab00a4214863d0272081429a81f10c6e05040e2828b004e081c91392232402485c20d8687091e0ba406a9104840f081429a81f10c7a0714013820704360c2417f868708d50c260038f5a843718fc31e8535038a0814013923d24620bfc50982a50611081e10392348273009c78b800723a503560598183021613bc09c40298c5a00a205cc27d0c42097405680cf127a12d2014c42901aa086c05c80290c7a0f82014c20504fa02d40bf81c507e60fa431e863f24d6494493380190836405c014927515310fa613e80b50c7a0fa42b288f508d7001c7a943e98c7a09f405a820524d223d42678553223a17340884207800e3d1a05cc21b0172081c1f4921d0c7e492400c90150ba2007486a43e9840e03541f480071e3d0fa621480d5043602e410383e908de02d40f8820508d511be31f82ff028208140c0845f08de060c2a9847f248e006400e892288ff106c3f9446f800e3b6222fcb730ad649cc200800708363d2a1f4c207043602e4908863f247e006480585d11379081e05c821b085203541f4845f040e001c79142078aca0bfc64c8823251e06cc103802888bf159422f81f1008a105c07c445f898a11bc2b288f5000e3c821f4c0d5043602e42148481016a098c1f4921505fe093441e88232532403c00c845e87d302d413181f1040a131423f863f07d2481223fc14105fe16bc23f928a8903035424080071e89120606a8481000e3c72240c0d5098a086c05c84290282081401382ff0b5e141c0c18553100e4a2c43c882504c61dac94c817f09be403205cc0d5017208140038f508173) (ReplayFast.packedGroup 6 0x16d405780b3008a0b7c13d81d9085203ec31185bd10310ede05c833e86ab135c029858d04320edc1d041a7816602bc16f81a70e4a37f41a3c34b0f490bbe31684da853f014c3a8402b8f6200aa106c0011de907063328a5d03820c4410642078e4a0d94059415fa34603848d34103a51249cc3fd856704b60a7c2f5812d0956101422c845d083e0bbc081853102bd04ee0028f00826301f435a919880fb14041a38f03026247048da807d21ea146c896820722fa02f412c83f3231600047d3800301724132098d1b50a3644b431c87e3237e462c781813b234a0074855851100060aa4826813109d60cde2438da680fb0cdc103917d06aa46ec28d912d0c7214048da856715262dcc41388f123161f8c8e0830300fa1d2c3a4867517ce1c7c8df41ff856a07fa1aacf030a3644b414c80011f4d045e21d8355022d0cde2838258840f081c7818007000246640b38fa6840f081c8c5850704b244b48df83f5066d081e103912d0a3700147814207840e06fc82680091f4d141e05e83468a03014c1a3413b8c7646fa015c13b005504f6316813c88f7005411542cd8ed6306212ccefd04b2001489342598a0e467c00e90a71dfa014c8d591af08f6464c07e83ed003212fc0418bc3082e223c12c8001115e266c1b18fa1235a1b04368850106d9096631b80070002000c8c98fa1208e0a6409ec2cd027902e613e80b902fa02b40bf82e306760c6445382588a0f18ec8d7424f8222093c0854505a356106c8d94427884e4492268c581236d0f360148efe83d3069407d419b8c6621bc0f4819b02f508ae1158a16827b1ccc14584f107a204f4094438b816602b42a584f30c0215ec08680c910b908ae1158ff1017a3fb474184d11fde00140d6863b1fd60e2c3618fe70bda3fca1c5c5051d063fa44ce838b00063f421c5c3ed0c5613447f7801d079a3f6420b84191fb6141c285838b0d323fc2283ce8300023d7a282c0071d0513e631d8a0889ef01e42708615118d068627b86dd00a2197c27c819f177618b414e85050ee21dbc13c81a08a0b150c4a9873889f3139427bc22109a11396011805089bf03941eb852e87b71b741ed44db8282060a0ddc639026a27ac2d4868903760a42268c05304550e2631b8633071108ae1158fea895300a40fa81ac86af014c2e29244833718cc0cd41ef8f0607bc1448356890f0b7c171817c884b000c4c543338cbe121a10bc33f084a085c19981c285770aec0be449d867e109410b83330109048607d8b81024111a674f80091cd104660fd857f023101ee0cf807a8337066c0f48a5685d72eec0cf86d300f701ec5cd843c809b067c205880f009a01ec5cd86f305d5119619f911e88bf18fc01481f5035a0064394407380c601ca227c21b001e07d400980051e6a009c759442b93ae2d9c7c743f38062159434543dd80262d1a1ecc63b23190ec6029868d21490d9e326836721490e2e1f18a7b02150d9e1b380bd214d0d9e1b3909f1d720fb4315805321520e2c85786610fc62c6c85083f506c6266c84686cf0da2000c4fc808301a6143c80d85b921120f8c1e181410f3616240c58b6e8717014c36190a886cf006475c862b000a27e41b3908c8713162c36c8053097a1fac29f852b0c0225c2060c01d21ce427c060917286ef05ac19f4353923246421a3d1bf066f18ec8d242a7a3520a9631d91c2844308840468005002602f431e81f5054a3ccc2cf8f46854b014c7a74221811a086e014855c840711dc10886ba811b1d0c04641638432058a0d3c0151349046e02d808b11fe0432054c2810a5902960fb836b1c0102361f48043004e003c33740438b2a00a628280bd011a137c021808d0052220c0148b5a808702340528053015200a402186c30c7a1562054c02912f502961c4808d82360474021808d023602a40528011076102a631b85610151046e31e804311f2134404680a5003a00648f2925f054e168c80840a582360474052411b808618dc08d8561014b18f405280430c7a02340d388f90d86000c7ad41a7811a006400e804309a223e402980031e223d4474785d11d89046e046804300521e44054c05301fa00745a984e50fb6149c4008dd8811b023419b40a580060044799408d811a18fc1f980a5008618dc2b0863f06ee010c1eb89130ade0ee40b580312512000c0548f38811b2c6c021407180023c32021c071017a010c3a083dc80e300a4337804300e219ac3848071017a0292038c0430e8201c4046800d000639c2046c0710c7a18fc01481a708be490a038c01100e21d0402140718c7a01c491d863f0c7a069c014850724a101c6021811d0406132431e81a7008600a410d8221089e0fa4316811b1f7a3ccc00c808d200201c491c842112ed086e0d383468407069c014863d0c7e086a0d3c1a70406059c021426780a60fa2101c0530715069e31f8053062d04e631c85a913d60f6414841358c4618842b1409d8c7204e2021c043017a00a43378011008602f4014866f0c7e18f402180a50ffa48c203bd28d09a61cfc21a846918f621441a940438c7a00a403b905b00ee18f40018f16806f00dc0f884470086027203bc0770c7a00a409a888320d904d6008863d00063cca043c0b5006e069c395829080ef18f4014807720fa000c7a34077893a18f41ee8087005206041338505045a12a403b906501fa)) (q (ReplayFast.packedGroup 6 0x21405c810903b220dc2a8806500be183c0ad81b9036e046c08685b30b26175c0b2411b810a183c0a6811a82b7017c088810b0b6628fa0acc92701f60c74088411b8032016c02080cd02a2058424c865482130214032803f008a0c1c066844b17fa017416d40d5810a01940ef8143008a0c1c22580cd8c1616e430740b991320cfa042c0b9010a019402f80af015a03340ec81e303ca03ec1438015072a0c4c27940cd815e019401f8045060e16e42258bfd002a0b6a05cc08501d202e418888cc817303240854085863a0cba032c065010a044408680cd071e0dcc18884350bca056400e801b0312051c05c81ac810b01943358587010a04240e18b9f05e206b4028801d085a02e6553863f164102162c3857b00ca19ac02f804b0c12021445a842d03aa1f742a280eb019e037416a80d5051d0216085831d0cd618242bd806510a6017c04287a703be076402880fb004222d42168385109603b405784e9037902160858065036e00fc16d804480cb214c335805f002a22d405c884b00ca042c04280c380ba06dc01f408592821e9a032c0650f66021205cc0b90219017e025805f01fe16340b18219022204341b98a3d0173019c1c7405f8096017c26e84d70172046c01f80c3029a08d4088834d0482056c0c1424180be137426b80b902360104061814d02c212640328067198908d602f84dd09ae02e408d8041018605340b08499073e052c032803f002a138c2c787b31962012c114833b050602b4243861f0d2d08a65388a728187017c26e84d70172046c020803f002a012c0858229021a030c03681b706e228f20c9c1b70d7d05de1708652817305dc460805f09ae137427080530096008411a81d102c20c1c0c9802904b2079c0ef81ed05de154c11d814702160ba4196837106ea02e20a3c0c9028e0fbc056423ba2e6001c77a419380be135c26e84e102ee08d40e88161060e014c01088c109c6012c0c980ad10aa37f41708a21059e1b3c0208ba30ca908e627e810c8327012c07480c902160d3411c81d9032508e61a6853b065908d602980211182135c025823503ca07cc0c18583073e01043b2882b0472051c0858375099908e63d184cc846b01141cf82278b060524086417780a205dc0cd81f103770e741b6417780360144460805f09c6135c26e84e1009607440b0830703be05da0d3c0511132012c0bbc1ed01560e6c453821f0e2212d202fc04b00be069c10380af106203441da86d50f6a1754029852a80bf017c05981df242614d41448135028601140dd884d0689017e05980af05be2f2c0258177007e0114065849b021604343c583750b0615dc1ce85bd02c20db43f6805f0f9a112a0bbc0b3015e0b7c0258227002e069c00a87bf058605dc7d78652844f02cc05782df044e01440b8833b114e06462de8190844f2f2c02580b306a2060c2bb85830aa602bc16f80530042032406880eb021620c40b082e9065a243c1ba8725005209643a880b9806a20ac24a86bc81570cb4127404b876e012c05c80ab0b1a0d543d440ab81560c8c13882270216176c648808503b2078c03282f106fa0ac407d40ab80960edc05c80ab02db197421d88b481570edc11a80ab07320e8c13d88fb061a02b4064816c819f02cc65b80ac8197032401f805b06da369c1ce85088173088412c40ab80960edc05c802704b210d419a404b817202ac1fc80cf044e032c22c804b11aa10a418680ad063203ec17186d7101602cc11c81f7008a0f043e44239809602b41fc80cf11aa032c214830d01560c6407d82e30dae278209dc03f116e0102065c0ab009602b44a8877d01960972067c0ab009602b436e877712a21df4065c2d901f502ae02580b3015a152c05584ad0eed02ae1fc804b0156116436b80ad1016117405983c1019600fc11d87c88197117405983ab015a152c11c8245096a032408680c3075d02ae025825d075602b406784b480970fe413b827b048202ac3be80fb00961172055c6db04aa10a2025c39d048204ec05583f90196182c309860301d6153c0258159166a07ac4a4823f08960f3c033861f0d75012e301860b108e012a065c13b0156032c20f810c81970fe4120813b0aa6030c06585db0bb2042c17483f90482089c09d80ab076e088405c860f002a06b43dc80350503001477a40cb8b6a05842c9839f087e032c4cb4241827602ac36e889d01a20da209dc13b015e138411ac3b7044202e4561413b815e0fe409d822704f609dc05c84ed0b721164022845d0efa0ae40fb413b815e09ec13b83f9027608d422c89d5048108d613d827709ce0f140b089b9029a10a408683190bae03ec0448b35046a01b2120c28104f609dc22c84f30efa184c07d81af8896117209dc3f9044e02bc25f828104f602e412084f3114a04ec0d78335808a11740fb41af815e0f1c21f81610292042c0868251066a037209dc0b9035a08841db82810262098c0d78b51027600141ad8f0689d70d6c8c0424187f202bc13d82770c26139c2a485470c321164225877d057203ec01f8241048a195226dc60b0c0612ae2c9885c819702ac1288111021616d4065844b0c26183a22ec041047a011222cc6db0dae10a412a8319016602b42a584f30c0216cc2dc810d157e0102214c1110216176c2c9860b0b6602bc20fc0c90c1d089e113832304e2042c2ed85930b66) (q (ReplayFast.packedGroup 6 0xb41e289e707ca1c92016c067021a0184025810b147a15f402f806f00ea184c045860f008213cc2488287005a01b203ac067021a0184025810b147a15f44dc859100d60cfc03782c306a2058403a82b90bde0b8439285470ad9019e03380cd01d9019e0a6805f00de019c042860f02c20f1404584f300820a1c2488499005a022633086ba810b019c05c806b067e012c03782c306a2184c03a82b90bde0b84392854701da01f6348865480eb01ac030804b04520dac4f381ae80cf053402f806b009601bc1a880610306164c02d80670082280c204836b047e080a037c06b00c2012c05980ad051a01bc2778015096a15441d583a303ee18bc253832d0216056c0a6841080df0054035806100be012c11481f300de0334320406f816601840258041011601bc1f2805b1372235a037c0410166017c14684f30b66016c086406b80c2017c025807500d60444086814b028a28f41e4806f03ce0cec2ba8283015a0a3469388df09e6016c2dc804080df01ac0888075021a052c030804b028a28f418a83c900be011459a8535019a03ec14180ce80d702ac03a802900be012c2a9807d00d6180430185890bb6042c174806f008a14d420b8cc902fe098c00b801504b204c4042829901121002037c06b0bb6042c17485890c06154c05580750052018402f804b038a07c40f6832d0736005c00a82590c1e12d425f8263051604c404c81b300de209204cd17909d645ea035c07500d6182c2d980150c1d0226439806fa4ee23bc037406b8132011403a806b011201f4055805f0b26058414682830316115419d409980ea01ac044807d0156017c2da8cc90132164c0a089ef08cd01ae03e80ab007e01040f885b500d6112a03ec07500be183430983c50116010400a84910c1e01f427980ad1a4e1cca055c0750186161c055842f10a102ae061857b01560584144828c818701d4030804b021a0bbc05cc06708c102ae03a857b02c22eac03a828d0b22017c141884b081201f4044805d00b603ec1c8810a80fb00fc03a82830676052c2de806c80eb018402f804b00aa01d401f804103da060c03e85b50c0a10bc2c9407d80ea0104030804b00aa00fc0f681830b6a079c0f880650896161c0ea854500fa03ac0a380ad02160c1406e407d80ea0104032803f03e20184025805503da060c2da844b00fa0084055839b114e12d40b8819080fb01d402080610096015401f81ed0306161c0ea805f10960e5a03ac07d00ea0154025806105de16d424d8065140e112a042c0cd09ea183a03ec07500c2012c02a848b0a6a019402f838b0512060c204884b05b625d203ac05500c2017c025804508ba07b40c180930c1a1814119859280df0934061405580ca01d403e860b0c26186402a885d0b2210c4225405580fa184c30c860b0052012c00e80eb010a02b41ae8263007e01bc321817b00363324115871d0b221184174810d08ae04ac02a824d0f79015602a883a80fb01d403e808506ba011418381610b7216d405780cb021902160748283015901f6032805f0c1e21742d984f305161cc4399407580ca017c30086030b1204340a485e50c1e1184279865703a1019631c814100ca122403586030b120444086832102920cdc0568283067603ec12983d480d701ac1f28161015e03ac139406b887e010424f808280cb10b402586390282018402f8429065a0e740c1846f0c0a0ba42a980290c32024c20b806b016609cc145801b00c901ae02586390282018402f8429065a0e741b6818308de181430c841701260ba42a9802909e2019400d81a680cb096403e8035080245e48b887892301018602f806500c201ac03a84ed010a042c08683290b261814051806100ea13c4025805f010a042c194810d0aa60ba425f806b114a009c032833f035a096403e80b9082e10044368873251e22b447780c304d2326437791b30ed646e2061d1890682463a05cc085021a0194030807509da017c08583290b2618140358618810b018403a84f100d6012c042801b0192052405683e5109e10fc0ef81d9058637f40208ba305c20e32051d2130c861c5a042c06b00ca017c488842910361794051808500ea018402283c709e2017c0258308810b01ac02f8065122210a40dc819280eb018402580af01660b7c03a80c910ae032c4f380d303c61c9203ac0af01660b7c0858311063a2332035c06100ca017c00a8bef00ea0434035892709da183a03ac06500be01845f78429062200544f383c50096053402d83e524261c92035c06b00be2fbc0328429021a164c2eb85d9043a06e435f406b80ca017c5f780c308510186032805f010a02e405780ad01aa24440358075183e0ca4105811102160a1c2be806109e60104309844a81ab02e405680af00ca012c06a815b06220c74084860b0b7216cc277804508ba043451080fb05c2046a084c065017202bc06a815b063a0c44056805f021200fc0228307166a112c07d8bfd050e018427989270219042603280b9015e03540ad831d062202b402f81d903ca03ec14384f30c26249c225810d01db016c02040d5817202bc042806500be0e5406a81e503a212aa06ac05f017202b4057839500ca021426d84f3050e070205cc08500ca017c08481e5017224440e8885d0b26249c1ca860e817304240f181d900ca017c5f780b901da056205ccbef01aa) (ReplayFast.packedGroup 6 0x189c08d81171f3d046e01580b882270e6c1d5822500e5042e2dd8151024a17ec17287ba82131eb48c240f981da4644030807584b200b4876856701f204243d680748213096401690ed0ace03e44f4917501da464409884a5111e22544118843157a449431980b5120a09f48c240f984b203b48c886590216042409880f9157a105c892863303e227bc0a0830a821703b401690ed23220dd41b783710f9a115c12d8873112212948d2889f00e9042603a85ff019501d60769191230a01d4079c013224901d607691911102050c32b80b504b245d48228263098e0a8c87680750ae246a2076c299019503560df80ca80af015c065cabd2249015e0ef80cb019a464431c8f8f0d5e098c8d48057007d03360038efa819700b4822813900f903261ef80532249022622f808901920332044c65b01aa022422f86e107b1022622f86e1019603240448f9b005a03a682080031ded022622f80cb0dc20224064800d230503760068f9a81ab0bac19f40cf8036005c12740cd811203340168a28819b03340658089001a2462066c9550197021c065801f0112286205bcef9001a39a2043c0cb003e14f412c83f500a6022401686e1081a17bc04383fb016e00741b34087805a021a05bd12f016e17ca065c07501930cfc32d82ea8187067c040801b05750266794800320cd01d604c912501863e7c03580748187022405cc00d232102665588089818602e43708089067e2ca404c899b2309026604c80c301120cfc4dd825901720fd455e40998132030e59481f5011202e431e899b22b902e631f809901120cfc055c63b0a3d0266044833f035a061c49c408981120ef431883c301c6162404c81ef052a053c0894099862a0c8414a4089809a00a414c8085884a11a203ad04500ea01f6008919080eb0a64037cf9f00db000477d406785d2155c0e282c080c30044822405f877228a202ed04f00a61fe202dc63b209d012e5cd864e8083014c3de403fa30a0a84876403d801e001474f403384424612016c04b00c200b401f83070066010402d80ad007a042c3e8809300ba0e6c4e2405d80b600b401f803d060e012c030803302161f4404980151479016e0208033005a0c1c022803f00c2012c02f85b502c2176c08588c50f160e7402d89c50125016e0258033005a0104022805f060e16d40b080610bb6042c03588c506960a3c057858709e2112c37c8122808300b4035804b051a017402080af09d2016a020c067021600b4020828c80cf0174019802d051a018402581bb0f150176146805d00bf00cc030804b02220d2c0c1405d851a017c025802d0066011401f80611096249c20487a500ba0e443c5403380d60cfc0168307008a00cc2da858902c20a340338b3507e21644036844b00de205c2a4856c80df01ac025802d060e011401985b50b1205842c8806d089617bc033828d068e1c92036c06700661624016830700d6012c00a83e50f4a279c18a872480cf00b41838045006616d42c4816100d6012c03383e5015e081c07589e680cf00b4022806b0066164418385b50b120584146804b089617bc02dc85506d900ce086803d02220c54016803300b601ac0168045007a012c27883c707820a3c16e8176807b00b41838045007e02cc056828d0b7205840a6814901260eac6d34033821a00b4019803d00b702bc020c2df019500f60888321062a04340168307008a00fc035804b0b7200f407d828f048a13a4079816108961794230403d805a0eac1b64033821a00b402d803e805b0184025802d073200cc0888321030500ce0358061005a0e641ce81f70066176c2eb85d902160dc401e86910d7900f601680330c061814035806107320e740fb839b009600f405689c50c3100f66fe862904420cfc56140338066182c30685b30b6a183c00a8618806700cc0358061005a0e641ce81f700da0c8432d810b02960e04452803d0da62eb201ec39b073201ac02f804b051e033a019c06b00c200b41cc839d02da07da016c061009600b4033824f069a0cb452d8041007a105c016805f00d60cfc0258067049e0d34030832d09520ba401d81c504b201bc2a9810d10ba1794019813b047e0222019c067005a012c02f806100d60cfc0e2824f05d20d3419684a90082105c12c806f0aa621743018601021a179c019844b03d61b8c2798574808300cc0168618806700b402f806b067e012c033824f069a018419684a905d2071430686050c2621742a980330ea6164412c806f082e010422e84a1093e07dc34d87ef0c1e18bc279406f880205d49479171193245e2033c02d00ce01d41b2806e80eb01ac016805f067e018403a82c3010a0eac07482e1050e07dc05788a5072a13cc309854700fa1862042c06b067e01d40338061005a00ec025828f01f61f7422e823f029207540428161072a032405740858c1a1244044806d80c2017c025806c80eb019c037c0c9015901b62c9818280cf0184035833f005a00ec025810b021a0d34196857d0b12019c056828d01d2058407d845d047e12440444067821a012c085834d00c20cb42be802d00d6017c03383ab01d20b5414381f7015e22941d64067805a01ac19f804b02160d34030832d095204342c882590b1215f42a982e9035a0a3c07d87dd08ba08f40b08035087e095a016c01500de0d4403580610096019c0858a3d1372)))) (q (q (ReplayFast.packedGroup 6 0x3942e28a3508b60f5c17e8a31091a28b2079c05107ae03cc27280e5146503ce028802901ca008c1eb918300224102028c3d7067203cc0d68051026a05dc0c1822108c6004c0549182830718fc17e805107ae08ac12c845b08c619341da812d0aa647220bbc0f300a206b41eb801302ed05e64899174826b03cc09a403380a600ca0b6c05307b904d602883d700a60f74110919081e7005c079801307ae04d456140f387ae05b41eb8ac303ea1b541eb8053000a003c75284e301e505de0828053122e45ca0b6c2212245059e02984a3156203220acd01f004e42f20a6c1a11ff1052602981a11ff504d631f863d0052014c8ae4105807e18fc01480530e5200fc31f8053002604140138a58820b099c01f40f9860a0b5a079c4b90fca1dca06ac6050c260b4a01fc159007d01863ef82f30979015e31c8688807f018402b8069007d02ce875800d1efd015e31680570ac2286202bc057000218e42b080b2816f000477040b392aa00fa037c16d1cd1018600280578d0a00fa02ad043005a3e7201fc05504b206ac01f806100de01ac02b86c30289015e01f805504b2015c0a68325015f0fd403ac0051ded01be01f805713e9018602b83fb007d015e01f8057035605ac05b405782ce015c03084231dfd01860b380850c72018418f814480c3015412c86c3007f06ac037803f208a01840a48635001e44942b0812a80c3018401fc03f232201bc0068f9f0b5a03ca01fc06f00aa04a435284f1092e01d401f802d1942043405780b3050e215a01fc057234201bc17386a5082e015412c90ed165210640a28c97007d01d602b91a100de015403a81851f3e002c892406f80de04c402b91a100aa03548c880f921da00b403040f984b2133c07c91a281ab04c406580ed2346015c8d0805504b218e40ef85a90d5e098c0a2835b09924114016810480af015412c8053026a05dc1eb81791f3e035402b4179826a014c036417780a604d40bb807d208905de029813523221b1409a805300aa09640bb805702f216b48924179826a014c5584177826a014c06a4135826a18ec8cd8135001a2b0c029862d0ac21c8a09ac63b1e0a04d40bac00500d104d631d80531e0a1d6409a80010e45057646c904082970004782413980a601ba05cc0530e4602e431d814b23350486117843705f612f202ac49d00a9012e0ce804a81df43dc31d80bd21d9015605e866b00aa18b42b1806f00aa05c409c82cb03ae077433586390ac6255400480011d3e03bc0ae8473024105c631d814b800e3c1209cc1ab00aa05ac05b835280ab01544a181ac80ab0154005813880ab004c02a413982d60cfc09c814a82db00b474f414b817a05ac19f8abc829301ac8c841479f4600b482441458292028e0a582592372051c15291a9028a43e40518a0a82431994090413d830a04f20b4c25714d905961d581a4813f0e6404f416394b226220adc8a313310566332821682a305e419f414d829a2daa0a7c02904b1053602481ac828b3c1c505802d0006414209fc6590c7210cc7c740a3828a41440a691310c7208b40b383e323022a4c051882704fa04fc7c78623038a06c40fe84790bba37620a6c0051e0d052e15280bd2351052602982a68147028c0a3c6c92339028e8c7814520a2006401690f91e0e014c8dc8005035a08b405e82590a1e028c8c0414580063c1a05bc06b0032051400380b6828b1d040d6406b817a25348b9806b15860a4c514406b84b2014c8ca9183003208ac03590eb0ace04b41a1919a80d701ac561414389921d1209dc1690cf904e631d84431f51046e180811a825700247cf412587560e8c0fc89ee824718fc12c4073835211341ce807280ff1dac0e68ce700fd047685d80532171045e1a7802d08c5041e05e82588207253418085690d02466a035ca2900d62862043c05306a501568cd863b017a4642017c029232202f40149191022e098c8cd8053232a1abc8b98dc104b200bc8cb808721d60bf45b9824d0ace0a8c3fd9273107a041c20186810802130426188230b9606d2017c0291df209640299195005e370400e8019214608ac29280030496410c4208055020643aa08bc0290d5e45cc0bf81c51df2007400c90a30a4a000c509904305fa01548754105a1da029c8d18109233e257c08787a6814f047431990ed0e7645d41818125230a076c5b98bc90ff649cc05382630516288423a883d104621c40da81fd020a041c3a5812b0f1e048c08b919e8247048c2d0411785160a2414186330cba207412180fb10f60e0a082c56b0ad2467c8d08881005602e47cf40a7a1da029c2b58569233e46840728116814f45d487683030c6605fc0e281b3104a23bc09291850582284c16280b51f3e2dcc3fd866d02d604143a480a70b5e468493d80b8824b085413e91a102fe07143fb84bf112d048e08491a30e76105c091917503c2050c28191908247105c08491a30606048c8c8841d1f3e02d4131827d230a0934240883c82471cec479861b059207148d084bf0fed042609191a5024a0ba41808108824b048c8d280e5234204944138535038a0a2c31681b322ea16a47cf842119261062092d273251214645409190824715ac091834111e249cc9448401082e106c8c8807915024682091c62d06060c048ba82372309046e29a817f0262098c1a083eb08e9045e36586590d46) (q (ReplayFast.packedGroup 6 0xac02980839e36000c830405989964192024c0c50566012402c8251019d016600d8049067e031436e818f055e020c4428017138e0acc23580fb031a01f405f883502a2102c30f823f131e0d82024c33f0092005c0d0404980921394064801b018a0acc15780bf06660ecc17c809b019a016407d40cd819202fc06282b3020a0e94107833102a219844ab40c9818a0acc157827904fe07a2032c39907360ad403240c593621ddc43f833e81071ed46d3407387360e8c1988c7e80b30d340a8404b8c8e012c04180730052014c3518059232205cc36a83fd140901ce041804b006600ac00a80c500961a8c08286270d96044c039829c8107032401b808300b2068c014817100522462064c053011a012c1ec40b780f60cfa055c6d504da037a041c63f02d60cfc31d805900ef004c8cd405980ee01641eb86a3020a014c04180ab016e04c40a2917501da07247cf40b782d6014c0138162815701dc02c863f0155020e03b80330c7e0f6403bc37700b301dc3518059067e219402340778036016603b8027008200ac04180590056009c0ca82590c36105c351814508f6029e0138105007218ec939803122fd020e27087e9004e04e203bc05300ee020c82280ed062d020e019802b0052016203bc63f0d4624e4432808480cb0a5c12f4061802a00aa01bc01b005700dc31d802b050a0cfc08280611e663c5c31c85c502b23d6a030c00300560a1419f8061002e0414316819f00ee25cc032812d20b5019629b8bc9210e01943a6407780560cfc0cf862d020a474c29b85c5247901c609287af0816273c2e48249073a0992030c0370c7600ac123833f008e2832028c1050c76474c0ac923c80970cfc319819f018a10f4365804a808f04140cf84530816013417a85c8806f011c029803700a200ac14284af01ee3ee201bc03700a200ac06b8247020a014c440801701fe01c403b8083005a039423881db0f0a01841428ffd245a48cc88488c9245d0186030815305e603ca041c053006e00ac028801700e2040203bc57302660e5425b4071886a289c041403780a600dc082802b00a2011c7d68071239a3c3400b8ff723ae035c4b991dd23be0dfc87e8003005a415201bc02b008e01440388053006e3ee44b981591f8d00de0158051002e029c03b8037048e041402985c5033e05645e48f4108e2056c001907a80ef014c0158071002e3ff40538077016e44240168100816f014406b805305fa2dcc3fd85c50bd615ac91940a78c5a014203bc0530056014403892290c7205641ab4071850a00aa023c0470b8a014400680530c722642028c33f0055011e029810500e200ac09a805314cd00ae1108051014e011c0158077016e014c15b40b7835a03fc08c407780ee02dc7c2407781b6042c0058fa5125a04c41eb834e805700ac08580a68057011c06b80a700a218ec0158077021a051203bc0530e4646f40e680010e02286a015c63b00562802023c05100a6011c064802100ee28a2064c0530042011c02880ff028a0414064911f205624dc4a28a79224644ac155813081930014064404780a2029c0648047000e246203bc63900ed032634280a780a6014409c84a3014e03240079045008e2ac2053c0510272014c0539045008e0332079c5e50829029e02980110ffa4642028c051044204e40288053044203cc892813f02460a648c88011208a029c3f391a8827f01440298221005a04fa091c05100a60884091813fa08a049e0018efa82470144110805321da468c079912504b204248d489f3019b03348c840f3844203cc028805302d60f74007800b232241147cf83d701da00b409891a309f643b2079c0f300a318fc31d80511e09015623f856b1d9d0146028805502ea00a4085c1050a450156091817500aa18e400180290b8a051401885370c7649cc09f8127066e042c87b904f02b700b427b413f8c7600a40a285a1082e01e482740558002000c003802902622864514805521d60bf431685c5028a0ff42b5919711ba071408d410b8b8a014c14c813f021613e416180b0826b056419f40f789c203da086c3890b89036e07f814481af036c14280db026a035c086862d02b217148624159833e18b429b40d7821a035c31d8639033e2f2417f85c521ad04d606b81051471036e06d83b0821b035c19f863f0d19036e31f80d780a6128c086836700520b1c06d80d6821b0cfc3168053020a42cc1f0863d06ce0cfc0cf85370b8a433206dc02902d9035e007815881a3163463980d11956035c0b0870f0219035e2c6820481a3163431184bb097a036c06880d7047104b6270816e81bf014400d80de81e704140298178815318ec8de407d81520f5c0118a2480a30144079807d01be03ca080c883013103ce02883d701e6014c1ee815b229200b453040f387ae0cfc31f811681e3041414f407d8daa0f5c029807d0ee612e42c181010e6e14aa03ec19f0c6e0f5c02984d507ee1bfc1dd405180fa005c02880df80520f5c0728a2880fb03cc36a806100a218dc03e85c509ca137c0728053025a041423881db07ae28d436a80f107ae014c06f8134825b0f5c51640df87ae014c09689af01be004479441359106419a03ec0f300a200a4029807d01ca411203ec05300520f5c03e40f380a203cc08283d701ca28aa079c05107ae03cc26f813501ca084a09ac63707ae) (ReplayFast.packedGroup 6 0xd430183c302821e5c1ce8019008d00ce09e80270c7200d430183c302821e5c1ce8299005a04dc1e5825900661e7c39c8037097e0104023c3ed003a0db43e48da7058602b2020c03f0072241c20287510ab61ef201cc00b09a100de013803f026e04f4300842b0592034c20b8661006e115c2eb83ff0ec221b4174832b255a1ae436086490f5e071469c867b22f500de07e86610592105c0698027007e1afc35b81fd021e19243b087af0aa6071420087630ea100d6285838707ca28ba019c3c30c7205043cb850b0cc21e7411186bf08fa0e1c22284928063002c01f81db04b2013c2e780310066439c8bd8301059900ce00582ff07e630643b591b28063002c2e7804f007e45c401f81db011630643b59188805700ac19f819f17aa416c31d8032805700ac11d802902d100ae01580210062009c12c899f028a45fc36187348063008481f90570c7e4154361844e80570cfc015863920ae1f8c018905c8067007c82a4031801641643618a3b20a900ae44d833e8043002c82c802722f1002e1108059004200dc005802b0c7601da010c0510016072c01b802102d600c419c82590056014c8c891a7083603842478144806300ac005816b006e045a010c059004200ac02b402180a2002c0e580370cc6243409880ff028a1dac0188021005a03bc17b8303103e237495681968063003c005402b80a200dc31585c5028a0f5c098800b005600c431d8033006e012c8de4033925a4632018c0370c5617140a283d70262002c0258053234624b48c2402b80d2002a010c03700b9002e00581ad0052008401b80471451008600581ad0c7200ac36e815709a6136441a827504f20f5c08285ed004200c40b280fb056a26c406c88090faa14840b08533010d00c601b800b0129008601b800b035a00ac0298639106a09d413c83d700421b740b281ff01f500ae00581ad005200dc31c8047008200ac01880850a16089c1df4031801606b431c8055005200dc0248259008200cc28585c5028a00c417f853724e6190c31c8033006e002c014822b00a6098401a84170ad600e48764055801606b40148037008e0212024c00b035a18e41eb8047009604143fe80550176012202ac63907b501261eb804b001606b439f842b006e00a404e8145020a011c3fe81310066014c0ed808b00921dac02a8a91208a43b408a8f9e80ab00dc00581ad0052011c02987230c7600248274047801606b40148037008e0154390825880ab00dc00581ad0052011c4f9814500f2105c31c821501ca04c411580330096014c02080a72346042403f90ed005a3e7a023c047005a0182023c209005200dc0728131008e0964024803300ca18b42e281450116001c02a4047806e00a40298209008e00ac3de404781a200dc01480ff028a0824024804b0066041402981db00fa098c14483e7013601cc0468047067a073439140738cc6104c21c8072813700dc01480330412022c072813100921dac331855311ba0d040e280ef11ca18b4456862502361bac259918d0e32304a045c2ff060643a203ec66300c208cc176812100e610dc25880eb016101ce639813a80c300dc01480b8809300a402c403380a600dc08280290ea1002e110804b006e002c0198fa500fa00dc0258061001644ac315800f2096240400a802b2311002e0288061006e002c0298426801701cc0308033006e002c04581450db20054024408b806e0f5c0988053125a1ef2005c0370dba002c46c800f1ecd0186030808a811b00dc0594047806e011c8c1408b806e01cc31c808b02ae1b74020408b806601cc01b84e10109021e36786bc80fb00348cb40738066015e01b8a18808f00dc06e4033808e005436e8037006601cc014805700ba00a401b807d0c76000c782407d806e014c0934073806e08840298427044200cc034c037038e00f2019c221006600dc0b3803700d2004c0324033806e00a40198a2880cb00dc0434059806e012c02980a9234500ce02c86dd006e012c08280330c2e11f403983a10bbe0192039c47d0c2e1b7401b804b020a1764032c40f01ce029402240338c2a00b402c803300fa00dc0258053090a166404f830f0f2a026c032829b0a5615041ac80fb04220e4c3ff4065890a00cc30a802d0b32016426b885103a50166019807d0dba00dc025861d0896181406a846d01161264242802d02aa166411186610f2a026c35b403383f608cc21b8033002a135c02386dd06d1011e00a802b00a61edc01b8040806700dc00a802b00b200cc02383d880b3005407f8a7903f616342bf84770cc600dc08286dd00e6097c02c82790692088c35f879315ae26c202cc1050dba01cc01b819900ca0afa028c03701e1012601b802b2242003c0ae404780a6023201bc049008e014401b8053063501460238049067e067c00b862d0b8a02ac0b2804b020a014c251801b139e02fc015811d07ce0164040920f241648240a483a7005a03e43b58379220611c4458404780920cfc055862d0b8a067c00b81650096011c00d89cf017e0f9c02c8081074e00b409680f906f20a14015804b020a42dc8808449029a480c8fe88c923fd011e024833f0c5a1714062804700a22602023c049067e006c02340c5809200dc52283b90c76003490040bf841e087c19f804b020a05ec4e78249074e016600d8049005602fc31d8058817f))) (q (ReplayFast.packedGroup 6 0xfc0088027064d00460088743007d00461f4803e8013001400f800b000a002400380130036000c2418f3f01423b02004c005003e002c0048005030200fc19f8007002641cc82a9071020200441f9907a8023002c0038013000a005c7ea9073067e091c0808ea70c722ca483c801b203e14a41548511004a023c061818f12c9002600280bd000e004c08080bd067e001c00987fd095d00160028009002619bc007800900860012004c0050052157400283f506f6086a002c005002628a2002c00b000e004c0028131002241148d0826b0992007412c80210aa600ac87681cf0146199c00488a91f3d00ae00580210aa6007412c80070022468400281310026411401f9175025e468c0a180a3125e04aa010c00b000e00448d080050262004c82284c904d6144c4458895115a210c3768a690e36469a00ec00b000e00448d080050262004c82284c904d600fc8ba82a321da15c4051808902be18e400e855313ca144c08f888f082e2dda00ec00b000a091c003803f002245d40098131208a09ac8d084c90ae2028c15190ed0112057c03381108023004c0088019007a06b2008c005026200441358007001603f400e84bf06ce000c77f85f31e0900460058639002600141d48247000e412474f904f0032059411583ed01fa0074049886706ce0af43a7853f0a2225e2002c00b007e001c0098011207e41248228005017a23e412c83f30289001600980111d3e001481540118016004400580070056468401091a70bf20964221812a8057008405e825907ea002c05e8259003206b41f980031dfd008601f80031de9004659480a2800f004400180070c7e004c02d4007867e18b40cf89cf000e197c01181a5002a03ea003c0110c76004c003800320c9001e00580130c760cfc0cf8007081600843d781c50c5a006c00b80110c7e00fc0ac8003210e013417a8b2916aa42142e480c30e5a12240fe86c1023e105c2204007802218ec0098003000e41b2010c0110c7e00fc31d80130006416a008c6950c7e00fc31d8013067e067c31680210cbe3ac40088f33009a008c3d7840b139e05942e48797002b0acc00a40218c7e00fc31d8f17067e067c316817d04c6114c0e28017139e006c1428013116618ec0ac8bc9067a0ba47ad8f331dba2ca4148839b049d005619f802b0101004e0098015067e060401f877108a60a2c0b280b70b9100560098285005a00bc010801511cd00be009833f08a607143b882630042060401f8015005e0cf40188a43239900c61428012805f004c1428013067e1dc413e8021002a26048fb402b843e03d2010c01f00270084015802900261572015c00b0066008400a8097005e45e401a820d00563e648b8802d018100be01c8031005e008404b800b000e01bc00e89608027004c01740318062002c01c827d005e008400a80970c5a09bc0bf8145038a02f412c80371f46051c05a90f10a0a123a01bc27d0c5a05fc0e2826f028a008c09884c50aca1fdc47a80371efe02d48794039801a00be00a8221005e43ac01bc02d143100be00a82212336088401c822b002a008401b802f230601ac4a6800b018e028c2f68ac280730064010402f802a088450c8221002a2b0c0058221002a008401b8039014623e409883d30c5a00ba01cc02d020643aa01bc00b12d900ce0108037007e00cc31e8015000a3cca01bc021002600ca01ac0bd004100ce10d803e806300545614021802a00841f4835280431d0c003875c802b008419f801503360ef4071821f00c50056010833f002a067c00d833f0c72009c01f840b04fa01c2010c031017a0082018c01500420fb45a980fd025213b41b1849913361142010c027004201b431d814a80431c8c00ac00b00620cfc016802708860ce412c8037082e008400c8015007214344674021801600dc20b8033127e00c419f8027088609640168339007e06b401081450b9e0a0400585a110ee1f0443988ef06060bdc3a591b3237a1c7c4674021812e009c0168031067e18ac01a8443067200cc49f8037082e06b40108259007e1f8c330879b0d7e115c23c83ff007221cc20c92770ea212fc10080748043002c22182590c0218ac01f81fd10fa00ec05187e30cc21e6c195835f004100ee01f85a110ee1f0404882808043002c01f887d03fa110c12c86b70da208941be83710076051402785a10bd221dc27f87c1119e0244010403b8c0218ac01f87e316de154c2ea84011bb221dc3a887c105a215548c44037808a00ce3158031067e009c01f81c500662ca401b844703d6061c11886cb044a11341cd829c806f18ac01a81c500661e6c33087e3165200c419f8027005a180401f851513ae1b943b085d70d6e1afc368803b03ee0dac00a883e806700cc3f484470c5216ea019c00b004e00c419f81450c5600b401f8443067209642e7803707a2105c2478032806f002c018833f004e00fc04b84bf09e204c401b8021055a46ca01bc03f0fee00ce14084648063002c0168027007e18e40a083c305321e5c01a86010062005c3b8819f003e114c00d808f051609f44eb85c1053a14a410f87a10102145c1bc8033009e1b7c2f486a9156500ce3d085f10bae1d82018c0270066051409e82990c7200d4300842b0262180c1e1802d007e025c39c80370072241c3fe8259006200ac13e8a930606101c7c740378c72) (q (ReplayFast.packedGroup 3 0x4c00285ed01d10026004801f002a005c014897d001d005e00a80130052017a00ac01703590046003801f0001003e0099042801b2a9c0038001020e003400380af00010036005800f001a001c0008011002a096200bc0070032000200ac62b0d86006a008c0bd0011003600990488013001c000c001067e0884065400180120004737801300063dba000c00d005201b40008011033e2f5404c4011804618e400480110042067c22989cf02ca07e2000c0010039002601480091df600a4001801680130024316819f139e197c00a83d48043008c03d40098012004c041401d80123c6a00dc7e30289005e00990448023) (ReplayFast.packedGroup 1 0x2210022003400380010aba001c00080bd0012001c0058001005200440a78005028a1b0c1e6801300064122002c0110052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40516 : (runProg 6 (evenMask 217) (s40516,get4 s40516 0) p40516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h68 h78 h116 h119 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s40516 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3454,(R Z7135 u123 123),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1151,Z5001,(R Z7695 u123 123),Z1151⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5710,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2472 112),Z6515,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z375,Z3679,(R Z7276 u123 123),Z375⟩,⟨Z1343,(R Z5137 u78 78),Z1343,Z1343⟩,⟨(R u48 Z2032 48),(R Z5966 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2763,(R Z6734 u68 68),Z2763,Z2763⟩⟩,⟨⟨Z634,Z3879,Z7434,Z634⟩,⟨Z1485,Z5254,Z1485,Z1485⟩,⟨Z2191,Z6134,Z2191,Z2191⟩,⟨Z2989,(R Z6813 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z936,Z4878,Z7577,Z936⟩,⟨(R u96 Z1608 96),Z5448,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,Z6324,Z2333,Z2333⟩,⟨Z3189,Z6935,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3519,(R Z7186 u123 123),(R (R u67 Z139 67) u68 68)⟩,⟨(R u119 Z1193 119),Z5033,Z7717,(R u119 Z1193 119)⟩,⟨Z1934,Z5750,Z1934,Z1934⟩,⟨(R u113 Z2508 113),Z6570,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u2 Z474 2),Z3735,Z7321,(R u2 Z474 2)⟩,⟨Z1371,(R Z5164 u78 78),Z1371,Z1371⟩,⟨(R u112 Z2076 112),(R (R Z6024 u68 68) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2784,(R Z6752 u68 68),Z2784,Z2784⟩⟩,⟨⟨Z692,(R Z4755 u78 78),Z7490,Z692⟩,⟨Z1508,Z5274,Z1508,Z1508⟩,⟨Z2228,Z6180,Z2228,Z2228⟩,⟨(R u51 Z3017 51),(R Z6834 u68 68),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u116 Z1022 116),(R Z4914 u78 78),Z7598,(R u116 Z1022 116)⟩,⟨(R u96 Z1647 96),Z5496,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2350 48),Z6367,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u119 Z3257 119),Z6963,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z3560,Z7216,(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨(R u96 Z1244 96),(R Z5065 u78 78),Z7773,(R u96 Z1244 96)⟩,⟨Z1966,Z5836,Z1966,Z1966⟩,⟨(R u116 Z2666 116),Z6626,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3826,Z7359,(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1412 u123 123),Z5197,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2139,Z6052,Z2139,Z2139⟩,⟨Z2840,(R Z6770 u68 68),Z2840,Z2840⟩⟩,⟨⟨Z748,Z4779,Z7513,Z748⟩,⟨(R u32 Z1531 32),Z5306,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z6230,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3115,(R Z6855 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z4935,Z7631,(R (R Z1093 u69 69) u81 81)⟩,⟨Z1749,Z5579,Z1749,Z1749⟩,⟨(R u48 Z2402 48),Z6411,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3328,Z7002,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z334,Z3632,Z7239,Z334⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z5091 u78 78),(R Z7825 u123 123),(R (R Z1306 u73 73) u81 81)⟩,⟨Z1999,Z5870,Z1999,Z1999⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6714 u68 68),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z574,Z3863,Z7404,Z574⟩,⟨(R u96 Z1452 96),Z5230,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2171,Z6090,Z2171,Z2171⟩,⟨Z2946,(R Z6793 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4827,Z7539,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1576 32),Z5362,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2310,(R Z6286 u123 123),Z2310,Z2310⟩,⟨Z3154,Z6892,Z3154,Z3154⟩⟩,⟨⟨Z1128,Z4960,Z7660,Z1128⟩,⟨(R (R Z1812 u97 97) u115 115),Z5662,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2434 112),Z6458,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3424,Z7085,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3460,Z7144,(R u2 (R u1 Z40 1) 2)⟩,⟨Z1175,Z5007,Z7700,Z1175⟩,⟨Z1905,Z5715,Z1905,Z1905⟩,⟨(R u112 Z2476 112),Z6530,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z382,Z3688,Z7294,Z382⟩,⟨Z1350,(R Z5141 u78 78),Z1350,Z1350⟩,⟨(R u48 Z2045 48),(R Z5980 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2770,(R Z6738 u68 68),Z2770,Z2770⟩⟩,⟨⟨Z660,Z3884,Z7444,Z660⟩,⟨Z1490,Z5260,Z1490,Z1490⟩,⟨Z2200,Z6152,Z2200,Z2200⟩,⟨Z2993,(R Z6818 u68 68),Z2993,Z2993⟩⟩,⟨⟨Z967,Z4896,Z7583,Z967⟩,⟨(R u32 Z1629 32),Z5458,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2337,Z6340,Z2337,Z2337⟩,⟨Z3207,Z6948,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z158,Z3525,Z7192,Z158⟩,⟨(R u32 Z1210 32),Z5049,Z7733,(R u32 Z1210 32)⟩,⟨Z1950,Z5785,Z1950,Z1950⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6590,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R u2 Z479 2),Z3758,Z7325,(R u2 Z479 2)⟩,⟨Z1376,(R Z5178 u78 78),Z1376,Z1376⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6034,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2816 119),(R Z6756 u68 68),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z697,(R Z4760 u78 78),Z7494,Z697⟩,⟨Z1512,Z5284,Z1512,Z1512⟩,⟨(R Z2239 u123 123),Z6188,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3055,(R Z6839 u68 68),Z3055,Z3055⟩⟩,⟨⟨(R Z1036 u68 68),Z4923,Z7604,(R Z1036 u68 68)⟩,⟨(R u96 Z1651 96),Z5505,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2360 48),Z6372,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6969 u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z300,Z3589,Z7220,Z300⟩,⟨Z1255,(R Z5070 u78 78),Z7779,Z1255⟩,⟨Z1970,Z5846,Z1970,Z1970⟩,⟨(R u116 Z2673 116),(R Z6646 u123 123),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u67 Z543 67),Z3830,Z7363,(R u67 Z543 67)⟩,⟨(R u32 Z1420 32),Z5203,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2146,Z6059,Z2146,Z2146⟩,⟨(R Z2866 u52 52),(R Z6776 u68 68),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z763,Z4800,Z7522,Z763⟩,⟨(R u32 Z1535 32),Z5311,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),Z6244,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6862 u68 68),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z1101,Z4941,Z7635,Z1101⟩,⟨(R Z1759 u97 97),Z5594,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2406 48),Z6420,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3337,(R Z7014 u123 123),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3656,Z7249,(R u67 Z345 67)⟩,⟨Z1316,(R Z5100 u78 78),(R Z7848 u123 123),Z1316⟩,⟨Z2007,Z5883,Z2007,Z2007⟩,⟨(R u113 Z2725 113),(R Z6718 u68 68),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z594,Z3867,Z7412,Z594⟩,⟨Z1466,Z5236,Z1466,Z1466⟩,⟨Z2178,(R Z6096 u123 123),Z2178,Z2178⟩,⟨Z2965,(R Z6797 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4850,(R Z7550 u123 123),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1580 32),Z5379,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,Z6296,Z2314,Z2314⟩,⟨Z3158,Z6905,Z3158,Z3158⟩⟩,⟨⟨Z1134,Z4969,Z7668,Z1134⟩,⟨Z1845,Z5675,Z1845,Z1845⟩,⟨Z2453,Z6475,Z2453,Z2453⟩,⟨Z3433,Z7097,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3488,(R Z7150 u123 123),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u119 Z1184 119),Z5018,Z7705,(R u119 Z1184 119)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5737,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u112 Z2480 112),Z6539,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z403,Z3703,Z7310,Z403⟩,⟨Z1356,(R Z5146 u78 78),Z1356,Z1356⟩,⟨(R u112 Z2058 112),(R Z5996 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2776,(R Z6743 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z4734,Z7454,(R (R (R Z669 u69 69) u73 73) u78 78)⟩,⟨Z1500,Z5264,Z1500,Z1500⟩,⟨Z2205,(R Z6164 u123 123),Z2205,Z2205⟩,⟨Z2998,(R Z6822 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4903,Z7588,(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1636 32),Z5470,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2341,Z6348,Z2341,Z2341⟩,⟨Z3223,Z6954,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3533,Z7205,(R u2 Z258 2)⟩,⟨(R u32 Z1219 32),Z5056,(R Z7739 u123 123),(R u32 Z1219 32)⟩,⟨Z1955,Z5807,Z1955,Z1955⟩,⟨(R u113 Z2554 113),(R Z6595 u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3762,Z7333,(R (R Z509 u66 66) u73 73)⟩,⟨Z1389,(R Z5186 u78 78),Z1389,Z1389⟩,⟨Z2115,Z6040,Z2115,Z2115⟩,⟨(R u119 Z2823 119),(R (R Z6762 u68 68) u123 123),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z737,(R Z4766 u78 78),Z7500,Z737⟩,⟨Z1516,Z5290,Z1516,Z1516⟩,⟨(R u48 Z2243 48),Z6196,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3075,(R Z6845 u68 68),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4927,Z7611,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1655 96),Z5537,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2364 48),(R Z6396 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6982,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z320,Z3613,Z7226,Z320⟩,⟨Z1281,(R Z5076 u78 78),(R Z7794 u123 123),Z1281⟩,⟨Z1974,Z5859,Z1974,Z1974⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6680,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u67 Z547 67),Z3847,(R Z7375 u123 123),(R u67 Z547 67)⟩,⟨(R u32 Z1431 32),Z5212,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2162,Z6064,Z2162,Z2162⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z6782 u68 68),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z771,Z4807,(R Z7529 u123 123),Z771⟩,⟨(R u96 Z1556 96),Z5342,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z6258,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3138,(R Z6868 u68 68),Z3138,Z3138⟩⟩,⟨⟨Z1116,Z4946,Z7647,Z1116⟩,⟨(R (R Z1763 u66 66) u97 97),Z5603,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2410 48),(R Z6442 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3384,Z7040,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z354,Z3665,Z7257,Z354⟩,⟨Z1330,(R Z5107 u78 78),Z1330,Z1330⟩,⟨(R u119 Z2015 119),Z5943,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2749,(R Z6723 u68 68),Z2749,Z2749⟩⟩,⟨⟨(R Z613 u68 68),Z3871,Z7416,(R Z613 u68 68)⟩,⟨Z1475,Z5241,Z1475,Z1475⟩,⟨Z2182,Z6108,Z2182,Z2182⟩,⟨Z2973,(R (R Z6804 u68 68) u123 123),Z2973,Z2973⟩⟩,⟨⟨Z920,Z4857,Z7567,Z920⟩,⟨(R u96 Z1600 96),Z5394,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2319,Z6304,Z2319,Z2319⟩,⟨Z3168,Z6912,Z3168,Z3168⟩⟩,⟨⟨Z1140,Z4977,Z7681,Z1140⟩,⟨(R u116 Z1852 116),Z5694,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2459 48),(R Z6488 u123 123),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3439,(R Z7105 u123 123),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3512,Z7174,(R u67 (R u65 Z127 65) 67)⟩,⟨Z1188,Z5027,Z7711,Z1188⟩,⟨Z1927,Z5745,Z1927,Z1927⟩,⟨(R u112 Z2484 112),Z6552,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u2 Z470 2),Z3710,Z7315,(R u2 Z470 2)⟩,⟨Z1360,(R Z5154 u78 78),Z1360,Z1360⟩,⟨(R u112 Z2070 112),(R Z6012 u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2780,(R Z6748 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z678,Z4746,(R Z7466 u123 123),Z678⟩,⟨Z1504,Z5269,Z1504,Z1504⟩,⟨Z2211,Z6174,Z2211,Z2211⟩,⟨(R u51 Z3007 51),(R Z6829 u68 68),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z1015 u52 52),(R Z4910 u78 78),Z7594,(R Z1015 u52 52)⟩,⟨(R u96 Z1643 96),Z5480,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2345,Z6362,Z2345,Z2345⟩,⟨(R Z3236 u55 55),Z6959,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3553,Z7210,(R u2 Z265 2)⟩,⟨(R u96 Z1235 96),(R Z5060 u78 78),(R Z7761 u123 123),(R u96 Z1235 96)⟩,⟨Z1959,Z5814,Z1959,Z1959⟩,⟨(R u113 Z2558 113),Z6612,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z518,Z3813,Z7344,Z518⟩,⟨(R Z1408 u123 123),Z5193,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6046,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6766 u68 68),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z741,Z4773,Z7504,Z741⟩,⟨(R u32 Z1521 32),Z5302,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z6206,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3101 u123 123),(R Z6849 u68 68),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z1077,Z4931,Z7617,Z1077⟩,⟨Z1712,Z5544,Z1712,Z1712⟩,⟨(R u112 Z2385 112),Z6404,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3320,Z6992,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3617,Z7231,(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z5082 u78 78),Z7802,(R (R Z1301 u73 73) u81 81)⟩,⟨Z1981,Z5865,Z1981,Z1981⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z6704 u123 123),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z557,Z3859,Z7398,Z557⟩,⟨(R u96 Z1445 96),Z5222,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2167,Z6072,Z2167,Z2167⟩,⟨(R u113 Z2936 113),(R Z6786 u68 68),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z775,Z4814,Z7534,Z775⟩,⟨Z1572,Z5349,Z1572,Z1572⟩,⟨Z2305,Z6268,Z2305,Z2305⟩,⟨Z3150,(R Z6882 u68 68),Z3150,Z3150⟩⟩,⟨⟨Z1124,Z4951,Z7653,Z1124⟩,⟨Z1796,Z5637,Z1796,Z1796⟩,⟨(R u112 Z2430 112),Z6451,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3395,Z7055,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z360,Z3671,(R Z7263 u123 123),Z360⟩,⟨Z1338,(R Z5127 u78 78),Z1338,Z1338⟩,⟨(R u119 Z2020 119),(R Z5956 u68 68),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6729 u68 68) u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z618,Z3875,Z7422,Z618⟩,⟨Z1481,Z5245,Z1481,Z1481⟩,⟨Z2186,Z6120,Z2186,Z2186⟩,⟨Z2982,(R Z6808 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4871,Z7571,(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1604 96),Z5417,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2329,Z6312,Z2329,Z2329⟩,⟨Z3180,Z6919,Z3180,Z3180⟩⟩,⟨⟨Z1145,Z4992,Z7689,Z1145⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u48 Z2465 48),Z6496,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3446,Z7118,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3455,Z7137,(R u2 (R u1 Z37 1) 2)⟩,⟨Z1160,Z5002,Z7696,Z1160⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5711,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2473 112),Z6516,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z377,Z3680,Z7277,Z377⟩,⟨Z1347,(R Z5138 u78 78),Z1347,Z1347⟩,⟨(R u48 Z2038 48),(R Z5970 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2764,(R Z6735 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3880,Z7435,(R (R Z640 u5 5) u9 9)⟩,⟨Z1486,Z5257,Z1486,Z1486⟩,⟨Z2192,Z6136,Z2192,Z2192⟩,⟨Z2990,(R Z6815 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u51 Z945 51),Z4884,Z7578,(R u51 Z945 51)⟩,⟨Z1624,Z5453,Z1624,Z1624⟩,⟨Z2334,Z6330,Z2334,Z2334⟩,⟨Z3193,Z6936,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3521,Z7188,(R u2 Z152 2)⟩,⟨(R u119 Z1194 119),Z5035,(R Z7725 u123 123),(R u119 Z1194 119)⟩,⟨Z1943,Z5751,Z1943,Z1943⟩,⟨(R u113 Z2515 113),Z6574,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z475,Z3739,Z7322,Z475⟩,⟨Z1372,(R Z5167 u78 78),Z1372,Z1372⟩,⟨Z2083,(R Z6026 u68 68),Z2083,Z2083⟩,⟨Z2785,(R Z6753 u68 68),Z2785,Z2785⟩⟩,⟨⟨Z693,(R Z4756 u78 78),Z7491,Z693⟩,⟨Z1509,Z5275,Z1509,Z1509⟩,⟨(R Z2236 u123 123),Z6182,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3018,(R Z6836 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u116 Z1024 116),(R Z4916 u78 78),Z7600,(R u116 Z1024 116)⟩,⟨(R u96 Z1648 96),Z5497,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2351 48),Z6368,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3260 u123 123),Z6964,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3561,Z7217,(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1245 96),(R Z5066 u78 78),(R Z7774 u123 123),(R u96 Z1245 96)⟩,⟨Z1967,Z5837,Z1967,Z1967⟩,⟨(R u116 Z2670 116),Z6628,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3827,(R Z7360 u123 123),(R (R Z534 u3 3) u9 9)⟩,⟨Z1413,Z5198,Z1413,Z1413⟩,⟨Z2142,Z6054,Z2142,Z2142⟩,⟨(R (R Z2861 u52 52) u55 55),(R Z6771 u68 68),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z749,Z4780,Z7514,Z749⟩,⟨(R u32 Z1532 32),Z5307,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z6234,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3121,(R Z6858 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z4938,(R Z7632 u123 123),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1750,Z5582,Z1750,Z1750⟩,⟨(R u48 Z2403 48),Z6414,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,Z7006,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z336,Z3644,Z7240,Z336⟩,⟨Z1307,(R Z5092 u78 78),Z7826,Z1307⟩,⟨(R Z2002 u55 55),Z5871,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6715 u68 68),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z588,Z3864,(R Z7409 u123 123),Z588⟩,⟨(R u96 Z1456 96),Z5231,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2172,Z6092,Z2172,Z2172⟩,⟨Z2958,(R Z6794 u68 68),Z2958,Z2958⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4840,Z7541,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1577 32),Z5363,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2311,(R Z6288 u123 123),Z2311,Z2311⟩,⟨Z3155,Z6902,Z3155,Z3155⟩⟩,⟨⟨Z1129,Z4966,Z7662,Z1129⟩,⟨Z1818,Z5666,Z1818,Z1818⟩,⟨(R u112 Z2435 112),Z6460,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3425,Z7086,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3462,Z7145,(R u2 (R u1 Z41 1) 2)⟩,⟨Z1177,Z5010,Z7702,Z1177⟩,⟨Z1911,Z5720,Z1911,Z1911⟩,⟨(R u112 Z2477 112),Z6532,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z383,Z3697,Z7298,Z383⟩,⟨Z1353,(R Z5143 u78 78),Z1353,Z1353⟩,⟨(R u48 Z2047 48),(R Z5986 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2773,(R Z6739 u68 68),Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),Z3885,(R Z7451 u123 123),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,⟨Z1497,Z5261,Z1497,Z1497⟩,⟨Z2202,Z6158,Z2202,Z2202⟩,⟨Z2994,(R Z6819 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R u67 Z968 67),Z4897,Z7585,(R u67 Z968 67)⟩,⟨(R u32 Z1632 32),Z5459,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2338,(R Z6342 u123 123),Z2338,Z2338⟩,⟨Z3208,Z6949,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z159,Z3528,Z7202,Z159⟩,⟨(R u32 Z1215 32),Z5050,Z7734,(R u32 Z1215 32)⟩,⟨Z1951,Z5801,Z1951,Z1951⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6592,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z501,Z3759,Z7329,Z501⟩,⟨Z1377,(R Z5183 u78 78),Z1377,Z1377⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6035,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2817 119),(R Z6757 u68 68),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z724,(R Z4761 u78 78),Z7496,Z724⟩,⟨Z1513,Z5287,Z1513,Z1513⟩,⟨(R Z2240 u123 123),Z6190,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3056,(R Z6840 u68 68),Z3056,Z3056⟩⟩,⟨⟨Z1042,Z4924,Z7605,Z1042⟩,⟨(R u96 Z1652 96),Z5506,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2361 48),Z6383,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6970,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z308,Z3591,Z7222,Z308⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z5071 u78 78),(R Z7780 u123 123),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1971,Z5849,Z1971,Z1971⟩,⟨(R u116 Z2674 116),(R Z6648 u123 123),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z544,Z3831,(R Z7368 u123 123),Z544⟩,⟨(R u32 Z1425 32),Z5205,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2156,Z6060,Z2156,Z2156⟩,⟨(R u119 (R u116 Z2867 116) 119),(R (R Z6777 u68 68) u123 123),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z764,Z4802,Z7523,Z764⟩,⟨(R u96 Z1546 96),Z5312,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),Z6246,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6864 u68 68),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z1102,Z4942,Z7638,Z1102⟩,⟨(R (R Z1760 u66 66) u97 97),Z5596,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2407 48),Z6422,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,(R Z7034 u123 123),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z346,Z3660,Z7250,Z346⟩,⟨Z1317,(R Z5101 u78 78),(R Z7852 u123 123),Z1317⟩,⟨(R u119 Z2009 119),Z5895,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2726 113),(R Z6720 u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z595,Z3868,Z7413,Z595⟩,⟨Z1471,Z5238,Z1471,Z1471⟩,⟨Z2179,Z6098,Z2179,Z2179⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6798 u68 68),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z883,Z4852,Z7551,Z883⟩,⟨(R u32 Z1581 32),Z5380,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,Z6298,Z2315,Z2315⟩,⟨Z3163,Z6906,Z3163,Z3163⟩⟩,⟨⟨Z1137,Z4971,(R Z7671 u123 123),Z1137⟩,⟨Z1846,Z5678,Z1846,Z1846⟩,⟨(R u48 Z2456 48),Z6476,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3434,Z7098,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3500,Z7153,(R u2 (R u1 Z45 1) 2)⟩,⟨Z1185,Z5019,Z7707,Z1185⟩,⟨(R (R Z1922 u69 69) u97 97),Z5741,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u112 Z2481 112),Z6540,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z404 u68 68),Z3704,Z7311,(R Z404 u68 68)⟩,⟨Z1357,(R Z5147 u78 78),Z1357,Z1357⟩,⟨(R u112 Z2061 112),(R Z6000 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2777,(R Z6745 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4736,Z7458,(R (R Z670 u69 69) u73 73)⟩,⟨Z1501,Z5265,Z1501,Z1501⟩,⟨Z2208,Z6166,Z2208,Z2208⟩,⟨(R u51 Z3004 51),(R Z6824 u68 68),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z989,(R Z4904 u78 78),Z7589,Z989⟩,⟨(R u32 Z1638 32),Z5475,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2342,Z6354,Z2342,Z2342⟩,⟨Z3224,Z6956,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z261,Z3534,Z7206,Z261⟩,⟨(R u32 Z1221 32),(R Z5057 u78 78),Z7740,(R u32 Z1221 32)⟩,⟨Z1956,Z5809,Z1956,Z1956⟩,⟨(R u113 Z2555 113),(R Z6596 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z3763,Z7334,(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨Z1397,(R Z5189 u78 78),Z1397,Z1397⟩,⟨Z2121,Z6042,Z2121,Z2121⟩,⟨(R u119 Z2828 119),(R Z6763 u68 68),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z738,(R Z4767 u78 78),Z7501,Z738⟩,⟨Z1517,Z5293,Z1517,Z1517⟩,⟨(R u48 Z2248 48),Z6198,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3077 u52 52),(R (R Z6846 u68 68) u123 123),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4928,Z7613,(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1656 96),Z5540,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2375 112),Z6398,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6983,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3614,Z7228,(R (R Z321 u3 3) u5 5)⟩,⟨Z1284,(R Z5077 u78 78),Z7795,Z1284⟩,⟨Z1975,Z5861,Z1975,Z1975⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z6684 u123 123),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z548,Z3848,Z7378,Z548⟩,⟨(R u32 Z1432 32),Z5213,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2164,Z6066,Z2164,Z2164⟩,⟨(R u113 Z2924 113),(R Z6783 u68 68),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z772,Z4808,Z7530,Z772⟩,⟨(R u96 Z1558 96),Z5344,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,Z6260,Z2295,Z2295⟩,⟨Z3141,(R (R Z6876 u68 68) u123 123),Z3141,Z3141⟩⟩,⟨⟨Z1119,Z4947,(R Z7650 u123 123),Z1119⟩,⟨Z1765,Z5607,Z1765,Z1765⟩,⟨(R u48 Z2411 48),(R Z6444 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3385,Z7043,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z356,Z3666,Z7258,Z356⟩,⟨Z1333,(R Z5110 u78 78),Z1333,Z1333⟩,⟨(R u119 Z2017 119),(R Z5946 u123 123),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2750,(R Z6724 u68 68),Z2750,Z2750⟩⟩,⟨⟨Z614,Z3872,Z7418,Z614⟩,⟨Z1476,Z5242,Z1476,Z1476⟩,⟨Z2183,Z6110,Z2183,Z2183⟩,⟨Z2976,(R Z6805 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z922,Z4858,Z7568,Z922⟩,⟨(R u96 Z1601 96),Z5410,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2326,Z6306,Z2326,Z2326⟩,⟨Z3175,Z6914,Z3175,Z3175⟩⟩,⟨⟨Z1141,Z4978,Z7686,Z1141⟩,⟨(R u116 Z1856 116),Z5696,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2461 48),Z6490,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3441,Z7106,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3514,Z7175,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u119 Z1189 119),Z5028,Z7713,(R u119 Z1189 119)⟩,⟨Z1930,Z5746,Z1930,Z1930⟩,⟨(R u112 Z2485 112),Z6558,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z471,Z3715,(R Z7318 u123 123),Z471⟩,⟨Z1363,(R Z5156 u78 78),Z1363,Z1363⟩,⟨(R u112 Z2071 112),(R Z6018 u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2781,(R Z6749 u68 68),Z2781,Z2781⟩⟩,⟨⟨Z679,(R Z4751 u78 78),(R Z7472 u123 123),Z679⟩,⟨Z1505,Z5270,Z1505,Z1505⟩,⟨Z2217,Z6176,Z2217,Z2217⟩,⟨(R u51 Z3008 51),(R Z6830 u68 68),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z1016,(R Z4911 u78 78),(R Z7595 u123 123),Z1016⟩,⟨(R u96 Z1644 96),Z5488,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2346,Z6363,Z2346,Z2346⟩,⟨(R u119 Z3251 119),Z6960,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z267,Z3555,(R Z7213 u123 123),Z267⟩,⟨(R u96 Z1238 96),(R Z5062 u78 78),(R Z7766 u123 123),(R u96 Z1238 96)⟩,⟨Z1960,Z5815,Z1960,Z1960⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6620,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z519,Z3814,Z7346,Z519⟩,⟨(R Z1409 u123 123),Z5194,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6047,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6767 u68 68),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z742,Z4774,Z7505,Z742⟩,⟨(R u32 Z1522 32),Z5303,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z6208,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3105,(R Z6851 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z4932,Z7624,(R (R Z1089 u69 69) u81 81)⟩,⟨Z1723,Z5548,Z1723,Z1723⟩,⟨(R u112 Z2386 112),Z6406,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3322,Z6993,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3618,(R Z7236 u123 123),(R u67 Z331 67)⟩,⟨(R Z1302 u81 81),(R Z5083 u78 78),(R Z7810 u123 123),(R Z1302 u81 81)⟩,⟨Z1990,Z5866,Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z6708,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u67 Z558 67),Z3860,Z7401,(R u67 Z558 67)⟩,⟨(R u96 Z1446 96),Z5224,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2168,Z6074,Z2168,Z2168⟩,⟨(R u113 Z2937 113),(R Z6790 u68 68),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z777,Z4816,Z7536,Z777⟩,⟨(R u32 Z1573 32),Z5351,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2306,Z6274,Z2306,Z2306⟩,⟨Z3151,(R (R Z6883 u68 68) u123 123),Z3151,Z3151⟩⟩,⟨⟨Z1125,Z4952,Z7657,Z1125⟩,⟨(R u67 Z1798 67),Z5649,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2431 112),Z6452,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3397,Z7069,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z366,Z3672,Z7264,Z366⟩,⟨Z1339,(R Z5128 u78 78),Z1339,Z1339⟩,⟨(R u119 Z2022 119),(R Z5960 u68 68),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6730 u68 68),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z621,Z3876,Z7424,Z621⟩,⟨Z1482,Z5247,Z1482,Z1482⟩,⟨Z2187,Z6122,Z2187,Z2187⟩,⟨Z2984,(R Z6809 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4874,Z7573,(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1605 96),Z5427,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2330,Z6314,Z2330,Z2330⟩,⟨Z3181,Z6923,Z3181,Z3181⟩⟩,⟨⟨Z1147,Z4994,Z7690,Z1147⟩,⟨Z1873,Z5704,Z1873,Z1873⟩,⟨(R u48 Z2466 48),Z6498,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3447,Z7119,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3456,Z7142,(R u2 (R u1 Z38 1) 2)⟩,⟨Z1165,Z5003,Z7697,Z1165⟩,⟨Z1899,Z5712,Z1899,Z1899⟩,⟨(R u112 Z2474 112),Z6524,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z378,Z3682,(R Z7285 u123 123),Z378⟩,⟨Z1348,(R Z5139 u78 78),Z1348,Z1348⟩,⟨(R u48 Z2039 48),(R Z5974 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2768,(R Z6736 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3881,(R Z7442 u123 123),(R (R Z643 u5 5) u9 9)⟩,⟨Z1488,Z5258,Z1488,Z1488⟩,⟨Z2193,Z6138,Z2193,Z2193⟩,⟨Z2991,(R (R Z6816 u68 68) u123 123),Z2991,Z2991⟩⟩,⟨⟨(R u51 Z954 51),Z4888,Z7579,(R u51 Z954 51)⟩,⟨(R u32 Z1627 32),Z5454,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2335,Z6332,Z2335,Z2335⟩,⟨Z3205,Z6946,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3522,Z7189,(R u2 Z153 2)⟩,⟨Z1195,Z5041,Z7726,Z1195⟩,⟨Z1946,Z5752,Z1946,Z1946⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6576,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨(R u2 Z476 2),Z3741,Z7323,(R u2 Z476 2)⟩,⟨Z1374,(R Z5173 u78 78),Z1374,Z1374⟩,⟨Z2084,Z6030,Z2084,Z2084⟩,⟨Z2786,(R Z6754 u68 68),Z2786,Z2786⟩⟩,⟨⟨Z694,(R Z4757 u78 78),Z7492,Z694⟩,⟨Z1510,Z5280,Z1510,Z1510⟩,⟨Z2237,Z6184,Z2237,Z2237⟩,⟨(R u51 Z3019 51),(R (R Z6837 u68 68) u123 123),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u116 Z1028 116),Z4921,Z7602,(R u116 Z1028 116)⟩,⟨(R u96 Z1649 96),Z5498,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2352 48),Z6370,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,Z6966,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z3564,Z7218,(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R u96 Z1247 96),(R Z5068 u78 78),Z7775,(R u96 Z1247 96)⟩,⟨Z1968,Z5841,Z1968,Z1968⟩,⟨(R u116 Z2671 116),Z6636,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3828,Z7361,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5199,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2144,Z6056,Z2144,Z2144⟩,⟨(R Z2864 u55 55),(R Z6772 u68 68),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z761,Z4781,Z7517,Z761⟩,⟨(R u32 Z1533 32),Z5308,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z6237,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6860 u68 68),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z1095,Z4939,Z7633,Z1095⟩,⟨Z1752,Z5583,Z1752,Z1752⟩,⟨(R u48 Z2404 48),Z6416,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,(R Z7007 u123 123),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3653,(R Z7246 u123 123),(R u67 Z343 67)⟩,⟨Z1311,(R Z5093 u78 78),(R Z7832 u123 123),Z1311⟩,⟨Z2004,Z5872,Z2004,Z2004⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z6716 u68 68),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z590,Z3865,Z7410,Z590⟩,⟨(R u96 Z1457 96),Z5232,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2176,(R Z6094 u123 123),Z2176,Z2176⟩,⟨Z2959,(R Z6795 u68 68),Z2959,Z2959⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4843,(R Z7544 u123 123),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1578 32),Z5368,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,Z6292,Z2312,Z2312⟩,⟨Z3156,Z6903,Z3156,Z3156⟩⟩,⟨⟨Z1131,Z4967,(R Z7665 u123 123),Z1131⟩,⟨(R Z1839 u52 52),Z5669,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2436 112),Z6462,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3427,(R Z7093 u123 123),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3465,Z7147,(R u2 (R u1 Z42 1) 2)⟩,⟨(R u119 Z1178 119),Z5013,(R Z7703 u123 123),(R u119 Z1178 119)⟩,⟨(R Z1918 u97 97),Z5727,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u112 Z2478 112),Z6534,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z400 u68 68),Z3699,Z7307,(R Z400 u68 68)⟩,⟨Z1354,(R Z5144 u78 78),Z1354,Z1354⟩,⟨(R u48 Z2048 48),(R Z5990 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2774,(R Z6740 u68 68),Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),Z3886,Z7452,(R (R (R Z666 u69 69) u73 73) u78 78)⟩,⟨Z1498,Z5262,Z1498,Z1498⟩,⟨Z2203,Z6160,Z2203,Z2203⟩,⟨Z2995,(R Z6820 u68 68),Z2995,Z2995⟩⟩,⟨⟨(R u67 Z970 67),Z4900,(R Z7586 u123 123),(R u67 Z970 67)⟩,⟨(R u32 Z1633 32),Z5466,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2339,(R Z6344 u123 123),Z2339,Z2339⟩,⟨Z3210,Z6950,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z161,Z3530,Z7203,Z161⟩,⟨(R u32 Z1216 32),Z5053,Z7736,(R u32 Z1216 32)⟩,⟨Z1953,Z5805,Z1953,Z1953⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6593 u123 123),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),Z3760,(R Z7330 u123 123),(R (R (R Z506 u66 66) u73 73) u78 78)⟩,⟨Z1380,(R Z5184 u78 78),Z1380,Z1380⟩,⟨Z2110,Z6036,Z2110,Z2110⟩,⟨(R u119 Z2821 119),(R Z6759 u68 68),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z735,(R Z4762 u78 78),Z7498,Z735⟩,⟨Z1514,Z5288,Z1514,Z1514⟩,⟨(R Z2241 u123 123),Z6192,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3068,(R Z6841 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z1044,Z4925,Z7607,Z1044⟩,⟨(R u96 Z1653 96),Z5508,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2362 48),Z6384,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6973,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z309,Z3595,Z7224,Z309⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z5072 u78 78),Z7781,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1972,Z5851,Z1972,Z1972⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6650,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z545,Z3832,Z7369,Z545⟩,⟨(R u32 Z1426 32),Z5206,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2158,Z6062,Z2158,Z2158⟩,⟨(R u119 Z2870 119),(R Z6779 u68 68),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z765,Z4804,Z7526,Z765⟩,⟨(R u96 Z1547 96),Z5338,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z6248,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3132,(R Z6866 u68 68),Z3132,Z3132⟩⟩,⟨⟨Z1105,Z4944,Z7643,Z1105⟩,⟨(R (R Z1761 u66 66) u97 97),Z5597,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2408 48),Z6432,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3341,(R Z7036 u123 123),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3661,(R Z7255 u123 123),(R Z350 u69 69)⟩,⟨Z1327,(R Z5104 u78 78),Z1327,Z1327⟩,⟨(R u119 Z2013 119),Z5903,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2734,(R Z6721 u68 68),Z2734,Z2734⟩⟩,⟨⟨Z607,Z3869,Z7414,Z607⟩,⟨Z1472,Z5239,Z1472,Z1472⟩,⟨Z2180,Z6100,Z2180,Z2180⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6799 u68 68),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u2 Z900 2),Z4854,(R Z7559 u123 123),(R u2 Z900 2)⟩,⟨(R u32 Z1582 32),Z5388,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2316,Z6300,Z2316,Z2316⟩,⟨Z3166,Z6907,Z3166,Z3166⟩⟩,⟨⟨Z1138,Z4974,Z7672,Z1138⟩,⟨(R u116 Z1847 116),Z5679,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2457 48),Z6484,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,Z7099,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3503,Z7155,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1186,Z5020,Z7709,Z1186⟩,⟨(R (R Z1923 u69 69) u97 97),Z5743,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u112 Z2482 112),Z6542,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z405 u68 68),Z3706,Z7312,(R Z405 u68 68)⟩,⟨Z1358,(R Z5151 u78 78),Z1358,Z1358⟩,⟨(R u112 Z2065 112),(R Z6002 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2778,(R (R Z6746 u68 68) u123 123),Z2778,Z2778⟩⟩,⟨⟨Z676,Z4740,(R Z7459 u123 123),Z676⟩,⟨Z1502,Z5266,Z1502,Z1502⟩,⟨Z2209,Z6168,Z2209,Z2209⟩,⟨Z3005,(R Z6826 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z992,(R Z4905 u78 78),Z7590,Z992⟩,⟨(R u32 Z1640 32),Z5476,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2343,Z6356,Z2343,Z2343⟩,⟨Z3234,(R Z6957 u123 123),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z262,Z3536,Z7207,Z262⟩,⟨(R u96 Z1229 96),(R Z5058 u78 78),(R Z7746 u123 123),(R u96 Z1229 96)⟩,⟨Z1957,Z5812,Z1957,Z1957⟩,⟨(R u113 Z2556 113),Z6600,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z3764,(R Z7341 u123 123),(R (R Z511 u66 66) u78 78)⟩,⟨Z1398,(R Z5191 u78 78),Z1398,Z1398⟩,⟨(R Z2130 u97 97),Z6043,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u119 Z2833 119),(R Z6764 u68 68),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z739,Z4770,Z7502,Z739⟩,⟨Z1518,Z5297,Z1518,Z1518⟩,⟨(R u48 Z2254 48),Z6202,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3078 u52 52),(R Z6847 u68 68),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4929,Z7615,(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1657 96),Z5541,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2376 112),Z6400,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6990 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3615,Z7229,(R (R Z322 u3 3) u5 5)⟩,⟨Z1287,(R Z5078 u78 78),(R Z7796 u123 123),Z1287⟩,⟨Z1976,Z5862,Z1976,Z1976⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6686,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u67 Z555 67),Z3854,Z7380,(R u67 Z555 67)⟩,⟨(R u96 Z1440 96),Z5216,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2165,Z6068,Z2165,Z2165⟩,⟨(R u113 Z2927 113),(R Z6784 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z773,Z4811,Z7531,Z773⟩,⟨(R u96 Z1560 96),Z5346,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2300,Z6262,Z2300,Z2300⟩,⟨Z3143,(R Z6877 u68 68),Z3143,Z3143⟩⟩,⟨⟨Z1121,Z4949,Z7651,Z1121⟩,⟨(R u51 Z1782 51),Z5623,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2428 112),Z6446,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3393,Z7044,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z357,Z3668,Z7260,Z357⟩,⟨Z1335,(R Z5116 u78 78),Z1335,Z1335⟩,⟨Z2018,Z5951,Z2018,Z2018⟩,⟨Z2754,(R Z6726 u68 68),Z2754,Z2754⟩⟩,⟨⟨(R Z616 u68 68),Z3873,Z7420,(R Z616 u68 68)⟩,⟨Z1477,Z5243,Z1477,Z1477⟩,⟨Z2184,Z6112,Z2184,Z2184⟩,⟨Z2978,(R Z6806 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z924,Z4860,Z7569,Z924⟩,⟨(R u96 Z1602 96),Z5414,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2327,Z6308,Z2327,Z2327⟩,⟨Z3176,(R Z6915 u123 123),Z3176,Z3176⟩⟩,⟨⟨Z1142,Z4981,(R Z7687 u123 123),Z1142⟩,⟨(R u116 Z1858 116),Z5697,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2462 48),Z6492,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3443,Z7108,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3515,Z7178,(R u67 (R u65 Z129 65) 67)⟩,⟨(R u119 Z1190 119),Z5030,Z7715,(R u119 Z1190 119)⟩,⟨Z1931,Z5748,Z1931,Z1931⟩,⟨(R u112 Z2487 112),Z6560,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z472,Z3716,Z7319,Z472⟩,⟨Z1368,(R Z5160 u78 78),Z1368,Z1368⟩,⟨(R u112 Z2073 112),(R Z6020 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2782,(R Z6750 u68 68),Z2782,Z2782⟩⟩,⟨⟨Z680,(R Z4753 u78 78),(R Z7488 u123 123),Z680⟩,⟨Z1506,Z5271,Z1506,Z1506⟩,⟨Z2219,Z6178,Z2219,Z2219⟩,⟨Z3009,(R Z6831 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z1017,(R Z4912 u78 78),Z7596,Z1017⟩,⟨(R u96 Z1645 96),Z5494,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2347,Z6364,Z2347,Z2347⟩,⟨(R u119 Z3252 119),Z6961,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z289,Z3557,Z7214,Z289⟩,⟨(R u96 Z1241 96),(R Z5063 u78 78),(R Z7768 u123 123),(R u96 Z1241 96)⟩,⟨Z1962,Z5816,Z1962,Z1962⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6622 u123 123),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z522,Z3816,Z7353,Z522⟩,⟨(R Z1410 u123 123),Z5195,(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6048,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6768 u68 68),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z743,Z4776,Z7511,Z743⟩,⟨(R u32 Z1523 32),Z5304,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z6224,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3108,(R Z6853 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R Z1090 u81 81),Z4933,(R Z7625 u123 123),(R Z1090 u81 81)⟩,⟨(R u2 Z1730 2),Z5549,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2388 112),Z6408,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3324,(R Z6999 u123 123),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3619,Z7237,(R u67 Z332 67)⟩,⟨(R (R Z1304 u73 73) u81 81),(R Z5085 u78 78),(R Z7815 u123 123),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1992,Z5867,Z1992,Z1992⟩,⟨(R u113 Z2713 113),(R Z6712 u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z561 u73 73),Z3861,Z7402,(R Z561 u73 73)⟩,⟨(R u96 Z1450 96),Z5225,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2169,Z6076,Z2169,Z2169⟩,⟨(R u113 Z2939 113),(R (R Z6791 u68 68) u123 123),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4818,(R Z7537 u123 123),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1574 32),Z5353,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2307,Z6276,Z2307,Z2307⟩,⟨Z3152,Z6887,Z3152,Z3152⟩⟩,⟨⟨Z1126,Z4956,(R Z7658 u123 123),Z1126⟩,⟨(R u67 Z1800 67),Z5658,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2432 112),Z6454,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3399,Z7072,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z372,Z3675,(R Z7270 u123 123),Z372⟩,⟨Z1341,(R Z5132 u78 78),Z1341,Z1341⟩,⟨(R u119 Z2023 119),(R Z5962 u68 68),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2758 u53 53),(R Z6731 u68 68),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z622,Z3877,Z7425,Z622⟩,⟨Z1483,Z5252,Z1483,Z1483⟩,⟨Z2188,Z6124,Z2188,Z2188⟩,⟨Z2985,(R Z6810 u68 68),Z2985,Z2985⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4875,Z7575,(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1606 96),Z5429,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2331,Z6318,Z2331,Z2331⟩,⟨Z3182,Z6932,Z3182,Z3182⟩⟩,⟨⟨Z1148,Z4996,Z7692,Z1148⟩,⟨(R (R Z1892 u33 33) u53 53),Z5706,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u48 Z2468 48),Z6502,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3451,Z7128,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3458,(R Z7143 u123 123),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1173 u55 55),Z5004,Z7698,(R Z1173 u55 55)⟩,⟨Z1900,Z5714,Z1900,Z1900⟩,⟨(R u112 Z2475 112),(R Z6528 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z379,Z3684,(R Z7292 u123 123),Z379⟩,⟨Z1349,(R Z5140 u78 78),Z1349,Z1349⟩,⟨(R u48 Z2044 48),(R Z5978 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2769,(R Z6737 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3883,Z7443,(R (R Z644 u5 5) u9 9)⟩,⟨Z1489,Z5259,Z1489,Z1489⟩,⟨Z2198,Z6150,Z2198,Z2198⟩,⟨Z2992,(R Z6817 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4889,Z7580,(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1628 32),Z5455,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2336,Z6338,Z2336,Z2336⟩,⟨Z3206,Z6947,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3524,Z7190,(R u2 Z154 2)⟩,⟨(R u32 Z1209 32),Z5044,(R Z7732 u123 123),(R u32 Z1209 32)⟩,⟨Z1948,Z5776,Z1948,Z1948⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6584,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z478,Z3756,Z7324,Z478⟩,⟨Z1375,(R Z5177 u78 78),Z1375,Z1375⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6032,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2815 119),(R Z6755 u68 68),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z695,(R Z4759 u78 78),Z7493,Z695⟩,⟨Z1511,Z5283,Z1511,Z1511⟩,⟨(R Z2238 u123 123),Z6186,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3052,(R Z6838 u68 68),Z3052,Z3052⟩⟩,⟨⟨(R u116 Z1030 116),Z4922,(R Z7603 u123 123),(R u116 Z1030 116)⟩,⟨(R u96 Z1650 96),Z5504,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2359 48),Z6371,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6968,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u78 78),Z3566,Z7219,(R (R Z299 u66 66) u78 78)⟩,⟨Z1254,(R Z5069 u78 78),Z7777,Z1254⟩,⟨Z1969,Z5842,Z1969,Z1969⟩,⟨(R u116 Z2672 116),Z6644,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3829,Z7362,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5200,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2145,Z6058,Z2145,Z2145⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z6774 u68 68),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z762,Z4782,(R Z7520 u123 123),Z762⟩,⟨(R u32 Z1534 32),Z5309,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),Z6238,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6861 u68 68) u123 123),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z1099,Z4940,Z7634,Z1099⟩,⟨Z1755,Z5589,Z1755,Z1755⟩,⟨(R u48 Z2405 48),Z6418,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,Z7008,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3654,Z7248,(R u67 Z344 67)⟩,⟨Z1315,(R Z5097 u78 78),(R Z7846 u123 123),Z1315⟩,⟨(R u119 Z2006 119),Z5879,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2724 113),(R Z6717 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z591,Z3866,Z7411,Z591⟩,⟨(R u96 Z1458 96),Z5233,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2177,(R Z6095 u123 123),Z2177,Z2177⟩,⟨Z2962,(R Z6796 u68 68),Z2962,Z2962⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4848,Z7545,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1579 32),Z5375,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2313,Z6294,Z2313,Z2313⟩,⟨Z3157,Z6904,Z3157,Z3157⟩⟩,⟨⟨Z1133,Z4968,Z7666,Z1133⟩,⟨(R Z1844 u52 52),Z5671,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2437 112),Z6464,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3432,Z7096,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3467,Z7149,(R u2 (R u1 Z43 1) 2)⟩,⟨(R u119 Z1181 119),Z5016,Z7704,(R u119 Z1181 119)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5733,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2479 112),Z6536,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z401 u68 68),Z3701,Z7308,(R Z401 u68 68)⟩,⟨Z1355,(R Z5145 u78 78),Z1355,Z1355⟩,⟨(R u48 Z2050 48),(R Z5994 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2775,(R Z6741 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z4733 u78 78),Z7453,(R (R Z668 u69 69) u78 78)⟩,⟨Z1499,Z5263,Z1499,Z1499⟩,⟨Z2204,(R Z6162 u123 123),Z2204,Z2204⟩,⟨Z2996,(R Z6821 u68 68),Z2996,Z2996⟩⟩,⟨⟨(R u67 Z979 67),Z4902,Z7587,(R u67 Z979 67)⟩,⟨(R u32 Z1635 32),Z5467,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2340,Z6346,Z2340,Z2340⟩,⟨Z3211,Z6951,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z247,Z3531,Z7204,Z247⟩,⟨(R u32 Z1218 32),Z5055,Z7738,(R u32 Z1218 32)⟩,⟨Z1954,Z5806,Z1954,Z1954⟩,⟨(R u113 Z2553 113),(R Z6594 u123 123),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),Z3761,Z7331,(R (R (R Z507 u66 66) u73 73) u78 78)⟩,⟨Z1388,(R Z5185 u78 78),Z1388,Z1388⟩,⟨Z2112,Z6038,Z2112,Z2112⟩,⟨(R u119 Z2822 119),(R Z6761 u68 68),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z736,(R Z4763 u78 78),(R Z7499 u123 123),Z736⟩,⟨Z1515,Z5289,Z1515,Z1515⟩,⟨Z2242,Z6194,Z2242,Z2242⟩,⟨(R Z3073 u52 52),(R Z6843 u68 68),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4926,(R Z7610 u123 123),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u96 Z1654 96),Z5530,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2363 48),Z6392,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6980 u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z310,Z3596,(R Z7225 u123 123),Z310⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5075 u78 78),(R Z7789 u123 123),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1973,Z5857,Z1973,Z1973⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6652,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R u67 Z546 67),Z3842,Z7370,(R u67 Z546 67)⟩,⟨(R u32 Z1430 32),Z5211,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2159,Z6063,Z2159,Z2159⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z6780 u68 68),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z766,Z4806,Z7528,Z766⟩,⟨(R u96 Z1549 96),Z5340,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),Z6254,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3133,(R (R Z6867 u68 68) u123 123),Z3133,Z3133⟩⟩,⟨⟨Z1114,Z4945,Z7644,Z1114⟩,⟨(R (R Z1762 u66 66) u97 97),Z5601,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2409 48),Z6438,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3382,Z7039,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z353,Z3663,Z7256,Z353⟩,⟨Z1328,(R Z5105 u78 78),Z1328,Z1328⟩,⟨Z2014,Z5942,Z2014,Z2014⟩,⟨Z2748,(R Z6722 u68 68),Z2748,Z2748⟩⟩,⟨⟨(R Z612 u68 68),Z3870,Z7415,(R Z612 u68 68)⟩,⟨Z1474,Z5240,Z1474,Z1474⟩,⟨Z2181,Z6104,Z2181,Z2181⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6801 u68 68),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4855,(R Z7566 u123 123),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1599 96),Z5389,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2318,Z6302,Z2318,Z2318⟩,⟨Z3167,Z6908,Z3167,Z3167⟩⟩,⟨⟨Z1139,Z4976,(R Z7680 u123 123),Z1139⟩,⟨(R u116 Z1850 116),Z5692,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2458 48),(R Z6486 u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,Z7100,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3510,(R Z7170 u123 123),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u119 Z1187 119),Z5024,(R Z7710 u123 123),(R u119 Z1187 119)⟩,⟨Z1924,Z5744,Z1924,Z1924⟩,⟨(R u112 Z2483 112),Z6550,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z459,Z3708,Z7313,Z459⟩,⟨Z1359,(R Z5152 u78 78),Z1359,Z1359⟩,⟨(R u112 Z2067 112),(R Z6004 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2779,(R Z6747 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z677,Z4745,Z7460,Z677⟩,⟨Z1503,Z5267,Z1503,Z1503⟩,⟨Z2210,Z6170,Z2210,Z2210⟩,⟨Z3006,(R (R Z6827 u68 68) u123 123),Z3006,Z3006⟩⟩,⟨⟨(R Z1014 u52 52),(R Z4907 u78 78),Z7592,(R Z1014 u52 52)⟩,⟨(R u32 Z1642 32),Z5479,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2344,Z6359,Z2344,Z2344⟩,⟨(R Z3235 u55 55),Z6958,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z263,Z3540,Z7208,Z263⟩,⟨(R u96 Z1232 96),(R Z5059 u78 78),(R Z7752 u123 123),(R u96 Z1232 96)⟩,⟨Z1958,Z5813,Z1958,Z1958⟩,⟨(R u113 Z2557 113),Z6604,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z512,Z3810,Z7343,Z512⟩,⟨Z1407,(R Z5192 u78 78),Z1407,Z1407⟩,⟨(R (R Z2131 u73 73) u97 97),Z6044,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z6765 u68 68),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z740,Z4771,Z7503,Z740⟩,⟨(R u32 Z1520 32),Z5301,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),Z6204,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u116 Z3092 116),(R Z6848 u68 68),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z1070,Z4930,(R Z7616 u123 123),Z1070⟩,⟨(R u96 Z1658 96),Z5543,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2377 112),Z6402,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3318,Z6991,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3616,Z7230,(R (R Z323 u3 3) u5 5)⟩,⟨Z1293,(R Z5080 u78 78),(R Z7801 u123 123),Z1293⟩,⟨Z1977,Z5864,Z1977,Z1977⟩,⟨(R u116 Z2680 116),Z6688,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u67 Z556 67),Z3858,(R Z7397 u123 123),(R u67 Z556 67)⟩,⟨(R u96 Z1444 96),Z5217,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2166,Z6070,Z2166,Z2166⟩,⟨(R u113 Z2928 113),(R Z6785 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z774,Z4812,Z7532,Z774⟩,⟨(R Z1570 u78 78),Z5347,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨Z2302,Z6266,Z2302,Z2302⟩,⟨Z3147,(R (R Z6881 u68 68) u123 123),Z3147,Z3147⟩⟩,⟨⟨Z1122,Z4950,Z7652,Z1122⟩,⟨(R (R Z1787 u3 3) u33 33),Z5624,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2429 112),Z6450,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3394,(R Z7051 u123 123),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z359,Z3670,Z7262,Z359⟩,⟨Z1336,(R Z5122 u78 78),Z1336,Z1336⟩,⟨(R u119 Z2019 119),(R Z5954 u68 68),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6728 u68 68),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z617 u68 68),Z3874,(R Z7421 u123 123),(R Z617 u68 68)⟩,⟨Z1480,Z5244,Z1480,Z1480⟩,⟨Z2185,Z6118,Z2185,Z2185⟩,⟨Z2979,(R Z6807 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z927,Z4869,Z7570,Z927⟩,⟨(R u96 Z1603 96),Z5416,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2328,Z6310,Z2328,Z2328⟩,⟨Z3179,Z6916,Z3179,Z3179⟩⟩,⟨⟨Z1143,Z4983,Z7688,Z1143⟩,⟨(R Z1866 u68 68),Z5700,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u48 Z2463 48),Z6494,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3445,Z7109,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3517,Z7179,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u119 Z1192 119),Z5031,(R Z7716 u123 123),(R u119 Z1192 119)⟩,⟨Z1932,Z5749,Z1932,Z1932⟩,⟨(R u113 Z2507 113),Z6566,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u2 Z473 2),Z3733,Z7320,(R u2 Z473 2)⟩,⟨Z1370,(R Z5163 u78 78),Z1370,Z1370⟩,⟨(R u112 Z2074 112),(R (R Z6022 u68 68) u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2783,(R Z6751 u68 68),Z2783,Z2783⟩⟩,⟨⟨Z681,(R Z4754 u78 78),Z7489,Z681⟩,⟨Z1507,Z5272,Z1507,Z1507⟩,⟨Z2226,Z6179,Z2226,Z2226⟩,⟨(R u51 Z3016 51),(R Z6832 u68 68),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u116 Z1019 116),(R Z4913 u78 78),Z7597,(R u116 Z1019 116)⟩,⟨(R u96 Z1646 96),Z5495,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2349 48),Z6365,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3253,Z6962,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z3559,Z7215,(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨(R u96 Z1242 96),(R Z5064 u78 78),Z7769,(R u96 Z1242 96)⟩,⟨Z1963,Z5834,Z1963,Z1963⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6624 u123 123),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z531,Z3823,Z7355,Z531⟩,⟨(R Z1411 u123 123),Z5196,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2136,Z6050,Z2136,Z2136⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6769 u68 68),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z747,Z4778,Z7512,Z747⟩,⟨(R u32 Z1530 32),Z5305,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),(R Z6226 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3109,(R (R Z6854 u68 68) u123 123),Z3109,Z3109⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z4934,(R Z7630 u123 123),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5558,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2401,Z6410,Z2401,Z2401⟩,⟨Z3326,Z7001,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3620,Z7238,(R u67 Z333 67)⟩,⟨(R (R Z1305 u73 73) u81 81),(R Z5087 u78 78),(R Z7817 u123 123),(R (R Z1305 u73 73) u81 81)⟩,⟨(R Z1998 u55 55),Z5868,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u113 Z2714 113),(R Z6713 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z567,Z3862,Z7403,Z567⟩,⟨(R u96 Z1451 96),Z5227,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2170,Z6084,Z2170,Z2170⟩,⟨(R Z2942 u123 123),(R Z6792 u68 68),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4820,Z7538,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1575 32),Z5358,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2309,Z6282,Z2309,Z2309⟩,⟨Z3153,Z6888,Z3153,Z3153⟩⟩,⟨⟨Z1127,Z4958,Z7659,Z1127⟩,⟨(R u67 Z1809 67),Z5661,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2433 112),Z6455,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3422,Z7082,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z374,Z3677,Z7271,Z374⟩,⟨Z1342,(R Z5133 u78 78),Z1342,Z1342⟩,⟨Z2025,(R Z5964 u68 68),Z2025,Z2025⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6732 u68 68),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z628,Z3878,Z7433,Z628⟩,⟨Z1484,Z5253,Z1484,Z1484⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨Z2988,(R Z6811 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4877,(R Z7576 u123 123),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1607 96),Z5430,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,Z6322,Z2332,Z2332⟩,⟨Z3184,Z6933,Z3184,Z3184⟩⟩,⟨⟨Z1149,Z4997,Z7694,Z1149⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5707,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2471 48),Z6504,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3452,Z7130,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40516 ok40516)
