import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s37623 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277139) (lf 738675003834531866) (lf 90117)) (node (lf 86441664234464075638292494) (lf 7527109338470707314718) (lf 1099008065544290386) (lf 86441664234464075638292494)) (node (lf 1056825) (lf 141304022614038) (lf 1056825) (lf 1056825)) (node (lf 14967070935) (lf 5682236762817187397644) (lf 14967070935) (lf 14967070935))) (node (node (lf 42334217674763) (lf 5756068777307456864272) (lf 90166933110820) (lf 42334217674763)) (node (lf 828759099802157192) (lf 9371765739143089799212) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 120410416455883) (lf 17249026086) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177937) (lf 1125997772773146636) (lf 16175177937) (lf 16175177937))) (node (node (lf 79724190736521) (lf 7822122132363240767512) (lf 13556564006) (lf 79724190736521)) (node (lf 102266796662930) (lf 7896161336625625464904) (lf 102266796662930) (lf 102266796662930)) (node (lf 185823237144659) (lf 141301337882706) (lf 185823237144659) (lf 185823237144659)) (node (lf 2105473) (lf 738668412133474318) (lf 2105473) (lf 2105473))) (node (node (lf 10330573015638421454856) (lf 9297933718055750565916) (lf 111063828316228) (lf 10330573015638421454856)) (node (lf 1531963) (lf 725164211797442572) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1062934183581794312) (lf 5973286937) (lf 5973286937)) (node (lf 3522847) (lf 693636813906198550) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 84669374971930) (lf 13221568645)) (node (lf 270365) (lf 9371864810638310735902) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 1157540563290570778) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 6567716507153875517452) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112709673787531) (lf 7895909104260166680592) (lf 882795693897973796) (lf 112709673787531)) (node (lf 130304007577741) (lf 7896161322331974303790) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 141300801765444) (lf 121509793849541) (lf 121509793849541)) (node (lf 138555110105268) (lf 945866981818122252) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 14161207443) (lf 7527046284777389129752) (lf 115456640434214) (lf 14161207443)) (node (lf 12416622757) (lf 9298239990318203011150) (lf 12416622757) (lf 12416622757)) (node (lf 12544200349672429731908) (lf 15839010934) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3293443) (lf 1062947378124177422) (lf 3293443) (lf 3293443))) (node (node (lf 32437673615371) (lf 9297996768450533867548) (lf 945863681806843972) (lf 32437673615371)) (node (lf 1126004373065261210) (lf 1098966829160628236) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1558296054712647706) (lf 74771488620552) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3195179) (lf 111060741046294) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740061028098951421956) (lf 3178869) (lf 1062957274534281242) (lf 9740061028098951421956)) (node (lf 99517413531813) (lf 6863008542915004121128) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924391109) (lf 141300801503268) (lf 116561924391109) (lf 116561924391109)) (node (lf 66528037642313) (lf 1062934183850229772) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789811215) (lf 6420241635954756255760) (lf 111061681225764) (lf 43432789811215)) (node (lf 12819226767) (lf 8855274924974350483510) (lf 12819226767) (lf 12819226767)) (node (lf 52232104501263) (lf 115459526115398) (lf 52232104501263) (lf 52232104501263)) (node (lf 136905641107641) (lf 137454792310796) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12147990661) (lf 7896161310237346398232) (lf 1062957276144894002) (lf 12147990661)) (node (lf 65424633258023) (lf 9372081028500401651824) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416773) (lf 630578721601978376) (lf 16443416773) (lf 16443416773)) (node (lf 3293453) (lf 1098956382189174798) (lf 3293453) (lf 3293453))) (node (node (lf 120407194820747) (lf 8043744272225569259548) (lf 115455700910150) (lf 120407194820747)) (node (lf 16980091067) (lf 141296774201358) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 882780298453483528) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522871) (lf 909834886935248918) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1812045835) (lf 3539321) (lf 1062964971115790362) (lf 1812045835)) (node (lf 22542605918217) (lf 9371846801737359360040) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745223) (lf 13556301857) (lf 57730333745223) (lf 57730333745223)) (node (lf 138554371571884) (lf 76970511876108) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 927828394321764490) (lf 9371846788543219826704) (lf 882803388063301670) (lf 927828394321764490)) (node (lf 11879686289) (lf 9372080996614564446262) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 115462277963858) (lf 7583965257) (lf 7583965257)) (node (lf 1711438235534327868) (lf 7231817309306648477710) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1252047977422454807) (lf 8855148809891132719132) (lf 137452510920754) (lf 1252047977422454807)) (node (lf 3825639465) (lf 88519813414920) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 6051207670890045292552) (lf 119311441748119) (lf 119311441748119)) (node (lf 3424537) (lf 78073245270030) (lf 3424537) (lf 3424537))) (node (node (lf 12684861595) (lf 6862963501421172195358) (lf 1098993771356258386) (lf 12684861595)) (node (lf 12819325111) (lf 141297310810134) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 129755929182216) (lf 14832804045) (lf 14832804045)) (node (lf 3162439) (lf 1098989369820086294) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 909817295017377818) (lf 1204363)) (node (lf 87421577519247) (lf 8855274911780210950174) (lf 137453047300178) (lf 87421577519247)) (node (lf 1564857) (lf 801729254693158938) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 7231763265011608305676) (lf 14967038159) (lf 14967038159))) (node (node (lf 24740957921293) (lf 6715299469142098378768) (lf 137449959637028) (lf 24740957921293)) (node (lf 483373) (lf 9371864818334892130348) (lf 483373) (lf 483373)) (node (lf 119860593524939) (lf 945853789087875122) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727597867093) (lf 882782499758440460) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 97316510998665) (lf 6420178589958019465240) (lf 134148203790374) (lf 97316510998665)) (node (lf 64325255864357) (lf 9150548940839411433544) (lf 64325255864357) (lf 64325255864357)) (node (lf 119861130461395) (lf 115459526410322) (lf 119861130461395) (lf 119861130461395)) (node (lf 1056881) (lf 111060204175374) (lf 1056881) (lf 1056881))) (node (node (lf 10268893321) (lf 8043591149838238384156) (lf 1098986069003124804) (lf 10268893321)) (node (lf 4228341787) (lf 801729253753634828) (lf 4228341787) (lf 4228341787)) (node (lf 16711885015) (lf 6567779555349635563528) (lf 16711885015) (lf 16711885015)) (node (lf 3309861) (lf 7231862349700968775702) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1351813) (lf 3539297) (lf 137449288548378) (lf 1351813)) (node (lf 1319069) (lf 9298122870339612098590) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 141303083122714) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 7748308127873434304524) (lf 2105567) (lf 2105567))) (node (node (lf 95118293082253) (lf 6715326490739862650896) (lf 1126007669988556836) (lf 95118293082253)) (node (lf 130304812884109) (lf 9150666020136072118318) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793849485) (lf 141300398358596) (lf 121509793849485) (lf 121509793849485)) (node (lf 69827109511255) (lf 111060070613004) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10537345171) (lf 9371765728147973521432) (lf 7919697958) (lf 10537345171)) (node (lf 16443154597) (lf 9298122900026426048596) (lf 16443154597) (lf 16443154597)) (node (lf 134704738771155) (lf 141304023384180) (lf 134704738771155) (lf 134704738771155)) (node (lf 3416479) (lf 882783596988366862) (lf 3416479) (lf 3416479))) (node (node (lf 10404224882845128286218) (lf 7822320292945868685340) (lf 137452107661380) (lf 10404224882845128286218)) (node (lf 4094124077) (lf 725162012908371982) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066955) (lf 129751499194376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326251) (lf 1098960780235423766) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110512261111941) (lf 3342709) (lf 111061009743898) (lf 110512261111941)) (node (lf 98967590600869) (lf 9150404808059149271080) (lf 98967590600869) (lf 98967590600869)) (node (lf 116561924366468) (lf 141303083204644) (lf 116561924366468) (lf 116561924366468)) (node (lf 1621361844068098120) (lf 6567779557548658819084) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 43433863536651) (lf 6862972500923845558288) (lf 9002956954059747770404) (lf 43433863536651)) (node (lf 3288719377) (lf 9150485880549023481910) (lf 3288719377) (lf 3288719377)) (node (lf 14966972619) (lf 15839010886) (lf 14966972619) (lf 14966972619)) (node (lf 140754200232120) (lf 5682272792713718054926) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 810733705035399300) (lf 9298239960631389061144) (lf 111062620356658) (lf 810733705035399300)) (node (lf 93696104730989123407757334) (lf 141303619682337) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587159) (lf 5534662808028219293704) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326223) (lf 111060204716046) (lf 3326223) (lf 3326223))) (node (node (lf 6862900449933387776138) (lf 9150566931048665137180) (lf 137453047005254) (lf 6862900449933387776138)) (node (lf 12684992669) (lf 1157540562485264398) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 1062957273326321672) (lf 8389369947) (lf 8389369947)) (node (lf 3408193) (lf 882787998256103446) (lf 3408193) (lf 3408193)))) (node (node (node (lf 221195) (lf 3391869) (lf 129752707694618) (lf 221195)) (node (lf 57727649128485) (lf 7896161319033439420456) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 115454224154657) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114734799) (lf 129751767629836) (lf 17114734799) (lf 17114734799))) (node (node (lf 1187857) (lf 9371864802941729341456) (lf 97863514603558) (lf 1187857)) (node (lf 16174686353) (lf 8043735281518988918842) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 17248632936) (lf 14027448521) (lf 14027448521)) (node (lf 139105067245757) (lf 1062934183984447502) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100615582834835) (lf 6346436651858344083484) (lf 945853786202193970) (lf 100615582834835)) (node (lf 8120639529) (lf 1157540562082611208) (lf 8120639529) (lf 8120639529)) (node (lf 999917878962176150) (lf 909809597227909128) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195163) (lf 1098956382323769358) (lf 3195163) (lf 3195163))) (node (node (lf 12684861581) (lf 6862972508620426952734) (lf 134153975529576) (lf 12684861581)) (node (lf 12819292335) (lf 88520752939030) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 945830695518486536) (lf 14832738461) (lf 14832738461)) (node (lf 3293511) (lf 1062964970847354902) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 2483101701) (lf 3359063) (lf 9002749782979330211866) (lf 2483101701)) (node (lf 122606218043535) (lf 7600959365160463040542) (lf 134148338385000) (lf 122606218043535)) (node (lf 1548473) (lf 1157532866709061658) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 639588119879991308) (lf 17114587295) (lf 17114587295))) (node (node (lf 42333143932933) (lf 7895891089861657165840) (lf 7748434241857140441124) (lf 42333143932933)) (node (lf 483339) (lf 7896026214343152943150) (lf 483339) (lf 483339)) (node (lf 1679437) (lf 141299190513714) (lf 1679437) (lf 1679437)) (node (lf 1675407239156768820) (lf 1126007668377944076) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7674638256168252850312) (lf 7822131139562495524888) (lf 13556842534) (lf 7674638256168252850312)) (node (lf 101716973740197) (lf 9372026963314640552008) (lf 101716973740197) (lf 101716973740197)) (node (lf 119861130453138) (lf 17248911464) (lf 119861130453138) (lf 119861130453138)) (node (lf 2105585) (lf 1098956382188912654) (lf 2105585) (lf 2105585))) (node (node (lf 14563877001) (lf 9371765730346996776988) (lf 111063828594756) (lf 14563877001)) (node (lf 138001394393243) (lf 141296639983628) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368537) (lf 7748371176069194350600) (lf 14564368537) (lf 14564368537)) (node (lf 3227943) (lf 738672809240461334) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 7748434236359582302234) (lf 13745036271621)) (node (lf 29140078370853) (lf 9371927861033094037534) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953868503918762827780) (lf 141297579900954) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 2105565) (lf 6051225687487578062860) (lf 2105565) (lf 2105565))) (node (node (lf 6346382602072256233604) (lf 7600770206279531741200) (lf 129753378504740) (lf 6346382602072256233604)) (node (lf 1062952877965025420) (lf 9371765743541136310324) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306960629957) (lf 107760058925089) (lf 130306960629957) (lf 130306960629957)) (node (lf 1684415537923154006) (lf 9002956940865608237068) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14295474323) (lf 7896107267041817853976) (lf 16779149350) (lf 14295474323)) (node (lf 31339772796951) (lf 9150666042126304673878) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470319301) (lf 5682227753418909384712) (lf 134704470319301) (lf 134704470319301)) (node (lf 3547567) (lf 1062957273728974862) (lf 3547567) (lf 3547567))) (node (node (lf 87421711769739) (lf 9298059818845317169180) (lf 1126034060415500356) (lf 87421711769739)) (node (lf 4094074909) (lf 738668406630522894) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 801715505160667144) (lf 138003407855819) (lf 138003407855819)) (node (lf 3506479) (lf 801723201742061590) (lf 3506479) (lf 3506479)))) (node (node (node (lf 110512261243017) (lf 3309943) (lf 1098962979258941466) (lf 110512261243017)) (node (lf 30239724216359) (lf 8855274917277769089064) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167279687) (lf 137449960644644) (lf 179226167279687) (lf 179226167279687)) (node (lf 139104396091597) (lf 7748371178268217606156) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961593105863934074890) (lf 9371765723749927010320) (lf 1098968476817358884) (lf 9961593105863934074890)) (node (lf 7583703085) (lf 7896161326730020814902) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 10805493830) (lf 1712209) (lf 1712209)) (node (lf 139654890217658) (lf 675618014128947214) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 954862087519223940) (lf 6420178592157042720796) (lf 1098976173398474802) (lf 954862087519223940)) (node (lf 104465954169010) (lf 725162012505718792) (lf 104465954169010) (lf 104465954169010)) (node (lf 65426781003847) (lf 639585918575034376) (lf 65426781003847) (lf 65426781003847)) (node (lf 3490065) (lf 137452510625806) (lf 3490065) (lf 3490065))) (node (node (lf 8043618171440365453450) (lf 9372026939125384740892) (lf 16778068038) (lf 8043618171440365453450)) (node (lf 4228341815) (lf 1157559254183215118) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 945830694041993224) (lf 6241820701) (lf 6241820701)) (node (lf 3522881) (lf 82470351978518) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10403045515) (lf 3506557) (lf 137454792425498) (lf 10403045515)) (node (lf 89464347826477860678565896) (lf 9298122875837170237480) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455598217) (lf 17247830054) (lf 114912455598217) (lf 114912455598217)) (node (lf 2089135) (lf 7231925394598193938444) (lf 2089135) (lf 2089135))) (node (node (lf 26939175854089) (lf 9298239956233342550032) (lf 107756837699622) (lf 26939175854089)) (node (lf 168229171789875) (lf 9150566947541339553850) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948557) (lf 134153975636084) (lf 16174948557) (lf 16174948557)) (node (lf 9445872513899808129212) (lf 6567779558648170446862) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782161559) (lf 7822176177757792567324) (lf 97864454570034) (lf 118209782161559)) (node (lf 12416639129) (lf 1098966828892192776) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 6051225685288554807304) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 693636808537489430) (lf 3375389) (lf 3375389))) (node (node (lf 17044242358287) (lf 8043591150937750011934) (lf 15839346806) (lf 17044242358287)) (node (lf 17114325167) (lf 1157540563022135318) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 74774710386696) (lf 6376087631) (lf 6376087631)) (node (lf 3391821) (lf 1098960780235964438) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 4630814725) (lf 3539291) (lf 882790193923670042) (lf 4630814725)) (node (lf 8191210140627843104910) (lf 8855337962174994251806) (lf 137455329968244) (lf 8191210140627843104910)) (node (lf 1515697) (lf 111061480194074) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 1125977981563551756) (lf 761945) (lf 761945))) (node (node (lf 81000834017446539126980612) (lf 6715317483540607893520) (lf 1125997774383759396) (lf 81000834017446539126980612)) (node (lf 3020201997) (lf 7822320302841473335342) (lf 3020201997) (lf 3020201997)) (node (lf 12249052440094493409292) (lf 141300398080068) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 139104933028021) (lf 129751767891980) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1466515) (lf 9371657641756916432920) (lf 16778870822) (lf 1466515)) (node (lf 134702859460787) (lf 9372026965513663807564) (lf 134702859460787) (lf 134702859460787)) (node (lf 51132995625029) (lf 17247944808) (lf 51132995625029) (lf 51132995625029)) (node (lf 3219847) (lf 801718803695550478) (lf 3219847) (lf 3219847))) (node (node (lf 50029859676187) (lf 7822257242551085383708) (lf 137452511068228) (lf 50029859676187)) (node (lf 138001260109979) (lf 945844441829752844) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794139) (lf 738665113598590984) (lf 1794139) (lf 1794139)) (node (lf 3408169) (lf 1125990076862726166) (lf 3408169) (lf 3408169)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 882790194058133530) (lf 22541666230281)) (node (lf 1315079681447624741) (lf 8043555127638289121320) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747322053) (lf 1157522971775352868) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 693631313126834188) (lf 1777825) (lf 1777825))) (node (node (lf 7527046286980775231620) (lf 7379454313390888255504) (lf 945866983428735012) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 9372062981116543303732) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132620) (lf 137452108128324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528440393833) (lf 1098955282677825548) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14295474329) (lf 9371864807339775852568) (lf 882803388197666866) (lf 14295474329)) (node (lf 34638307680295) (lf 9372081014206750490710) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443449557) (lf 7231754255613330292744) (lf 16443449557) (lf 16443449557)) (node (lf 3293449) (lf 111060204437518) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558603) (lf 8043708243428550230044) (lf 15839346758) (lf 102814874558603)) (node (lf 8389107741) (lf 141296773939214) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 1062947377721524232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309875) (lf 1062947378661048342) (lf 3309875) (lf 3309875)))) (node (node (node (lf 900812294652502148) (lf 3424633) (lf 111061010022426) (lf 900812294652502148)) (node (lf 161631833538599) (lf 8043681228427855724584) (lf 161631833538599) (lf 161631833538599)) (node (lf 48933166964805) (lf 107756703236129) (lf 48933166964805) (lf 48933166964805)) (node (lf 138554573168844) (lf 738667312621846540) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 113810124972175) (lf 7822320286348798918672) (lf 137454792507428) (lf 113810124972175)) (node (lf 11879702701) (lf 9371909859828724056118) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 16778534982) (lf 5436465169) (lf 5436465169)) (node (lf 2072701) (lf 1125982379744346126) (lf 2072701) (lf 2072701))) (node (node (lf 47830836387863) (lf 7526983236581629083676) (lf 111062620635186) (lf 47830836387863)) (node (lf 104465887019158) (lf 801729253485199368) (lf 104465887019158) (lf 104465887019158)) (node (lf 65427317907479) (lf 1062927586511929352) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293463) (lf 945833994992893966) (lf 3293463) (lf 3293463))) (node (node (lf 51129237069837) (lf 7379454321087469649950) (lf 137455328985158) (lf 51129237069837)) (node (lf 8523341879) (lf 141304022548494) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 74774710108168) (lf 14832853205) (lf 14832853205)) (node (lf 3227973) (lf 137449020375062) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155085) (lf 3408255) (lf 882795691481808932) (lf 1155085)) (node (lf 101166882300068) (lf 9372062974519473537064) (lf 101166882300068) (lf 101166882300068)) (node (lf 114362699776136) (lf 17247944742) (lf 114362699776136) (lf 114362699776136)) (node (lf 1974385) (lf 801717706465624076) (lf 1974385) (lf 1974385))) (node (node (lf 82209907356971112272592904) (lf 6346382606463792283672) (lf 129755525972006) (lf 82209907356971112272592904)) (node (lf 837769598330101906) (lf 9372062984415078187066) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16174948497) (lf 13557047414) (lf 16174948497) (lf 16174948497)) (node (lf 17114816735) (lf 7748371179367729233934) (lf 17114816735) (lf 17114816735))) (node (node (lf 963870386017198226) (lf 6420241642551826022428) (lf 137454792622130) (lf 963870386017198226)) (node (lf 16711622837) (lf 137449759113224) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 693629114103578632) (lf 5973385289) (lf 5973385289)) (node (lf 3490077) (lf 909811797190721558) (lf 3490077) (lf 3490077))) (node (node (lf 52228882915343) (lf 7600878300367170224158) (lf 16778870902) (lf 52228882915343)) (node (lf 516145) (lf 1098966829831716886) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 1098953083788886024) (lf 6376054815) (lf 6376054815)) (node (lf 3457359) (lf 137454792392726) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 17314168836) (lf 3293523) (lf 6567779565245240213530) (lf 17314168836)) (node (lf 86441664369572614550798358) (lf 7600896314765679738910) (lf 129756465905746) (lf 86441664369572614550798358)) (node (lf 1056817) (lf 88521021112346) (lf 1056817) (lf 1056817)) (node (lf 14967070927) (lf 6051171644292049518604) (lf 14967070927) (lf 14967070927))) (node (node (lf 15944059559941) (lf 5829855753602429288464) (lf 129753378242596) (lf 15944059559941)) (node (lf 3959808045) (lf 7527109346167288709164) (lf 3959808045) (lf 3959808045)) (node (lf 113813212455051) (lf 882803394304573490) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175177905) (lf 882782497476739084) (lf 16175177905) (lf 16175177905))) (node (node (lf 97316511015053) (lf 7895909108658213191704) (lf 115454224416806) (lf 97316511015053)) (node (lf 1482805) (lf 8855392028460266979400) (lf 1482805) (lf 1482805)) (node (lf 185823505580115) (lf 129756466258002) (lf 185823505580115) (lf 185823505580115)) (node (lf 1056895) (lf 1125990076325855246) (lf 1056895) (lf 1056895))) (node (node (lf 10330573028833030774806) (lf 6862972507520915324956) (lf 945863679390826564) (lf 10330573028833030774806)) (node (lf 4094124083) (lf 738678858970333196) (lf 4094124083) (lf 4094124083)) (node (lf 8120901657) (lf 9002704737087451774984) (lf 8120901657) (lf 8120901657)) (node (lf 3178789) (lf 1125984579304505366) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155205) (lf 3473761) (lf 129752707153946) (lf 1155205)) (node (lf 270361) (lf 8043708244528061857822) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 88521021653018) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 7231799293808627335180) (lf 1827037) (lf 1827037))) (node (node (lf 95118293049483) (lf 8043483056850111528976) (lf 1062957275205369892) (lf 95118293049483)) (node (lf 103915460010125) (lf 8855401021365870575662) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 945863684692525124) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355885252788) (lf 111060070498316) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 12013756563) (lf 7379517368183718068248) (lf 137453047005222) (lf 12013756563)) (node (lf 16443187381) (lf 9372026966613175435342) (lf 16443187381) (lf 16443187381)) (node (lf 12544308438262711230546) (lf 17248911478) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 3318163) (lf 9002812826777043746830) (lf 3318163) (lf 3318163))) (node (node (lf 50029859659787) (lf 9371783744745506291740) (lf 1126015368717549636) (lf 50029859659787)) (node (lf 1126003273486450842) (lf 1157559254048997388) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733439179) (lf 111059801522184) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244331) (lf 945838390623125526) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205143287027277828) (lf 3195253) (lf 9002893898167406329882) (lf 9740205143287027277828)) (node (lf 99517145063557) (lf 7379517376979811090472) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284611965060) (lf 90170758856740) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 66528037642281) (lf 693631316348059660) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863553039) (lf 6862963493724590800912) (lf 137452510806052) (lf 43433863553039)) (node (lf 104465417232526) (lf 9150422830154240180278) (lf 104465417232526) (lf 104465417232526)) (node (lf 1504253957957607438) (lf 141301337702470) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 140754200461528) (lf 1098955282812141580) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 14295474309) (lf 8855392002071987912728) (lf 9002893911361545863218) (lf 14295474309)) (node (lf 65424633258007) (lf 88520082333708) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406084) (lf 1062926487000285192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 78073244991502) (lf 3211535) (lf 3211535))) (node (node (lf 120409073901723) (lf 8855401011470265925660) (lf 129756465610822) (lf 120409073901723)) (node (lf 12685058221) (lf 111061480095758) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 909834885995724808) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391803) (lf 7748515298953851863062) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106507) (lf 3187075) (lf 9002956948562189631514) (lf 106507)) (node (lf 57727112241189) (lf 9371864816135868874792) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 13557309478) (lf 57729259986953) (lf 57729259986953)) (node (lf 2089201) (lf 111060069957644) (lf 2089201) (lf 2089201))) (node (node (lf 927837190414786698) (lf 7600977371862391160848) (lf 97861232902182) (lf 927837190414786698)) (node (lf 16174686381) (lf 8043681238323460374586) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 13556842529) (lf 5436416017) (lf 5436416017)) (node (lf 14020102025498824769596) (lf 693632412638461966) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1252047979033067543) (lf 9150296715071022415900) (lf 945853785262669874) (lf 1252047979033067543)) (node (lf 3825639449) (lf 141296371548168) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 675614713446580232) (lf 122609976631447) (lf 122609976631447)) (node (lf 3473689) (lf 137448483782670) (lf 3473689) (lf 3473689))) (node (node (lf 14832345243) (lf 7527046288075924013086) (lf 115462277873746) (lf 14832345243)) (node (lf 12819325103) (lf 801729254424723478) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 1098989368880562184) (lf 16980353237) (lf 16980353237)) (node (lf 3211591) (lf 111060741701654) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 9799024772) (lf 3424597) (lf 7748371185964799000602) (lf 9799024772)) (node (lf 105014032031895) (lf 9150422816960100646942) (lf 134156257230952) (lf 105014032031895)) (node (lf 1564849) (lf 801725404724740122) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 639588117598289932) (lf 17114587351) (lf 17114587351))) (node (node (lf 42333143965709) (lf 7379382255796850196496) (lf 7231925407792333471780) (lf 42333143965709)) (node (lf 368651) (lf 7896161321232462676012) (lf 368651) (lf 368651)) (node (lf 113263389532298) (lf 97867340251186) (lf 113263389532298) (lf 113263389532298)) (node (lf 68727597867061) (lf 1062957273594757132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697043081) (lf 6862900447727854010392) (lf 7919419430) (lf 114908697043081)) (node (lf 64325524299813) (lf 9298122893429356281928) (lf 64325524299813) (lf 64325524299813)) (node (lf 981902380739747986) (lf 141301337997394) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2105599) (lf 945833992576614414) (lf 2105599) (lf 2105599))) (node (node (lf 12416393367) (lf 6863008536317934354460) (lf 107760058941508) (lf 12416393367)) (node (lf 3959840795) (lf 882782497342234636) (lf 3959840795) (lf 3959840795)) (node (lf 14564384921) (lf 7231862342004387381256) (lf 14564384921) (lf 14564384921)) (node (lf 3326245) (lf 738672806958759958) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1613957) (lf 3178857) (lf 7231925402294775332890) (lf 1613957)) (node (lf 1319065) (lf 8855419026968287068190) (lf 1319065) (lf 1319065)) (node (lf 46734143692805) (lf 1098966830100152346) (lf 46734143692805) (lf 46734143692805)) (node (lf 1826977) (lf 675616916899020812) (lf 1826977) (lf 1826977))) (node (node (lf 112711552868493) (lf 6862900443329807499280) (lf 111061680832548) (lf 112711552868493)) (node (lf 846773498580074636) (lf 9298239972726016966702) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130305886871693) (lf 129755526733892) (lf 130305886871693) (lf 130305886871693)) (node (lf 69827109511223) (lf 137452510609420) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12147957907) (lf 8043618169236979400728) (lf 16778068006) (lf 12147957907)) (node (lf 9002857885867424759972) (lf 9371909876321398472788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368595) (lf 17249026166) (lf 14564368595) (lf 14564368595)) (node (lf 3449251) (lf 909834886398377998) (lf 3449251) (lf 3449251))) (node (node (lf 10404368998033204142090) (lf 7896107269240841109532) (lf 1099008064604766276) (lf 10404368998033204142090)) (node (lf 4094124061) (lf 1157507577135939598) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356819) (lf 74774709846024) (lf 138003676356819) (lf 138003676356819)) (node (lf 3391789) (lf 82471291240470) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92919001391241) (lf 3211639) (lf 945840589646643226) (lf 92919001391241)) (node (lf 94569275629700) (lf 9371765736944066543656) (lf 94569275629700) (lf 94569275629700)) (node (lf 47834058006599) (lf 1157559255659610148) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361844068098088) (lf 7231862344203410636812) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 43433863667727) (lf 7379481334988652527632) (lf 945846089620799524) (lf 43433863667727)) (node (lf 7583703087) (lf 9371846809433940754486) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 17248911430) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204713140443) (lf 6051207674188580175886) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 954848893111255172) (lf 9372026936926361485336) (lf 945853783786176562) (lf 954848893111255172)) (node (lf 101717107957911) (lf 725156514947497992) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 5682236760618164142088) (lf 65426915254343) (lf 65426915254343)) (node (lf 3408145) (lf 129755929231374) (lf 3408145) (lf 3408145))) (node (node (lf 8043492070650799079562) (lf 9298140883638609985564) (lf 15838543942) (lf 8043492070650799079562)) (node (lf 16980091053) (lf 88520216346638) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 882780301674709000) (lf 6241869853) (lf 6241869853)) (node (lf 3440961) (lf 1126007669049032726) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597722763) (lf 3416479) (lf 1098962979259219994) (lf 9597722763)) (node (lf 57727112224777) (lf 9298113868637915480104) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 115459526115366) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114734767) (lf 1098955282677284876) (lf 17114734767) (lf 17114734767))) (node (node (lf 9346855575561) (lf 8043708236831480463376) (lf 129754317864998) (lf 9346855575561)) (node (lf 1466419) (lf 9150548933142830039098) (lf 1466419) (lf 1466419)) (node (lf 16174948559) (lf 15839346849) (lf 16174948559) (lf 16174948559)) (node (lf 139105067180221) (lf 693632415859687438) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 118207768879251) (lf 6862945485923151052828) (lf 1126015367509590066) (lf 118207768879251)) (node (lf 8120639513) (lf 88519813693448) (lf 8120639513) (lf 8120639513)) (node (lf 118761685926038) (lf 675614717875765256) (lf 118761685926038) (lf 118761685926038)) (node (lf 3244315) (lf 1126034056791621646) (lf 3244315) (lf 3244315))) (node (node (lf 14832345229) (lf 7379481342685233922078) (lf 13556957288) (lf 14832345229)) (node (lf 12819292319) (lf 141297311072278) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 1062964969907830792) (lf 16980353181) (lf 16980353181)) (node (lf 3342663) (lf 945838393039405078) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 4630585349) (lf 3424599) (lf 738675009203240986) (lf 4630585349)) (node (lf 7010483411371519295630) (lf 7822320294045380313118) (lf 137455328985192) (lf 7010483411371519295630)) (node (lf 1548465) (lf 88521021374490) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 1062927586780364812) (lf 778333) (lf 778333))) (node (node (lf 42334217674757) (lf 9297843639466133225488) (lf 801730900605157412) (lf 42334217674757)) (node (lf 1342104577880981514) (lf 9150404811357684154414) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 44535388872717) (lf 137450900168754) (lf 44535388872717) (lf 44535388872717)) (node (lf 1675405039931916340) (lf 111060070219788) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7674638256168252833928) (lf 7895918115857467949080) (lf 15839346726) (lf 7674638256168252833928)) (node (lf 12416622771) (lf 9372062992111659581512) (lf 12416622771) (lf 12416622771)) (node (lf 1744981) (lf 141303619682408) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 78073244729358) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576584) (lf 7379535384781250838556) (lf 129755929673796) (lf 7969822190145161576584)) (node (lf 105015911276699) (lf 111060069916684) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885001) (lf 738665112659066888) (lf 16711885001) (lf 16711885001)) (node (lf 3260711) (lf 1062939682079539222) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133315338245) (lf 3285391) (lf 801725403047018522) (lf 40133315338245)) (node (lf 24741763391493) (lf 9372026940224896368670) (lf 24741763391493) (lf 24741763391493)) (node (lf 1459208065542299652) (lf 137449759260698) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1810593) (lf 693631310979350540) (lf 1810593) (lf 1810593))) (node (node (lf 7526974222789667537028) (lf 7895918111459421437968) (lf 1098968476817080356) (lf 7526974222789667537028)) (node (lf 1062952877763625100) (lf 8043618184630142189620) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 107760797532228) (lf 130305886822541) (lf 130305886822541)) (node (lf 1684412239320891446) (lf 945832895481266188) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14295670931) (lf 8855337958876459368472) (lf 134148338384934) (lf 14295670931)) (node (lf 31339772698647) (lf 9298239994716249522262) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916741) (lf 6051162634893771505672) (lf 14295916741) (lf 14295916741)) (node (lf 3383707) (lf 9002893891570336563214) (lf 3383707) (lf 3383707))) (node (node (lf 102815008792731) (lf 7600977378459460927516) (lf 137452107776068) (lf 102815008792731)) (node (lf 8389107765) (lf 738678859104550926) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 909824990390927368) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162419) (lf 909824991330451478) (lf 3162419) (lf 3162419)))) (node (node (node (lf 756688309946753156) (lf 3342711) (lf 84670314758170) (lf 756688309946753156)) (node (lf 1324087980348211239) (lf 9150422822457658785832) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167328839) (lf 141304022728740) (lf 179226167328839) (lf 179226167328839)) (node (lf 139104396091565) (lf 738667311682322444) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105864873598986) (lf 8043618164838932889616) (lf 90167873175588) (lf 9961593105864873598986)) (node (lf 3288670225) (lf 9371900852629469298742) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 8658010182) (lf 5436465229) (lf 5436465229)) (node (lf 1144052860663316666) (lf 909809597630562318) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 954862087519273092) (lf 6641539521041959993372) (lf 97864454291506) (lf 954862087519273092)) (node (lf 855785096552530070) (lf 725164211529007112) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 47834326425623) (lf 909805199181332488) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522833) (lf 945833994053369870) (lf 3522833) (lf 3522833))) (node (node (lf 8043618172539877081226) (lf 9372062967922403770396) (lf 134156257230918) (lf 8043618172539877081226)) (node (lf 4228341791) (lf 88520216461326) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 74773770584072) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 129752438980630) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624270987) (lf 3539325) (lf 1126034057596928026) (lf 13624270987)) (node (lf 97318121808009) (lf 9150566937645734903848) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502109321) (lf 17248911398) (lf 119310502109321) (lf 119310502109321)) (node (lf 1695919) (lf 801717704183922700) (lf 1695919) (lf 1695919))) (node (node (lf 44531361898505) (lf 9372026932528314974224) (lf 111063828299814) (lf 44531361898505)) (node (lf 168229171806259) (lf 9298140900131284402234) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432081) (lf 141303620386932) (lf 14027432081) (lf 14027432081)) (node (lf 9445872510601273245884) (lf 7231862345302922264590) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 118209782210711) (lf 7895963154052764991516) (lf 137450899701810) (lf 118209782210711)) (node (lf 16711622839) (lf 1157559253780561928) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 693629111956094984) (lf 5973401685) (lf 5973401685)) (node (lf 3391773) (lf 6567734527049943171094) (lf 3391773) (lf 3391773))) (node (node (lf 34636696870935) (lf 6863008537417445982238) (lf 16779149514) (lf 34636696870935)) (node (lf 17114325151) (lf 88520753217558) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 137448081129480) (lf 8523604059) (lf 8523604059)) (node (lf 3457357) (lf 82471291781142) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 9463472261) (lf 3318163) (lf 84667093270554) (lf 9463472261)) (node (lf 8191210140627843072142) (lf 9150485867354883948574) (lf 16779149430) (lf 8191210140627843072142)) (node (lf 1515681) (lf 111061010227226) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 5682272791614206427148) (lf 761937) (lf 761937))) (node (node (lf 81000834017453136196747268) (lf 6862891436130552741904) (lf 882795691616272420) (lf 81000834017453136196747268)) (node (lf 4094009357) (lf 8855337970971087274030) (lf 4094009357) (lf 4094009357)) (node (lf 114912724082885) (lf 111063828299809) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905641074869) (lf 1098955282677547020) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1728659) (lf 6715371531134182948888) (lf 115455700910118) (lf 1728659)) (node (lf 12148170917) (lf 9372062994310682837068) (lf 12148170917) (lf 12148170917)) (node (lf 64327135158341) (lf 16778535016) (lf 64327135158341) (lf 64327135158341)) (node (lf 3227907) (lf 909824990793580558) (lf 3227907) (lf 3227907))) (node (node (lf 32437539397643) (lf 8043618171436002656284) (lf 945863680867319876) (lf 32437539397643)) (node (lf 855787295844221082) (lf 1157540562351046668) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 51133398278171) (lf 1125990075923202056) (lf 51133398278171) (lf 51133398278171)) (node (lf 3424553) (lf 801723200399786006) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 909834887203684378) (lf 40133852274697)) (node (lf 1315075283132653572) (lf 7379481348182792060968) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 112713432342661) (lf 882795697723179044) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105553) (lf 909811796519632908) (lf 2105553) (lf 2105553))) (node (node (lf 7527046286980976582788) (lf 7600815242275805528080) (lf 111061681111076) (lf 7527046286980976582788)) (node (lf 3154436111) (lf 7379535399074901999670) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898083468) (lf 137452107866180) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 113643749955258445950812216) (lf 76973733642252) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147957893) (lf 7822347312344609701912) (lf 909834888814297138) (lf 12147957893)) (node (lf 34638307680279) (lf 9372026973210245202010) (lf 34638307680279) (lf 34638307680279)) (node (lf 134705007206597) (lf 630578719320277000) (lf 134705007206597) (lf 134705007206597)) (node (lf 3326217) (lf 945833992576876558) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603019) (lf 8855364982673246896156) (lf 134153975529542) (lf 120407060603019)) (node (lf 12685107381) (lf 801729253887852558) (lf 12685107381) (lf 12685107381)) (node (lf 8191345281055680184474) (lf 9002812823478508863496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326259) (lf 801723204963287062) (lf 3326259) (lf 3326259)))) (node (node (node (lf 900812294652559497) (lf 3449251) (lf 1098989370088521754) (lf 900812294652559497)) (node (lf 1384489) (lf 8855337967672552390696) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 107762944606246) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554573168812) (lf 1125990076191637516) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 113810124955787) (lf 7896107262643771342864) (lf 1098968476951674916) (lf 113810124955787)) (node (lf 11879702697) (lf 9150666024534118629430) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 17249026118) (lf 5436448841) (lf 5436448841)) (node (lf 1711438235534524508) (lf 6051225688587089690638) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 47832447000599) (lf 7600770212876601507868) (lf 129755929526322) (lf 47832447000599)) (node (lf 3825655861) (lf 1157522969896304648) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 639585921796259848) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326231) (lf 1126015365093670926) (lf 3326231) (lf 3326231))) (node (node (lf 10478164998020239958042) (lf 7895963155152276619294) (lf 16778182726) (lf 10478164998020239958042)) (node (lf 4228243487) (lf 725164212468531222) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 137448080850952) (lf 14832853197) (lf 14832853197)) (node (lf 3260741) (lf 945866982489210902) (lf 3260741) (lf 3260741)))) (node (node (node (lf 15944059559947) (lf 3473791) (lf 90164651409444) (lf 15944059559947)) (node (lf 96768365985928) (lf 6862972516317008347180) (lf 96768365985928) (lf 96768365985928)) (node (lf 118760746287240) (lf 16777527329) (lf 118760746287240) (lf 118760746287240)) (node (lf 1657395039200477232) (lf 1062947377989959692) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 82209907429036952849072140) (lf 6715317487938654404632) (lf 1098986069003108390) (lf 82209907429036952849072140)) (node (lf 102266796671155) (lf 9371864833728054919240) (lf 102266796671155) (lf 102266796671155)) (node (lf 1728595) (lf 17248632950) (lf 1728595) (lf 1728595)) (node (lf 17114816703) (lf 738668411193950222) (lf 17114816703) (lf 17114816703))) (node (node (lf 963870386419859607) (lf 6862963500321660567580) (lf 1098976173533069362) (lf 963870386419859607)) (node (lf 12416524441) (lf 725157614727577612) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 909811796251197448) (lf 8120901717) (lf 8120901717)) (node (lf 3359007) (lf 7748326147769501958166) (lf 3359007) (lf 3359007))) (node (node (lf 52231030431771) (lf 7896026205547059920926) (lf 129756465791058) (lf 52231030431771)) (node (lf 499769) (lf 1157559254720086038) (lf 499769) (lf 499769)) (node (lf 8523604047) (lf 1126034056388968456) (lf 8523604047) (lf 8523604047)) (node (lf 3162451) (lf 1098960780370280470) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 1138821) (lf 3342675) (lf 7231862351899992031258) (lf 1138821)) (node (lf 86441664369572614550798350) (lf 7822257243650597011486) (lf 137454792884306) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 141297579245594) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 639588115450806284) (lf 17114587355) (lf 17114587355))) (node (node (lf 24740152582149) (lf 6346364587667236257808) (lf 1098968476816818212) (lf 24740152582149)) (node (lf 3154485259) (lf 8043618180232095678508) (lf 3154485259) (lf 3154485259)) (node (lf 120410282221707) (lf 97867339972658) (lf 120410282221707) (lf 120410282221707)) (node (lf 1153054011597390000) (lf 909834886264160268) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 97316511015049) (lf 8043483061248158040088) (lf 6979895334) (lf 97316511015049)) (node (lf 33538661834789) (lf 9298113886230101524552) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823505596499) (lf 141303083581522) (lf 185823505596499) (lf 185823505596499)) (node (lf 1056893) (lf 882783596853903374) (lf 1056893) (lf 1056893))) (node (node (lf 84628054252200188107210760) (lf 8043564128240474112028) (lf 107759119417412) (lf 84628054252200188107210760)) (node (lf 33539064487963) (lf 1157515273583230988) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384981) (lf 1125984578364981256) (lf 14564384981) (lf 14564384981)) (node (lf 3195173) (lf 738672804811276310) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 1098962979258679322) (lf 11074117765)) (node (lf 270353) (lf 7896161313535881281566) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 141297579786266) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 675616914617319436) (lf 1827033) (lf 1827033))) (node (node (lf 112710479093899) (lf 6346391609265000529936) (lf 9002893903664964468772) (lf 112710479093899)) (node (lf 130304812884133) (lf 9150548926545760272430) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1157540566109143108) (lf 112713566560397) (lf 112713566560397)) (node (lf 138554908508340) (lf 129755929214988) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 14161240211) (lf 7600878297068635340824) (lf 15838543910) (lf 14161240211)) (node (lf 12685058213) (lf 9372062995410194464846) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230532) (lf 16779149473) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3326211) (lf 801718806916775950) (lf 3326211) (lf 3326211))) (node (node (lf 50031738740763) (lf 7527172387765978988572) (lf 129755526266948) (lf 50031738740763)) (node (lf 1126004372998078618) (lf 88520082243596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003542139091) (lf 945830694041731080) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260715) (lf 82470351716374) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205152083120300036) (lf 3277173) (lf 882790197279359002) (lf 9740205152083120300036)) (node (lf 99517413499013) (lf 7896026211044618059816) (lf 99517413499013) (lf 99517413499013)) (node (lf 112163609419908) (lf 90168611373092) (lf 112163609419908) (lf 112163609419908)) (node (lf 62129453998121) (lf 1125984578633416716) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603750411) (lf 7600833256674315042832) (lf 945846088681275428) (lf 25840603750411)) (node (lf 3288719405) (lf 7896107283534492270646) (lf 3288719405) (lf 3288719405)) (node (lf 14027448523) (lf 10805379142) (lf 14027448523) (lf 14027448523)) (node (lf 140754200461496) (lf 1126034056657403916) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14295670941) (lf 9298113859841822457880) (lf 882803391418892338) (lf 14295670941)) (node (lf 65425170161703) (lf 13557309569) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 630578722541502472) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 137448483504142) (lf 3244303) (lf 3244303))) (node (node (lf 120409073868947) (lf 9298122869240100470812) (lf 1098993765584617542) (lf 120409073868947)) (node (lf 12685058205) (lf 141300801323022) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 7748515291257270468616) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 882787997316579350) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812062219) (lf 3219847) (lf 945840592062660634) (lf 1812062219)) (node (lf 26940786663433) (lf 8855364989270316662824) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 13557047334) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974479) (lf 945832893064986636) (lf 1974479) (lf 1974479))) (node (node (lf 927837191354318991) (lf 7896125277042280857616) (lf 111062620192806) (lf 927837191354318991)) (node (lf 11879653521) (lf 8043699252721969889338) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 13557309544) (lf 7583965201) (lf 7583965201)) (node (lf 139105067245805) (lf 7748326143371455447054) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1252047979033116695) (lf 9297870667660967264284) (lf 1062964972726403122) (lf 1252047979033116695)) (node (lf 8120639541) (lf 111061480046600) (lf 8120639541) (lf 8120639541)) (node (lf 122060287959250) (lf 7231799291609604079624) (lf 122060287959250) (lf 122060287959250)) (node (lf 3490073) (lf 129751902502926) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186381) (lf 7895981169550786134046) (lf 137453047988306) (lf 103914386186381)) (node (lf 12819325087) (lf 1157522970835828758) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 111059802177544) (lf 14832803997) (lf 14832803997)) (node (lf 3227975) (lf 137452510691350) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1089541) (lf 3490133) (lf 738675008263716890) (lf 1089541)) (node (lf 122606218076311) (lf 9297996769550045495326) (lf 15838658664) (lf 122606218076311)) (node (lf 1564833) (lf 1157522971104264218) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 909805199449767948) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217707533) (lf 7526956208386795044880) (lf 801730898323456036) (lf 42334217707533)) (node (lf 483375) (lf 9372026947921477763116) (lf 483375) (lf 483375)) (node (lf 119860459298954) (lf 141299190399026) (lf 119860459298954) (lf 119860459298954)) (node (lf 68727329169461) (lf 9002893890470824935436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674566190327676371080) (lf 7379409281792660979736) (lf 16777789478) (lf 7674566190327676371080)) (node (lf 93091568025198314593337380) (lf 9371909869724328706120) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117661972979858) (lf 137453047652434) (lf 117661972979858) (lf 117661972979858)) (node (lf 2105597) (lf 78072305205262) (lf 2105597) (lf 2105597))) (node (node (lf 14563877015) (lf 7896026204447548293148) (lf 137452107382852) (lf 14563877015)) (node (lf 11584834534455804051482) (lf 882794047046451212) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564368585) (lf 738665110377365512) (lf 14564368585) (lf 14564368585)) (node (lf 3162407) (lf 909817294748942358) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 801725400765317146) (lf 13221798021)) (node (lf 1319057) (lf 9150566932148176764958) (lf 1319057) (lf 1319057)) (node (lf 46734412128261) (lf 1157559254988521498) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810649) (lf 675616917838544908) (lf 1810649) (lf 1810649))) (node (node (lf 112711552835717) (lf 7379409277394614468624) (lf 945846087204782116) (lf 112711552835717)) (node (lf 1062952877965025444) (lf 9372026949020989390894) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306155323589) (lf 141303083466820) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528440148023) (lf 945832894541742092) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295441555) (lf 7600959361861928157208) (lf 134156257230886) (lf 14295441555)) (node (lf 1499191) (lf 9298239993616737894484) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 5239505895649074839560) (lf 121510330785989) (lf 121510330785989)) (node (lf 3482023) (lf 7748515294555805351950) (lf 3482023) (lf 3482023))) (node (node (lf 10404369013426366930954) (lf 8043681221830785957916) (lf 129755526381636) (lf 10404369013426366930954)) (node (lf 8389107771) (lf 725164211931660302) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356811) (lf 137448080588808) (lf 138003676356811) (lf 138003676356811)) (node (lf 3457325) (lf 137449020112918) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 84669375234074) (lf 110511187435657)) (node (lf 98967322140804) (lf 7379535391378320605224) (lf 98967322140804) (lf 98967322140804)) (node (lf 1468220762757857351) (lf 90168611487780) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621357445551554600) (lf 738667309400621068) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 9961448981879765196810) (lf 8043564121643404345360) (lf 1126015366570065956) (lf 9961448981879765196810)) (node (lf 3288703017) (lf 7896125297933001785398) (lf 3288703017) (lf 3288703017)) (node (lf 13893197967) (lf 141303619682374) (lf 13893197967) (lf 13893197967)) (node (lf 139105067032763) (lf 6567716508253387145230) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 954862087519273106) (lf 9372062965723380514840) (lf 97863514767410) (lf 954862087519273106)) (node (lf 105015642841239) (lf 1157502079175065608) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470535) (lf 6051171642093026263048) (lf 52232641470535) (lf 52232641470535)) (node (lf 3440913) (lf 1098989369283215374) (lf 3440913) (lf 3440913))) (node (node (lf 8043618172539944263826) (lf 9371927859933582409756) (lf 134148204068934) (lf 8043618172539944263826)) (node (lf 16980091037) (lf 129753177767950) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 1126007668109508616) (lf 6241820749) (lf 6241820749)) (node (lf 3473729) (lf 111060741308438) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10403029131) (lf 3441021) (lf 137449289089050) (lf 10403029131)) (node (lf 57727649128457) (lf 8855401018067335692328) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 115457378631718) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16174932143) (lf 76973733101580) (lf 16174932143) (lf 16174932143))) (node (node (lf 26939175854093) (lf 8855391997673941401616) (lf 1098976173398310950) (lf 26939175854093)) (node (lf 32439284441139) (lf 9371909862027747311674) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 17248911562) (lf 14027448465) (lf 14027448465)) (node (lf 9445872513900345131196) (lf 1125984578767634446) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615985504407) (lf 7379454319987958022172) (lf 129754318307378) (lf 100615985504407)) (node (lf 12416639157) (lf 141296371826696) (lf 12416639157) (lf 12416639157)) (node (lf 122060287959190) (lf 675614718815289352) (lf 122060287959190) (lf 122060287959190)) (node (lf 3277083) (lf 137448483897358) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615939724) (lf 7895990176750040891422) (lf 16778870888) (lf 8117414157133615939724)) (node (lf 17114325175) (lf 111061480161302) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 945830696458010632) (lf 1826911) (lf 1826911)) (node (lf 3408201) (lf 1126015365630541846) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 2483134469) (lf 3359067) (lf 1125990077131161626) (lf 2483134469)) (node (lf 8191075032088930599054) (lf 7896107270340352737310) (lf 16778182760) (lf 8191075032088930599054)) (node (lf 1548449) (lf 141297579507738) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 9002650696090946486284) (lf 778329) (lf 778329))) (node (node (lf 42334217805837) (lf 5829873768000938803216) (lf 1062947379600572452) (lf 42334217805837)) (node (lf 1417261) (lf 8043618181331607306286) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 141304022843442) (lf 51132458639373) (lf 51132458639373)) (node (lf 1675407238955171892) (lf 945832893065248780) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1237139) (lf 8043492068447412797464) (lf 134153975529510) (lf 1237139)) (node (lf 134702591025331) (lf 9371900864724097204300) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972369477) (lf 7919697953) (lf 48933972369477) (lf 48933972369477)) (node (lf 3187075) (lf 137448483241998) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 7527109337371195686940) (lf 1098989372907094084) (lf 1269787)) (node (lf 138001528610995) (lf 111061480079372) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564270233) (lf 1062939681140015112) (lf 14564270233) (lf 14564270233)) (node (lf 3309863) (lf 9002749780780306956310) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852209157) (lf 3408241) (lf 801725403986542618) (lf 40133852209157)) (node (lf 29139809902597) (lf 9372062969021915398174) (lf 29139809902597) (lf 29139809902597)) (node (lf 1459212463588810756) (lf 141304022646810) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1777873) (lf 6567734521552385032204) (lf 1777873) (lf 1777873))) (node (node (lf 7527046280383705464964) (lf 8043492064049366286352) (lf 90167872897060) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 9371864822732938641460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 141300398473284) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1684415537855774774) (lf 1126015364959453196) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10537345157) (lf 9298059816646293913624) (lf 137455328985126) (lf 10537345157)) (node (lf 65424767508519) (lf 9372026971011221946454) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416787) (lf 630578717172793352) (lf 16443416787) (lf 16443416787)) (node (lf 3178761) (lf 882783600209592334) (lf 3178761) (lf 3178761))) (node (node (lf 102814874558611) (lf 8043699236229295472668) (lf 115462277578822) (lf 102814874558611)) (node (lf 4094009373) (lf 738668412871671822) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 7748434226463977652232) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195187) (lf 7748434234160559046678) (lf 3195187) (lf 3195187)))) (node (node (node (lf 900803498022609028) (lf 3375481) (lf 137449288810522) (lf 900803498022609028)) (node (lf 161631296618535) (lf 7600959370658021179432) (lf 161631296618535) (lf 161631296618535)) (node (lf 1646665) (lf 97867339808806) (lf 1646665) (lf 1646665)) (node (lf 132507057627309) (lf 1062939681408450572) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87420906365067) (lf 7527172381168909221904) (lf 137449960177700) (lf 87420906365067)) (node (lf 7583703081) (lf 8855401025763917086774) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 17247944774) (lf 5436465225) (lf 5436465225)) (node (lf 138555311210682) (lf 7748308128972945932302) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1237015) (lf 6715326497336932417564) (lf 137450899423282) (lf 1237015)) (node (lf 101167352135830) (lf 1157509775756574728) (lf 101167352135830) (lf 101167352135830)) (node (lf 65426781003799) (lf 7748272096877392019464) (lf 65426781003799) (lf 65426781003799)) (node (lf 3211543) (lf 1062964970310483982) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 6346436652957855711262) (lf 15838658630) (lf 1286173)) (node (lf 8523341883) (lf 141296774594574) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 129751499456520) (lf 6241755165) (lf 6241755165)) (node (lf 3178821) (lf 1098960780235685910) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624369291) (lf 3359103) (lf 137449289203738) (lf 13624369291)) (node (lf 101716168319113) (lf 9298239969427482083368) (lf 101716168319113) (lf 101716168319113)) (node (lf 118761216090308) (lf 141303619682342) (lf 118761216090308) (lf 118761216090308)) (node (lf 17114456239) (lf 909824990659362828) (lf 17114456239) (lf 17114456239))) (node (node (lf 44531361882121) (lf 9372062961325334003728) (lf 945863679390810150) (lf 44531361882121)) (node (lf 102816619602099) (lf 9371927876426256826426) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948553) (lf 13556957217) (lf 16174948553) (lf 16174948553)) (node (lf 2089087) (lf 738668408912248846) (lf 2089087) (lf 2089087))) (node (node (lf 819742003801809042) (lf 8043537106642709839900) (lf 1099008063396806706) (lf 819742003801809042)) (node (lf 12416622761) (lf 88519813808136) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 6567734519353361776648) (lf 5973401673) (lf 5973401673)) (node (lf 3440925) (lf 7231817313704694988822) (lf 3440925) (lf 3440925))) (node (node (lf 52228882915351) (lf 7379517371482252951582) (lf 134153975545972) (lf 52228882915351)) (node (lf 9371806279240076607646) (lf 141297311350806) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 129751499849736) (lf 6376087583) (lf 6376087583)) (node (lf 3490125) (lf 137449020653590) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1122437) (lf 3375457) (lf 111061009481754) (lf 1122437)) (node (lf 1318945) (lf 7896125284738862252062) (lf 137455329001588) (lf 1318945)) (node (lf 2105529) (lf 141300801421338) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 6051207673089068548108) (lf 729169) (lf 729169))) (node (node (lf 86321394720907) (lf 7379400270195359711248) (lf 909834887874773028) (lf 86321394720907)) (node (lf 11068316686594672459788) (lf 9150485876150976970798) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130306155323595) (lf 111063829061700) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104664330421) (lf 76973733363724) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10403111059) (lf 7379454317788934766616) (lf 129756465610790) (lf 10403111059)) (node (lf 134702322573477) (lf 9372081008709192351820) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 17249026152) (lf 64327403610181) (lf 64327403610181)) (node (lf 3252619) (lf 7748434229762512535566) (lf 3252619) (lf 3252619))) (node (node (lf 50029725442059) (lf 8855274910680699322396) (lf 1062964973934362692) (lf 50029725442059)) (node (lf 1126004373065261234) (lf 88520082128908) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52232909905947) (lf 801715503818391560) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457321) (lf 882787994900414486) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 7748515301152875118618) (lf 40134926016521)) (node (lf 1315079681179164676) (lf 8855220874082240544808) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 117111478853765) (lf 90170758578212) (lf 117111478853765) (lf 117111478853765)) (node (lf 1712289) (lf 7748326142271943819276) (lf 1712289) (lf 1712289))) (node (node (lf 1171471) (lf 7895963147455695224848) (lf 129755929411620) (lf 1171471)) (node (lf 11142112670088899641358) (lf 7896044233139708969014) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 13557309510) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445145505848) (lf 137448349564940) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14295441541) (lf 7896134288639582126104) (lf 7748515314347014651954) (lf 14295441541)) (node (lf 65425170161715) (lf 9372063002007264231514) (lf 65425170161715) (lf 65425170161715)) (node (lf 14832804037) (lf 909804099669688328) (lf 14832804037) (lf 14832804037)) (node (lf 3178765) (lf 78072305467406) (lf 3178765) (lf 3178765))) (node (node (lf 120409073885339) (lf 8043735265026314502172) (lf 13556957254) (lf 120409073885339)) (node (lf 12685107373) (lf 882794047180668942) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 801715508381892616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391797) (lf 1125997773444235286) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3473785) (lf 111061010137114) (lf 1138699)) (node (lf 26940786663461) (lf 9150485872852442087464) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 10805100582) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957301805228) (lf 801717702841647116) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 113811198828687) (lf 8855337954478412857360) (lf 1126034058268016676) (lf 113811198828687)) (node (lf 11879702673) (lf 9372026953419035902006) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 115462277578785) (lf 7583965261) (lf 7583965261)) (node (lf 1711438235534524476) (lf 693632410490978318) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 47832447049751) (lf 7895918118056491204636) (lf 1098989371699134514) (lf 47832447049751)) (node (lf 3825655833) (lf 882794046778015752) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 1125977981295116296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3375385) (lf 129751902388238) (lf 3375385) (lf 3375385))) (node (node (lf 10478164998020239958028) (lf 8043537107742221467678) (lf 115462277759058) (lf 10478164998020239958028)) (node (lf 8523341871) (lf 738678859641421846) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 945866981549686792) (lf 16980353243) (lf 16980353243)) (node (lf 3293509) (lf 111060741586966) (lf 3293509) (lf 3293509)))) (node (node (node (lf 42332338626571) (lf 3506559) (lf 111061680570404) (lf 42332338626571)) (node (lf 101166412497032) (lf 8043564137036567134252) (lf 101166412497032) (lf 101166412497032)) (node (lf 118761216090248) (lf 16778534950) (lf 118761216090248) (lf 118761216090248)) (node (lf 13577380161131920359472) (lf 9002812825677532119052) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907429036952849072136) (lf 6862891440528599253016) (lf 107760058925094) (lf 82209907429036952849072136)) (node (lf 100067639189650) (lf 7822347338732888768584) (lf 100067639189650) (lf 100067639189650)) (node (lf 50033618231379) (lf 16778870945) (lf 50033618231379) (lf 50033618231379)) (node (lf 17114587327) (lf 1062939681542668302) (lf 17114587327) (lf 17114587327))) (node (node (lf 963870386419851410) (lf 7600833263271384809500) (lf 1126034059207540786) (lf 963870386419851410)) (node (lf 16711622825) (lf 725162012774154252) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 7748326140072920563720) (lf 5973385241) (lf 5973385241)) (node (lf 3408159) (lf 693636812966674454) (lf 3408159) (lf 3408159))) (node (node (lf 34636696838159) (lf 9297978755151535980574) (lf 115456640614482) (lf 34636696838159)) (node (lf 499761) (lf 88520753332246) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 137448081244168) (lf 6375989279) (lf 6375989279)) (node (lf 3195219) (lf 1126034057328492566) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 1204357) (lf 3375445) (lf 738675005982015514) (lf 1204357)) (node (lf 86441664369572614550765582) (lf 8043618172535514284062) (lf 1126034061355024466) (lf 86441664369572614550765582)) (node (lf 1564861) (lf 801725399423000602) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 6567680478356856487948) (lf 14967070879) (lf 14967070879))) (node (node (lf 42332338626565) (lf 6420151563962208682000) (lf 90167872634916) (lf 42332338626565)) (node (lf 385069) (lf 7600977387255553949740) (lf 385069) (lf 385069)) (node (lf 120410416439435) (lf 111062621102130) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007157) (lf 7748515293456293724172) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 6198817661073102192664) (lf 15838265382) (lf 114908697059465)) (node (lf 64324987412517) (lf 8855401035659521736776) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 1157559258746617938) (lf 120410953392339) (lf 120410953392339)) (node (lf 1056889) (lf 78070023503886) (lf 1056889) (lf 1056889))) (node (node (lf 10330573028833030774792) (lf 6862999529118679597084) (lf 129755525988420) (lf 10330573028833030774792)) (node (lf 4094124059) (lf 88520081588236) (lf 4094124059) (lf 4094124059)) (node (lf 14564384969) (lf 738665108229881864) (lf 14564384969) (lf 14564384969)) (node (lf 3260709) (lf 6567779563046216957974) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 84670314496026) (lf 13221601413)) (node (lf 1319071) (lf 8043735266125826129950) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 129753177866266) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 909809597496344588) (lf 1827025) (lf 1827025))) (node (node (lf 112711552835723) (lf 6420178585559972954128) (lf 882795694837497892) (lf 112711552835723)) (node (lf 130303739076749) (lf 9371909855430677545006) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629963) (lf 107762944901188) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135043461982617780) (lf 1098989369148997644) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14161436819) (lf 9297978751853001097240) (lf 134148204068902) (lf 14161436819)) (node (lf 16443220149) (lf 8855401042256591503444) (lf 16443220149) (lf 16443220149)) (node (lf 119311307530437) (lf 137455329353844) (lf 119311307530437) (lf 119311307530437)) (node (lf 3350935) (lf 1125997772907364366) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707979) (lf 7600959364060951412764) (lf 107760059220036) (lf 50031738707979)) (node (lf 4094124085) (lf 137449759145996) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139083) (lf 74773770321928) (lf 138003542139083) (lf 138003542139083)) (node (lf 3309867) (lf 129752438718486) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205152083657170948) (lf 3309941) (lf 1126007669317468186) (lf 9740205152083657170948)) (node (lf 810742502202318980) (lf 8855256902879259574312) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 116561655931012) (lf 141298250874916) (lf 116561655931012) (lf 116561655931012)) (node (lf 66527500509225) (lf 738667307253137420) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43432789794827) (lf 7895981161854204739600) (lf 1062964971786879012) (lf 43432789794827)) (node (lf 3288719401) (lf 8855337975369133785142) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 17247830086) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153058410180837560) (lf 137448349679628) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14295670917) (lf 8855401009271242670104) (lf 1126007670928080946) (lf 14295670917)) (node (lf 65424633159703) (lf 17248911393) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 1125976881783472136) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293455) (lf 945866981952339982) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868939) (lf 8855419025868775440412) (lf 115456640434246) (lf 120409073868939)) (node (lf 16980091061) (lf 945844441963970574) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 882780300735184904) (lf 6241869901) (lf 6241869901)) (node (lf 3375425) (lf 1062957274265845782) (lf 3375425) (lf 3375425)))) (node (node (node (lf 122891) (lf 3375485) (lf 1126015365898977306) (lf 122891)) (node (lf 57727112241161) (lf 9298086847040151207976) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 17248632870) (lf 57730333745221) (lf 57730333745221)) (node (lf 1974447) (lf 76972793577484) (lf 1974447) (lf 1974447))) (node (node (lf 927837191354310794) (lf 9150503874056812068880) (lf 945853783786012710) (lf 927837191354310794)) (node (lf 16174686377) (lf 8043708259921224646714) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 13557047400) (lf 14027448525) (lf 14027448525)) (node (lf 139105067245789) (lf 693632414920163342) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87421443301523) (lf 9371657643955939688476) (lf 9002956961756329164850) (lf 87421443301523)) (node (lf 3825541145) (lf 945844441561317384) (lf 3825541145) (lf 3825541145)) (node (lf 999917878962176150) (lf 675614715594063880) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3522841) (lf 137454792327182) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230797) (lf 8043555122140730982430) (lf 15839346792) (lf 121506572230797)) (node (lf 17114325179) (lf 882794047717539862) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 137452510576648) (lf 16980353229) (lf 16980353229)) (node (lf 3260743) (lf 945838392099880982) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 872488965) (lf 3539285) (lf 1062939682347974682) (lf 872488965)) (node (lf 122606218076303) (lf 9371783745845017919518) (lf 16779149416) (lf 122606218076303)) (node (lf 2105535) (lf 882794047985975322) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 7748272099076415275020) (lf 17114587343) (lf 17114587343))) (node (node (lf 24740957888517) (lf 7600743184681767469072) (lf 909824992269975588) (lf 24740957888517)) (node (lf 385035) (lf 9372062976718496792620) (lf 385035) (lf 385035)) (node (lf 119860593516682) (lf 97867340365874) (lf 119860593516682) (lf 119860593516682)) (node (lf 1675407239156768852) (lf 882782500697964556) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7674638256168252850316) (lf 7600770210677578252312) (lf 115462277578790) (lf 7674638256168252850316)) (node (lf 11363716799950966136868) (lf 9298239987019668127816) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119860996235410) (lf 141304023105618) (lf 119860996235410) (lf 119860996235410)) (node (lf 2105593) (lf 129751901847566) (lf 2105593) (lf 2105593))) (node (node (lf 12416393353) (lf 8043600157037493141532) (lf 945866985576218692) (lf 12416393353)) (node (lf 138001394393267) (lf 88520081850380) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885013) (lf 909817293809418248) (lf 16711885013) (lf 16711885013)) (node (lf 3211559) (lf 7748371183765775745046) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3309929) (lf 909824991598886938) (lf 1122313)) (node (lf 1351717) (lf 9298140884738121613342) (lf 1351717) (lf 1351717)) (node (lf 1459212463857270853) (lf 88521021767706) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810641) (lf 1125982379610128396) (lf 1810641) (lf 1810641))) (node (node (lf 112711552966797) (lf 7526983229984559317008) (lf 90166933372964) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 9372062977818008420398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323533) (lf 1157559257807093828) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826975031351) (lf 1062964970176266252) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147990675) (lf 7822320290746845429784) (lf 15838658598) (lf 12147990675)) (node (lf 31339772796967) (lf 9372026969911710318676) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804051) (lf 5534653800828964536328) (lf 14832804051) (lf 14832804051)) (node (lf 3514795) (lf 882783599270068238) (lf 3514795) (lf 3514795))) (node (node (lf 10404369013426501148682) (lf 8855337961075482624028) (lf 137454792769604) (lf 10404369013426501148682)) (node (lf 4094074925) (lf 1157509776159227918) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356763) (lf 7231925392399170682888) (lf 138003676356763) (lf 138003676356763)) (node (lf 3359023) (lf 7231925400095752077334) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110512261177481) (lf 3277175) (lf 129752707416090) (lf 110512261177481)) (node (lf 98967590576260) (lf 8043618178033072422952) (lf 98967590576260) (lf 98967590576260)) (node (lf 179225630408775) (lf 141298250989604) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621361843598065704) (lf 909817294077853708) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 9961593097067841052682) (lf 7896026197850478526480) (lf 129753378783268) (lf 9961593097067841052682)) (node (lf 3288702993) (lf 9371864823832450269238) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728590) (lf 7919419425) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139654890217690) (lf 7231799294908138962958) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 954862087250788484) (lf 6346391615862070296604) (lf 129754318028850) (lf 954862087250788484)) (node (lf 855785096552530070) (lf 725157614459142152) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 52232641470487) (lf 6567680476157833232392) (lf 52232641470487) (lf 52232641470487)) (node (lf 3457297) (lf 111060204830734) (lf 3457297) (lf 3457297))) (node (node (lf 8043618172539944263818) (lf 9298239962830412316700) (lf 7919697990) (lf 8043618172539944263818)) (node (lf 1564735) (lf 141303083024398) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 111059801784328) (lf 8389369941) (lf 8389369941)) (node (lf 3506497) (lf 945838390623387670) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13624254603) (lf 3473789) (lf 129752707809306) (lf 13624254603)) (node (lf 57728185999369) (lf 9150548923247225389096) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 141301337702438) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2089167) (lf 137448349024268) (lf 2089167) (lf 2089167))) (node (node (lf 44531361898509) (lf 8043744265628499492880) (lf 137450899259430) (lf 44531361898509)) (node (lf 168228903354419) (lf 8855419042361449857082) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432137) (lf 134153975898228) (lf 14027432137) (lf 14027432137)) (node (lf 9445872513900345000124) (lf 738668406764765198) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171548823) (lf 7600815248872875294748) (lf 1098976173398753330) (lf 118208171548823)) (node (lf 12416639145) (lf 141303082975240) (lf 12416639145) (lf 12416639145)) (node (lf 122060220809366) (lf 1125982379341692936) (lf 122060220809366) (lf 122060220809366)) (node (lf 3293467) (lf 6051225692985136201750) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 8043564129339985739806) (lf 134156257935476) (lf 1302559)) (node (lf 12819226783) (lf 945844442500841494) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 1126015364691017736) (lf 6376087639) (lf 6376087639)) (node (lf 3490121) (lf 129752439259158) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 4630618117) (lf 3391835) (lf 801725399423041562) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 8043681222930297585694) (lf 134156257247348) (lf 8191210140627843104918)) (node (lf 2105533) (lf 111061009440794) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 639588120819515404) (lf 778321) (lf 778321))) (node (node (lf 80999653353768227677749252) (lf 6198808649475800924176) (lf 801730901544681508) (lf 80999653353768227677749252)) (node (lf 4094009381) (lf 7600959373956556062766) (lf 4094009381) (lf 4094009381)) (node (lf 1495245659191222284) (lf 107762944622660) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 139104933028053) (lf 76972793839628) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269907) (lf 9297870665461944008728) (lf 13556957222) (lf 1269907)) (node (lf 12685058227) (lf 9150548943038434689100) (lf 12685058227) (lf 12685058227)) (node (lf 64327403610195) (lf 8658010216) (lf 64327403610195) (lf 64327403610195)) (node (lf 3195139) (lf 7231925395697705566222) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 7600896313666168111132) (lf 111063828709444) (lf 32437673631771)) (node (lf 138001528610971) (lf 111060070703116) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711884953) (lf 9002749773083725561864) (lf 16711884953) (lf 16711884953)) (node (lf 3326247) (lf 738672810179985430) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134925950981) (lf 3441009) (lf 1125997773712670746) (lf 40134925950981)) (node (lf 29140078338053) (lf 7379472340983537303592) (lf 29140078338053) (lf 29140078338053)) (node (lf 1459212463857246212) (lf 801730904430362660) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2105561) (lf 7231817308207136849932) (lf 2105561) (lf 2105561))) (node (node (lf 7527046286980976582794) (lf 6420223621556246741008) (lf 137449959899172) (lf 7527046286980976582794)) (node (lf 1433647) (lf 9372026952319524274228) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 137452107366433) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2039929) (lf 129751768170508) (lf 2039929) (lf 2039929))) (node (node (lf 12147990681) (lf 7896125281440327368728) (lf 16778182694) (lf 12147990681)) (node (lf 65424767508503) (lf 9372062999808240975958) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564368581) (lf 6567671468958578475016) (lf 14564368581) (lf 14564368581)) (node (lf 3211529) (lf 1126007668512161806) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 9371864809538799108124) (lf 13556842566) (lf 120407060603027)) (node (lf 8389107757) (lf 88520215805966) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 801715507442368520) (lf 138003407790235) (lf 138003407790235)) (node (lf 3277107) (lf 801723204023762966) (lf 3277107) (lf 3277107)))) (node (node (node (lf 900812294115631236) (lf 3408249) (lf 945866982757646362) (lf 900812294115631236)) (node (lf 161631833489447) (lf 7896107275837910876200) (lf 161631833489447) (lf 161631833489447)) (node (lf 44535120453701) (lf 141299189956646) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127393965) (lf 9002749775282748817420) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113809185431691) (lf 7600959357463881646096) (lf 129753378897956) (lf 113809185431691)) (node (lf 7583703057) (lf 9150548930943806783542) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 16777789473) (lf 7583965263) (lf 7583965263)) (node (lf 139654822838458) (lf 675618017350172686) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 30238650343447) (lf 6862900449926877265948) (lf 945866984368259122) (lf 30238650343447)) (node (lf 104465954168982) (lf 738678858701897736) (lf 104465954168982) (lf 104465954168982)) (node (lf 65427317907527) (lf 639585920856735752) (lf 65427317907527) (lf 65427317907527)) (node (lf 3277079) (lf 9002956941965119864846) (lf 3277079) (lf 3277079))) (node (node (lf 33537051025421) (lf 6715371534432717832222) (lf 16779149382) (lf 33537051025421)) (node (lf 4228309023) (lf 137449759162382) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1098953083654291464) (lf 8389369885) (lf 8389369885)) (node (lf 3195205) (lf 82471291502614) (lf 3195205) (lf 3195205)))) (node (node (node (lf 909811796654784651) (lf 3383707) (lf 801730896981180452) (lf 909811796654784651)) (node (lf 828759099802157192) (lf 9372026945722454507560) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 972891882211803272) (lf 10805493798) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 139654084542638) (lf 7748434228663000907788) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 82208726765350394861289480) (lf 5829873772398985314328) (lf 107759119400998) (lf 82208726765350394861289480)) (node (lf 102816485367955) (lf 9372026955618059157562) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027399313) (lf 13557309558) (lf 14027399313) (lf 14027399313)) (node (lf 1720445434923302974) (lf 909817294212071438) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 963857191877664914) (lf 9297915703657241051164) (lf 129754318422066) (lf 963857191877664914)) (node (lf 12416622745) (lf 141296371941384) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 7231817306008113594376) (lf 8120901719) (lf 8120901719)) (node (lf 3473693) (lf 693636810684973078) (lf 3473693) (lf 3473693))) (node (node (lf 34636696870927) (lf 7527091324072197799966) (lf 137455329689716) (lf 34636696870927)) (node (lf 516153) (lf 129753177833494) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 137454792278024) (lf 6376054863) (lf 6376054863)) (node (lf 3359055) (lf 129752439373846) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 11074084997) (lf 3408225) (lf 945840589646381082) (lf 11074084997)) (node (lf 270367) (lf 8043699237328807100446) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 945844442769276954) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 675616912469835788) (lf 663585) (lf 663585))) (node (node (lf 95117487743115) (lf 7600761199080276983824) (lf 7748515306650433257508) (lf 95117487743115)) (node (lf 130304007577765) (lf 8043708253324154880046) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 111063828799556) (lf 114912724082829) (lf 114912724082829)) (node (lf 138555110105300) (lf 137448349286412) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 12013723795) (lf 7895963151853741735960) (lf 1098993765584617510) (lf 12013723795)) (node (lf 16443154611) (lf 8855392031758801862734) (lf 16443154611) (lf 16443154611)) (node (lf 64327672045637) (lf 141303620665460) (lf 64327672045637) (lf 64327672045637)) (node (lf 3260675) (lf 801718805977251854) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 9150422815860589019164) (lf 9002956971651933814852) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 141303083008012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558297154291458074) (lf 882780298319020040) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3506473) (lf 82468070014998) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40134926082057) (lf 3539313) (lf 882790196339834906) (lf 40134926082057)) (node (lf 1315079681447600132) (lf 9150368779262130241576) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117111747289221) (lf 111061681578020) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445732885817342951584) (lf 693631315408535564) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 25840603766799) (lf 9297915697060171284496) (lf 1098989370759610404) (lf 25840603766799)) (node (lf 11879702671) (lf 8043618185729653817398) (lf 11879702671) (lf 11879702671)) (node (lf 44535523106831) (lf 17248632902) (lf 44535523106831) (lf 44535523106831)) (node (lf 113643749955257345633878072) (lf 129751768285196) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14295670937) (lf 8855364980474223640600) (lf 882803390479368242) (lf 14295670937)) (node (lf 30239992635415) (lf 9372063014101892137072) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443482325) (lf 7748263089678137262088) (lf 16443482325) (lf 16443482325)) (node (lf 3244301) (lf 129751902109710) (lf 3244301) (lf 3244301))) (node (node (lf 120407194820755) (lf 8855392004271011168284) (lf 16778870854) (lf 120407194820755)) (node (lf 12685107357) (lf 88520216068110) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 1125997772504711176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424565) (lf 882787995034877974) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006739467) (lf 3506553) (lf 945840591123136538) (lf 1006739467)) (node (lf 31338833174565) (lf 9298059825442386935848) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 17247551526) (lf 57729796874311) (lf 57729796874311)) (node (lf 1135039063399170220) (lf 882782497342275596) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 783713206245908618) (lf 9150485859658302554128) (lf 137449960292388) (lf 783713206245908618)) (node (lf 11879686313) (lf 9372062982216054931510) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 115462278226002) (lf 5436448785) (lf 5436448785)) (node (lf 14020102025498824769596) (lf 6567734522651896659982) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1252030385236410391) (lf 8043492070646436053020) (lf 111062620749874) (lf 1252030385236410391)) (node (lf 8120639543) (lf 1157532865501102088) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215052822) (lf 5682272789415183171592) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3408153) (lf 1098956382189453326) (lf 3408153) (lf 3408153))) (node (node (lf 10537361549) (lf 6420241643651337650206) (lf 129756466593874) (lf 10537361549)) (node (lf 8523341855) (lf 88520752676886) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 111059802062856) (lf 14832853149) (lf 14832853149)) (node (lf 3342661) (lf 129755929296918) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42333143932939) (lf 3539327) (lf 945846087204519972) (lf 42333143932939)) (node (lf 101166882300040) (lf 7896026213243641315372) (lf 101166882300040) (lf 101166882300040)) (node (lf 972891882211803272) (lf 16778272806) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13577380161131920359472) (lf 801717707405148172) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907429036952849055752) (lf 7526974227183351070744) (lf 137452107366438) (lf 82209907429036952849055752)) (node (lf 102266662445202) (lf 8855365006862502707272) (lf 102266662445202) (lf 102266662445202)) (node (lf 1522266157846528083) (lf 17249026250) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153061709118423230) (lf 9002749776382260445198) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1253401) (lf 8043555121041219354652) (lf 137450899816498) (lf 1253401)) (node (lf 16711622809) (lf 1157507577001721868) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 693629116385280008) (lf 8120901705) (lf 8120901705)) (node (lf 3490079) (lf 1062934184521318422) (lf 3490079) (lf 3490079))) (node (node (lf 52231030431759) (lf 7379535385880762466334) (lf 137453047185490) (lf 52231030431759)) (node (lf 466993) (lf 141297311465494) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 5534662810227242549260) (lf 8523603999) (lf 8523603999)) (node (lf 3227987) (lf 137449020768278) (lf 3227987) (lf 3227987)))))))
set_option maxRecDepth 524288 in
private def p37623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c56f8641159610e434f531d86521a8298dc5d703b94c665cf829918914c4608d811526214c5e3188423082e045c0f6531383be4c4c386870b001606d40dd93158da634a2989cba30e16108420b802918960aac14c8a80a6232fec683870b0c6e18a466685670aa62b62987c417081e1c641cf530d8732048c180530b80e2074a984c7110e1a1962983c505260b000c40088330e3d4c0e1cc81c8a60308240e552ff808a1e3439ac8630e694a96386870b0d9e16d438c47978f2e4a9422852fd867e4a7297dc12525f301c400552f78e16183c31f52f58bbe06ec0f64981a5ea0eb41d48980a5eb25ec1db89a0a5e713bc95e52d9a5b20772978c2bb1cbd4bbe2078629043106d60dc81b50015073e11485df039d4bb639487bd061d4b8e036800a839f180c31f41cd839e00240e64a1189d2180c9718a110c7e1204975c58d08911a1638884f50d094ba6314862b08494b9e21c85e1096d4b963888684a5c717642ed8448952f1f242024a1189d2133a4f5ca11018603044f54a11942202fc54b52d1a5a21012970c24105014b7e08b8148a5bb01b405852db8e6220a296cc6210ee621ac40f52d58b8a17bc96a52d7845217a405781eca5ab15cc27e86210a42207c404c86b1011209639788250c414b4e85a855321951fd641387f4a5a31f1c43ac87710e94b3e24085ba8eab21943aa52cd90d61ef2965c5930d911dae426876aa59315041954b85970a2e0c21252c785be0f0c12082aaa58b10e42a14c5398a2314c21252c38456064c31b8424a5830774187877510b61efa95fc24107860caa95ec43908fd4aee006800aa5730f841cd5287a50e1d5295bc31b05fd4ad62c88192a5670c6c0a441938456064a109c22707ca084a958d2870f1d4abe069927d0fc94a86069879124fb21343a252618236002a91fc86b0ee5395e33e8cfb880a20e441d87cc99db14cc2874ce990d620d265ac31b063e395a408c87710211fde43b87f69007200c34a8723108d1eb63bb872d0f5a0a72652c329049d309620287c90e521eac14e4c1d8f261d5e419875694a718c43148423081e06fc2de8121042d29463188629024e048c2de4a4d8e221c3c5298a4d0c8229425c8d297089d1c9e40d87e88e371c6c0014719a4c22e4438c8c2518621c3438586cf0e221c3c31d86370c52108420b8c1d185216c432c865b24fa12ac610856508ea3044155855108b648fc58486b918591c763cb85050e4e201238cc7190e3a33ea650c6ad0c8e114264cd2470f1931062ad8ad697ab49043b54bc9804218dc31485330a1a052c0c4856c8f4701ac92c471d8e3218a4930870d0e161b3c3688b910c6216ec674871d0f451ea601292288f474984386870b0d9e2e4438c86310c5216ec67481270e2218ec211841719e633b435c86590cb61e8c15381ed096e0c6c29992548f471c3c31d86370842107420b827918820aac25984751942116c52e471d8e1e1c3431d86370842107491f869f0d4214c413c850705ea11d46508c4108b6295c52e86ad14851c665c892610e1a1c2c36883810d9e166431b86290b6215943d48bc90f46154428287fd0ffe1c6438e878f0fc61dac12c825508a20cb41a38b3117ea047c0be806903de06ba598c7110e1e2cc23d1c59917920e04388870b0842103c68c806917aa19dc1618073194a32d4228855317fe047c005800d00061c5c38d87190e3a1e3c3d18c98996b116c2318cb516ee008465fc119001532963f187e90e321c8c3d0879519330a4c12a829525412f56388870d090219646914bc98e221c2c15b8677097a133494782bb17a91ea6386870b0d9e16c45c886d107021c4468080690f520adc15d8677099a2f223d4c7110e1a341432c865b24fa12ac2488295194a2e6c149845b002e1ea42198bc18e4e1f7a5c8cc150e1a1c2c368806907021c445e08cbf1996196432d927d09560a5464c8b910526005c3d392ad80064aae391872097831c4438582b7057619dc5e084cd197d4aa63938796a54f1e5c22992a58e4e1faa951c7190fc6114a3b4c7690e8721943a152a184b6099c1318b77189e4a7e00f824aa53b495c12c529b84b6113c94cc255252f1fa440d8794a52b008422252938042002a948c02900152b6e388870f0c8a191c56d4b318c8a191c598528f8aa24a36229928b8a0a4a263f1928790ca1ff2942c43725071f5438a87138e26000a940c019047d49fe393878aa4fb1c443869264a4f7009c2528448a4f348f43fd52618e1a1c2c930522d800648b411f5277868249d62a8925ea4e71a2c344927185e24974281526f9036200a936c08d173d49ae4198800a4d300a41275267822a002a932c4a30cb1498e242800aa4c3105c207839b0da1497e28282f324bb200c40d87b8a4b7098c12b5259804e002a92bc78f0e321ed4179525580520542929d2230f694946177924f8f6a1c643c78256a49b0cfc5ff524b86820bca924c7b3248f218c3c15245860e0bc239ec8630e79490e387870d0a6a1a7a3dbc8330f6d4906426871a955f1abc557523f8e1e1c3418e86a0988331041318ce8a47b218c3ea523b87160bca91cc06b0202038a91bc31b049d48d608f800aa4670c7c3505231847a48be001922d8f06218c389522b803648a6035800aa44f21943f15225909a1e8a911c8650f1d488632d8c72a43f138416a86450cf9) (ReplayFast.packedGroup 6 0x1c3c58d870d163a1ef43458689156a2c5412081450c76108c21080bb017201ac08847bd959e009403c822f0e1e1c2c58d870d163a18ec21184210f7a23a4088806b0f7e26dc05c85d70772090455a83651443088496047bf959e009498480a9194a347a3ded3090f7a0ca468f47bd8e221c2c58c84e505ae08945678079045e1c3c58d870d163a1c0455a83b306ca07f449c830f0f7a1efc394872b0e961f243ba80fb080a288498d89b6944302f4387870d0e16108c0ef813925de1a9c51081f7185907f6387870b1636160c1b2870d163a0ecc3888b1909ca0b5c1128acf00f208bc38086290846103c18787bd0e521d2c3af87c901f6060c20280bd02aa07f410d8a20959f4c24210841705622b3a934c30f259a1d7a567cacf2612347c5b1c32924d12b3e385870f16361c4458c8adf0c822bec3218a6315c223a4984870d163a1a2c3448ab5162a09041218a8913222b3a570c63b08461084027811295bf4c246884add80e22b6608b800a95a731d411d4acf828a26da565c70f0e162c6c3868b1d0d161a2455a8b15028a04fc4db89390442175c1dc81dd0b060dac0c38ab18ee621ac3af48398e5a20e2540c7790e5e21c43704a4b8842105c156499183aa0a5404480bb173d23465b18b5f08b62db2055c421083a09e413f801f00150126055870b0e222b740248acb0e1e2b7c3208d108fdb00ac22440498c760124017863708f911b6387870d0d3d0c36037800a809302ac5b7870b0e222b743878adf0fda190c525870d15c20c34028804f1252234411184e500922b3c2e9846d00f203fc3a587f18e521fc424b446d8e1602ac2108417173e02341588a8080931c2c3888add0e1e2b7c3f686431496013c468805112520124236830d015618ec3188423082e2ac425d84b908722b4c56c8a810112264498b8d2983da32a603a800a95b31c2c3888add0e1e2b7c3218a4b01561c342108417056a4c4412086a695a702ac5cf4ab18e161c4456e84e50e1e2b7c2c1822300f2217e07f88598e9a1cac3b08186906f029c00547ed815634423cec4510f3710d430ed23d0fc111b61b4836b14960144494430d85aa0b5c525804f11a102ae385870f15be1c4438686370c62196430e80ab0af615fc2c18ad3159624a421c8543027e1a82055c61d0e221c3432c830d0e161c3c56f8ae10e0218dc31880ab0d0e1a243458ad31562150c09f8145084e10e449489911596175c1dc846d0d7b1ca443486e088db1c2c3888add09c21c3c56f836b04461c0431b86290ebe1fb442b818308da1af40aa855b0ad22b62055c30d0e161c3c56f871115ba1c3457087010c76108c21080ab132208842eb83b90f361b8c1ff836906d621a44388a4b12521ca439788350ef219fc0ee84e109ca01e456588d100a2044a055c7110e1a196432d830d0e161c3c56f8add0e021e7435f885710b2217c394872b0e5e21a441b8765195224a41118187005e02ac46882d709ca19fa654c70d0e162b843808139026e2b4c55885cf17830ecc371479d86d60d94494813715611e6e1dc85d70d7e1b8c42b861f90d621a230ec70b0e1e2b7c5e08a4b06d213ec388870d0cb2196c1868ae10e0234a45698ca9254a187435f868b1562187c5b680ab11a200e409f8928815718ec21184210155187e385871115ba0b543878adf06d20c34380802f04e21e6c3ce872b0e5a20dc3b1867f0c3e138427281871596234402689288c3b1c04386870b15c21c3c56f830d09f62f0452583691a5232a4569871115ba0b5432c863b0c6e18742bf867f159620dc21c872b0f3609c40178476a54b1c2c3888add05aa1c3c56f83690e1a196432d830d0e0218ec211842110b22174395872d106e1e7433f827109ca00bc46880ab8156044a694c6890af6173c35f85231012215a654c7110e1a1964248865b052a0c34385870f15be2b8456985350a66344c654868b003210dc3ef927f047d2f069218bc09933326412b4c758f12311e40d87dc97831c2c3878adf0e22096c38686590922196c14a830d15c231d455882411a261a245698533188e32a411c878b80321e2c5e0843698eb1c2c3878adf0e1a0c34570868b1a250c36385870f15be1c4456e870d0c7618dc3208acb061a196434f843908e90c36989870b0e1e2b7c3868ae10e222b743218a4b083a196c95f8ab10d160c3463a92a51a514c4e186870b0e222b743878adf0c822b2c3218a4b024e0bf4388870d0842107432d865904820a04024800b014e4b1a186c70b0e222b743878adf0c822b2c3218a4b0e1a2b843808421083a4c7c99182eb0cb6196498984b3087610e456986890b9e4c44140822f04822ac41d98365061a4c9e37187bf264b216c43653118e1a1c2c570870f15be2b4c344871115ba190456586431496014498892c7029d4c4e385871115ba1c3c56f86411596190c525870d15c218ec31b8631082e150c23f8ad300920144344811902964c4c96b47678e621d9a991d31f0e161c4456e870f15be1904565864314961c345708701083a196c32c92bf15621a2c1d99323084e10e4569857b0b9e1b8c436872b10161492991c70b0e1e2b7c3888add0c822b2c3218a4b0c7618dc318854308fe01240288153029e02bc98b531f8e161c4456e870f15be1904565863b0c6e4c7c23a53218e5221a436e531f8e221c3432c870b15ba)) (q (ReplayFast.packedGroup 6 0x11d42368d13195e33340e0845b161a002c0e38c4b0e9e090432d474f8c7618c420b8151049e02bc54092d6838f1c2c3888b1104b600742e785130e02006421987dd0e461e2411e823b060620d40a784e5009623820e0c7110e1607043208ab483831c443858a4b16210606210841d25c104ee388870d0cb5036606b813b01b104de06d881c81b304dc385870f0e222cfc98485cf0c7618a40e3802f003a036425581c109ae139459288f50202133a06cc70b0e1e25342be8711167e144c31d86310c52108c20784b70d7a045c08d811501b2060410b8b3709ae28d40ac8b2517e2120427e8b3c8d7b18c421184171a52052a0c0c70f0e161c043148423081e045c08a80d9042e2cdc51a81590bf20604346c6210a431d8442d8820838f1c2c387894d0e222cfc31d86370846108423b8b1309c2070408988f5007623420e0c70f0e164c2403c84ab00460704052800b025e1efc55c868d038d0706385870f129a15f409b85cf0a261c04318862913a6052c1dc81170236036496c85bb166e17bc59e413b826e1c3c38580d72612173c31d8631084607044e983b90a421a3455c812b0276002c35e8a350e9e206425b80a701424b7403592ee8e9f18ec31886290846103c01781890e9e085c540c075096d1af6387870b0c7618c42118421150200bc3a784b700ea1af42418073175e2c9408780c111e91d3e385870f0e222cfc03c80a70142077454788f50eee0b4427280ff0e5b1cb43a74a818e161c3c3888b3f0e0218ec31b86310c5211dc589857909c2206425b807900d64b6426785fd16492066387870b0c6e18ec23b8b1300ea1af46088c1508ba2d523bdc73110311486387870b2612035c0e089d3077204dc2e785130e0218ec31886e310e21cbc3bc81dd03b601e425b8521025604ec00586bd832a1c3c3858423090a01cc59e92ef033228d2290c70f0e1a1c2c31d86370d4e32bc66681c702a2007423b8b7308ba2c4a0e3cccd0e1e1c2c08d811501b2341c5fd8553166d070631d86310846105c09481350016029425b807503d904de387870b0442088c4e9894d136e04dc5a4868d1571035e98485130e1e1c2c31d8423084200ac25984471636035c1118225129a23d4026811281af1c3c3858b1b0056144c22393090966128c2e7863b0c6e18a4211841d082e035c30a85730afa2cdc4a680d90d7a0654290856703260134287800b11ea070497a81c700e228d44e98af9099e0f4c1dc81db164a1dc406087330ef6081235ec70b16361c3c06b8573166e03642be894d0056144c22393090966128c31d86370c6218a4211841703da1af42dd8bc908f91af606c86370c52148428785668a4318ec31b818908f9036e43b877a81b318dc314811b022a159a06bc70f0e162c6c3888b3f261212cc251802b0b9e1c0431d86370c6218a458e86bd15022be406d862109ae139459288f5099e035c06c800b146a045c08d93170b7615944e98b3d166e065c27e8c2081b74c24213802b09462c6c58e84b30c62108c20b861701b607b429040db8e1e1c2c31d8629022e036c59e81c1146a17f459292f9099d070608b81c10015036e387870b0c7618a42f885f5164a28d426780db00152a06213930909462c6c0158b1d0d7a12cc2e7870f0e161c045a389d316da188429081951502076a290c5cf0e1e1c2c38086310c522dbc59e85bb09f61484370932510152dbe289870f0e161c043148423081e4b542fa8b37146a085c0b7811502952db6387870b0e222cfc386863b0c6218a420b840f09ae139459288f5099e035c0058117023604641cf85bb0d9d2d1e3188423082e06d40f646bd8b9e1c0435e881e963b1c3c385841707720eb41db89d315f22a3c0da92d69637109c2e787010d1215ec292880b0e5621b436d4b0d999a1c2c31b862902360454683856717f6154c586483585a20edc37188690e5220d433d4b19830e2ac40ee4b158f6a212e432884a94c7298c2364afb8a0249741774adfa60a140238fc71f0005298e3de863b0c6e11d45314acf831204540bc4a638f7a298c9848acf0e1e1c343504acf803a0ca409f813300b2096c181800b00ba32b462480192461298e9848a629597332c68285511a452a2663a843494c72a2431d863708fe1c44387870b14c6344459f8b11156b191c53b4a8988421074387870d263a0a02531c63b0c6e11fc387870b1a2232b45b784691626292e3218a60936f1c3c3868139026e1a9a49cc7110e1e1c2c59f894b14ee2c44323803f16d923a6648924d18f11efe387870d026204bc35347bd8a821fb23d5c4330ea731d411e467f8e621d4a0fec42103fa1c2c9848417056a4c64544429d83fa0a749848a4a853b07f4984870b0e1e2c6c3888b19084210745448d110c82190c57d8a63050200bc02793190e221c2c58c88e909ca4c243868b1d15122d1c1db82d10e0201e456580ff26421d2a0fec70f0e162c6c3888b1903fa298c3218ade83fb2b3c03c822f0e161c3c58d870d163a1c4458c870103fa2bec2bf84e10c820a745448241156a1a2c1d983650d7e4bb442b429d85a20edc14e867f19d21eaa0fecacf00f208bc385870d163a1c4458c87bd005e013c474822505ae139407f874b0e521eac0fe8ab504822a241db829c83fb1c2c3de80511272013c474870f16361c3458e868b03f91ef656780250e16) (q (ReplayFast.packedGroup 6 0x15a2096c70b0e22103c31480ed02aa108c10b8a33032e2bdc0fa8637082e04641cf85b1009a2cbc096894b02b215a459a404d8e1a1c2c3888b410772175c110804b0e1e2cfc380863b08461084344857b0dbe21a443688710e521cac397875f103e202c3bc86210a4a11b424981fd09022c8c26c84d511e62c440898ae1009a00bc53b894b06d2061a079c127001503b6388870b0e1a2d041dc80ed0e5221a42eb87010dc103c6385871110d21c345a083b90bae1c3c59f87010d121b8a077c22103b903b6385871104421c3c59f875f01da252c2c1836b030503b6385871101da2adc387870d01de07fc09f869f17f503be025870b0e2218ec211842101de23cc0c4811281df1c2c3878711167e03c459a8577103e1df43868b410bae0884025870102e20fdc1af804902da062451985f90c42081c07980ef169905c642b870b0e2203b455b870f167e03c459a857702e2207c3e4877d0e1a2d041dc85d70442012c3808417081e10140ff81890d761ab4024816d146617e41e9862115ee0bd41cd81950fd208040798b4c82e31c4438582d3059e29dc5468189030103c6385871101da2adc3e4870d16820ee4110804b0e1e2cfc380863b084610840b78171146601241af83d7080a062408988f305a60b3c53b8181151903b63e4877d0ebe1c34385871116820ee4110804b0e1e2cfc380863b0846108434583650f96252c3ee86150aee15ec2bf8b35165e2c44096880d02de05c4519804907ae101410380bd021e23cc07680f0901b012c5fd813d14c60fe62a0880c81db1c443858637083a0fe416980ed14ee081c0288a3302de064a078c70b0e221c3c59f87dd0afe2c442bb8b350c2a1d7c3e5894b06ca1f243be870d16820ee4110804b0e022dfc0b78171146601241eb8405040e0b4c0788a7700a22d323f4c81f0efa1c3438587111682175c110804b0e1e2cfc380863b08461084356804902da28cc2fc8621040202f4077810f11e51f76385870f0e222cfc1b2870d16821a2c38088570d7e1d7c3e5894b0fba1c34385871116821c3c59f868b0606012c210841d082e103c3f492c317f600743538a630a8204b4406c7bf00151fa6385870f0e222cfc1b2870d16821a2c18183b90bae075402587010c76108c210841d0312045408988f3011607f43f481c1050208bc993830e8fd318ec31b847f005610e40a847dd8e161c3c3888b3f06ca1c345a0868b0772175c0258421083a2dfc5108189045e2d34140826b14ed1f2e1b282210b06060a3b0c22316311c8e387870d0a621a7a0b5c11d25c503e620281850f9603de42d87608143008c56c409f8f961012025c04b0046499c388870d0e16108c210840f00d601b439182c325de2ab451980bf11e6028404f865f01f231ca025c0230e161c44025894b01ee05ac391800b0e221c2c3148423083a103c08b8119042e0d3c519815700911c8e035806d17721c645ec416b81ee1c2c388804b129618ec31b86290846108420e840f017a086c519815703e201241a7811902d6002c012801b004e09dc23b893882d701b460280f98e221c2c210840f017a03e207bcbe10e221c2c210840f01ee2eac07cc2c30fb903de5f08beb009603dc15b816b017a1c2c3878711167e012c4a5836b0b06088c03c802f003604040c288f300a601543b0825b08aa1cac12a874d0f2a03e439184d90fd2113a07bc70b0e22012c556816b017a1c2c3878711167e012c4a5836b0b06088c03c802f02020614479876105921cac3a680f68fbb0aec55647c18446217a398c76110b61d321a4cb2f028a2ada0b5c63b0c6e108420e827f08fa24e2095c72f1019012e03c804b02d6008c388870b0e1a2d04380800b0256274411085d7077211b43bc872f10e21b8c0ffc70d0e161c445a0870f167e1a243458b2f027e2ada0b5c1550e221c2c3868b410e1e2cfc3808167025205ac0b4811f0242047451989d1166a01242bb86ad06be0f5c6188d0b192206640cb927315ee1aec987886106921cc43e0404b8842107420b840f00964b0a095c70d0e161c445a0870f03fe2cfa025c01b00f2012c005870d0e161c445a0870f167e1c04096812b02522cbc55b86a713a2173c34483b3169211b43b9c7790e5e21c436f404b88461c34385871116821c3c59f8629081e01ac10d8a33009627440ffc139136e02940518b2f0cbe1a2468f404b843e01ac03c870d0e161c445a0870f167e1c04210840f0bae0ee423687730e521f2440c8a8d009629dc1b482cd080a0f6c3ee404b8e161c3c3888b3f00a2012c58888f3059e07fa40cc70d0e161c445a085d7043e01e423687730e521d2c035802f0842103c04f80a711e60a7426f80ff05921f761618aac83ff1c44385870d1682175c27187010afe088440f86210bf22cd43e4874b077218dc20e80ff01f600bc01d81ff129610140c9835f02e201223dfc7110e1618ec31884230842105c25b848500e601d42418b3b021e07b49778b2311e6274451980c103322eba3b2c8270ec91d3e039800a88db0ee40ee41c78236143206cc68b1781035e387870d0a264c2406b80d90d12071c34f86370c7611dc388870b084210745b98caf199a11745888b0d08da1d3c1408a608e9f190c689446d8e221c34014800b0e9e196c12081c11a25071e06c868901ae4c2424885130e221c3431d8637003a) (ReplayFast.packedGroup 6 0x1c345e284830cb22f3a3bcc72b0ee701cc0388c670e3233fa3b8c771116a032c46647718182030c4f747518c7618a4267872a8e8b27ac46b473383e21cbe069800324821d12395c7110e16108420782c30ced1ca61108367030d1c8e01d82cf01121f0238ac2e1021d1c065498aaf15491b7e0c7814e88f70d3418083e502e911e623c863508f51af627785db0c7d19f6384867c8d1713dc0874689859619ea32fc69d0bc61bba188c42506220aaa0a9c3b90dc105360a98007029918562c3860909d218fa09bc621026e081a2d0c77b0f0115fe32b87ec83bb089404585d503b915ee11083b5011207722acc00317aa06a2290c11b0a6a143a236c36b0b0610f6310852103050fe63cb825687ef08941b5858310b203f21b4cad308690d96011816a8693129414ec06f0165080609292e283ff17443b041fd907a076e413875083030b5c27280fa82e31504015844682db04540bb40a180da028209dc2210275051e08b92908277175c1dc8170826b209c3bc40f181e227344d181a512cd03c60788a0f03322bd2096c31f05fd03d661a838b192903c60cf8197146103b61288c7081af31c468c83411919013619482aa8097105c025863108461c2c388804d13a203c453180ed003a07b498b870d168218ec00580750f7e12e42a080d7165d03c620b804b0c62108c3858711009a2744076801d01e207b498b870d001606d497a931481db03c402580ed01ea2e8a076c0ed00961c2c388804d13a24c5c386870f025a04d41fc86a6826b1c2c388804d13a2105c0258631025a26dc07693170c7610840a283290d7a12e4155813a825b1c3c386814102861a9a07ac70b0e2218ec21084230096044c47980f10c62105c02689d103da18dc5b980eb17a201c407a894b00762c44096802b08ed04b638587110846012c3188417009a27440f68071262e002a07ac04b0e161c4402689d1262e03d2076c70b0e2218ec21084230096044c47980f10c62105c02689d103da4c5c5318b73174603ac5e880ed00e229dc01c894b01eb04d400540f18e161c4402689d10e1a2d043878b3f0d121a2c1a440ed8e161c4431d84210846012c08988f301da105c318804d13a2298c0f693170e1a2d043878b3f258e2adc3458b73174603ac5e88071001600a415540ed853a012c388870d0e162a3432f926c809b012c386870b0e222d043878b3f0c76108c210841d082e103c076815501e2044c96188f31296013414e808b169a00e453b8a6317461a2c55b92c70cbe2e7a026c70b0e1e1c4459f8421081e105c20e80ed02aa03c4961894b06d6160c31d84230096044c479804d0e1a2d041dc85d701ea1a24597812d25ce2c4401d814681eb03d431d804b009a18c425b802b0e161c44210840f082e1074076815501e24b0c4a58423022623cc0ea8b73174600ec01c8089162229dc54692e70302054a07ac63b0096013431884b70e161c3c3888b3f0842103c20b841d01da055407892c312960dac2c18423022623cc3868b410772175c11087010c6e18a434387230dc621a4394881f10ae1aec2b48b350aaa15645cd8b6901ea1882078c70d0e161c445a083b90bae1c3c59f802f01e22cbc096816d1296160c0ed41478442051a0b6c12d0e1a1c2c3888b410772175c110870103f904b602680ed02aa1c4438586310c52108c2078195042e28cc0cc8b3b0b7605b44a581ff248633ca078c04d01da0554386870b0e222d041dc85d70e1e2cfc38086310c52108c20786890af603c40ca82171466066459d85bb09f61b7c436872b025903c6385870f0e222cfc3868b410d120ee42eb82210e0205c2026c04d022e03c20edc22106d6051e0c38ab103b503c6078804d00ea04f600e800a81e3013408b87110e1601340ca80f1027a2cba078c70b0e1e1c4459f8421081e105c20e80ed02aa4b0c4a5836b0b0618ec211804b022623cc3868b410772175c11086370d1203c40ed87290eea1d7c3958187101600ec2928b11084e11fa09ec04d00ea002c289870b0e2210842078417083a03b40aa92c3129618ec211804b022623cc026813d167616cc0068147162200ec5a68b690116140c3fd802b0e2a2d7c3ea8436828f1c3c38686370c6210f42a181470d4104f6388870b027a17bc59a80ed02aa18dc314856709f61c345a085d7009a06541008733102a1682100c70d0e161c445a083b90bae0884100435f8056002a09ec04d032a1c343858711027908063b881da809b1c44385804d16761c2c388840f0c5203b40aa8423042e28cc2fa81990e1a04f65a083b90bae08840ed87710e6620542cf404d8e1a1c2c3888b410772175c1108701009a04f44a581fd83fe05c63b981da827b01343858711081e18a407681550846085c519870d16821c3c59f863102b2055c59a8049027a05c459785070da216f20b8c70f0e1a107420785130d1230b4353831f06a504f6076870b0e22103c31481550846085c519815702b21c3c59f8583009a16643868b410772175c110838102da2cbc3448c2d03b61a9c18f8775181a1cac92f812d9016148a026c70b0e22103c31480ed02aa108c10b8a3303ea04b40268b2e825b1c2c388840f0c5203b40aa8423042e28cc0b6894b03e207fc09e812d00e612145318bd0825b04b4005416d8e161c44207862901da05542118217146618dc0ac8b350a0e)))) (q (q (ReplayFast.packedGroup 6 0x1c3437846ef8e1a1bba376c70d0dd91e3e1e492d68f07101431092db0fa11d460ef81d08e931e0c3c64747993208ea399c7c708091c0620287d30fa118de10480e08c630474104930a8c5301c43ea442180ca1cca20ec8770f5d105e25282b4881f489c3c2416b804211f207ac01b02d503b63e2874881af206c3a340ab803a48d2025c55b08a5012638080d70156105c207839d009618c405e86370c5210843a8856d009203d40928834815703b4025812101550126207841d06a21c3c31b8629103215b40248abd0d522b0a3bdc9fb0182233a388c01d04ed1c060258127015603b60768631017a1d443808d1c884318c405e87510e0234aa076c631017a1d443808711081e10840764711881e10743bd835100961c44387870d0e16105c090812510320e6c36880f50f951dee31880bd0ea21c0402581270842103c31880bd01db0b0c3bd80ed05763202395c6b90d651c662d9848e8e03012c386870b0b621b3a31dc7b52495121e35987e7084720cc42742438186032c45940ed8e1e1e3a025c04b0c6202f4386870b0ea218ec36884870e161c340258631017a1d4431d86d10842103c161841d06a218dc314856504861efc38080ed04fe108c08e80aa8847103c20e8351017a1c4438784230c52206410d8ad515ae237c320804f158903b6207841d06a203b438c8819023a1dea38cc7110e1e1fa2380c70f0e1603d45768aeb157a1aac695463b8e1a1c2c20b840f073a0e6c2db86ce890f336c4348d2a8157121c05542438e221c2c380867719aa31e468c84bd0e31012e31b86290aca012c66a863118f20aec210840f017a0b0c387872b1a3212f438c87dd0c76090c3c7c85910be28fc3208a3a8e331c443878aa3154a114c3219298838329cc3208a58809718c405e86370c5215943a8872b097a1c6408f863b00960cb412181c100ce1f8c15d82590f1e21943d0880b256e0e0417a8293052a0922405c7110e1a238432d8aca8fc7317c2a88c6e838303b40e04243890e108420e8279101609fa0e0c631198e31c43df87c881db1c3c0e088d0809718ec08f8421081e18c405e82c30e020bf412187bf101a012c07647bf857631c238cc631017a1cac25e86370c521594386870b083a103c1ab87bf0d9e4c342cc871918be4a3c63747bf8fc6103c43084170742048c17e831b084218c405e87510e221c3c386841d04f2238432d87bf15aa2b5c52286431a212386388870d0842105c15682ab0956196246fc8cf017e27ea434c5511a1d1efe64083471801070638781c116621efa357ca1b153a02fc46f404b8e1e012c35586af10d103b6387870b11c2012c0768a6091c31aac3578b0891a30704584864314ad23365c882588f07218c3c1823a9193488c3eb48598e221c3c42c48c384b2200600192ab0f291f7640087dc90d32cc453748619002330c2aa8bea900315442ad8bf083831c440e047a58aa61e02318c63110c21c2c38686cf0b321b441c0871101ae0e6438c8c0518f2317c43480690b62133463786770aa20adc282880110661e941498295244121a6385870d0da20e6438c8c6681af1c2c38686cf0b321b441c084870c6e18a420e8417081e0d441cd81c3038a16d43bd80ab0aca035c406817d103320645f088e90686315a06bcc8d198e346406b92751a012186385870d0c621b3c5dc87190b6e2f123eecd0b0aa62ffa0e0ca6d16622c1a025c70f0e16012c0e087dd0c8a2c4a42fc6430c8a2a7242ccaa9147a191c54d48358b66144240ac11d041205f23f1c11906011e06229872180061f8c43287168c6333fc24387110e162f642668677091e0adc3188a510e4216cc3c081c3190218dc314856519b6121c247859910292036388870f101a2b6c5638643159120566958d0f0aa21c7412c832d068e05f46004721890e1334247863114a21c443858677056e105c20783a106020cb40058c8104b21e5440d8721001a30d403480028c63121c266848f0c6216cc6408cdb0b321c443858677056e34ac64a8d0f0682154438e82588c63103c20e8351082e0e74388870b0cee0adc31886290b7a03d440a8859106a320242cc4870e221c3c210841d15822b0c321864114822aec055827f14a6013c0704835890e2064090800b01561dec526826304ce20d41a08c39003e2d6a41acc4f003e2dda40cc8e906820d1c5f2481598e2035c94e8c8c901b1c443878a4714921904521463b890e18ec31b847508fa008491a4243890e108420e8279048648d2405c01f24691fa656a8a450c862b5a3eec70f0e16070453c47018e1e1c2c38087dd0d561aa454847dd8e161c3c38080490d5a2a9a3eac20901cd1f2e5608ac30c8629023e4d2a704b11efe3208a6e8f03121c20e840f05fe0c041ab8209001605040e4477b890e18ec31b8475252611f23bcc02708891dce541897b0116230a243c773017a0014388870d0e16108c31d86310842105c20787510e5619cc03780750906121c08781ed0cb21b3c15883a10ef231cc15d877b13062644464477b8ee602f43a8806f0e221c3439584830cb219cc03a84870e161b3c21084170562103c1d084230c76043c31881ed0ef231cc15d84bd00ba002400280f506020cb412c879510361d1c06880d30ef6069461a477b932226123bcc423017a4bbc64082bb14fa277c53d81a518511dce3b987790e22) (ReplayFast.packedGroup 6 0x4942da81ca93c3253c4f3819f13c1344e08080549a23096c3274d0f84ce0952685c02d0495341e2ad834707f1341619f82ee90cb219442c4d0180ba4ab231bc0710c6d33fe5798197139533ce3a180d099db00642194ce988aa10d266dc51b086920a6036882899ab48bc6144ccd8b321222665c06701a132fe0118cbe998f008c0ef811702a11df6103877d247e03ba661c07301cd32be06b8788995b01d42d9848c994b01bc252848a992b0ab40584c91a5721b4a646c241055932061a087c893a7006c4e94c79803210da63ac26304a92ad600c8ab498e712f43e44c7184aa31be954883098cf0cb462fc30305f92c7612d8b1c98af1244219487b90f619ea627c93908a5312e35c86b09893096c6144c39850e1e2411d4c3580ca4ab2618c1270a2130b630f87c69853006411d484f80be213a610c8750ded305640082569823003c956487b907221ea606c123073930163a68c0181ee061a5ffc06f0956122a5fdc45b00c6005c5464bf588b610cc5f9c61d089d2fc61dc85d710e21b825f5c3730d912f9611287cd0f961cb407b80fd07fe061a5f0c005021e0434172805897b307b41e2814e97ab17941df81ec97a3046495b4bcf805a11125e4c3c905612f161f78218978304842864bb98b6a04942874baf8e42113a325c6b90c952eae07380e117470b740894b9f8d6e1aca5cdc55108a52dfe5fa8bf308492dde30f8a9696e715542804b6f8682095a5b6c11b19d92da61a3825696bf15145adc5130a192d562a285130a112d362a28b498b6a049428849cd852a27325a3c34305e52d062da86d6967f0f0c16c8424967b0c0c5974b3b97362e642124b379842307c2124b358d72193a598c69d0da92cbe1a082ee964b1ae43484685805a1a14173844509e24b92591c56502ed2c76181824c96370d0458cc2571507096c5414b13849a1a8c12d86b704ae1acc588c4230f252a0e541824c961b3b8422e8d4a96133c5c22e8d4e95f306240a74af784b60cb412b4af582323ed2576c45d1afd29ce2aa8a7295d715442284ae1a5a21bda56dc37504fd2b6618e82fc8d0b00b434282e705c6092a56ac11720352b4e09383009597004c6c34ac9868648ea05dc7b70e3d02de05d8005016d2b1e917823a95871b5c36783c10de52ae61b986c695532aa40594ab7824e0bfa55acad308652196530878886b3143c28480070a8a21921aac35908120d52558c38b24952abe91a8f8e955b11642a5845095530f241564aa784ce095a297c11b0a5e143a547ca8f0a1d2a9627a858d08e92a8e2d285ab0c7d2a7608d850e9527491c42c4a918a621434547c00708912a36941843283cb07940e44a8386060bba540c013250929ee22a844083cf072c11481e70c7d29e616c82ac94ef0d0c51e4a73868e0592537c36b0f052166130885894c7144c935850094c300449564a598576294e1a3825894a31d540b24a4d88461fe2410c82110a1292e15d8258866b0d1419a8782949300ac22247f38fe61f32523c5990a09290e0c4801d00b128fe00c80111b3d28f618382ee9467115428984468c8f1acc323825685f70c0c1c082fa9463115447484469443116c2284a0f8d661ac44f7c70307b220b641686f693a7040402b49d188c611424e6c25b049526de2348d7893470c0c4c8c6b90d25259e222894d88921154289894b88a224e6944850091eb4ab43dc82ee91e7082406f48e98a261402470c38f05fd237e1c88397084923462cb814e90ef1a4c435c7d10f6521a61f5821a90cb111c22a845090c70c0c351486188ba114242fcd6100263e2242dc26b10b3004411d484f81d6003c38d873f013121361778845a49208fa420c06d24b120ee1de82b0906b146c28048338312052a416c82510f920ae1c087f88a2f1c0428b86209053077c05c4827805a1122411c39902460bfa410d26f0a01207e016824e903b01c440dc11d001520663868817a44e11423a8c06d022e1d42409c11f0601203633d880b90721f323fcc6b50a0a1bd42cc86d686230f0c188472389c61c8a236c22308d91fbe1d88a2083ff15f40ff471980ea1c62394c57d0e511a26384868888f7047c23d46df803a1b7a0a9c70502a5036638380d88d7f1c1c35f46f78e061bda35dc7070d751b7638286dc81ff089407f40fb844a03ea0c3c223030d060e1118182830b088c0c246e38e0a1b8a36dc7050db51b8638286e08cf71c2433d47c5904e1fba3bfc8270efd000e3e280028f771f143dd475b8f8a1d6a39dc7c50e751dbe40d876e8eb3206c3ac474190361d0239cc81b0e711fce41d87f88fd320ec3f947e390b6204a3eec86b102d1f0e43587c28fab20cc422476d90661db239fc84d0e7d1f4e432882c8e6f219439b47d190c621023e7c8631055188641486208f9b208c31047cb904218823e3c81f0c411c9640e8620880b1f3c20247178f9a1012001c72500051c3638b80028407087c1014205843e081207ec22501f9081e10f82068cbf1c3432f470f8e1e4b2a38ac22d0e291a2e116868a8693009c1a447bf805a111a0c0c22503011ebe2c692f2822708b4089410d845a0432088c22d0221043e116810e83db08a40f6421b844e086a10bc227042d1c2e384921e8de71c3437946c98e1e1b22363c70f0d8d1b1638786c48d871c3c3614215844e085210cc22704311bfe38586fe8de3)) (q (ReplayFast.packedGroup 6 0x107c9724a0d9a5628329d6c36d06ad325620f8415045208b464a53ab853208ea0d5c76b0355025e110822500c6025a3b4c221044a087c144828703521da406653a98bbe07b29d3c3790d361b1a9d2c06500054e8e251848ca74301a4001539f8e2a13b49cec4f90ced4e6e1e582d905551e6e3cd844ca7331234273848ea7031b9436a44438042110a9bec7d30f094c9e15393650966197e32e865f0cc14c7e29987eca637067c178531780264c9a987c51302a14c06003800526014c0e28d8990a5970f84127931f04994a8e2738aa30a224b2c28744b58a5615842854253a4b2180c246407d8c6618ac9be84fb00fa16ec2dc9375096a094a422c123260512d6013805d045208b405984b319d5094e116822900ba4c6c02e8229044e4e04056931700ba094c153838107324c3c4228c3e84a708b411484150c7a18cc20f84b5016e4e6c156407d80fa094c240805d045208b49bf939c82db4a8c3fe407d805616649be825309024e6403184bd045a089c114822b00ba4a342a2855300fa02cc0b68b7c80fb18e4113863d0456001c0bb8b7d17ce006c23b8b5108ba01f29cec05d24ce4e6412984bd26fa16649468553272d4e6e1168229004a02ca9ccc253090201749cc822d04524dfa9ccc063171d094e116805d044e0384129536b80aa007c13c425380ce4dac5ff8bcc80fb01f4129539780c62df29cac55524bd4e4e2a28176a6d7018c9b553918aa2154c5fe538f865605324d2c553067e497a46ac22d044e038203ec22d045201f446a807b13494e265e385b317594e1e22a8054a70b098455a537da6fa08b4113822900ba019c9c2806900c64e349c48025270e02ca9c6c41b082a107c2068b3b0b662e029c4c639045a08a420a863d083e0d249c482ad095602cc00d847704a64e3460785b319454e369c585b3198211745b3538b982611745a95389845a089c11480b7270f12040705385a6fa2f1c2d9806917594df69be938380ce2f0a422c22d045208ac02e80b1052a211418192de908b00044225381845a08a402e937e908b2114178537f804602ca9bed37726ea01e431c863d19be32f409282010f46006c64e847716ca4dee22e8252a6f32d441308bdca6ef01a460c537580c62e52129c02304a54dce0c180f7013d4dc61dc86e2a6df02ec179536d897a03829b5c06716f51c46289814c84a700ac5c68007001a106c1168227082a107c206822b170e01fc02d8b4b00522e1413088b913b22474388936b04a60cb40ab817516f94dae114822b0f2a1e346239247086a08f49b4c51306060532388c005045a089c15b80bf01be2dea03fc41b083e00a4388407d845a08a403e807f11392d86234845b16c14d9e23486b9086a4d443275365804a0a9c127536380a6016427b8714a6c322cc0ab88908567318c1a38bec855f0abc20982b2a6bf0db4126535d80b2014c2c384f708491cc622d844e8adf0dac2c181850e6203f22b5c56f0c4a15aa9adc5870ac9081e05f83db040d4d661b782db04fd4d5e09393590602084c1f282190ac64d5a9acc12707d605cc10c93578c0e14423bcc4a50ef14d56152829f07494d4e2809279a4f210d29a8cc47105d1a9e09780b88aff15fc353534f899a122a9a6c5530a014d2e289814aa6930fcc3088218a68f144c0a753458bba1bc29a1c4ed02254d061908246a67f116c219533d8236052a99dc1151f354ce60168449091a2f3c2c686030bb213a421246bd8c021af299bc11525214cd661686e2a667093c1ba824aa6630c84997c01f04ea0932996c46908654cae8a6845d227d4ca62f08424882f128c20b532788ba10ca992c6b925b6193a991c45b08694c862d885108d7b161c35e41118046044298fc36f263d05ce1f581730c1a086a98fc2df077a0e92959c029045208ac08c92b2a62b4c5421b531d900a140298dc02301614c660338002a62f045c0e45315a4f2140a989c25b08aa016a988c55325194c3e11682270452105420f840d05560ab40348c87181212ac059848d000e16dc985c39d03914c26130825515272a4c3c652f58056052a979c229045604640a5493d845a089c115893d1122030448952ef845a08ac00e80528cbf00b41e386510cbe1122976c65b0cba0f1c2f386eea5cf116c326844f25b71c9c41752d98236007429987ed088e143428784730c021af296bc60d04294b560b2845325a31d6c3f552cb8b0a4b0e3048424a583001c00692270e6e488c228804704ae15140bf832d02f14afe2d8848c83870f9430381c3042d4ade911922708a21ab412b436980320da2955c33f18294a96039848ca5331624364527586fa1b1a1adc3d106b62a5a939c5d724db187c37042d185a219ea92cc4a3091549361e586570de14926133864f18de095a921c5970d8d49062d8848d0012143a59fc4b30ef12a8e2ed85e10a1d044605c80b305c20442024c049167d079e02481e69423012455148df8092237a35ec0490d791856024861486230124188463f809228420e7c049039d1096024863e874b012421243a38746101c1d2522180ea0e6a90fc1f1068627ea6c3c4bd091d358624884bd091533fe67f8a2e9a5706644d04d2980be4ab2691d26f108d1d4e00c87530869347e12d824c8d570f7c37b46a98d521aac5664d1d92ba055c48148fb92aa056447d4d19936a287c0cb8ae493cf) (q (ReplayFast.packedGroup 6 0x8b446984e507631fa424b41d781b6027c1fd83fd076a075c1d883b9150a2acc579865315de277411688d309ca08ac49586390f8215f42c18ae9274e260a4eeca85156608b4469822b1256106c20f802f00724b8452749cb8dc6137c61649c985ae139472b49c7845208b4451899b01b6027c16782d712fe194c4d047f189be022c3f887c690cf036c4e3809f27021a1c113822904561bfc078885d044e08a44ab83df0bea28342e488670db5271e04f93810d0e036c1138229033e069437f80f10be60f544e38965075a1b74433cc2110cd271e115822910b926861138229138e065c51546ff8c56103437f498381b6260c578498b81b6089c1148cfe9307089c11493b092a3036c1138229157e27cc0cc898a90070c1c401850081b7027c1138229039a036c5c08643183122de037848c876715444b3420788ea015206dc983044e08a40e68c03013e25449c08c2b045a107c206822b1846036c60793a3094600140398489088a2eb416184bd08aa0aec10380532536304a103cc231806106c116841f16a609fc13383b3116d036e00b89a11392124421b87d7244e488c06d848f097a1cc460940db845a08ac002848301b6095412d8267040d27262468489097a272421a87d7244e113c60949c9800a08b4115845508d201545a949a18836105420f840d0a26146c54e8b369307089c11481cd1831036e1168227056e0aec06d48eb845a089c51188eb017e2a7a4a8c22704520734619487d899a123a406c41f081a0b0a3e5c2d70cf51ec616b84e5101919f62c18a6e8c8701bc255848c813f089c11481cd013e309a1d9c06f00e62e040758bac840f014c5a940e58aa2320206dc0e51759027e31c841b045a089c10e8229082a18cc115809f01b606940cf88f7112a34ac4b0870909ca081c1d980f10dae0f5437886f712ca21e443a85c9075a187c39286e30b061a1c3638962876708a404f80db034a089c0cf8d2b12c2069c1d9464198021f2a1d9c229045a089c44a84e505ae08ac47b8639083619c433786c912a203944ad896301862f4c5df8bcb176e190432192b71a0e1c34018856e840f08a404f80db033e069411385f112b617cc33780f081b708b4113863d083e036c45583b3044e036c04f88fd0452255c34e899f0b06081c2e5821d0cfa03c42f98825082a18cc9da8bf1141919f631e841f25ca089c06d8207013e23f434e899f0b0608a44ab85cb043a19f4412883d14124ecc33d469b8ece061a33ec09f044e036c2f8866f1405081e11380db0c7a107c384820687671394103d2e51411036e1168229013e066444d8d2b133a139411380db01e21c0c4e485f511fa18e420d821d082a18cc37b887d0dae1bc450685c9104a160c4cf86c70d0e21e430f887d043a08a42e486e3104a0ecc2be89870d36266206dc22d0452027c0cc889b044e036c4ce866b0cd2260c07280bf1799036e4e4809f0c72106c33880db0d92267a06dc22d0452066444d8983017e139416b8709034617d447e821d0b06268441287250c421ec441e80db0cfe0af433e820701fa190c0ab8257006220024d0c2290c7208b411384150c7a18cc2e485c50b3626844cc86f30cde03945e58bc70c8214c423a8992939308a404f8199044e0f7c1ed80f10ce2260a04fc09f0c7a107c4e492e515dd1aae2ff86aa939308ac04f892b0d3a2bc42c1836b139208a44cd822d11a6089c503821d082a107c16b84e5139606041d883b503ae2acc54287c10072323452749cb845624ac11688d3044e281c0fb81f307b60f5c2b78a95157e07ee017803926b2293a0c0c1fb09ca0b5c3c1840503b2076c3b2818103e2060a0fdc2d703f511b616b858306d60ee423681fb83f607d49b9446d8772175c27282d70b060dac3c181f308d9272604f822704521c243818aef0cc603c2407c5d702a51a5e3b285811a490ad62eb86e2813f089c48a82b5032e027c2c1880e86c718e4113836706c627744f8869b24e9066e31c841b044e21cc36386870d2e066a04fc227056a065c48a809f06d6203e516869d8c72106c364409f87120ad40cb822d044e22d404f82d71395066e3718a2e813f0ad40cb8227139227c448a822d116a087464583ab013e03dc2028d25026a1c0440788730336105431993b90de61a1c34e8a270ba24eea4e4c21d056a065c64583ab013e03dc48a89c9030d4eee0c381dd0a4a00c454653b9856a065c11393af02a628ba692c03b030d322e1138709139734ac51549c9844e0ad40cb863d083e272438492e51455272615a8227032e245411688b50076285c0178303075618e410e82290c7a101409a81dd1a321c4495e8a268e2308a41158710856b08a420a8633045634944e586f3056a217634c869702990ad63198415045234944e586f30d0e089c4af83d3045a228c48a863d083e27241b5858325ca271c16b84e527720ea41d3838512fe26249dd89750072190c35f8c8b10ba0c7439682b500f203fa9ddc415083e32329dcc229045a228c27282d706d61c1c10e8701107e19ea9dbc02f08f94ed636b86f09a4b349436c86d4a76708b411388ab05ae28224cfc2270452282c0cc899e941b089c1148a0c921708b411388ab09ca13645048669140523f61138229045623f40cc890aa76327240cb8a2ca75f065c2eb8a2e922b089c114822b122a065c4824d2b8c7a) (ReplayFast.packedGroup 6 0xd8e11485c90b8e28343288994859300e4169819b8336188433f80fc83ef08b4114889b043a186c26f89950caa19444c08a0d0e0221cc37041818caa27841da80890ec1054e113822d1156036c04f822903024ecc16782c913c227a432a8a0109be19ac0a9418181f2089c11489570b9608b4455813501b623f41b58707013e08740c080f102a6137c27284d91402282450186550ca219b44f08a0d13d20ed437083dd16ed054e06d80f9044e08a407885f312ae172c09a88fd0b061c1c10e84150c662094438815303ee28320fcc03b09c619020c0c0f9044e08a44ab85cb026a036c47e836b0b061c1c0fc8227045a22ac31c821d0c7a242c31087670d3634940c041fb843a1ec20fcc22701b603e447e81350c2e17c450186691412089c11688ab06d6160c31c863d0f9620f441f86970d3606069db89fe826b04d406d80f9033e0664113869d141504d607c80db026a06020eecc0501f9075e00b92848303089c114899f034a258a09ac0f90c72106c43386c681f318e420d80f90d92260a07cc13501f208a40c083ff044e257c1158905083610342c181dd03ae06120eec13501f2271c4c58229045a228c167897f013e036c4cd82d7134219544da85d307fa49b43af419b83e207e43468184830308a411688a305a60d8a07cc227045204d44af822b120a08b4451899b01b6066c0c081f1017e03044c289b90cea03e41fd83a7131207ec4c18583030608a409a8181044e257c11688a3017e261406089b90cea266c06d80f103f20f4c610875c81f3089c11480db026a06044af822d114602fc4c280c1137219d4078870303e2266c1e9822b120a08740ee87750b060dac07c41dd845204d4113895f045a228c0c080bf130a036c0fc819b13360f4c1158905043a00e44ba81dd13061c1c1b5873310ea1bdc33880f0830308ac1148135120a08b4451818100720d8e4ba82b5805e106c20f827e83bb08ac114863910ba49d20c0c775045208b409a88a30302089c4af822b120a106c206856f03af05540ab8357131d066e0c08229026a266c06d822712be068411688a31316066c2e985cf1a3226f40eb86d303ba0d8c15a80fc86c708ac1148905045a228c01d8031135a2a3421c8cb8856b08a409a899b13160eb4382822712be0f4c11589050c72106c10e874b03b6187c20286dd06d61a1c4f841dd826a08a4113895f045a228c06089b9017e261406d81d701e206044cd866d0d5621ec4d041d78452089c09a895f045a228c0ee89b903ae02fc33a898483af04d4114898b0336173c4de822701b6174c68c899b075a1c140c0895f07a608ac482822d114608740eb41dd845204d44c5819b0b9e26f411380db0ba634644cd83ad0e0a06044af83d30456241411688a3043a03040ebc69d13060dac38b872d01fa00bc01d87af1359066e4c58229026a266c1d68705044e257c1e9822b120a087437088730f821c020c0c229026a266c11688a301b6139426c89a10cca26e209ac0db030204d40eb83890335075e116822701b606040cb88b5013e08a43848705134228bc3288653143e02dc0458b42826b08b411380db0302065c45a82d71342027c11482cf13c2195450f8653275e262c1d5815310e204d40ee419b844e036c0c081970756245410e81d70c3215f42c18a2713060d8c380819a83af036c0c089150f82075a0fdc4150c661a640fbc6d70ddd075e116822701b606040cb88b50756245431c821d045218f438b8701152e101441c8873247e1d9434b8a1703ae07dc3c185d50ba234640c38777144d07de06d81810756184c33d89a103ee08b411380db0302065c45a809f0452194c2bd89e083ef1b844c541d7845a089c06d8181032e22d41d5809f0452137c2728d1913421944939898a8303036c04f822d044e0874114822b140e24ac46981d713e61a744c187070b0607dc9c086ff01e20f7c0c08aef03f6199457341fb843a036c1138a07045a234c115892b0d3a260c383858313e6075c114809f03ee4e0437f80f107be060457785ff08da136406081fb059e2a14329898b0bae4cd20fdc7170f061cb40ec80fa83ef08ac495869d1306160c38389f303ae08b44698227140e036c10e82b515de0b5c272818103ee07cc1ed83d70ade2a540fd8950856b089c50380db04520ad41ef83db01e219ac54a42b58d3a260c38389f308da075c11688d3013e087411486e30e020ec44398a8501122e8405b8651056a262a371c22b12561a744c185830e0e11b40eb822d11a6089c50380db013e087411482cf05922a1454a89dd0caa19ac4c58ae501e2175c37184df0bfe30b24f9c22b12561f061b5877488db08ac49586390d0e11b41ae836b12a22ae44c1446d845624ac23685830eeb1a744c1446d845a234c2368a8501120b3c115892b01b618e411382290c7a1c8c57187750c3617542e887c11a322ba43bbc02f25791dd611688d3045624ac2368a8501120b3c34381d7044e281c06d8639043a15ec3b08775026a00e407b8a4f030649d40f989830e0e1012236c687076327744c585d7045a234c04f846d15de195457284df01160ec411688d3013e27744c5846d15de195457281d70eee0772236c705045a234c115892b044e281c06d86390836087423689f18d8e260a4eec1d7045a234c04f86530cae2bbc572808b0baa27743bb80ee93bb))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4e234826b0ea5255e114822d016125460ea81ac8e731ce43c4492b8916245630185bc92174d34009845d24f1241692e8500821712bc08580b483d707ac05c48fd88ba2a3233ac3e10749127e24f867491a7156c39548b584d615ea455c38b0359228e24793992585226e3ef843490f7181c10a486d80d221ae1c5886781760bc242ec0b3079202d242bc22b04520522154c2a905420e9234ac86b0d2920fe09382fc905317642f0848c8fe3098c3e047cb865a06023e0c34704ae1ec6588872a8eef0a1c12a477582421584295850c8ed301bc262849f09151d862cc928c8ebf1c9c3aed26f0e97114c399c4bd148e123a396cbf308691c8e00d92348593116c16447178b624afc380d2a3091d1bfe63a828704751b8e13180190dc60a1c1478cd48dc7098c63a87950f1a4ab4923828b04751b8692387b324891b7695885008da71d540b146bf860e341234ec8c908691a6e24883d48d3301a41c580bb24891a5e131845b0ea51a361c592448cff01a45d7467d892231e233ac4a9084919b62de809e8cd7348c349464180de1902334c0691dc919062d892bf0c8612a4561461b88b62eba30cc4bd17fd185e31285bc8c27052495a81508be316642e945dd8aa64e8498e45d3892212322e4c51b0a021ff43fd9227247a10dc6b084528b8708943f845c1844619f22bdc01326cd15be037937e89bf08944e444b5844a1ec224cc0690ed1079e03681e686b70e9c1ad446da672122a1ffc5810e4503ee16b80fa87fb00549d543fb86de4d7a129c4a304a50fde08a813c87bf006c689413b8e0a04ea1eec4e50f9509f62eb937084f709f420c827a87af045425a43d5804620a21e9c58f274d0ec62c9927487570dfc92143a9824e14321c4c5e724990d8e95b864e859f124424542c98a360ad657581fd8aa224e20fdc01308d210d20fbc45b19d90676298850d0337001c2234181823e0bf20a9c5cd092d03ee27280fb03fa1f2a09ac5c30c46170207cc55b08a103de2ee86ee81e30b6416140db804a0a9c12540d989361114274848a813f089c11480db02a603c407c80d9034a067c04f85f10cde256a04fc0db01b20e24113822901b604d407c80d9033e08ac0d288f70b0608b444a8707013e060441f819b13c20ea416780f70c3617242e3896512b2194433d896081ef21cc113821d0452188437080f712c9066e114822d044e225410e819b0c42137c27289590caa25820cdc227045206720c0c13501b603e406c819f044e08ac11481a511ee0dac11688950e0e027c10e819b13c206040cec5c90b8e259432b89588303036c114822701f203640d2821d026a1c1c0cf822d112a08ac47b836b033627842c1809f0302259432987b112c1066e1d482cf0e01060609a80db01f203640cf8227045608a40d288f706d6160c11688950e0e027c10e83ad0dc21c0443882d7059e20944b089e109be19544ac4153826a036c07c80d9033e089c1158229034a23dc1b58583045a2254383809f043a17cc1ea815312ca17241d686e110e221cc412870109be1394167895912c219544f0415381b20f5407c85f3026a036c0cf8227045608a40d288f706d608b444a8707013e08740a985c712b2194432b896113c20b5c1d48ae082a7027c06d80f901b2067c0d280f707aa17cc09a8227045608a447b85830e0e087441640f7845208b4113889509be13944ac865112c1036609a870701f2036c04f822d044e087411488fd0b060dac06c938101ee06642e588ab0dfe03c42f981f901f2089c11480db013e03649c080f703321bfc07885f3045a22ac2e5813511fa160c383821d0fe203e406d80f70332089c114809f01b24e0437f80f10be608b4455819d0b961a1c09a88fd06d6160c3838a0102a60604113822d1156087450484e50c81054e1138a0113fe08b445585830c7218f4017803900624ab4546815308fe215c21c88090a4a28120a9c82f06d6160c383821d0d7e1ec432640f7845208b444d80db01f223f407b8039056a25aa07bc2270452036c04f80d927021bfc07880f912ae17d4116889b0d0e04d447e836b0b061c1c10e80f702a626740cd83fd059e25ec32a8653132a272c506419b8452087447e822d1136089c4ab85f502a626741ef81f70335054e16b84e5033503de06d809f01b24e0407c859b0a42343206cc22901f2036c0a9819911fa03dc2e385c5133207ec06d80f902a60664114822d113603644ce84e505ae04d447e836b0b060b240f881850ec620e433d41fb845207ec4ca42c9845a08a444d84e505ae0fda0fdc22d0452226c31c863d005e00ec95e899281ef08b411480f901b6054c0cc889b01b226742fa813511fa160c38381fa81b308a407c80db02a606642fa813511fa160c383809f043a0d8c07b896b059218843e688250cfe1d9c3f4887101b225ec1d883ab132903661b1822911fa0dac2c1841b083e194c50680d9130e09040c3802f05010ec61168229113618e431e82cf011a03fc24c802f0076109c23f899287570d8c11486550ca226043708a0c859303e406d8153033208a4116889b026a23f41b58707013e089c26f84d9132a265c32a897b0cd20b3c07883df03ed03de04f80db01f204d447e836b0b061c1c0cc8229045a226c10e88fd0bea0d8c16484df132a19445068655130200e416981f70dc207cc43680f70309) (ReplayFast.packedGroup 6 0x21faa06c58f0d91502e08a8ff695071edc54192aaa7d74ab43ca87b927d550262dd809e9023018c706466d83e206ba0e7c25b01b5042e003800917fe0a9c08586430956073c05c455f9022157a1cfc40d0c6610541cf866ca80f045c08a8f82a7870d0c9e15405867e0d0c8904a09800e2822a01c11921c906fe08c81bea803046478d53db82324f6a9b3c11926cd4ffe08d81151fd54f7e03281f127be1c7a9fec1151f594fee08a8fa8a5d301940f892e90e3d4fe608b906ca7ef045c81453f5822e40829f9c11720391b7652985550db94fc608a8f84a7df046408a8fbaa7db1c0c416533b82324cea43fc1870ecf1d9c43f53eb84ae2c745974abf802e2afa589c32916254fa608a8ff2a7cf04547f153e5822a3eaa9f1c117022a3e0281ac117023240d2431c6b710c54f8608b9026a7bf1d5c0b253dd8a3620827d2c1151f494f6e08b90169307004c4c153d98aaa24145a353d7822a04647de53d5822a3f9293ac11924e94f4e7f1811f22bd4f4608c8117206d4f3e08b905ca79b04547cc53cb822e40529e4c119211d347e68f8256a78f179c25d53c586f24a629e1cf81067e409a5cfcb9f0d454f0619f88c2a537045408d8fce9ee71ecc3e88990942f04647b94a03942e047c5014c21a536049c61053bf9f66049c7ed538f845618cc20a8229083618e42a1938ea77b04547d04197832e0bc29ddc33f11e94ee60ea81a8a76f005c728536f867e4dba76fd3b7024a049c76f53b79dca048c78e53b5857610829d9c013276311a454653af8a2610d29d5c1191e394e9e2db8642956b2ad4179537f857631d29b9c5b70919413e08b904ea6e30a2411f5367822e3b7a9afc30303aa13f40a6817f02c14d6608b8e308b8717542e14e3b80c638ea9a0c79504ad4ce602f9284a66b04648465323822e0464816531d820202ca98bc11922a14c5608c914ca5d31db40d752e5822e401a410c5550686208439552e1a4de2142961c3e905854af6623926f0be317c421b52b7822e412295ac009188e49bc63c85f18be2140a54bc38b152d4abe15d929c96ef04645bb5279823249e294dcfb70242458a946cfb30242455a7b9c117022a3dca563c263158d287e946811f143d4a367d7811d20554a267e0811f22752fce5f981250242049c7b94af582362bd293ac1151f6549ce08c9274a4db49cc93652798236455a93ac117205d49ce0928127205d49b68ab812320ad497e92f812502423dba92fd00b023a3e3a92ec115022e3dba92bcf89023a4012926c11720111fde39287f709851fa63f487cca48704547ee523f822a045c7b85031822a3f027bfc1172045395e92b89fe9a5728341794d25822e4162691c505083b05940d282f2857b107415e4bf182362fc268cc11b022a3f6a613c117184d344e14482f09a0b04547f04cff822a045c7be4ced822a3f7a615c1171855301608d8c0499ab116c4b24c8d823604547f44c8b822a3e32640c72112c9315e00c80171c9d30ae08a8f78984f046c82b4c2380c601a471a4c21a2c6047c7f34a9583e22a52602c1151f1d121e24380f898030054031829924592bd608a8af497e72fcc08e811f20612fce7bd81231f692fc608b81151ef52f365e68e35024e38f25e6c125024639da5d0c4a115852dde08a8fae96a7098c1fe474984c61d2463a4af38a364d32578c06100052ba622d8ae895df2594944934c9273154c28d893912c91a2e029868b00b10b3e1678bae95d300244b289bd0fc2166491e8c5709192b9e03192ac90e71d9c4394ae580d2154c3104ae38a364c8a55fc06125591afe35f925313fd2ae692982ee819f1d0c0674ab5835e1dbc3dc4ab3a55e113a54fc45b153d261e0048987091d2a7e2278d61267d2a7619f8a4a952f0aec97e424784fe091a54ac55b02c92a163c6845b0d7229be3e7864e94a316dc2474a4f84c2291e64c823c935b11744d64a2f82364312515c45b0fd61f7c2278d6103ed12a60038009095222dc2ef80b8944f15441a0875f04ad288e823838b228d287e0918f74936b04644da4a1782323e1a3afc75f0f2927fe13189fe8e67154c004872724de1ccc4c2475d8f6a1d743dc4a0d94a21ed2505cc1d14e52826080805284eb09d49a04a07897a2612502c0e901a1280e08a8f869403096c5b749ff867e095a310c00913c10d76310816102ca1d9c1ae49f3860608f21aec35d030d27c608b903293d3002403289e1800627763f588050e95272e1a083f89393045c08a8f7e938f04547c849bd8aa64a2c4b241678012059a0dfc1151f6d059e080923907be03840df83ef0c0e059c10b49b9822a3e9a4dac1151f7126b65f993169343116c6c9499fa44e2baa4ced09304ce41da4cdc46904d62ad24ccc05500a6115412d8ab483431ff492f8755034205924cbc51b06d1265629b8994837f002424081bf01c12656239844292d7117428d896a9327117422749878012261a4c7c45b17e607da4c5c45d0e592626131826b1b49261e08089810c0e03824c0c009130126162a984528ec3154c3b0416d8aa605b49a64983a50607ea4c0c101247203841f7821692ff123c245859909224c524bdc553194a129425e8761116d25d6982934c859f12f41678a8c92d710d430e89658aa611423aed2270eb925861d292e90c72159a4afc32b078a052a4adc0230b16161c0a5809d00a9)) (q (ReplayFast.packedGroup 6 0x59c54181670e66059c254816715aa2ac41a087b52446292c3dc926f085a29bc00486f70a061664246848f0c861244266819f1c151bde0b3842d14de042c289851b0dee1f6637283290d49067e0308017000e4af421b87b90fb21f6c597924b0e7e49ac1818503049e067c14a809a885b059c54181670e66059c00c8ad502162ac425487b90f664ad492385130a361bdc372842d0d4a098c4f94ad5822a3f5a541c1151f9929be08a8f8a8e6704547cf46f7822a3f52254c1151fa510b608a8fd082cf059c2549273085a059c2549323001240d4a1887950e66116c4de8599091e13349b38a5927b512a6216816709521bdca1887950f7227c49f946f78dee12a62168019002e059c2548a6f08b626f4a1885990f2a1ee4541864313e23dfa541c00726b22c649e64a6f895210b40b394310f2a1ee49fa89f1867e096448ac28d05e51b4e0c386d2895310b400c801702ce001c00493d725ca1a9c827442d885a059c939842d0952059c5748733823227c2216c4a90aa6059c0858733279e0d0c6928cd50fce1edc935842308591cce48a84a90aa6059c31087330f724f841488b46922b12a42a98167000e0cfc48a8d2519aa50b43f387eb249a1edc9548b18922b12a419f85531057503431046f782ce4ada254c16726461bdc0b392e509520d0c5418ad48def059c56a86e3122910b64158b4682cf10b437b851b15ca4f2c0b385130232001c9e48acd22ba0ca422d8cd5049a1a8c3f0825b0d6e29ba572d3cb0dee146c216810b15ca005c2159431137a1e542cc81190012123c9fc84cd0cde1b3c3728f2121d629648bb53f9a2ea190c73e53cb82ce4f2c37b4ae595ca10b29e5c42d0a36283400393f9279650c43ca87b921822c6488b53cba7f210b42a980072796430488b91f508b60ca4126833f04b60fe29fcc10b085a2b9400b94310f720e2c179833f226639b49fb912ea79750748884a0d8aa60d0c506842b286226f44b287b90fce2d1c99ac757034a059298bc45b00d2320298ac01900d218820b3c42d262a154c0b39403159a347c1a3942c82cf10b400c85530c4201940309317137a11740b35317885a154c00c862100ca00242cc81a3091a123c24884bd131e4b5499a8347262d4cd62668f6082cf26f422d8009262226f425e84550916123c08c8db71e3e059c73c5315885a0064506855300d250743109116941b154c1a194170342069c0d18a0d168d06862a981a10a094bf608c909290ff358421746f7885a4d343fe92270eaa212c66a887f25fa005c009816d15de12f422c93150dee4c5e08c90e8a62b04648af917717fe39fa37bc553068e29cc35a86b302c607d40f986f6a5fb1774216487f885a4d343fe922719aa20143dd838b168e0bcc19f91288def21fc37b4d1f8232457a566c11922b11aa63728b14885b10b4354811921c510b63548d1f0032442c1a1855509f605542b582eb084e0d5483d838b27b2144c28d842b085a44245628acd065213bc23a85930d45347e00486a915a12c56352869f06061adc1778b13962a1aca568d10b071615541a1939527be1664783887d22011aa668f8019002e1aa499a93cb068e155427d81550ad6001c08c8e7306aa2b44289851b16264c5a568c1190aaa2b440999365229d1aa668f8019002e06540aa84fb05d60cfc2b5835507160bcc97e87b5050e1d54911884b04ae096c98a855527b24e5453986b50d6629fc21681990d521e3c4c653159d3a42d406d91d49a3f347c28d8513262a507498b86e3266a046400391530aaa0d1c58953f797fe12ac9e8c6e50cca196298ad41d2629347e0348d1ea57b002495e4d1f8006201494284910012347a9e5c11922a5347e28085030aaa166424691bc8217042c9e59406920b241428087fd100a488c3dd8d1f165d4f2e08593d102164fe49e5941f000e50bca1887950f722c649fb5269a4d2061aa17c10b27ee042c9fc93cb067e2a0ea068a82a7f3042c9fb941f0aa6042c19f93f9285b116c13183f8a83f042c08b905496330cfc58c53d7822e38e268fc30305da347a482c551120a492a9eacbff1ccd4f3608b8e329d3f045c08a8f76922b045c82644a9822e414a085c10b27ae042c0ca84fb1d3e005c00c93cd285a4f54a178643054e2ffc2548914a8331544a0c53fd8aa2140274fc10b27fa01a438f87b71562507a30bc5990c85042ea198013002e50d40ca811909f63a7c84c8e811b7e45848bc810b0c2e190a74fd433002e50d474f838b28621ee417882f306060cfc8448e6f26ca44c2a19ce9f02320024a1954359d3e0464004801928674e843f58cd50aa64e8440285050b3201a4a1991611b0f361c3c05433a83a44aa74fc11922aa50cc00b80191d3e42dc886833f2846475aa19c11922aa507488654318e4e49bc4b2842b269950be08a8ff8a85b04547174a83867e2a0a578c01715e1185e3168616a72b0d0c9ca542b802e3932a14c6270b794e2e22a822b045a01549c554278aaa1f02943d2870a01509608a8be2a81b0a44147929ca65f1a84997940c8d4f0a9c9b284ab0d4d508e9b280db28430c0c12d92509507001c541871ea83f04547ff541d80d20e2c9b7541b80263662a0cc9051561505e2aa83430e3e4c1c3ab87b702ca06945a35415822a3feaa09c3430aaa2beaa07c38b281d504637286a4a81f0d04957487f86d6) (q (ReplayFast.packedGroup 6 0x1bce618923b0b0a18242b646ed8dda1bcc2d285e324754b962f186ce8b17162c2c8850ca5a711d423e80210891044e1728112a59b090435252bd8b0a178c21252bb80da01bc2df421587d605e410a52b782f2085a3eec7c70fba167a81ac1b104312f2600e92b483770b8415541b7837606dc00542e989f20ba23facd2926810c7618e90348eff0b7c5e4468980de0fda0b9c2f5024e30c491d8145039a07440388172892f1ae423492488103098c00c845b131e4b9c227872d0fd617349548255175e020426e84970fea20f434441eb80de255c212849f03d508161ed82048ceb099c2318d068c8f0db433a45d98d064bb2202c6e527021b4430285d90b750e0e4259223244e15441a0864715d5099655880690175084e00e818926c5080e15d8067001e03ac956871b04261e543d3927d149609541498ccb019a0cbc19c826507160e0c2fe84050efe080a95ac149029e17940f649cb8aa2272a336c0650cd949ce98d8502a4bb4b4c7cb524d805a093291fc5110ac60d5a91dc1270a1d228e41488a284930c7412442f9823e0be2569cad3275a2ada1bbc37702e90be61a5831305f1487e09181c907d60c022f5c5eb03d943ae08c82f8a09f06240bb42e985d2043a81ad2cb05fd3f56352869f0b263e961bc86c89eff197432c83cb0bc61bba74fc5310a191c06380848c914716144514d2b88c62eba692c5d90b0a18042124b1b9636111a468c8d10d451b0636085971a0b05e40bb8cff87d60d42676d39925ee123a663c39d07ca072a35ec6bd094218542474b1b88921af42874b15865a2b3a574c447088a161499449f192b600340b3830d12b6005c00682bd02ce27c46548e3893e350c43ca87b913e12b9603780751c6129be28d85f094a30ca41264a1780ba25fa506d3990bd212ea501c4cd12fd256e19f940d0425215622e826107f11fbe2c2895a896b1c2425a44df8e12137a13ac02904e91e7e03a93728d7701d452845d38702074a1b0c70d2446292a19dc2bb00ce4f02198c163142e0bba165c513198d084e9b7828d2781068e16582bd0426154c19880170346116c66a8939137a50c43f387b90eae107419f8e63222a0ca49b2911286630af410981a1262e4442165c2130aa6068c22d89bd19aa1f9c3ab87b7083a0cfc3f58af115de144c15e816720fa398c00c802314de32020d1c2130346444415ec2130aa6280c117836108b6335457789bd12721f843f287e70fd6146428a8a0d0b3248f43e7876b244a1d5c3db8af1083a0cc419f833b0ba60004006838b05e20c0c3f7824d0352096c0f8824f0c9a193c14a86bb0526215416582bc8ba7000c99f805d0ba50d86501879f0426068c1c5806f00e6399c786801706c21772501c21300d2280c22d8cd5137a32043f387eb0b32005c00c87b7255227c472386432105280e1c580690426154c0d190810032000c2ee87eb100a0d845018f0c95ab003455ec16706191aa612794210495084e10986a88ab3005c74942138ab2004c00b819502aa0bac0b384fb15aa39846d0838b24563c1c2b58355221615541a1921f04262af256ac559002e0064572807315a92b960b392bb0ab12b5654b8f3f1c163bd41878f0695a30ef41cd45598ab21aa68db91bf237a15541a193dd23760e2c9ec85130d5246e24e4c6e50d9d20ae55388c903f51e7e0b392908f33023402246d3805220aa2acd41d221615541a193df13910e16131874686c3019438f87b70eae144c0f88558861f0cfca114271897a12220d1c1a30341069e9dc81488347004c00c8553067e50c43ca87b904b2095c17982ef058e0e141b082710f3e1e643b292cd061e2bcc49c87fd08b21b4a0d0c553067e2b440d081a7034634aa568c33f0aa61c7c983933526dd29be0d381a30eb61eec1788161142f0c0c0bf814e940701cc3a54559a5d215649af82f093d348bc42c49c995a201cc78349b980de04f24dac7bb247517c640287df0be120ae00e8d8c8d4f2bc473041bf8026366a0b3c6a7037e059c61547d98dca1982353c6a702ce06fc50b46f78682292a353c1bf02ce48fc0b381bf0dee497435380170fb210ac4e447d9822e045470d46a7837e059c3538e9e8def06fc0b3923f037e059c3718cfe8d4f4f8c1a08551105518862a884a8837f06fc085816724e910ae00380090d4d06fe21581bf00d2042c0b38007001226d49f785510c42005c35386f6837f042c0b38a0326761b8c0df46f7822a0464710442b82ce042c08c81151f610b3e32c86630d9d067e0bf817a8217042c16781672779042e0cf842b0aa20b3c0b3810b000e0d0437b842d0a26146c6828b150dca33b237bc42b059e059c64580691562006405d442b859e059c9f342cf833e059c08582cf08561bdc4f48fa513e6144c3ec89b893e7116c15a49e98856067c167855102ce27a422d87db27f527a60b38fa48def10ac37b816727e110ae0cf842b059d267e22d8aeb120b1f9c3f587b710ff4aa458d442d8aa22412215c55100d2506455886210856267c3da42cf833e059c085887f27d2116ca0582cf27ee10b243fc167033e0024a0a93e92816146c22d82cf10fe140c2cc8643085921fe3fe87fb244e48f443f844e8fb7146c4a542cf802e018400482ce8e6715444f446f7833e1bdc2a893148def059c9f281670dc64fa2254c01926a510b608a8e2c833f) (ReplayFast.packedGroup 6 0x6c5d3822d04561fd49898818a7af2c8c38e85b118f94e4e6048227023e08ac9c953cf801e34a2460c0eb053223029bdd2b305554b262cc930691cb2284463809511c92c8e11586390c56089c604811f16451c76604811f0b3218ac11382290c6608ac96485bb0b7221149868071065a05dc2a28cdf18c62f0c38e8a4aa593302408f807d044e08ac65e8c63259205dc0ba85450a0e0cb4443800500d64dcc5ca8b65001e206422a845d088e3272964c227181232f4631811f045a107c206822b05862f0c964854502ea0cb452587950f1a1c9c923845108aa4dec9e7801f00b6006c61f825b07fa2e529bdc0f117854b26113822b02ed221e116822701be221c0704c8f969e11444308455088e2ef262ac019047930261568c09023a321c61bc5b30b6e33a2604c2ad045a08a46478657181201bc1a48c830046029a23bc6390c7a11da053c22d0452255c05380b298130ab46048c8f19121664113822b171230dc641816715e220149c98504986f0ab46478599190a0ab45c48155259230dc9bd800f16b2509462a537b855a4b2461b802d055a30246448657045208ac08a814b0e9e144c5dd8503274a2012964c415083608a4115822f022a00ac42b92c90295323e1568c870b62324a62acc8f18a911de23b937a9893105420685b1013e0e6c9108c48a79f08b41158054a79b01cc26680e0a71b02b405b42ada71a048417582aca44310542069220902f205c3da52f5845208ac29992f4a797128c22253b9887e143a647c22d044e08ac00f817502ee014c1968545191d4eb60088261246102ee922801101754d2e9a58502a71f4e3c0b3838b181d4e3e1c58c1ea71b045431c862b044e08ac59153898c7218cc2a182290456052c014938e99d30e7c1138229082a1034674839d270b01d40e4439f8c560e7a9c1c01d26e708b4115805300aa4d9e12d845507f14d7e116822b0042323c0294ac5845a08a44628095113d03c65b280f119792856113822b142a248c486815d1261285650a8ac502b227d250ac15b02ae2852653c071039523ae2a9855b1a110ee66538b61192d03c667286390c5618f423184cf08fa0ee2056c0f1015a318a078c8eb01e20024156c41b044e1034115835102e902b65f688eb01e201740048005055a08b41158c8710ae0c0c120805316ca4eec0078013172a3274056931f106d4c2e23192498d724922653cb61194e118c5ae4c8f883608b420f822b04b609fc9c383f898e70e642da809e921305643c048a7867e323a443c2b718e503c6078822d044e037c33988d4828f04740e540f1855a0a54206938301e232f46318bc30576051c60c88a7110e1e84149838b2566321a443c2bb045a089c11592272446292c12a832d04b605ec9858545110e2d92453cc1918c60aec116822704562fb40f88909114e4d7c3d087a724464ab412a803104b64c2c5b2535f983218ac319840d05260e041c5809f190e2b4c2dd4147828e0ab2443c451007e00f4443530b845a08ac00f8052a4c3045c0e5447f824211fa5e5c62b082a18cc2068bca99d318ac20a8633081a0e742dc809e8caf18ac20a8633081a195a624c22704521054206812513ce4c2a5e5c3a10b7e027a475d2b3055920de004862b0c6601b4624447f8c561054319840d023e047432b42ad882a107c15682ab08fe2cfc41b86390c7a11f241bc22d004e106c20f822b04f2014a23fcc9d106e107c20a82ab0c7208b4114863d04562f2c059806b040e203431c862b0c7a11fc5b084cf07722f0a3b8c22d044e1dc44754c498b764cd25e5c41f082a008c1554bb785761d2248ecce900a920de0e08415083e0ab415584b31939195e1cd9408815b02b441b4417882a107c20b45c1803208b41158a8d0e2611549238c4900b5070621382270452105431e8633083e103405382b1055612dc32b926103821204241809f0b82072c1d087458cde1b3a2e0c117000e027c20d8415083e10341cd82f704fe09320e0d261082a107c05386330c7a109c25b82950922106c1168227081a07040048167091e03842e087450b622d9c5e3884f16751d163158633023616f2357cb8916fa2e041c592e88b8306540929389271a213c5b341c1882a107c05382ab0382137e014832910ad070620f8415014e0aac01492610c6618f421380a7096e107c20a82b10caa195c31c841b001601cc406847f0d8e2d8420d841f04fe070420680f107722edc5e58267169d0ee611682270e890b5e31c841b0d8e08b41138b4f16d62dd45b886b90d5d07061168227045208ac52d891d13b225b452f8a5d117228ec38482d706d6175c1dc84e507b6170426f85f50bfa07042408a54a4c3029c930535985760952930c41f082a0aac662c01f084e18e4116863d0456081a4ccd2b30735029e05680a713320a9c9308cc488634a0c2184cc5884e33149a9c639045218cc115885702960ca42a14cc582ce340a5b0cb6116d61174662474593d61d1446580cb11591d1611682270e8926660568491082a107c15684ab13314d062cc8381013d4cd631c862b044e105431e840d013e079c1cd4999852a30fc4cc9334a6770e6c04f4999845a08ac4cc533596ca30fc631938508d23392994c18d0a72052a991c5370a7a109298dc37d262f0b7c13f53158a821a8a96dc4630c9e4b6c22852f788b61e72973c59102f5)))) (q (q (ReplayFast.packedGroup 6 0x545f38bdd065215040a641a584ce09da0cbc07f032d02ae00d8ca70155023e03f808f16fa065e011819700de2fb20cbc07f045a08a40538957185e2f9a085c11718c5023e03f8bed00fe023c5918ba8811f21ac0cb808f097a017c0d2830300fe042c5f38c0117ba4acc5f192ad250a1ee424882f10e662fb403a838b17b5042e435819700be0694181807f110e2fbc00192ad100a1ee42818599013e0e041788be32566042a435c19700fe003400b801517ce2f745ef92b310d6221e08d92f490d701fc4438be2832f017c0d283030d0e01fc20d822d045210541158513032e2fbc28d8be700564bcc0a58be30656045c3df845510d6003c5a8805317be2fa412d895290d701fc43541978a26069418182290456046c0a58029032d1cce03f848b17d9065e03f810a811f065c047851300fe4acc0148be30e66005c5f3853317be221e5f78bb317d11cce03f819725662f8c0d2805f06061ccc435c86b17b51cce04781a50266065c959898b048b089c1148075186e072a0cbc07f17ba00540d2805f06062fdc916408f834a0c0c03f808f021730045ee408f817a01e40d2807f045208ac047829504820914959814b17c6045c08d936317b62fbc5a8810b109e2f9c2488826811f221c0cb808f00fe2fa420d822d0452105420f840d045600a40a5811b17de25849c888a0811f01fc5f48887083608b41148415083e1034115808f0052052c08d8bef12c24e44463408f8c7a02f431584cf00fe2fa4047807f045208ac014814b022e046c5ed8bef0e662ff20cbc88700be0694181807f045a089c114822b118a227c458808f256600a45f1814b022e4ab45ed87b9032d221e0d2868700fe106c1168415045603ac5a8801d123a4bcc5f1832b00a609045ef88870d5124760d2807f00be0c0c48e808518862fde03f829917b9247603f81a50a2603ac5a8801d00be0c0c116822b17ee14cc5f3801724e62f7411f8789188e2472939c07f034a0c0c621d2b317c6221c47a4bf780fe2fa428980eb16a2007402f81a506062fbc5a78bdd25662f7c5f18bb3885a2ff25a7c01524591c4621b93a50fbd1bbe11382291885069634381a50dde00a431c82290c6608ac5a7814c8ddf0694388898b00fe2fdc24886870c7208a420a8633045605342a18bb30236215c00292bf0dde19825d9cbb3082a107c1554bb3834a1a1c5d9498b80fe2fb2388c07f13162ea438881a517ce1a1c5d98b7d002e4ce268dc4bd0e31262e38881a50d0e346c03f8be7002e18e41168227045218cc115814d0a86046c42b8005003a03845a884bd13162fa268dc07f034a1a1c5d98b7c994f07044ab4c7780fe2df45f3801b08ee2d42631c227045201c40e44c438b6601d40e54c3d88aa1efa617c3490159069603f8229082a1034115802b029a215c96f85130a6604645ed8bef04722df40d28061260a140c2cc933a98130e2c14941a580fe08ac114802b25be053429988570232069411c8b7d249a096c5f18bef045a003c5a8805517be2fa422a895393962ff211cc22d04520d2432b41a580fe00ac42b811917c608ac114814d0a662fbc96f8bdb0012144c5ee83071812069411c823d052a00544ab8b7c834b089c11487890f0e49bc3db850324e60bc40d28952981301fc116822b04b6014c9bc8bde976718e41148633045605340118b4f8a86046c42b4a398c7218cc962488380fe303c5de92e917cd00d61168227045622b401a888293b308b4115805b00fe106c20a841f081a2d445ef8b7f16fa2ea44ec826701d622e24ecc07f0836105420f840d16a22dfc2348be693ab106c116841f04564dac13f49698046255a453c8a718ed221e03f8bfd17be0d045f147af80fe4e444758bee8f3701fc5ed855b185d1e5e2a989dc8e3b098c11c447f808a1cd4389443fa5fe095a1dcc54510310b5e28983a8855b1e5c12c4277900209520a3c167191102ae1168229003602ca03fc2ad0e3a01fc23f80ab028e4cd45c4414780fe11fc38e809f044e08ac16b807f08fe02ac0058023172902ae03f847f0e3a027c20a840d087e09dc1cd81470156105438e809f081a01fc23f843f04ee0e6c113822b05af05d417a82d684ef089c1148ca6828f01fc5b2807f18c6107c1dc841b04ee089c115807f08fe05d438e809f028e089c115807f08fe10fc0ba832d02ee15141dc80ad0e3a08a40e58887187a0a64130879a828f00140a382f510ad1e6e1138229147227544b48199183110fe1dc807f178630fc14c801518c60aec3a48ce487734acc0a3c07f055a321a03fc147023e1c7404f8227045605d417a807f05af001442b40bf8fce108c395407f8e3a051c113822b023e05d419681770a8a107c2068b23058618e4315800b001a123424784bd0aca48ec289843f25661484055807f0f5e0ee416b80bf18ba1e6c62d40bf845a089c5a783f9117228ec4ec80bf177d2d3e13082671885051e38e809f044e08a420a840d073648840a34b23845a089c9e6471d845a089c38e93cd18121c7459185b1023e16cc206841507420c041968cd927ae4e4c68d8bb327062d3a5d9d2b325ea2ecc42a8bbc9a372c8c604811f27ae4e4c38e85b10b66103420a83a106020cb466c931314961e54393845116f2118c68d5313a7ae4e4c6048b230e3a16c408f85b3081a10541d08301065a336403e9373001a) (q (ReplayFast.packedGroup 6 0x65c4fb4467828e0a7404c815f0f3e303c1c58882873f051c14e8bbd0132057c3cf8c0f00ca087414a861b11060e0408c92b305fe22c461d429d828e057c04c829d011d08760a3809902be1e7c607808f043a07c45de829d80e6226495292bf192e12f42cc93111945025604a8884850708b4114822b04d223e40468880843b051c1168229016e07d45c641ff811e1c7c3b6821c82bf32740a3c147002e057c46341f3845a08a49c6415f828e005c006822d0452057c14e88c482bf02646248147002e00641248b83028e005c006841b082a107c2068249073e4d4a0a3c099011e105420f840d03e61e7c0af807903fe017c14181f10e3607d43b582ab08ce15241cd809f0b3219b40149353271e051a2a4c1ff083e10540af8079011e0a0c0f8937b03e9119e04c92b318910a0e0ff815f013207cc3cf8283257e4904002851300be000c3ef938b08690a0e04c81f30f3e07fc0af805f00f2106c1148415083e10341158b3702ce153c00285490506166404f8467244115262a4808e8a9f017c047840d082a106c20f8b37091a166414185498aa6304a141c40d082a106c20f9307166d07fe0af809903e61e7c047841b082a107c20681ff175a01cc9528063257e304c2cc889f166d07fe0af8079013207cc3cf808f045208ac0ff8005001201cc1418bc7057a2eec233c14b070f18e420a86330456150c18f92b4850716c499084890a8a12f40308781177d07fe04c81f3257e07fc4358bc683ff07cc04781ff0aa621ac5df41ff83e612342cc815f03570184983415f813207cc233879f1702023c20d8415083e1034034815f16f601cc44c92bf171e12f43d28b3a82bf1e7c03f81ab0b32057c3b986ae83571e7c5c093a50fd61cc4244415f970201a4047870d0eaa1d0c389924703e22d0c03f841b082a107c20685990b621ccc35781ab25d22cec1c0838702ce0bfc1808303065a08f491693df02be0d9c14185490a9e07fc06685c325091cce5c08069011e1c343aa87430e26491c0f8807f0836105420f840d0b3216c435792e916760e040b382ff06020c0c196823d245a057c14180390199119e12481f3918e02b40f984670132089c114822b183233ac3ec873313ce31cc2da8005190e027c96f83810606219a399c1170c72089c11486330456150c9c4814b000a2112233c07926e907d60fa873284d308a411588ff045a08ac4908089111908760f881a9268206aa0fac22d044e08a40fa8959011222ba0fac22d044e08a404a808d112907ce04c80ad03e61f6467541f3918e0654114822b03e6053418181f5180230fa0fac22904564acc014933d0cad07ce4638513015a2bc43ef81f3187e00a421a824b08aa27520f9c0ad011e2afc3c48af10fbe087463c8435092612545a28cef19ca0a6460083fd08ce1ccc185830904d207d40f98782918f08b411480ad016e2e52462c0190ee522c6181922c914b0c0c5a7489f8aa64c1a44cc07311a9026604c8cb88ec315549834733845a089c11489e3129e022c452461b802a1cca04cc09919f91086116822911c62a1c04489b2815708a411588f90116248204cc0990c3602ac4358899002e023c5eb84210916122403a859925d230ca210c08f044e08a425e842119b230cc09186ef00ea072c3b08d0c913321ac5eb82bb18f921ae039934e815708b411480ab10d51cc625e8b9d0e622e3a435c22d045202b405b8ba68f5f00740a54773a5662e0a399d2b31875186e04c8381013e1ccc315863325760e0426f8ab70606186a399c0990702137c55b8303024e027c3158227045218cc0e485bf0492186e9598c5118022e9a0d5c1f103561c6a2b7c4bd0f01137e04f862b044e08a431985bd0b72048c9c24477a6d20bc21cfc1671675065e11682290122021c44c4099873e11dc5e5809904922e9a04ccc93073e065c65c8d2717961054206839d002e023c04f807d0b32106c20a841f081a02649b78c0325d22f5c039874f027a00a45bc80bb18a50e7e08d839e832f065c674839f822e0e7a0a3c1471905065e08d819708ef091467e41979796065c116822908ee15bc5c64477845a08a4055cba700de02ac0598b7908ee33620cbc11b082a10341ce8c9300f2105420f819709be0aaa0cbc099045a08a40cb82990ee5065e5b18c5081330e2c619408f80fe2fb40cb807f011e2fe42a0809909221fb22e0c503089e144c53d419780fe065c039807517b6170403f8ba916fa2f9c31c863d17be0aec55f879504aa11d412d89d8832f02642488733097a01fc5f485c116fa2f9c43581970836105420f840d0c362dfa2e0c0990922092611682290add065e04c849100fe08b4114805d032e01e4059802718ee2fa20cbc07f272d026603f8197272e01fc0cb8b7d113e2ea404c8be70492213c5a885c100fe065c5be889f175202645f38249109e2d446628bdc849301fc44f8ba9032e2df443587af17ba4ab43ca807f011e2fe45fe829517be0aec37b825517c6096c12447af80fe065c14c8b7c813301fc0cb8b7d0f5e0a6403f8bdf0f5e227c5d4807f032e2df4435808f17f2106c20a841f081a4ab438987950e7a02645f4817108aa2ebc5bf80c318e91bbe09286ee8f5f01fc5ee8bfd005a065c5be886b17d2000c3f58805110e2fbc3d788a194622baa44fc07f16462fb2435c07f011e2fe4114822b002e) (ReplayFast.packedGroup 6 0xce31c807f0c5615b40198509197a4ddc047803111d61c34913809919ee023c03d822d044e11440258455097a111c00280e08133023c4758bc300624ddc31c807f0c5615b420d822d044e10343c083570ef60acc67b40918062023c4758818806700cc03d4087910e16f2041c88700f500d600393b8806718ac31988870b7500c603d8887083e103401a80bd058600c4006803300f608a4116834903e612cc64a822b0012215c41b831f029628e402a80bd01e100d6018807b045208b41a48bc3006600c403d800d045208b41a481f3096601ac64a403380f6221c03d8229045a00c41a4800d015a4b7495982388063029c018803300f6023c03f86390c56106c116822704521034115888725660d4c2b48035010e056447d80831111021e1168229131a020c4674035811e08b411382290456057468e808326c100ce5c7807b014e08bc047841b082a107c2068773110e2e2459d855300662e1c19f935e80672e7403d808f0c7218f45a5847d08c61efc2898aee8063029c043803100f61efc289808f006600d45b58887256615045b38b5916e220845ba403580f6221c03f86390c56159c04c822b045a016c10e800d2566024442b403380f6221c0af4031844e08ac01a8031006624320afc40d0836105420f8b3b011e01fc31c862b0ace2e3c2a9815e810f01ec053808f0836105420f840d032e021c4438b3b0aa62e3a043c07b0c7218f40438439256611f444382290456053497780918482003404780910aa631ac2a48c88812300340478c5d0a923212043c22d044e08a40488895010e2562048c22d044e024404188ae832f07040cb8098848b221c2b341c1814e057c0cbc07b00fe106c20a841f081a221c4b0415f845e023c03f841b044e10343b98b89069e2e1c19f89fa814f057c00a8011014e2d2a0afc41b082a107c2068b85001e2d5c053c41b083e09e49774099845a089c11488b30106257203dc099014e01ec0e086390c5618f40cb815f048a01ec00b88c482bf0e7c0af82450246029c03a841b083e4acc09e8280873f18f431c847500fe18ac053815f0dde159c04c8227045201d41228123039601f442284df00f61244047822d0456016c5b08a1505ea05342898430870f0aec13b4245848a045c0af4245814e09140af429d860630020afc0a7013201ec0e086390c5618f4319815f032e12ea0afc15f011e029c04c84ab00f6070414e800d0032005c5c18773171215245c3429d813201ec2488a8d00f618f431c847501321244114822b16c24a1428987af043b08b4115800700a9081e22d8a8c82bf01a40af81eb80c62e020afc0a7013201ec0e0815e832f008c0f5414789224a12053c22b045218cc31e8099096e008c03d80a70012052c289805d028e12445408b64828f0264319863d096e18e4116822b0036081a03dcc9d043a065c03d8599013e10542068147171a186c1cd8117048908760348c0f044e08a403d859903cf0174930419780f6166404f8227045210542068197097a08740f380750d76092660681ca83cf026431c862b045a089c114863d0c6612dc05681e7000e4b7210ecc9d032e12f403d8599013e1054206839b091e0014004806f171a4acc9798c3b070e0a6410e41978c6618f404c8197096e000c3f5807b0b32027c0478415081a092464b8781130a15146518c310735092603d8599044e08a403a9260843b2e3420a822b0236229495a4197828e32720afc06f12d101ee64e815f00f6328c04c808f00fe106c1168227045218f4319840d00f212dc3778c0f032e003430d8c8302361d3c5de8c5b069e07c419f8955010622a20cbcc97197201ec65186330c7a026403c84b70dde303c0308197024e16c4990809f0a8a0e0444180731b0d065e03d8ca3189232e203dc08f043a325c2a9807b181e0184983807b181e087464b808f0c36170c64189a518b501ee03d800d049101ee04786330c7a026410e8079096e065c64b855300fe18ac27d86390ace01cc03d848f00fa4c1a124c6330c7a026410e8079096e065c03982270452045c23341978c6618f404c821d00f212dc1138229177a0e7c124854f03920e0414e800d032d153e08b82498132087403c8249177a124414a884f16ba13ec20a841f0a9e0074155935325664e3c64145c38c360e2c641454f811e2ef460781f1043a017c441861b19062ad419f8c5a873f107c2068483090a0b0c3b842498c6618f404c821d00f212dc124854f001212141cf809e8a9f0924319863d0132087403c84b709f601fc31c862b045a089c2a78c970ace170c070807b811e154c116822909024c1c4e0807b11dd170e31e8639045a08ac007820716b9153e124821d011e0a7400a861b1876320c62d8549867e1aa214ec29d1779119e0e4839f8702065a14ec21d00be0a72124c08f044e08a40068005000e0e7c0e5807d04910e7e10e8c0f00c2003414ec08f0493227c64b421d843a18cc0af8b8d09f618ac2dd806d015a25a210ec15f171a13ec04f83810046065c08b81190cad065e27d8639045218cc115885702960c0c289854324e20c7c641415f971a051e04c84ab195502660a3815f013209245c640998132057c3cf821d082a107c2068079032e166404f89990555065e04781470132057c3cf8c0f053a2ef40f8807f0836089c206839f1906119c62d834f067e))) (q (ReplayFast.packedGroup 6 0x175c616880e8433181c10c40c1843e136406085fd026d064e1bf85970325086e1f2821a842f184410b416982d2002a2b3d301103915962f084ef0129055e2b28157123e057448d415782ae0564522456593b6241c0ad89d689bb137433d454fa162152614c8e9887631a941d845078d8e09ec13f82df16c5137e92c93a301324f2a267c4a501e1127e1a3855b02c5044e276811288ef004c00b8d3288db13a404a44679fc23e341838fb28873098421c444d8a0e1a9221cc2670682434a218c99d04c209ac874442f9b1a26846c54425a656118c2349138884318342b2441f9f3e3eac2a88fa2883718340ba856a882f08b4223441584c2004413b40fb857603ea206c019151208fa10ac21504310ffe2d3848c874b196417182aa8487046c0158533048505ce2da930d02e6208a051c009000a06240a480a307922f221d0ca5303e24a821cfc20902ed0d4e0318e62869f096460e8164866f0454827431d8aa2001c3da87b9244e49bc45043118a62090a159c41106ea4ad2154c5850ac90a0e0a4814b0606144c57d428188b610ba121c2430a19038e00480e284d34a9c12a42498ed2169c04a424584ce15ea018c0310639090e0188b1a847300c4574422d80624c8a115c031257908a601888a2844f00c4676421d80621c02107c0311a4907fe018864683eb00c435e41f380621c5a0f5c031093d079e01882a8839b00c49aa41c180624d720cbc0312595057e01892a2821700c496c40f1806211b2024c031009102c60188a10815b00c446f40ab8062185204fc03106210266018863e812b00c4212408f80620e92045c01312d5020e002848a80ff005c97b407d80e621f203dc071041e2eaa019c01b25c500c603d8229045a00c41a4803300da009c05680b0806300c4019807f00fa01d403d888700062014004822b045200140a58513011e337c9a68cbc80ff020c04a807f0066089c11480990702022c4228c87011e01f401892ad0f7208a4115847712e90266041808f012a154c03e809f0b32026204ac07f0066089c114808b13ce337a045ccfd00ff01ec03f84a300661bbc68180830062023c03e80030fd600cc2a9808b140e1aea048c455088d020e0af8033044e08a4041408b80fa00c4964819681071664930407f806603c403f80830dde2f0a041cbbf00fa023c5e385531786042c2cc809080ff01fc0418b99172a2e3c047855300fa00c4964810a80ff03c4019807b00fe18e4315822d044e08a420a841f038201d4377879f0216159c2cc815f012a0ac41559259097a02ac0f38a1d12ba022c45940ab80f62f3c22a822d045602ac0f381cd1121079e04785531a190736114822b1206022c49b40ab80fa00c4047815900061fac226409582be01f4018808f03ea025406089090155070603d807f0c7218ac31e80ad099e07d40e680c1048a025604781f5012a0564116822911c90256116822b04d20254141410b806601d43cf819681e300cc03882270452042c07881ca8217070403e808f0b32057c0858cdf0aa60262085c0330216071497a807a815709a404680aa839b08a42108ac5011a022c4be410b821600ca0e0c03300e24d3a0cbc033044e08a420a840d049207320afc15f00fb01f401982270452079a0afc03100062014019807b045208ac0158887022e4d2c66040f1822e00ca053c7b9168d02660189306812300c49838bc6810f34744c6403380f600cc31584150c6610341d08087013d02262519259000a1112019c08918261e6c047807b045208b40198349014e18e403f862b0ada00c404c8c1f01221c7c001845524d64d344ee8513000a111a044c07b045208b40198349014e18e403f862b0ada00c40478089013203c46848cd10aa615bc03d807324b23482078c63900fe18ac2b6803301120264039808f00f608a41168349014e00c411380f111d64db43c040f18c7201fc315856d0066022404c807300f608a41168349014e023c6608555198201ec01893070b324e8c66440e180421d3a04cd321024e3122044c63900fe18ac2b6803300f608a41168349014e0264070808901e2023c01893a5100a00ac4438cc10aaa505c2808c850a264bca078c08f03e201ec114822d069200c42ad81ff0f0220649ef84bd066e4964113822d116608ac4898415083e0ffc15889e48113023c04c81f100f608a411680330692029c31c807f0c5615b4018822719a22e940ff888711d64f7c459808b011228744f284172566229a070c08f045200cc31c807f0c5615b4018822b000a002499080e119a234240a585130bb9038631c807f0c5615b4019800926420014047809900f608a41168349014e00c40708cc10aaa505c9d28c85100a23a497940e18c7201fc315856d0066023c04c81f100f608a41168349014e00c4113855b0f02090c40689ec8133023c03d8229045a00cc1a480a70c7201fc315856d00622efc5e9855b0e1a1c7c00187811032489c93584bd08aa00ec5e385010a262774002808f0ab608b41158055191d00ee99085b10012123a019c07b0066009c04c8bc319ee00c460c80650e1a1d549d287eb0c5618f4267863900fe15b465e808f045a089c1158a950ab603e49b0893d08aa00ec02a8b64813301ec013806b015a255a019c07b110e029c0198513013232f2053c06903d5026604788eb00621c7c935850119bd) (q (ReplayFast.packedGroup 6 0x18b47ea93c50cb2021c026840b0542055c2db8171096d013637286d11392189431694110d3e0de4056804d0956071c2dd404da822021c1e1804c83ff3cac0b38f46838b17440e1c5f7096906f62b9813b8e0a173c09d415d8c5a18d425b415b8daa1b4430285bb0c5a1b220abc31f15a104ee3e3861f0db501261f88048825f1b9417180ad011e1bec368412b863e5042043c8ff0fb20c9c4e485db0b32504437286d107760e041cb84fb0cb6124434f837906061a1c31285710b2e164c2c480870012001c17b81c502ce04bc223815d0b761a0c33384ab03fe023c1e783e502f6039c174832900aa09e409d815b058e148c095852482773ebc3238fbf24ee3e72043d411063e1b9434f85890b26165c2b887d9064e27242ed859928221b441dd8381072e196c278837906061a1c0de800d000a008c0a08171096e1abc2db848102aa070c341866701ce07fc047815b079e021c194801d04f2055c16385230256149415e813b0e2e2c2a15ec15509f60af4974843107191abe2c487d90bb616641c084fb0dca196c2788491096e16dc24086830cce023c36083e501ce1abc17887b50f721edc911926f0a0a107c40380690e3d201e76486f71f011abe7d88faf1f6e38846118206837b13ec32d84f10b2e18942ed81bd0b7612ac30a43278dca196c34f941106f20c9a323cd6d1f2e3fcc7e483b78026191a0dec5af037a02542cb814a864f1bec3418327011d0e5e372839712221b421cbc6e50d3e0dfc1db8545038e5044194831f07761b9434f865b0fb20de4181887107ce0e5c1f2866513923f5436485db02e218942dd84ab27520f842a2817b100e3ed47c78fe71fd63e8c3578fc290e350441dd86e50d3e196c1bc8906900f15c42c9815a82bb176c30192ce82b7201c0ae815b121e243447b85ff122d201e47d88070bf205644598923124a249c38184d50441201e4fc89f513fa17fe2fb84d50e0a08821dbc3b70ae223fa1dbc90328220ca419387d90dca196c278869f06f21a1c48485db012a165c2c9858902e2071c48886d1122616ec25586830cce4ea4453808f079e0f9416383b70a4717442e789c4876f04ac29142c7954222bc5948a25165629a44a08a8b058e0edc2ff8367114504ae403812b10ea21c436d8a290d562ce2489c5db038a06f42db814b004612da488c6e50cc6196a484d411064e1b9432d869f06f227249c083e7120f1a0c04749038c4a23fe372869f1f4a504247cc2f507764ae2477c8a51b8e098c6cf46958d2a0bc2103c017040d23ae23987bf0b22015218cc01d25f50c5618a8319011d23962d8848891c7128c97593ca84a7128c92c8253016f1fb452484e90459013e59f84b326ca0a9c06d847108e64b4c0278145016d10ae037842b2521237e194925491ab1f7c93f87d72446095c6338c54919f077c96e48c78dca1b9c25c48c58dca196a39ec189115110de95f85b10922123c25e8bf483ab0024002831081371cf491e809b086e075498748b39252057448c45f38be6228a458c489091601d42de48af843e088c48848a9800a0152453c2e704f122966c590a104ce41e2451c70315c122861f5808e86ff165c1bf86c881c7205407192b68d231f443484899a67e1874510489589360252366c6cd17a1163e1318a4687a7163c1e98beb05f92236298850e911305fc30a488786522d8c3b8931b0d45221622d8818862f0c5c470488380e607ca43ec52d0129219e08c802b0d9b0c6c0cb82fc889b1b34226466d88b619b45104857898e122a01ac531088200d42234845831205d23e5c3030f9520de03784ce901b15549438a728f8717942a147ab8446087c2a9870d0eaa05823cdc31f05f91e0e39581650eb6214a243c11900610e366aa8d491a9e068c6a542bf8d72156c1a1848683cb116c575413589e61972081c0691c75037630381030b7a04d403980dd0bb6122a081c6071789033e02f80eb019e1c3206fc06b0412047406f808f015a079206fc06b057e040c06f435b874e0bb41ad87c3071907fe1dd81fe89cf180c273809486631d5c3db83308ef701bc0f94407880e104c161470f8a2630f210ec0750b6608721e0c3730e1d06d6352802b02320bfc0a883c1036a17aa3b9c307002a0a64426432b86da0d44203832a8c23184412a4771805229423b6c341154d05be0d8816f02951da61bd827e8e73118c42d80eb0e7201123b1c4a310d51af60a7836d0d791cce3c785e92522207c05283c503d91cc6824806f1c71044e06f811301cd1c5e38b845b15d91c5e4db904c8e0300740c486ef80b2014c27b84748383062400e850f0a1a053c0a58563078a177c195837503811af64af814e8d5f098c1a08c9918a9086e234867a8397072c10d81d08cf70d04924466d8a8a2d6c21a465788261064195464788d209ac3d5463f84c6315231ec727188e113c6b084328aef116c2bb4639a15a0c1c8e24633897a1aea2bbc4691ba1060e1358463047a1e1491387370fa6114402380450c9a193c2bb836b03060f7441c87628c5714cc5dc461b8a6a2ee230acbd90295184606180448bfb16c428745dd80c2003c38f4229986208a491d421787e6085a2e1c11d19510fb61ca86d707da0c0216ec2dd021d15a629687ec880719649cd865c82d711240b58440806300c456c440197ca100420181dc89b314d40e342218442) (ReplayFast.packedGroup 6 0x20fa310c51b0aaa2b7a30fc39f081f103c4e845ff8a3618822fdc26b25b5165e12c84bd0b2d175e39588530ba31eec55845cf906a4b8439541538fbe1fac22d844f08a207dc11285f709a6054c2e685730fd116ee3bb823a881315145ad822486eb062439e805905ca035413c840906ea40d40a44597856e18a22b2cc350f2903e607c834725a22a521bec3ab0d8e0df437745238c5a1852240c2bb1a1d08ce00c80c6836b0c7c0da4141800e00141cc88230b6e05040e8422b88ba1f6a04fc545102900de75e80371cf21bdc954809f07163a8c71f856500ea157c756409f8f261edc01b924b1cf100de75181190a4600dc1c0809f0f2a1e4c393875924de1edc21184531d4612f435d8e3f156239e417f8301065a0db43fc8a951d5a38ac2fe85b1264223941a6923f09021b5459884130dda1274115409f8576096452c86f7065a38ac4098e78806f019c01b809f0e1a165c751409f8576019c00685bb0fca1fac91292a90526095412d8233013d16ee006845308a23a8c25e84550d7638fc2cb87b515623adc73c80891d12006491b8e528b2f148c15d92272446114c2288a5904aa12f422a8e2b04b63adc0448e8910c2290c6a0409f8496394a01bc2bb00ce0a5414987a10f4e489c91192ad08a2096452c82550dee003422a8037065a38ac12d8e791a820bf4409839500ae0b8404f45658682159470892af071638fc75e857180ea04940f9456580fa16c475e455f8aa22772291c5450aa24c84756451d83e2154c0b245078eea1c0227cc51d08b210d227bc7050e0e1a3a278c29913d1139e1b78375107d13963528661070f144c33e40c9895621aa063c067070d0316062834f02ca4b543ab80c90e3d031606287eb08a6032c06388c2818b4aa400180c504b113867c7900b25d23be2240c3010daa0bfc1e3836d011d11de10b808f06260d2c17e441d88ee428485784e108aa28bc240800925fa271c2a989bd13ba1d6c3dd841d067e4202271c1f11019138600393cb219d135e004927b0ef2329425bc8290b1a12d626580948903045c806447782ce28ba237c06900c638e2218c4a510d5107e264809488031d64200440b8d7215541a18b1314ed101e911828718e910163c387b70d190f9e1a083e6880315541a1816487e7200463a43f1802235921f4c34104c60f9e9278a3c83770cfc0dd414d829e053408b878e87cb168c04a43dd860e0e7a1edc46304ce1f4c1b143d18022293a1e7c00902f10f0e70782991df10e8601481190d990c8e19186de873f09ac008823c82df00140b7439b880a00e21adc53911a1021e1ad8086872f004c47e40cf801e033a1c6c37d0a0d0de603283a080f7189c03d435b82aa4f0a193c65f103d0c5e01088ea843b049410e41b58a8206d2124c5ad04910bde08a932885c70e4c90f42d380121fba163c023119d0af62988a8e8543006423b427d823a0e7a112c0190869088618f9314842f046418b41e78bb6139a0eec58d0ac9076e39589910d72192c5928c4b0c9e13842e783d90af2114c2fd882c838b04740bb41c3855e0b7c55441bda5fe095202ac74f001601540378be083770d0c87e403fa44e00fc228418580d241620aec5890129056e27b810c807f488c3aa8163007e095a0acc3ef07d205d20abcefd0532384a09ac4f90269052e92283070d221eca09dc6eb037504be26686ba8257098c75d40fd87a20d6a071c01912b5030e20f80c32216154c89040c38aaa156c88140c19fd60d047da40afa4a60bc2043cf7106823e02026c3e3080e0e6a024c55f0e4900e601c8665010e00e4a0883c30dca1a7c1bc82e3011e04bc37d89c90d924f14316862507860ca40e382ab17fe16ea01ec6d50c0a1b4201cc6e50cb2504404383c30d3e0de434386c906fe4f147ea86350c4a15c4026804902ae04ac0b880af095600ec35d878f018200e4963815a80731e3c12d805b007200f4111803f01fa038c0ac814b0bee135409d80c311e1052e4dd814b1641030e11185f70276273c55585d1018610020acc9c31666052e3948873101d038e47689bf165a2c9c58f84e30e0a038a07ec03f06ce19143858de91afe36dc6e3883d03461d940c2403d84b6016c0a584e3007a24044a18945128224ec38480e38bee088201ec4e3044a00f44a4894702ba24fa01ec03d09c60b4c11287090c8a1c2c6f88de91afe371c41e851903b61f1441280fd08de1674260928e80731e3c01c814b125e24d44988933125a08940de40c185c2043c047807307e6039a057d4110dca1a7c1bc808702e218d431680af096e0f9c0f3403984461e3c0e1803907e6085c9a4835101c500e601c8b0311b22c0457e8b051532284c38485d7018100e62e8803911ba2c1c5878aff1536286438280c187b6056406040398e1200e446588d7115a135c1ed80cb11b6088c2fb8159026d00e616a8367007227ac27281dc838722744d789a7135626c44d481bd89ca05762fb81bc82b705740ad88b914be295c52d8a550bae070a0adc1c502b6138c382827d044221bc41c83dd14da17dc53241c5917a22ec2ff88be82bb25bc4b6889712e225cc4bb85f709aa089409d415b94d629c453381c514e9052e4488881111e222c2ff8892815f504404386e50d3e0de40b8815d004602bc0e3814b022e056a0abc66f009b1b9436889c90d3e50441bc86c90c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a40c78275a05e41240c9c02d120a064a0c7c18f20b635ec80e80d520b2099c13a94271ef109d608f8274858b1544231932513a109d600f831b249a207c16f827f06de0bf20c7c01f005a40746bd818f205e0d0435490590eda1e4c3db8b2f0606493416f827f06f605360168541029a209a0c9c02d085a1c3c575418f82a2007a0b4cd7b2012407413080d520ba007c0b4902f16de1e4c3db8b2f060e416c0b88455139641220b4c01f005635ec8048011203a098482e8c17183604640a8905b20b205a418583090016017443292ad0f2a20bc5538d0f166a192c1a282c508d633ec1684169873e1e143c387d30faa2cd4519899082a3046401582210f360c7c0968541029e05441df87ed032617a40b4401f84ea40ec80e80d520ba063c81786bd003e4124198905b10ab146c2164331a0ba035480e903b04ea063c35e902f02ce0cc4948484d86824faa198c01f068203541948b630ee2028c12d8f7916d215543ca879324de23a419846bda01240ec00c905d203a063c817834101aa09d40b390490d7a0c0c43e882b803a0f840c493468d7b224442643e18aa24ff44a587fd08aa488c5008a4287531cf41d48a42831f09d480e818f07c2035481d905d20b6416435e8f79003e059c005801f063621ca35ec555068e173a1f0c18f20b6417481d901d01aa402400c905904c60d5c22d904887530b941b7827886af336c9a88b34831f09d406a903b02ce063c804801f0061063e0c7903b203a0d5c82c418f84ea035481d81670a26007418f818f0f350d5e131801906ae1a74824435781aa059c19682fd06061a5c824418f825a053c0c783e1065706241ab4275a07635ec80e905d065640bc13a905b0436416213ad01d068235ec13a900920b220ac2898886865740ec06a832b20b6146c122905884571544115432b84ea402406a8167005200c213ac01304c209d41a08b6f0f2a5034956427584ea416c13080d50a3615ec82c4275a05e412406a81670aa2215206ad0570486407406a8f7920ba40ec824888f20ae136482d80bf20b1035682b80d50752007c090800b06560bac4478acf066e0fac1a88321014609d21d4d057048640ec6bd905d0656223c8249057203a0d0482c882b0cea144c5e08f788657035482b902f02f300a443a40d5a0ba40244479057203a05e41d482eb1116416c06a903b20b21afc7bc8c2703122b3c29986bc81ab40241d4905d203a05e41a0888b20b60c1c175888f0032291c12d80e3184e3de404ec01d066e06241fb8acf07d6014c195835101aa052420c809d0d150ea6804905d203a05e4447904920ae40bc1d4851320b2098c299903b114a006434e48a5911e0cb41a38acf1ef1222e82b888f09b105e66bd826102f2095c3ca8c47114a222c81748a5911e415c26c905b060e0f42445c88f2092415c1d485131116228e22e822482f3223c82b832d068e0d047bc902f24da0ea441f813f02f1218e2fd88630c3d1af601586bc8383048429981c091272cd49be8c54911f415c4458893205e223c82c9049203a151444ec45b14420ab43f387b71229224e4479059203a151444e900920ae41244498874913b415c2a2901d20b2223c8248263285a0fe481d8463021635ea44bc1d501e5225628989a29127007c0168d7b207611a413383f8911f41242a2901d20b20cb482b888f205e20fc445830314421f84923863f06364022448c28b11e9223e1a0905c9117090c81d485590aa0cb43cd4875863621d2440c1fb1192343a43ec01912b63de243ac83f032e2ada439c0a3049d066e01085ad0b4e0af4221819b24c50af623982bc90e3108c5cf486f891a4e649e3469d84ae116c34e4227897612e42988527044e2b0a2f4c5e9014a07b242bc299002a2eda41ec341067e3f8a0aec60102b920ee19f882da54e095a412c2991cf5085610a81768bd748bc5a944eb88c62e4468743cd879a17aa263c489083f131420f408989d613d404444418a622a4405584408173009c05c40f7a4ca4e8c07b865c896b131c25a48158b1a11f21e5c4d70f4503de1e580f682b7009c03784de821b04340ad84ed0111204e0038444901f14b41f28095091a18240048510900f122c24684c507c91bc6a079196878f1a8c34f83c70de11fbe29885088fd313bc23a47c78b0a21f23e2ceaf0532431a3d7c2df10751e3e012830c88db25440a842bd88e202520fac78f0a5a23942368444806b075415e81f500691e861a3834e8f1f128444a42718b3209c22d2c5a50a5d1dde25180b717fd1826300860909111d9603988568107110422484e9010512b6256847125291ca622a8b3e8e4b17143ee470b8a6200e2384c0950162158c2884705829a093a377c017002634ba366c8ef114a1b3413590f687770c041dd82fc8ddb00649db43e58b520f92375c4a7093a02520ddc1bb21c11ba61a38b6916221ad236dc6db002a003c6c546db9c96004469c466980ce19a236ac06700d23b6a368c01900263642366c26111491b1e78b82bb21c11b061308c5489e300442784581a81e40f2111c45b0c7907e62c0822303f11abe2c292e68d4b1ba4350469192ca28cc9a6468d80e621ac03e84cd0bb618a407382110b790d3e0f882bb069d19f609388828cd7146c3358834817f0d1c2ad80bf144119863ef8cda8cbf0cb4425872a8cb706243d74647865a) (ReplayFast.packedGroup 6 0xcae10b831f025a1e6c95a839506e20caa0e1c4a50eca135a02dc4a5088601bc1a480b50272070c02d48c382ce04f2460c765079522e6011830c8dc301cc09e43e98dc208fa17fc307169d066e14c82fe83334eb4001830714de44e206cc3e90332003400c801500223a0c69d8e971d3a036445c8e0a81b301cc03e80d90b5a08b40cd48b984c60aeca078c751ce61e3474c81b50f9e4f2c74d857788aa2cd20ccc19907d2153c45c8ac7239506660cc83e900e6230c1f488b900e6002414c85770c732b1c79e45778c7234a460085770f2a22be1818673149506660cc83e9117222bc46481670ec6232c46048c99172232446084cd12fe144c28d88cf80723a6a464c8c91196133492c48cb8bd64612464c86b099a12444bf85130a3600e48e68299133604f46eb48af83320fa412988af1187382c2428e96915f22bc7948857230922be45c92ad00061e2453785f116a622ba17fc2bb1a521e9c60082ff0525204e15e8812918301cc1298e82917f4c1428148b9832a11ba457c23923990fa61f4806f197d205613187efa55a48c43c5c7950ea70c0c12b8673865a0bf21f4c3e9001a00640088405227237041c586891f7e0cfc72b9184880b101425b43e987d219cc064826523a919ce064914e87d315dc33993f700d218e479e8f4307d23d02339c0691e7e18e695687b9090a2ac48e74577a29a121478c44b78ef2009c2528ca5013222da202c06f0ef249ec65280d9096d07768b18e7710ae3c720ccc199080a3a5403081dd229647043c58299023204f445c4405833207748a5806f23821d4c45b848b0b5a101431c827b0aee460c3bc927b004e036440a4577a382098c213857708f213343398f3b057628ea31cc3b7090a3cea202c019117d0ede08c922a83bb06640ee91c50c720edc74a801500c24eec9d68fcf1ba247043c583f6876f01bc1db88b707fe16b420291830ef249ec01380d90b1a0af423e4405a382101431f43b780de1244252918323821afc1db88af1f9d07760cc87ef1d2a47043c581dc917f02dc8c1478b80e6215c79d41dd83ba1e2a3f7c19903ba01bc3c5c48b27a2470a242c263018d07760ee8491090a1d4c74a801500c2470413192ab1f9e1e2c8c184a323851e2e030801507ee15dc54647538956470a0eec1dd1d2a0054030875300e63cec69482bb07160a643d382928ea7123c8e1866f1391077632191c2833306640ee4745823607ca0eec5b10a42077201ac0350fdd07760ee83ed82361dea0eec11b0b624c840f985fd000a16143388aa303ba128c1f681f48ce316c447284c70cde4b920eec883264217f42c281950b621d142b681f3000a2a8c0ee86eb0e120e7c1578e99158613cc79f86710576215c4608dd28e8b188c313860909921be425d86d70d9e194402686768de7046c44141998b6248ec29a85b1186248ec2c28513024e1dec33e85e3098e124430981991e7a382c794878b16a5184e2f185b1186248ec2c28229000a07d445e83ed8df22b0a0ccc2bb0b6219f4093877b186248ec2c2819526ae0fb42b185e3098e1bac10b8ac303da19c40cc45e38b6248ec0938aa30bc61d144724419800a14bc1cf87e9098d0fb62d88c3124761614289854504520014093877b07da19f40ca856d0de62b4c31186270c121be45ea8ac308ea1b3c328867705860b7420c82db00ae184c18188bf0f423f447df87531acd22fe8e78dd90ea6462a45ec5b1186248ec2c28229000a128c30481f483330abc0cc48bb84c64aaa0ccc54f12f229f40cc89de917321946e848b3868e4f7a457c3f71ba122b613184630c3e319c1fc48a78dca00e41e99232914b1f9c9358a4c8e13048438448918046499a447c535007121ce00c887283d300ac0b88541022a0d7c018844909de11f4316818d05ee18540f485e891171544983487d8d7209ac32748758d72283a207c40f10b503f61768c0b180e03f2439c0111aed219e12d8a088f8315040da870f89661fb2172c32d05c91af608a835e810312f404042ff87020bfa325c023245115fe289851b00724042235c03911aa144c112440b8f1230a217fc30305fd0f4622a8170877f046491a8845159e0e7c2c38420873f0ea41cf4323805615040a88221063e04641ad83230d910e7e4228acf0c1a0dd21b7c2631c7d0cc6181858e861711544e943098a8a2b3a172c30307a109d62a080388473144c01c414d829a207a0c7c32916c615042bf418183122b3c422841b08424d6c31a823882d3009c259896681ab1544430405186522d8c0b88051029902464338bd0806300840c483f7022a15042248833029e0f142f4401f803e407406a905d012209d482e80d503023de42aa8091003e05a4010901d06360464926803120b2096c3e0905a8303007c0488169004248d418d80a3103d024682e801f203a03548048091205e06047bc9059081627fc82d879502e21c9c824845515d5060682e901d012240bc06a816902aa41646159049070620ac3da8b3c8123402400f81690042035482e901d20b2098c0c08f7916d21e549378b732092144c0488d0683034074804905904c6007c0b4802120ba035491a9049031e416c168845514861cf41d482e503020c4c13c418f823e00840c4818e85a34c9457541db847a1e143c392270fa6212c3ea81da831f150418f814e82d3035482e901d003e)) (q (ReplayFast.packedGroup 6 0x994759423b8cfa3a1c00c867d00e6046436083591a7d03ee111803700e6036411d80fb1ce20e2c18286db07ee388c19f85530eba0bca182ce7104ca3a3a07dc03700e602f406c801902ce01a49d092ad0e3620c43dc876b027a03ec1c581a105e20bcc2f889dd060a0ce428c854d09fa06b43be81ae81f7006438687371a6e39e4130845d082a193407d80448477088c01b807301b208ec25d83590db512ee11d80732742157c747423b80e600640b386c100d220541ac8d40844700dc06c8223047612ea34fc45d10b218f43c444bb80c2005495687890f4e1ee434f82990ea612ec1fe47538de644f234fc061002a4ab43dc87a70f1201cc195829916a60ff48b184bb87161a7a195c5b1257e22cc247423b80c2005401b80d9255a1e2411d832b0d9a0ff2195c23b00e6005403080030abe4ab43c485e316a637c211dc073002a0184001855f255a1e2411d832a844700dc03980d90cfa12ec08c8359044637148cd8b530f0a0f6c8d04223802a1b046f48b5304461e22360c26108ba18f42f3c7890f2a1d4c36045e3802a1c3439b826108ba21943cc8396897700dc03980d90976005403080030abe4ab43c4832b002a0184001855f02ce0d2440a82611be112ee0398359823204f2195cb53234d08ee03988c2846f16c401a41578abe4aa45b4412b8e4e49bc22140598b624afc1138358806f016406c80370256055c11b8e1104c608ec703832b1c2d08de0348015255a00543c48b530975055e0348f2f1c122d4c00a922e825700dc03480590256055c15d85e30bce098c63a87910f2648943db82bb00d2105406382371a6e042c0ee45e38532215c00a82bb1a521e9c149838b0c16458a095c03700d2016406c8157057610542f1812a846f0e2c149823705e1178e15d8415002a215c14c8d2900061e9c3f5880505260e2c6db8021088645c2195cb6f255217820abc06902ae39c4a078e8e82af0aec00a8857053234a489f87a7181100de0348059006e0cac70481570477182c7074157806e016403480d9065638441318e0902ae00340da8e151c2e0b4422a93cb1c25055e01b805900d20cac70882631c124ab440a87890012001c11d84df02ad0cae06c80150656178c2f5860b1ea5178e00a85eb1e5d0cae00a92ad00061e245a98f2f0bc23d8201bc06901b20cac2f18897006d179e3058eac806f0aec01b826318ea1e343e780c7001a179c7598eaf036a4f2c2bb8eb0912f0aec20a812b857604ac006803718ea4aa42f08d451d7e223625187c7895a4f2c47192d30a7a08b4339c5ad098d00de01b8eba82574c6406385e10255178e0348232865701a402c80d904663a2c1958e87024e4c842fe85450b0a178c3388e8f093a1e843848e22865701a415d8e8918ea1e5495686db1d1231d43ca92ad023200343c9842324de1c9c5c581951d1e0cac2a88b9b15d64ff47468505097e130423085c510e9184e181867324b50cc619683308c1716c45b645e7912e184a138c2710a05178640287eb0abe0014221d3fd14662baa1bfc73d07ed089e24d85e1094616c41bf8009044d08ce00a82bb255a1e543d38a4b065a08ca1bfc5b1111a4c843e382fb8c162b0a119c29918020bec149405980b20364034837f0bce08cc22145e780d200642f38d551aae22be21b80091195179e46e801911a90dfe457806900b2006406c92ad00061c343ca87eb0e6e0dfc30885e686ff01a400c92ad0f120dfc6ab8b531a5922be034805901b222bc46884431aaa355c69681270bfa098c22d829911d3144c1b448d181b2016411988af00d2006446888dd9bd2215c69f48af80d200640b38349255a098c13087951a8222bc6ab444388ba00641cb8baf08860f0a119c2610465236e99085fd0a8a144c46cc8610c3a228a1e1c3c310ca3552308c01904c2264c22e86109167124425e928516aa1e0214ec55b1165016602c801901b20a7446ac0690236232a14ec06900320a7446a81dd0576503c13b826323f90a7603482eb00324ab43c4879511b20aec14e8c751842294c8fe48d99ea62d4c707429d8576292c63a832d1d5a0a7417e48d78a8a144c97b436380061c34418836291974c842fe85450a26232a46acf1d04ca3d62468c5b12476144c618854511971e049428443897a124447243d3803a0caa02cc0690032036495680030f121e9c3dc87df00b20f4c465826316a62b8c2218e1491973c7c70888c987160ff414c869f85e6094414945e780d2006400187eb255a1e2425d8b5303ca385a25dcf1f04ca3d821e9c05901b20dfe03480190006201495687a70f2a4d6415d826306fe15449fe940f106a144c8b7803922d90dfe8b88ebb07160a64149405981b201a41a482630032000c40280591ec215449fe88350a263d7401c8f5e80b30364034834904c6096c00c8003100a1fac956879502ce109c1e9920d0aa22bac9fe8b9b1116157c22a8513097a1664002805700b21224279837f0976179c41a869f11910f4e06c80690692098c12d801900061f7c40292ad0f2a059c1e988c90a36336c57993fd08aa290c7f948c99d7222be4578c0087a700e4372851307a64ff4350829d1d751d960c6821489cb059c32544d7803200547444443803201a4956800324621e243ef830304760a540ab86e509c90dc63ca8b6e82770ba432e813b0cb10d260b380190fdd) (q (ReplayFast.packedGroup 6 0x2dc01b80851de2422c06c800d212e154419a909481b3019401b80030bc2425a042c157016e00dc0428ef301b200347808551021b0cd477e40d9806e01a4780809380061782042c157016e00dc06c800d010a392c72c8551066a3952042c0b702ae046406c800f006e003404290a71b32223486b408581b2003c034832b001a0aec01b85510f420c5409581b5001e003415d87950f4e292c196830105fa0e0418982930d8a024c04283bb077e365c6ca810d0d72128c47343bb9f2615ac7ca84a30d722c5a19ac4a3129a4f2a18acd8b062a3e22195c00d006e394c20e800f1b26434c15d85510f423e4418ad23505370e7c1df8455065a0ab206cc069006e031c18a826701b2392c6998021053611549e58e5481b301a49568795062a292c19687a7057600dc19590a701b20c0417e83bb07020e541898293011e0a5486b84a30d06197206cc009000e047c26f80d886574ab43ca8a4b0e361cfc00187eb10a2031c2a8888b19422bac2ce859b08c2117c5078499012d0c560018037214217848694157816e00dc0ab90911ca21bb401b8ef9218a116c0328195157e2ebc54680c70f2a12f42488267149612242458d91065a1664002800906020e041df84e082af02dc01b815721263bc4724845b00ca005c40c8551212d055e01b806902ae3bec5d88bb51c06081c22d8017092a124c5d788190bee130c2a387f282af055c72983150e4e079472c43159ca6059c3ca884714960cb417e8303196a4c0c72c429b9032154472c415780d20aec0b3801715e22afc06387eb0fbe1e543d38a4b065a0c041c08293052a1264166829b02763114869888b15d62ab42ce859b08ae0cd209dc017040e0794571849121ae1f6486d40d99f26296486b40b7816e00dc857908d1c9a426c01580d9001e363444690b081b300dc08c802b1dea01a495680c70f2a096c1338a4b1b1a42c419684a305fa1fb409d813f00a502de01b90ad006e059c03490af211a3bd47268af1157e0aec42487950f4e292c19690b106020bf41c0839506060a4c85a8295260642cc02dc3150d06231201bc03700de1d1401b805b01fe02dc06c815700320044276803700de016c06c80b701fe055c006819524ce189491584cd1301055e31a8157079611b20abc06f02ae0cac1f8415780de008c9338625032a48ac0ab898108aa12f433f44ed88623712236c0c923390fc66f483dfa74228aa195c069060b11741cb817b9ac22eba0abc19107bd03fe03780ff0916123c2d681ea81ff01bc26584b503d60ffa02dc03700de1d1406c8037016e055c0bd801900220e2c07f8f2d00b6355207fc06f255e0cfc2a6825301fd05ee0bd92ad0f121e541828f5304c61bfa182c17b0e1a1cdc91392ad0f2a000c182832b08d90c16037861114562a5c1f84157816e00dc03780d902ae046c08c8af5060a4eac89e832b00b600446da405b804601bc2528ca504a622dc1ff89950b5a0af404a84ed00b515367e186891b8911b603782bb08da329412984bd01fe13ac8fd446d8576466c7e186891b8a467430c84ea87e33f9c3448de8865705ec9568795276a0aec25e8c75194a466a182c01902f6000c5158f5318420a748fe417b832a19a20abc8b9006d03fe7f486891bd503b607f855d0fc61d3205bc03700de036405b817b02ae10c4037823b0046499c0bd80ed00323f22076c06f004608ec1c5806924ce05ec9d092ad0e3627743dc876b05e20c0c0768fc8847717442af417b83420cfc2a989dd25521eec12b823505dd055e01b8023080a00dc01180b700de03640bd868902ae006400886cd144e372a0abc0b7071601a401b802300de055c06c417b82f60064767940f1f9105ee1c5806902af4e8413292ad0e3627743dc876b05e20c0c11d80ed82ce17c428984fd08d902de01b80d901da25ec06c80ed006e02dc0ab806f0046499c0ca817b003200446d784cd0975055e06c8037016e03b4037835902f6004400c80c91b9103b601b80b7086200dc037802324ce055c1ac80ed01b200dc037802324ce01a40ab835902320cac40a86c11ad5055e037802324ce2af47d740ed80320fc205bc03701da129465288b70b5a02da076c03701b20c140bd801900de055c076854c82af154c0ab87a104c63cba182c03700460c1400c8b7706190c16034803700de03642e08b77060a3c5c40a8f2e8b8301a438692230e6e01bc9d0855f0fd6059c5378a2b0b823c7c7db86110d1236da2e0cf6114960cb43cd921081db03b40348f3503e20aec06984bd17fe46b22a6c06f0f2d05ee2a9806f02f512ee4c3922a865700dc03780d900d24e842af91a71f92451408f8814860b30d43ca82bb018e31d4366913f0e463f1211dd1a7090a3cd20bdd3a113b903ee25193a324b2166425e85c080b307bc0bd4037806e01cc07d80590476094c3058eae8477016407d803700e6036411d802b04a6499c1578ebf09f615ac1aa855f0aa21eec55888251c420d1c53f423b80b203ec01b807301b2094c1ac823b0022350a11dc0732742157c75f4223a74649642cc84bd251d016607d803700e6036400a806104460164030801500e6094c956878916a647ea02cc72100b1088e06c803700e6005403080030abe4ab43c480fb16a6094c90640fb806e088c07d823b0de63a1a11dc037044603ec06c823b00d20064039832b1cee) (ReplayFast.packedGroup 6 0xa4c12e8c01046603f2086c03f021a050409d879f00ea128c19d80150022045c9498d4286771e7c2518e990f3e128c2a78063047618e219cc11d252508ee03182991a520aec3ca87a704b20a4c176922c828304340a086bb0f3e16dc03a84a3047605ec8a7423b80ea1af20a0c03f027504360a0810d04763a0c7948fbf002a0cea11dc339021a050400c895b02ce006435d84bd00ea16dc768823b1c490ce601f9039021a050401f801912b63dda086c141021a1aec2db8075067244e40bdc12302f50ce635d84bd00ea16dc00c816702f63c64739823b8532074a0bdc39902f6183c36b41d380c634a415d832f0f4e07bc2e9829282f74c341cc886903a5043601f9039007e00640b3810d2059050601f814120723a0c3cf807505321244794884f07ee37020a0c03f02f605020ccc7950ded05060a0823b0f3e12441fb833900320bac69d8e0b00ce4a1443281990a26233c2a443398532018c4328d5110ae374a197c06705761cba11dc03f07ee066e71c846f09e235e20a0c03f0336050411d8075207108ee0aa8a1f2072002c89c4141807e05ec0b3803f02761aec00584bd1b623c64739826101d60aec1fe8caf1995002e0a0800a833700fc1fb817b80ea04ee71c8ee310ae4132086ce391dc611bc0cd40b780c6380201fc4fb032a00dc08680b700e608ec07f833902f604ec19783af10be068c19f85531b16277401f875b0f761ff469143af897648ac25e81671f1206442a98867107504ee006807324ce04ea19cc4fb021a10c411d432f847613ec08682af80e6224211dc4fb016e043403982af065e08ec0398253006e435a197c32f055e13ec0868073016e00dc11d83b6865f0abc27d80b7021a01cc01b817b04ca4e84197417b855e13ec05b810d00e600dc034826527421f7c85390d308b605ec99f42af89f604340398037055e094c85842af806e13ec08682af067204ec05b4339801a0b360399266855f02dc141c03704ca42d209dd09b03463e2a086c13b096e0ce4006813b055e02dc01b8195059a380c0078d4d075e0a0c765855302190a0e1418f00875f00dc1fb8ecb067e154c4da89dc859b0ce405b8037032a0e2ca0792af065a0cfc1668009001a39647cb800f1b32211456781890c1a10841548522859b02dc1c592af067e503c19c803705990a0e1a08551001206241f0882b0506144c1e285e908910b3672c8f97001e0b3219cc13b096e02dc15781a1006e036400192ad0f2a1ee41328f01016e0e2c179803702760abc9ac832f000a0cb47cb90d7094610e44b383091b310cbe40287eb01f6435a166c3f71b3104ee15780b7006e04ec03782cd0476429c0b3801313723662166c06f00f200dc034838b04764ab43d387b905e60bc419c832f189a3c0403482bb018e0a4c24c82cd075e309209dc0b7006e04ec1e5c3bb281e0eda1ddcef3002e380a09dc0b7071600dc06c82af04ca3c0495687a700061f7c3f582bb05260a548538e590276434a1dbd0a7002e396219ad0a71cb203bc869432b894a204c4dc40d1897a0342157c0b7006e3bd4a0790b481b301840328e02816f00dc0428073016e036484882af0656422c01384a5194a22dc25e92670b324c447c3432b80e600dc0b3922b06563622157c03701b202dc04280731c920abc845876321290abe0308017212603be22d817b040d0366042803701de036484f8431023200dc06c8085016e03bc84f807301c2364443584a3218a09ec3e282af04ce118c8658a371a0e10ec55740d9810a0cd408c80d8876b49bc39385510e950cd604280b701de01cc9d0855f006e429c43583158946435a077c0b7010a01cc01b80ef062a01a40ab83b71b210cae0348156862b03bc05b808500e600dc72886ed00c2431422d817b00c2081a077c167016e0214039803701b24e843f587df0abe2a7c86940d9801a1d3a05bc085016e00dc84d886b094642c205bc037016e42b401b8167245642bc6c6801300d221ac24893b0816f00dc856803700d242bc0b380731c9a005c4358491276204f46c64085806e021405b80d91de23be407784b71de503be01b8efb00de059c22d806902ae353400d92351d96154c66a89390fc21f9c77f923d0eae1e6c18f832d02c605fc0a785130a720a041248491116d036605b8085006e03bc84880d92116056c84a40d9806e0194037816701b2055e009830481df02dc042803701de055c84f815b218d055e01b8157023e12dc7c48553061b1e84853415782ae019403780370006157c25b90a682af003418640ef816e021408c803701de431422d806f032a055c00692351f1e03e4865415788b601bc31e8795149612041968d91218e0c0400d92350c860e042cc84e081df109c0378079006e059c0778013137210bc6cc855112961f6c2898d9700723652077c2bb02ce019495680030e36031c3ca87a70ed6292c19689dd0be20c0428c84fd07020a4c0d682cd076a1eb407740d99372362205bc0371dea021401b90ad006e02dc56a80d8816f00dc05b80d9a136056c85840b780de4c6453790b30be208e48584085806e02dc0ab80851df2394406c800d001e364484f888d218d036601b90c500ca00dc84f80d9218d0c4e13380eb0379036615d80d92796115425180c7175e099c25e8d910912169c2d682bc81b3001401092591b2212f4275408582ae)))) (q (q (ReplayFast.packedGroup 6 0x3f471e8ee5021b005411d40fd82da03f43058ee081fb16c415d80fd179a38dc288850f03e6089c2a2873111ca12f41b7826881d315bc47240d3807e006406980e90d761e7c2db84bd092203fc086813b17ea3d4c35d879f0b6e03fc15d8067278208ec714413b807e03a4086879f0b6e1aec07f8f3b0d761e7c2db80ff003208ec74a410d8f3e16dc00586bb03ba03fe092815e81d3034c00c8037007e03a407f81411c0103fe15d8067278208ec70d40e9827600640b680e91dbe380403188ca81d3006403380fd179a232a069c019007e03fc06986bb0f3e16dc03a811d097a12440af8bf5135a0fdc6f440d381fe006401b803f01a603a409081f300ba232a074c10d1dc9034e07f8155006e00fc5f980d320c216c428885450032143c28992f720d1034e01b803f02aa2fcc07f801902da16c4288850f11b600ec0f985450a2612f4002805d25ee114c39687e50fd6115493e92a91dce0aec9ac8a4b1996034c12d832d01d207bc0ba8057027e0bf46ba416d9c7a3b9442b905e81ff00fc07f811d0b6e1aec3cf815f1e7600fc07f811d0b6e1aec3cf815f1d2a215c8e0410d803208ec71e40ff806e04ea01dc03b11ca15842b186ea807f03fc097816d007e043407f879f094a1aec25e800b02fa3bcc84582bb01ca429a0bec10d01fe00fc9d3819b02fa27c47c9419b821a03fc0b6803f0d7612f49d380f51dfa3654033845d00262eba0bec03f01fe002c08693a7212905b601f810d01fe4e9c858403f821a03fc01f817d025e1e7c25284910d7612f49d3800b03360a148a08fc70aa60cfc988816d04664b542fa85c5057608142d0859e850b263c14289f11fdd0a16790801900ce1e947dc419b8f3e12949d380f5033637241308011018e3cc20cdc00b0f3e124435d84bd135a066c6ac82bb01ca37d20cdc9ad1b7105f607f812f021a03fc3cf84a5274e05f48c3800b274e453c4f88fd282fb043407f879f094a4e9c8c380f5274e37541308019018e3cfa07fc10d00de00fc0be900701fe40142528ca5116e12f4448859926223dba07fc03f02fa401c086819b01fe01bc0b3922b1ae2008c4488f6f13e2022c8019011063e0d6a0cdc10d096e05f401f90050daa401c0868167137235c4037815682fb04340be84a51182066a04cc02701321de20cdc10d02fa129445b85ad00de0ffc195803f0eee36041308011018e3ba20bec03f021a066c142817d019241020bec1672456006403782af062a357c2a987171afe4bdc3ed851302f90c5600c869f05160c12142c03f20720434272819b821a01bc01f819b003221cc77086891eea40e42a9875f14b241120cdc03f03363b840638263207d066e01f810d033601bc0b3831513722c346a5863d04c21a7c1828795050a095218ac16700de019c98c8157145626e46bf419b9dc6019c15d870d244631d4826410d833604bc086803f03360c548028763201d0c5601f810d1c62018c0cd8073002e000c2f8857f201d066e086803f066a066c718879f094639520cdc335021a0f143cf84a31dfa0cd41e2879f09461aec25e800b0336043415d909501ca0c543cf43c5866a043401f83c5001a003c6b8888d201d0f8633982bc878b00fc0868edb26321fac402900f007e043419a819b01f600142219012866b04341e2807500160fc47018e491c96019c4f883e106690fc6086819b078a1aec25e800b00ea018c19a801707761b6c84582bb07ee08cc7c4433583360f1435d84bd00ea1e042a8819b021a0cd21e2c10d007e3b6c802810d007e38c400b819b26322014807857f27fa404a0cdc3c5025e066a1e2c3c503361e7c251810d21610f1608683c51c990f8670e83f705410f160cd800b021a018c8468ef52136005c95687950dee42d21d7c16724ad066e086803f200d04360cd810d067700ac08b8ca8821b0434039819b04a600fc7208063002a01cc389924716a6133492c906883370434097819a85cb208c172930c83370434039803f033638dc00c81671c7204f4698845d04c21b0471a89cb1c85074e1428c748337043401f80150336018c0e992ad0f122d4c81f41d380c60a6400a807302ce04f434f8003145635fa0cdc10d00e600fc81c8167027a066a0becd83007236020bdc29904c22a4c9ac412384c61a743e58696821b0434091817b0d761e7c00584bd02fa128c73d8e130576039475f417d82f61e7c24886bb097a002c03a8123021a074c19d817d00ce38244d689f11a5a0fdc6ff417d82fa38244c78e1082fb1e042a98545255a1e5415d832f149631d40f7832d1d1238ac0b3817c8677006436d8e0925e20fdc7118233867e154c3e441d39ce2263c73c417b8246043401f8e0102f6019c15d84151a62008471f8c750f2a1c9c93784431c8505ee01f81231c6e0064700836f018d048e0bd86bb0246043403184bd002a4ab43c087890aa208ec5a98f6082f7048c01f8141802a018c11d82328247005408681410d761e7c2db8075097a05ec251800b00c61e042a885531f760a6400a811d03a63c82005c0750246002a0bdc141021a1aec25e80750b6e005414c80630f02154c19d817b1d9a3ebc0b381d286770a6400a80630d7612f45d780750b6e047400581d307ee2c22119d2ad0f122d4c7734141807e005403192ad0f122d4c77380fd802a018c95687a70f2a0a6415d80c71496) (ReplayFast.packedGroup 6 0x4d5c01b821900ca20547ee829d23d5086600e833707ee21142838545073e0cb49b341f988aa0ee206bc0d70032016c01b810b2301070613c868a8353104c32b92b482a300c40e040d7806e01948a48815236d016e01b80d71e8e035c02d8037035205420d7c6bf07f20f447a641a9834e00547068f4b02d215447a741a780323caa0cdc2210f360f040b8415181d2035e06b805b002200dc6ee819b01ae016c00c8037231e06541c592af065a0cfc0a88fda8337035c01b805b033600547509157057647741318c750f1a1f3c8ef8b3f0f8211548f08b3523c5066e00c918e82c327fc60e8a9481af00dc02d819b050600440ca80d7281e0e2c957832d067e3f8c6f28151a5262b3c422807705a6108206bc03700b600440a8915f1bca00dc02d819b0506054415d81a7001a0a5c15d800119f23f8c8f581f1069e0ccc1318c75065a09a43ca830109821c9c06b87590ede0e0422880cd02c206a40d785cb03f1069e2a285531fc600340008195066e2b3c0c491eb03de4d241f5821918ea1b5c3ca838111f21dbc0d34151806e016c0cd8283002200540ca85510f420a146d98d3d02a2378c6ef826305a21ca46f04285806e0a147d98031252645740069159073e098c22a82d0850b0aec2a88015001a00dc1428323052e3f847ee826305a21ca47ef429785364a4a142c077246a389a141c28300321bc2141c0192276006415d919118ea1e543c9872724de108c8c991972322326c2a88aeb1736229c282846108be13048ca859b10e908d640287bb0ffa488c5b78235165d097673a8ea31d4e1afc713419b833600dc8de940f2291066e02d819b006e46e20cdc015003200dc8db82bb04c631d43c687cf03363a4c8de8b3f114e115459a91ba833700dc8c0405b80b600dc0cd8f46846700ac113c39f07ed066e01b805b0335081613187890f2a184c11e405b80b600dc7a4806904c607769568c3904ed05f6034881482bf16742cd84d50af21fda077c55100062b7c3f588050a2600e47a6851b03a63caa02dc15f006e016c01b80ee82db4dfc8ac40ef82fa30d43dc879502da0aec0778c7522b105b60ca839b00720e040b641d38056110a0b6d3a5100a144c9fe80650e1a1cdc3f58c350f721e548af81a105e614047f1832d0a8a150456791970c22379202dc065102a30d43ca80c71496097c12e832d05fa0c041818395245a0a5414b81d300b605b20e9cce719c647a48f593a5100a1fac032888b17364ff41a2859d0b3612fc28b419b890a47720afc03702be3ce20bec065255a1e540b6d37f23cd057e01b813b890a46da077cab10d3247d2069ce751a7a098406940e9806e3ce206cc26316dd034e5b78ea8807f00e41c393810dca1f641c783a4806f00fc1f6803f0de600fc01b80d901a61d1403a8ae5002e182c80240d381b200fc01b80e9024a02ac80280d3200d03a606c803f0b6200dc288850f03e6161403a80e9200a14b411384c681d300fc0f98075006e401c2d8850f0a2614442a292f7006e00fc0f980752019036606c80ef007e00dc30583ca81b304ec01b80d9007e16c40af80ab01d1057e077813b006e0364132803f023600dc85388cb007d04ee01f860b027502ae2d88009000e4afc2478227094214240558446827700dc09d828301df00fc30580ee81d314442878545044e03a2077c0ef007e16c401b815f077614bc08d85110a1e07cc2a285130b0a05b436d8419061a3e220b6c0171ca628843f084c7247a1244140415f81de00dc06c815f1de605b47c4829d214d05b601b80d901de057c01f908b0b6230c42a28781097a00ec851415f807e00dc06988ca81df00fc305803701de04eea15909a81df00dc84d803701b200fc2d8908d186248ec28985850a5e051c26340d3801210dc20e40d18a8a0216289807e807f00dc01f80d1010a032486340d1810a00dc01f813b20164e9c8634085807e00dc862808500e6394403190ad01a2427c3b190c681a3005c0774085807e00dc72880631df202140698d91001e03ac06890ca8283099c0de40d1857600dc01f82650dee402c3ca86bb01ae0342069c03f006e04ec805879f01a6128c86340d3807e00dc09d900b00ea021477c82bb1ca2018c84f80172782034a09dc085006e00fc77c940f219503fe00b8884810b00dc01f9091010a002c80540fd801e34aa076c00f01d6118c133847e81a70fdc7c74037806e04bc069403781a61bcc0698037007e03b40698073006e00fc00c904b20be098c515927f2552000c0e98c2881db40f403984cd24b24182069c0d307da034c01b803f01da3b949d38f5481db00fc01b80d301fa1e7c9d384a5233a00fc01b80d301fa1aec25e93a701fe01bc03c91c30282006403382bb2782031c19792ad0e362ebc3c0825d0f2a49f422c84570bf21bdc0768cca81fb01bc07e813a8283006422e82610c7a1e549ac40ff81fe3b940058f1c81ff03fc09d879f0016129489e413ba07a056c83040ff81fe4e9c005916481ff01bc07ed04b00324c64515905e81a700fc06980fd0d761e7c2db807501fe04ec0a08e0f1e5a00540af833912b63b520afce0f00c60f0a0a0c03f01a603f42db86bb0f3e03fc0a08e8709463aba0a0c03f01a603f4086813b8b6e1aec3cf80ff001644f4251916481fb04ec01f803701a603f40a0860b1c6d04ee01f803701a6)) (q (ReplayFast.packedGroup 6 0x456489d826308b604141918e74820b44ec14c899706d2456c11c915c81cb007c41183312619037e1b08037020a037c13180e51f82006422d8205188e2b8c7f0846b1fbd0396019803701ca0064008816c81cb0394019803706460c3469e40e5806600dc0728205188e1c9c131845b03ca07dc571844f092212f4956805d006600dc75491f50036040405a885d247211ac53c40df806e46447ee8ea323d600641b880370066154406f818506920c2c40c4105820a0e3e00a806310290416019803723223f741b891eb003a06248f3847b114e11dc8f48105270e17fa1c3c64b1ce90d8601b914906c200cc01b91bd236e3f3401583230336098c40e8e9308de46ec14c8b5310ca1e146e787d30aee08ca1b8c0371bbe0984172818506910d8601b918106e200cc01b836104c200dc172801f00d20d221b8c033006e0dc400f8071070e192c09e8d3c870f01c414c8387027a36ca1c3c82306060c7c94087870faa04f46ef8de52606378a1b8c033006e0dc41c3864b1a790e1e019803724563a4a1b8c195006e45247e68079006e085c8db8b530f0e1f548de8dcf003a06241e992b523760c0c981411fa51a047c9df436f822e007a0a1c81d0286159a1b1d26f27f90d163d18d3c861b0d1418643618c9639d41a7c06309e10d16147828b261107e69568795041207e457b884483f3082452181f9066d037e986882306da0d3406f4335802200546ee922b1d410cce13085e6865701a41868ddc864701ac448430b84b60c2a0a3c0390dca144c0a38658862b1e8c754430d90ca0a1c20a430180d22322176c30707d10b1e00c801500b50a7601b81a7006508ee2a885531f91069e0088015003205b66e180e5a4563a12032d2291d09016e89d87a31ce900ce01b805b003e045c01b805b003e05b401980651082069a032c03302da005401b8e0c806705b401b805b003e00cc0328841002a18ac7504065806605b4032803700b6007c15d823b1082039211dc03302da00dc02d801f108208d600a8e9281cb00545cb8b931d5208d41a0855101ca4ff428282ad044312fc26085790e4900ce0b68011002a006401b805b003e3a140198dc282db019401b805b003e05b4110823b053a0b1a171c2431ea50b1e3158f46853b3d247a7829386820e0ca06870c847700dc1108f3884634ab41b8422180ca00dc02d8221003d08961a087b10ded088603382bb278208ec95684150f2a1bdc7f18ea901ea3792100c243238d07fe03381af90021bda0b6c03700b6007c032816d1e563ce47a4826308b607fc0d78f4683ff272c7a741af9692235c5dc416d80ca00dc0b682bb00ce4ab43ca8c7523210686011820082db019c95687b90f4e1e543c482bb26b209640b6823105da0a4a0b6cd1325010586623926f18f2089428085030bde171c2ba84db0fb904265218af7159d019601b805b003e01940848161002a210473a4161803244ea084c03700b6007c411930d065a0c0c0328011002a0064006816104c6095c3ca878d0e4e49bc923871d052a04240b9803702da068425983d483433a8474984431d510426411930d06da370c742806d042e077c16382e30212023a0b0c03700b6007c0328015003205820b6cea51082464a0b0d19110823a8a077c03722b103a64008a5280cb00dc0328f1b090a4562032c03700b6007c411930d06060cb42c780651e91035e12d80c680cb019c1b0405b80b6046c02d80370442019406b8f4703fe3d24a008263022a3b4c19f8553035d035e18080d723ba04547ed91e3067e058206bc301003203a406b80d9800e490c13193e7046a2dbc94b844280cb088403280d903423d1a06cc11501b1019611080651e8e3d2c03480ef1e9d019603293a50fd620140b6811f061a0a748f582bb07e50c3600393d31fb6059c221928884430c3479c91b5150607c40aa82210f2a10048de430da8020c06566927924ea098c0f88d1f055f282c5b441a183420454769425f863a2cba074c1151f82035e2a9833f069d016e01b80d701d2097c02d429b8d7217ea12fc0691e92118c008826106c63d3a10cc2050e4e0aba0c3c45d0022000c40c87df0a8a2d6c451413b80220984956878b2759016e09d801901ae016c01b82431e5504ee10c80d7006e354c09d829a82cb2da41a3855b093e097c35a8165030e1d9c35542d38ab61fc210cc03700b6035c07481950432354a157c12316be288214dc13d00ba3b4c7a488bb1e3505f629084d9025a0c7c22640e981ae03a209dc17d1e91035e02d803701ae04ec00c8011052f090c6e1413b81ae019402d8037052e04ec3869223053609845b7873700061fac3088243232d0a6e38692231bbe098c5b78de482770a5c032870d244600dc09d429781ae00dc032870d050a488c1309358850b377c40a8db2844f007411340d980ca1c3491180d9053a27fc8f540d99fba03647f142219f9a27fc8db413ba37a03648db40d781ae016c01b813b0032090c378413b81ae016c0ca80370276088410cc5a5003a1dd41fb8219073e1c249a484e909ea189c5e286768443019415d940f27823f8a06bc05b006e035c1108019021644ea110c03701ae05b62b2816c81af035c110801900b616940ca9357006e086412191911f8207c48c9888f232a465c141c55b068e1e0a10cc337043208cc2b182bc8443016c121819500b6) (q (ReplayFast.packedGroup 6 0x12cc59f844900cb115428982b480b70e2c9ca403f87061ff419f800704be0c7492583a708861f9c3ab8423093e1cac359836b0b0649a2019c037006600fc03280150022016c8ee8ea31bbe01ac04bc11b0279016e03280150032003402d803f006600dc04b92fb006e00cc01f805b00ca006400a8011012e0bac05e80d301b248ac71381511d0903661a28dc281a70bac0aa8297027a48ac12e81d51d0902f600c80150236025e8c780d31a321afc8f085410072477a032c065007e00cc01b91dd012e02f45a48bb90c560c642a28513232223646ef40bd807e00dc03291dd00b6007c34c91e9111e479a04bc10500cb025c019806501be00cc032832304c600dc08181dc80cb02f404b806500b60bac019803701b2007c5a4861b06321514233861f1ad103661328fe2817b00cc01b80651f9a0c8c0714097806e00fc8da80651fb6025c1318033017a37740c480d9231e116c072820904fa21142a2832d07f1039601f80370066025c8da80d9231e3374670801f274204ec0a940d9884e04ec06940bd806e00fc8da803300ca3f6c131802f08c60cac00f8323103a3a84960878516a5025e032805b007e2fc413293fe80cb256c02dc05b007e00dc93c405b806600dc05e82c700ca036405e8033006e016a032c0bd00ca025c01b915904c6116c683915e81b304ec07780bd817a03640068019002a090c05e803301ca01ac07940e5806e3a1206cc0d901ca00dc0b180bc81b300dc03280bd02e600cc08f80d9030a048a06cc065012e02f408f803702e6007c0308abf0bc62bc4386879510a21f7c3aa817d23d213e40b291ea817b00cc01f8037066a02f2069d18f0f463a8205ec03f01ca02f2032c03300ca034c00a801101b1034e0328033006e0e1c09d810480cb019408240bd806e477204bc03f15ea025c05e80371f6502f605e8033006e042c06980bd012e050c0af8033006e016c03480191cea48ac0c382848287025c077410b803e037e2da81431771025e05e80d3006600dc04b8fdd01be042a08fc01908b608143938c4708122882085ce27245635a400888ad040a1514623850d0a2614cc4518fc081bf098c5a987850fa63f8c1ed817d1ad23f840858b3508b63f0204bc037017a00cc06980df034e025c12183231d09025e0d38263002a0a6410283850e820cb404b82fd0606060c12182fd0606465c64f8dc302fa2b3c08f9194834f006410c40df806e037c0b1c2432321037e01b8173003e01a401980df0247061c0b640df806e05cc8f58019084e00cc03c8299042e05f42d2877503da1b0c06f827b1bbe11e4130833308ba1d1c3938a5d0d5a114206fc427003a037c113883304b6115447440bd807e00dc8ab803f006e3f6c069803f006602f401b91dd19c233740b18ea10f46463c00c812308b608143938c471442113c0fb85730bee134c2e687f682c700fc01b815f23b9047e2a281da81b339cc9158db081a700fc01b811f020a4524032c033006e074c072403f80ca00fc01b80d302c6036419f89ff0f261edc179838b06dd03660b38a8301b240c20b1c0d3002a019401f8167000e00dc8c88ea32486028419f801f07160bcc3da87b9236e489c937844323d5034e032803f006e034c4ad8a8305264f9a069c065007e00dc921941d06dd0196032803f02ce00dc93a8d1f04c60d1c2aa8b690dd20abc3f887950d561d64937887902c6140428288090afa17142924065807e00dc566403f834e004400a8065006600dc1a281a7006e00cc00a801102da00fc069800d24562b7400f8ea907061ed455841a7834e098c09681dc834f019401f8037034e0c346ef41a7806600dc017929302da017403892ad003e1e243d387b90601034e019803703a6019401987a3007e04140d38037025a034c1a78dce834f00cc01b922b01c704ec7494065853a019206fc189003a1c04521862d0b0e163413e861480cb037c019803701c6069c742802300c9069e096826304ee4ab4143840a825b0a2c147874881a70bac956879501a5038e06f8033006e0c340b640df827600fc01b919101be038c7ee40df806e00fc14c806310ca377c01991b7255a1e243d387b903f20c0400f403f806600dc01f8427025a005402d812d0022005401f80df006600dc0d3823503360b949158de305a63792172cea705a63aa211ac033006e074e00692290469069e0088015006600dc0b6cea32456377a096c03f006600dc096842722b204ec02d412d807e00dc07291b7025a01740c2929305ca377a096c70d0e3e489c93581d323d500fe01f8033006e44ec8ac801902760e1a01fc033006e069c06f803f01cb00dc40a806901c900fe0198037232200640828371007e208c986839906060cb46008a471d46096c4e98455025a24e48f4403f820a0dc400c80370066007c0c293a119020d2440287df23ce115412d8af313a647a401f8599113d041601b91b681bf037c1b08033006e04148ac87a31cea057e00a813b80c617aa082c033006e04141c7813b003e01c41729293068904ee1c78033006e01a409d815f1c4e48ac6b4415f806e00cc1c78069027620540cd800d04c61e8c91a8d3d1d4e0e7c22a82d10629041601980bd006e3f743d18ea3002a018c082801f00e21af2082cce719c64e843f5880523d615444458aeb27fa057c22940df81be0d8401980371f66) (ReplayFast.packedGroup 6 0x437c84c940f0dee40543ca85b30e3201d439384bd0992012c1d383d71f31116685e80372105115e175808486bb019c2a887ab26320d7442987030e0e1ac21aec551113e1e943868c8108ae16742cd84bf0eaa116422e81f106b912de02e85c888af154c56f876110321e0428c851508ae13043ee43d188fa02247bf4271a436483c90c83d11bed03ee38692270e3e49ac25180fb000a11141388448896b118c252c55b102e2d1a24fc7df0fd619b224cc9f321810eee1dd8434890b1c7c935802b083a4362138c45504e11076471841c84931b2435241eb80de0924246848f099207aa23dd347086911de211838107d50bee12d8b34856b154c2a88fe282c714b42d882b505f6058a138c51300062ebc4028270816f01a405b441d89461124289841c88db000c1dc446b999a140a233c07509bd114e2a989e087731fac1dc444fa506228a226c4a3263d110e231887c874b17f41d2932088834a0c66d43e987d200e221dcde708ba466221ccdf308ba46a2218d1a70abe466a217c59508f9108608a88b88817017c20543fd8a26146c1fe441d8a0614f42cc84c68833008444644158b4a131a205c0eb08fd102698c8a6e880b128c3cf4401a142005c72941d18b6e1e7c03a8a0d03a102660048ca5094a026424643ff8032005474841078b4a1c24083873c839308240e443fd807245421fccdeb18223aba1f9d1952322465c2a8872a87e300e429c853f06e2089e2d6822687db0a6420743eb8aa21fe21f4c51311450f5625987bc87a74b1c05140e3a3a2038c6ed43d188c609ac168407b8c0601ea1e5c45b08ba377a1e2c1cd0cb90f0e2de80730c4e132c5d54385870a18a21e0c33120f106fe0df90a8877f04843a743bb8a26146c01c90be870f017c1c3406180c2088a1d7cb4d003d0e962a285130f390e6e35d879f097a12444d6409f865a027a0f3c4f303ce18da1c3c00f01d633cc386433980c6393a0a9c4a3257e49040a980050c4e058a0dac551094606d217ac55115bd09e60378252844f01cc25a848e8447003c1b741fd80ea0ce20eac00700121d8c26f4151894607540798386810b0214081d0ab20f600dc85b4085810a423c0fe8103213a42e485e90c32176116c86081510aa21f6c85f4103a17a430c08190bf0b4a049c85d909d08b641f486086b9017e3e343ba86c30e121a041118507044e139c13c82df04671fa432e4223a0fa42ec13d839b1b1d07f6042908f20fa42ec85e90c32182090c85c803f0aa200ac08290bf01b2363c0fe812b017a2144111872b068e3e32111c217005615441198189077e115495a832d05ea229457541fda61a4be41968ef70e562c4452540d984ce0b12042c0d920ee42040fe9079010a41fc841908904460544842422382ce420484385510b9e1ae41968c5f0cd507f6042907f2106128c8438551036b088c00293cb0892115428981fd08a1021609381b520f24224990877b0bfa15140428e46836b420c45e908881b300dc84c8037074a435486683af036a42a406c831f065a116c86f855103ca252c3f3851310e10ee64028442875f00dc86690d521ba0ebc854845b0fb6154486f43af806e433401b90d90946437c1d787ec836b009c0da43af80ca29221d2c037074a435401b90a908b608a480a90d900d20ebc0378bff019212ac25e8f03100e0aec3ba8ab303e23e621d7c03704524054854845b00d20acc16b43a78dd6201a1d2c03721aa4364251839f004e21ac6cd8e5b01da3c0a1cfc4a3004212b40a98448873711e41338a5c872b1174009863c871f00741df438788824962141c1f105050e165d1863686e301cc25a86eb09150dbe231881885af1c4c40c923d0a8a0b5c21a435f80e2045c1af436b99fe2b3a17fc2ff222904360868eaa83830c0c0e0824e86c3045c0a787c325bd0d263fa8b1d11e90c261968308868b21dc178433580664792199c7bb10fd070605183f6818350140608fa2835306a40e081230d150cc600c80171c8d0cae019909c863b00cc85e431580d2007a185c273253d0c0600980171a790b96429872a858f00cc8fc42b581564c82159d0a9002e396a114c5b300ea08a2092c12519510abe823940f23650a8678480331ded0a767c680331f41087e12f821e852f4b5c43d8510852741e400a8e5e830b061456741f583ea367c0078e5e83b728fc0ed4287802e38b2142c3410d5109f66b1800f1c3d097e00980171a6d09766db800f1cf108d66ce800f1cb9087e6d7800f1ce1086610c8dcd002e351a10cc00f00263a42102c535110d07e60fc8dcb002e35120fcc00f00263a3a0fbcd73001e38ca0fac013002e34d20eed41b214d076e565907883a7396c0078d9a834f213476b419b849a4c5c127418587f633fa0c1c9cd018d05f6126877f049d05be3ca8a5882cb0d0c9ef41638a4e07d20a9c527101d054608c88a681db017c07641438ce2490209dc0290e0904de2518f7e81ef128c07b412d801205ba091c37b05650006000812c82170ebc92f40838936020a082c1190335040e093817c804f009c202405180a21dc2079c4a10ad103be15086da81cb045442240e380264cb206cc1190f3500ce11780328137005c04d40d3843e04da01fc033006e42ac01b80332172034c8608167213a001c1a083830aa21ff422187eb2552322c553803e81a700dc01993c8817b))))) (q (q (q (ReplayFast.packedGroup 6 0xcc02280650122053402781a903ab20dc8ad41a980ca00c40198045029a013c41b8076829b00c4019804501220534032802b106e456c8ab80bd22bd05360188033008a0194015814d106e063a0a6c837003e503c8f8808789660a9c06d93330cba0b9c13f4077a3be064c8f84065806201dc01980450262021c018807700660114048802b029a308c0d48283184606a40328db501da39da032c25d07724aa42408db909464f2c0328826810f00c403b8033008a021c098c3310b5a189431180510df2131c2518ac2810f00c40198045029a01dc043813103a607540fecd5503fa3d620eac0310066011401581931ab6385c7b285dd24d610720e9c033008a0b8c0c98f60810f00c4019804500ee00ac0e9829300b2128c47181d52796209c26383c10b5a0c0c09f935b042a021c55c8a4a852741bc0c9906083a700c401980450056019c03b81d3152e0e2ca07829300b2128c47181d52796209c26383c10a2616642d68303027e49c49ad82151fd50a4e6fa80ed1d7d074e0e98193281e417a0e9cdf123fa3aec906800f01f501de0e9807685073c747918d4f01b23c9212ece7f01da36f20d4d16322e209742364077806200cc0228091003e456478d81a900a245748af807705060fdc7d941d3806200cc022818f003e074c03b83f7281e2a5c7f14271a3ba064c8f541fd82063d5a0e9c031003e00cc022818f281e06ce7548de501da47aa0d4d1591b6639d40768f1a831f3d1c0c98f4e82bb455c6d98e7507d6457a098ceeb03263b92086c12b22bd00c61218030820b09c41fb40cb82ba0ea40724099901a032c36e40318056026402c8031031e06cc082810d0946238c3b1846727961fb41938f7f0746022423e8095098e4cc43028607039a0d5433383f4821b479401891bf020a45840c991f8820b0244018c105078e0264015810d0946238c3b1827908ce4f2c3f687bd1efe19e4044847d006207f4904916b1eb6503c833410da3ca026408681a900562cfc38784b307aa14dc7bf868108fa48a409881d2821b04141e3810d013200ac8df80bd23f104368b0810d1ea109c61d4838e820b02641e381050946016401588e30f821fb47bf8089012a18249e5847d0cf211543b184c70c0e0cdc0fe838704c647fa0fec02b09461fb428993cb08aa119c0fe82630c9a20bc937841c83fb3d8c90a906d09c63fd2082c10503530f1c8f6815f1d55041604c8b3f08aa1f041e391bf23ee47948fc91ed04c60b42070c01501f502661ff8098806303840fe803081c300ac08a874f03fa06240d44099a3e60f1c04c854124f63b040af920e813309c41e3810523e6038408a8099069509c61e3810523e60be4015827100e6499c90c91791ff21afc9074271a41e098c14993590f1a48648bc924707ba37da082d1f3078e046408280e181c23d9c907885713723b02082d205078e041413891d6869748648bc8ec11ff20cfc3b942f98a8249ec760834f1bed0a4e1868d58836706cc0c780590056128c47193cb0fda3dfc04484c708fa0254025c607009506ce149932700560c6c12781b306364cc41fb80a3039a0d341c990ea836700ac18d81150782066c1a5818b05f205240d98174871300ac127811524ce207405183c0831f15045b181710ee21ef4194818f07120ec21ffc09123ae48148bc819324350fae007846c87af003c1a443c180560f021e3c04521861d8c86c43c1a49a048c0cd4387a3923fb46839208829b2d8c3b8814d05be1da21bace93279e373a198c2b3179e1fb429e82bc856700ac250849b057a105a150c7950f722c62149d1f923ca46fc0c9916081830bac0604251801e102a110c4d70801072608e81c883cf18d40f341d380d64c720e1c3ff056506fe1988292836b019c4084099838602620a6c329029906be08a865a833b176c2de8117195216e204ec11501390576002837481e72bc424f404b8c020cda022c04b008a3bbc01b82a080973c0c022c04b008a41ea025c045074e012a02cc4b10a7a1fb2025d0b7008b012c022907f02fe4332022c05902ba011484080f320f2421c4f985130072420a0aed089008b0214022803721820d0437b92af0f2a1e4c1c0926f08460faa067c341070607943da87fd0fce11dc9254045808a021486190d9019e190c5ff8599097a4a3c86f40cf80ce0acc0d790de80b3012c02c819d02ba033c83e806720f2421428d90870aa2313c56f84bd07822ffc841419fa5621bda0aec059009605740ced07f02ff00dc85c415d819e03ce843907d036a420a067c08500b200dc85f90c10aa2089485d40cd8aa61c9c3ac926f130a259428e85010442141202cc04b219a430c022805900de42a486e840902ce26e40df405980ce42a486e82b300061f7c57190d4808b012c86690c3211201140ad90d8808b0214022802121b2128c23389670a8a154c7cc901507162c54957404580ce074c24240418a8a0cb438987350e3649f4075804108960114021825102fe01640664041865a017c00787130e6a03ac1c380cf04a207bc0cf8040810749bc348403582a214c401a808301e60f941e3859302ba0672081c4630cf5012e121804b02050ebe85b83a7806e42aa025c04b08b24364025c04b074e0aec01b8085213a42ec860845b0682503c1d782ac874f019c83c908120fa16c43218331115d012e22b90c32112) (ReplayFast.packedGroup 6 0x664027842b015e08ec0a78cb319623cd40d48fc8829f0d041998383007a214c3da80750e562ac482140af809e053c18180af07061ed459740af822a00a40188e8f1e6a03b46e580951952096c8229359071602ba0a7c115009e033c0148031049a060c0cd83fb02460dec03a83610d76053c01e86af097a3cd40fc81ef065d060e08a93310312060a0ccd19706820ccc42983f2832700a401891a723220ccc02784311e5e01d4a07903e831f036c12d8b6f030b31bc59a41838052093c9b28149029e0a940e692b50bca150c2c2820b038905de19982e482e301d431e41699fce0514756415d9fba3a8c0a2c01712b504c625e8a170005033e3b883290dca00e43508539265e0e3205cc029006204c45b1877106520b7c05c91b92386461c0b3835b03d60ac42088248817304c43b8825b06522d8c0148031028a02e422d80cf23be480c5b78d070f2632343db835b156207ac83087af03a1033e067816723e20d6c0f5874f1d7e3d940a6c017018d02e68fd80b9241905168d680b9233904c61758029006204c48dc91d523860d048c389f12396474c7e9821b0b9e37542a2814c826300a4098814502ba480c90091fb017e32343a78f551952503c830415d85d600a44f8815d068215440b4845b07060ab43da891482d3059c905874f106a067c7ae415d82ce00a47fb9217241a1d3c28d845b1eca252c03389830a8a37d40a6c185066d05168ef91f1068215448f385cf23dd04c60189193235a46748d291ab0aa208940278f30825b116c28d8017113604ae03180170005043600b8ae681730d0421685510666144c4298b9e81433ca48c5940f2071020e00b8348809f00a4018807324ce08ec4ee92a90f760ccc58c8fc8807b0ccc2af40318486013c01e803100ef00cc1d3404f812200f403b804f01061d8c8a740838062024441b8e73229a00ac78c914f02624f2c6d8845504ce094203bc04f012200f48a440659a2a37c47b08d1701723aea027c04f007a01940358837014246e2032c04f0062043403283310c46020a032c04f021a014499886c5012200f403b8059237a0d048da91bb236e1ae4032856b06aa3f342aa8ad680cb00ac56e838900ca0c940f6410d809e00f40868763237a0d04a068dcf1d2646dc3b6800f10010436027803100a200f403b807301e2128424d8083045a1efc22a91d523a6472c33d8dd4809f013c0188131009e04b4028803d005646f48da8341266246ec79c91b7044a503c2a285550d52007c7e681cd04160cda027c12d007a00ac043810d08ce4f2c25188e308de04ac413847d009e144c274880508d504b60188077026201dc41b803d005602f41a0940d1baa3a641eb8f3e8257080479d940f209504368de8f3906ea066205eccd3199e3d0c6ec8e9d0173003c0c1820280ef00f48dc404f8666000c6ec800f1d3900f60188033007a013c042403d809e00f4048807700d602840ea4077807a01dc3b18091009e455c01e80770ec6013c05c8051012200ac8af915d056a3ecc1a3812b10a21cac8ac40b9807a00ac03b8763009e207418a803d0056207408a876300b20144048915f22ba04340ae884703120e248ac88950c2901de0188091009e00f4015807700e603c4250926701060acc8bb8db91f7219d48b640838c4a089a03bc09122b6013e018803300ee00dc85c803d009e0c8c018803300ee00ac04180bd24ba05a2041c083006101de01e804f00d6133c027803d00d601dc050c70f09660a9c9b281450171013e018804f0a8205c43de805109de00dc4638fd4809f00f41af80310066013c01b801f005642e486085d10771020e01b831c809f00f4015804f0ec601cc9338083052600f4015807324ce03043b1803100d20e2c17987b902620fe2041c7630526064c3b1838b00fa3fdc2cc89a4809f00f4015807700b2007c0278ea123c2478c1a0826515621aa400787b5054a377442581ed04e21cac032855b1fb5013e00f838b00ee016418a803d006200ac0c98ea923ea09c40278de5095a028441e8fe305e61ed43dc922701050286175802b022a0e240c48303064a1854289822d24e21a5437c82110b321b6464880e4809f304411187b9056a013c1784065871206bc18185131ee60bba027c303071100f602780a1009e0cec0188033008a014401e809122b2457c8ae915722b6036435c85511b664cc425686c500ca15ac1aa8fb3021f0d1c56b406580560fdc0c4809504b609cc168810f08aa22a201ec0310066011401e8065031d03f612d80958426092a032c031007a074c0198045009e1aec25e813103fa064c70b8d5b00c603f201ec04f022e00c40198045012200ac032846704e206cc998803d23c6478411285450ab605dc7ed403d806200cc022802b009e119c0d9819319f233d401e8fe3107a053201ec031006601149988059009e045c01583f70312097425e803d065a03941e7820d025900f62568033008a4abc3548381039a1c5437d8159062e19dc04a8653007906ce13881b323c647840818ddc8367064c0d94177831205dc567820b06a109760278117006200cc022802b07ee062412e832d159e039420d812d855204b212ec18926621aa40e682130416096c0e28545105901960278117005632a403241a9867e053652580cd819a1e52032c031006601dc02240518a820144443404f8062)) (q (ReplayFast.packedGroup 6 0x5e40234065823614d446f4047808e4524018804f01fa011c8c091b7237646f410d8dcf00ca2d2418c8545044a3ce2032c047009e00c401480fd230246dc8de91bb0436373c2d2801f2372503c0328f390eea1c24191926701e6041c3408232808f013c07e8029016202f48ac804717722d24289854500fe068473a4047862a169408d803122b245748af845b017e3ecc3ba870901d23c6c19192671cea005c24f873b22b61a040238db301e608cc0834047848a099c2898889008d03a68ac80bf1f66116c01882bb01a636cc283825b18e22cd2069c2bb017102f60588031227502c6058804f01fa2d2405e854501a60d0444e804f01fa2ee45a480bd0a8a144c07483190796377c009879c81d3013c07e8bb9169202f48f380d30682151429585a5023606847a4815d05761bdc38482ad0f2611541e5842306fe4cc40c486b5026a073437a8159273d034e5a485451772144c8f5807f03423aa205ec545006246448ca9197017a089418c8f2a8163013c0748315009e03f408d8029003e0e2c08783411562503c132929d0f6a1ee43d9801700260ae491392230ede311c3e88aad16de096c126830302da116c51084a50a8a155c0e385110a2614ac2cc80b1050226440d68ab509a233c42ea80d282db05b47a4410f809e169408d91f123d6035c754830f054e3f8c3ba810f0e1103a607e811b005200c48c89195003e465c07480bd15620d04915813d050a1ed4079884b11a63f02087c681095e197207ec11b0a6a136419486a3110e1b7c94c40f387a6141a074c01f0de23caa06bc01701e5013e1d080d7009e452c02780e90062035c89e802922d203f403992671f6a45941f89167017e458a07ec0d7009e03a48b2842b1e3a0aec8b48031227a00a473b80fd1b6a458c067845b22ce02fc7da809504b606149ac40fd806244f400b845d01d606f4133916281d3035c027915681af0e8408781670052035c3a7817681af03f4087804f005205dc215818f07fa3c648a68e730576019c00b88811b62454c0748fb101ae02520c7c42b019e063c78f8f2308b61f6c2a88f24831f00c415d8067031e116c0cc9331033e39f48bd855101fd067e49c87db0a8a15447dd836b066d066622d821f033239f41898dba8333116c28d87db110215446de418fa2de39e48b8851b002e0bd20bbc04f021e03f48a480cf22b2116c8ae87db0aa2457a07ec0fd021e059c02780290e9e456a07ec10f009e45b48a78f2108b60aec8bb85510fb6252c15691750a260d1c07e8fb882830ca41ad81ea821f013c0148031021e05041d09139228a44ec2a8807307e2499c8a18faf068e0ed4428872b227d05060278168821f013c0188169074244e48a2913b0d8e3c5c2a8842b02824cc4067913f0d8a450c35c81771f5e0d542b5810e82ef4cc42a88029006204540c1809503120c9412d827304d20b4404784bd08aa1bec0ac837f273a01520a0ce711b5e087c21280eb028244fa0b4c031074245020a7c017002634fa0a2c06700c637fa07ec115065200a457c88868137005c04d87128183048c13f40bda32e46540818dc28173004c0d24083802e064a027c0310172013c06780832306471c8e091c50682086c0608dd11f9e4a6c8da89b902d1020e05c80cf009e00a401880bd01fa01940b389f11fae0d04215874f1c4a3b44031808281fb46148c4918b1f7e0d042aa8176817b02e4067804f0052045407e8145029e045401480310e9e10ac05e8183012a096c12082851d3a05347a140bd817a0d04a06818f0436004c0ff8f40831f35440418d3a829f045417591bb237a086c1a08dcf0b9e4cc40c485451a0905168e78341236e1d3c79e842b00ce020c74b40fd8062462c8c08341022a00a4018874f1e5210ac0ff8e8302d2003c6e040c192b60c3c00b8e9480cb3f34187855912b5013e05c8029019e013c03280af08b603f406086a9281a0a9c0968145029e156c2528171851a0ab20a7ce29040e020c248886b1da9051675981451fd504b67ed91e3057e478207ec065015e116c014811501fa1d3c215812d068205a40a7821b0026099c21f8eb101d63d5a0b4c11500521d3c0188183012a0904354414f9a7e355400b86f7281e1e540b88d7c825b0454014874f1d663d6400b8063057609dc12d82670496084c6f640fd88b6478c8f0818f23c6040c6ee845b00523a8400b8265003e20740148f47012a1bdc12d8184815f00a48fe91dd08563ab40b48017022a0994654905e80cb0bac01480312342466c8cf918f0682040c35c8dc526621b14032856b06aa31047e14065806204543a78f2d19521602027c0b9019e00a40278065015e116c4cf80fd13e23fec2158287032503f615a87db23e902be05789f11fe621547f8406582ce033c0148065133e04b43a7842b029e3da47618067057603b400b827701fa37e20a7c16700521d3c22d80310a361f6c2a2814f06420c940c981f9012a09cc56788a1066d064e28d845b15c604c639681310fbd053e0678029049a060c0cd81f9024618cc396412d8052267c22d91f5025a146c3ed82a70a8a1aa41968acf1bca004c0fd88810fbe0a3c001412d9d5204b48fa406582ce00a4057874f029e10ac032414f885a00f428d80751ebe503c835406580523d840328ebb012a005c06b40afa3d221548f5404f8172033c01480310326) (q (ReplayFast.packedGroup 6 0x2f2060c5210b660192057d40f2435020e04180af007a046c023802922c245e421580da80db046c2d9806c8107020c0238029006203cc06983551f960cfc3549199231a00c402391af053e020c7e5833f015e00f408d8029099a21ac23c87190caa0e8c0608a231582290455d8645087103ce01e80af02361ea2076cff908563f92069c083015e00f4102804701a6379c8fb91f90682125c0ae40d381a600f4014811b01b71334435807d093a129c1f2852b0e32162c30a40d3807a011c01491f31ff23b0426682a1157e1c648384083815e00f4023802900620efc191881d00ca46648fc830104ca036a032cb630a42019404182a5275102be05780470062451c057803d008e00c410291b3231a37348d88103235102e605080b8815f02bc0238f27008e019c8b980d31b7d02e629a8b630ee2148426c8065259a0f2430093a90bbe4d1421585be815f00f410280af008e036c05c8f631ed6357410d8f6c81730aec033940f242a02e46fe40dba0da41cc6c2821b20e9033682a8f45281e476a05eceed04ca3db2057c0cd007a011c05e811b00da16cc0238f511bce019c05740cd807a013c0da80471ea2379c057c0d323d902860148521036e0192041c029065205f4032404f823600a4654404980520c84091824c807b0e8401e40418146093a01ec03d014200f4020804722d5010601e80472392010401e804f008e01245b187710652096c0519205015e01ee22d8386809300f4027804700923fb44ad8017240a10ac75a4049807a013c023803100f64812020c03d008e45ac01e8041009e011c024802900e6499c023814f12b63fb2020c03d008e472401e804f008e0104024c42b2409010601e80471eb600f40a7804712b637bc22e82bb00ce4ab440c87951d6a3fb40208258807b013c0238031009203348a38b630652036c0518047005200c401e80832319036e0238031228e011c01880db16c60a540238029006203b401ec073236600f48c640ed9d2232dc65d8f3704063732066c04916c60ca402780470052059c06680ed01461d3c079842b22f103ce7408fbd1e4e45fc8aa801706b903b6194804701da4d948bc40ed82ce00a43a7877104b6011c12f8e811b7e3c9c07582bb22aa11740de40cd82ce01243b8825b06522d8c0278047005227c406680a30e9e1e3c717814d1db1033602789f100920ca402380cd01da4d947fc40ed93e2059c3b8825b00521bbc063874f028a069a066c049009e10840b380290e9e1dc412d8047006208640638e1900c621347b640a387ee01d40514049809e011c0148031009246bc06d9147231a03b47e5833f12b61aa410c829f054a4cc4047808310d601f426682c1033a181c66140839f960cfc65d8cb71e6e033404140ed808e00c47488029022a1d3c03d8f371b9a03b48d440839f962a7479b4049809e011c014803102ce01243a7808322f245f4793842b00ce3a048aa801700f63ef49828af280f710ac03d4083809e011c4f880831ff23ff42158e2f1fb2005c0794083809e011c018868900f6483c90c8ec10106475a024c04f008e01248bc917d1b7e10ac009915501fa3a02024c047005200c44f880491ade3ff40098fd901e7064c7fa404982ce1d3c079878f02ce1d3c10c80491be6064c6ed404993e201247a28e1901fb117409586608093146c033931903fe4a1440287df109220d42818cdb09ee15d42f785c708ca117466b804881e73dac90c8dfb0856019c00991d91d8a11741a480411031036e21591ae817b00a42098411064a0a8c123407b822a00a43a783f70312060c04a8075258e4bb4174873d09ea11d45528522809f00a405e8487008e02f45b1804f054e47ca027c04723ca02f45b183290ee2096c03d8167008e00a47559161002e018c95580c71fca3d4406d8071009e08240cb83bd073a0f8c072811281b70b7c01480c1031247cc15292b4817b02f402380db06364d948f940db808e479403d80bd008e47dc07e80db04b64d9418182a722c2146c1878fe50bb22b6c8f680f3237d03f602391f281e7116c9288309129501b60ef806d198e1d42074c029064a0a8c12740bd8742011c8b080bd008e46fa05ec04723ee01ec02391e5008e3aac28d80470062005c031812b12b61c3440287df244620d421a8fe50a8a1154084843a816300c48cc40a1808e00c48d1404f809e18c203dc031008e4662027c071041207240f185b90c020cdc03d4047809e046c02385b10a421dec99081f302f215142fe852b0a2615c444185a5006202c405080bd205a454c78c914f098e1e8437585631f6102f602e85710b62131c2488483017a382c79f80170076256c76840bd817a4144826822520a502f6a079285002e3a72058c04f0236011c2d8932103e605e42a285fd0a56144c2b888830b4a02c407484c70922120c05e8f1f22e240cc8b687a100763eda074c1f300ba4c842a285fd0a26220c3bd85b1098e124424180bd01e603a494280171c2103ce2b890691c7e00ec00b895b1ef903a6a0781d71d7502f6510861d050102c60278047023616c4290932103e605e42a285fd0a5615c444185a50062131c24180b1228a05a48158f170f4200ec7d740b18ae202c47978f331dc23cd41a085d6816315c4058903f2086089482240b185760e2ca07929d235a0cfc01d8fc88143028489c4047809e) (ReplayFast.packedGroup 6 0x116c03493a106de2ebc1cb87df1062152c2ab84d303f6192459a851f05aa202c26e4041807e013c04e90fb21fa43dc2a890f3008200bc14d89d1058a41e43f3825b0052108c125824d21fe43e4625829f06420a9c37a809f017a07d41b74041a1fa43dc87985510082406403a8113076a214487f872b001606ea020cd9f21fa43dc8798c5900d2016c78280d50b3216742cd80d90f6a1c3402090f921c2190c1d081be808300741c58b4705e249147ce8303008241e206cc551244e212c5cd8aeb18961cac25f846113dd035603486b90aa23164282928f260e1ff43ff84bd098212fc87c922710961dac5ff8aeb1cbe06fc23083a1141e43840ec88aa80b7367c00e90fd0e9e01f403981190b32044c02d90e0813b0274893845b01aa44cc2a8881900c6019c88a912d1cd6032478840d5802e00647359085222a10ac896409d82ce146c04e912927fa1ff440292272222449406a8da7003a1d3c7868b9b263212f400b93d4813b116c49c82c91f56027400b80131cda36ac3449116813b0b2457187df222e042498c8f12809f00fc8789105221644240b386b90a364434027907b0742438c4108f9f220200a488490f10e9e3c1c03389831b42170c80d838b220e0d141818182809f442428d8167221644141178019116a368400e91010e9e3c1c03386211f3e0fdc0c485c30d120264730845505320d5c254840d04b61514181809d11c24ad201fc03d009e00fc065d09b0066463201fc04f007a00fc8528033236100fe027803d007e03168508033235100fe02780cb007a031485380d91b16036c09e803f2151036e02280732139031602780332366098c019804f019600f416980d907ce0b445bb84551f9603146e640cb807a01ee84f80332345013e01e804f00f64324019920680f7013c01e807b216600cc8ec40c587ee02660c480cb0752106c1e7407b807a01ec86e8037217d01ee03d845b02ce00f40198263243a272c683855122fa3ff4a1688ad065a0e3c6fd407b807a43440199212809f013c03d851b0132006413180c508b62b8c1b484070fad031613180190066146c01e91db048a0f9c1ab942708aa376c7ec810522a9026628d8167007a011404c90b5048a1b4c3a790aa813300f4022845b0fb624e42a88f9706460edc28d803d032604a203dc03d009e031404c813504f611e403d90cb1b22040c042407b807a1b44019826300f6036c904845b0d722cd452e882f0d861b141d585890c7a0dcc1e740db84c6116c8f180db11260cb41a0830305fa455a03dc03304c601ea04cc45b0012045c08a80f1025a026400c83de813300f404c90ca825b04b493c4135803a116c01e813523c642e435c82d30032098c3278fdb112620bc0c48303188e11ea09ac03d006e482401e801d0e9e0114131801908b62cd4418927f255216ea062c03d215a02fe01991c8813302fc602404f807a013c862803323fd013e01e804f00f342bc01991d0809f00f402790d300664852027c03d00f2088428d81670aa208ac062804f1bbe042401e82210131013e0b3851b007a08842a8804e8133146c2a8822b15be313c02e81350b9202647a440c5807a364c027c04f027901e60b3803d00f2011485790d3245608ac6c94079806647440199215003201e428d8551045603140278135803217247ee83f71bbd0316115855102ce0d1c31080c5096e05b2094c499215504967cf8fa702a609e470f80631f46128c07d800d0f8e09f2059c92b0919014e00d805700a6064409487e90165048e01c9114823f442401c910c82273e741fb8d9e821f00c484e41098a3601cc5014107824e047a07ec03d0672018c0008ea281f304844dc409f8b6e02b436b4047a44e011c04f8860810f1bec04340f380de16c4320866f091d02de03380b681e3417c8319065017e3dea076c6cb0ced03a60478683078903762cc88be81b7478c8f091dd26163772069c0af00fa21ac34685db01ba0f0a043c08f039a0c2a012c025010d03369d78038818301c41c883c9039102ae055831102a602ac0b185fc817b01a40318e36815f1334435807d03ce0e12050c4a311c64f2c1e88448812b12c429d844881070adc346406d894603c2003c005000e07ca032c4370012035a027c05d15bd011e91392230b2e264a01ec03d02f2013c0238031228e00c4023804f2332013c014803d02361d3c02380311e6e00c4023803d00520494157404f80da011c8b0803d009e046c3c7404f80da011c8aa803d009e011c036811b00521d3c8b0404f80da013c01e8065008e45cc22d80831f7a3c9c81b80f922fd020e023808322e6116c014809504b602848be8b3522fd028641788310e4e4aa4510830904ad013e036804722c2013c01e406d814201b402380af23e60c3c07640af808e00f40508083023648ac03680f51ea247e4a07801e814301b402391bf010601b401e804700523aac8fc8017068209944ad801f1fca0c6405080951ea247dc12d8a4b150a47b2036c06d008e00f4014811b0e9e0494066406d805200f408d874f008e02f4074842b00da3d9c0579070817b00f405e802902361d3c01e80c1008e034c4ad80171c323b1c75e8ec50ab60892069c03d008e3fd422d8ed91ffe0aec1a0940f119a346c7c140bd8052020c01e811b0e9e011c04a812504b602f400b8e191d8e503c72240bd818e)))) (q (q (ReplayFast.packedGroup 6 0x10425193cb11c6028404a84c7285211f2020c051004620dc020803f204636a489791251cd2154403040518046014c01680510892128c89840518046014402d40798186114202dc053004600b402d84a30ec612b47bf832708ce199c3318665054a122404893310662083c30383a301d20cdc1aa83f480b7014c01f8513004601e4048807b103e028c897912d1ff2016c8bc407ba662008c04884c90a2620dc029802d007e0c0c192813f02661d3c03d8d0b06161a1404786fd0cee4b0c1f780e5225e3fe4a09917880f700b4120936280f30cc4011405b9042483a029c02300a6016c02880790df20cc203cc023005a223419886230b5a2b0a02dc03f0082445c2a8911100a6008c016809100a2439488a805b0ffa212c395832d06864ef40c08fa080b7024487293310aa200b49fe85050a261664223844908aa11c415f93bd1f424a4c0d780a50e6606e40f081e30972021c36b40538082008c016803f00a6445c8888c611b4615444e887e10fce1f443db926b08464ff42828513088e1124277842f01224394028813b222a0c0c1628b250e56312c178826f04da0eb419e85f280a7010401f8023106e014c7338e6d1a6a15444e887e724d620dc736802d27fa144c22484a31cd1014e011803f0082018c41b802d00a2014c02d80791b561774935841d225d01e60318093001e0ecc2518da880b7409c0fb846c80a716dc35d879f080a19bc5d040418046440441b8e6100823684007803f005a018c88384a32796238c413847d0a2618bc06e84c680834434011802d22022234883403f807e010401180531b4a003c02d4053807e0104011805320fe005402dce65004e443a029c03f0046016c5e78827132a14f488783e12245010601f804120fe014c01f802308aa2f3c02dd11d0946443a029c03f2242446c011804120fe014488f86b90122439c029901f10da4e8418188311a224932029c03f221e00fc011807500da4472020c03f221e00fc0118027008200ac732911b045e448414c8053001201d4039901f1e16016c0f481890132447c23984710d321ae48739123042e4ad4181823f0f0e1f5488e86930946144c969405ba2423e8c061816527be300463390e680a7094c88e4041804600ac01f80271cca446c8818da5053201042078f0b059a030a020cda513121ce201fc0310047008c01e803f00f6010401f802300f2016c2a880530066098c0009199235e02048a3808300061fbc00489dc8107016c01e800d038601bc0649235076a3cdc0b78fca810300f45b782310f2a070c03783b480f300f485380332365016e01e80ca80a700fc011803d00b64272020c03f004600f4062403f804600fc029803323fe014c0118033007e4794011803f0082014c03c8263006602fc22d829910ae0e1c3a480831eb501e601991c900663ad422d826300660cd4037863d240a1e245ff80811851014e01f802300a600f40bf4053804600f401f90cc808300f400c86ed0da242b402290c521960c8c080806b2456116c7c7805304b6341a01fc023007a059c020803f00320edc0ee922b008900fe0208023007e00f4860803d006e437a01fc0790082008c01f8033058e485422d809f0a26033c3c4882f0135033e680863c80f30104011803d216a00cc8ed4041804601e404e80190066059c0208263000208c43f79154813b00f41d74079804600f401f855100f2116c0f2894b0fc21f9c28992470f9e1edc211809b013a0c0c5978084813b00f435186b70d660d04042409b8c7e098c181864f0d6e1a8a03cc023007e02f404e91ed0aa2059c01e906d21aa01a400c807915be2064132800500de10a48b98ebd063e0a6404d40bd807a00cc01b90ba813b00f48f690d500ea01e600c8167061a157c98c8df30dc23d8a02dc023007a00dc854404fa37e00cc8554041807a01e2011c0410046013c01f90fd0aa243cc87c90ff0072144c9fe8c4f100a12f45ff86bb20324e8406781be809f0104011805b013a00fc0b3804f225202f40068017003239b40a09086817b116c04f8513007244ba04fc1310869013e0b38551009e027c05e88050a0208e489240bda7424c64810812f1e19027e00680170032399c0a09080809f15440b3804f03ca16643f387eb00fa49ac280851300723c3c033931901fe003400c8e690282011204ed137225644c404e8017009e185c737409da256116c89b85511032013c033859900fa3c5202dd1190046010401f91172222154402d907d019e444a02dc45b0952144c01c91128047010401f805b2036443401185b72201008e88690f102ce440435d8075025e132433786cf13921b9c437841f03be008c17b81ca80b701a402090f1007e4434880805b0b32441c32189c91cc2198c00b814680b7441c34391052202047c28985030ff648f40fd8da10a0620140b389b90d4d013e2a8928b03c9010687a910f0082005c00c8e6520fe10ac88e4041807e43d488791032236116c0208f0b223a0fc48914041a6321f7c21a911d0472448a01fc03f0082443c01f804121ea447c881911b2242013c6d286b908b631b4634805b00ba01bc732810d01fe081c24a8493105e152c2ab87cd0c922cd441c82d509b9016e22d83f71f460afc1ac90e6809f448488d910318da31a4027901f00ea0e54417815708864474031907f08563992027c0130d72) (q (ReplayFast.packedGroup 6 0xfc000802f000a066c01e80752232096c194804b1772144c88a9117222215ec879403f807e00141fd811d0642062c0a481b102e900fe08e9290806f000487f89ad2219008e1b68376803718a49a188f28033000400c830d006d0066011803f0002006c00c913121f21174020911d02360e92020c01b000244c400c802321f20e6c811806908ba00fc40c8551225d008e00c80232262009e30580148047008c000834f006d008e0008023061a00640138e688047006401b8022807f006400080110026003c01b802321f100de00c803d006e4362011d083106e39a200dc01923ae005c8834019a22647cc01e831c801b003426f80ee802f00f401b4007a1ca0bb488a4001802e001c000803d00ed005e0038001007a00cc0428007000200cc01e80371b1e043c019803d017a011401b8427218200644ad8265053a042c00f922b01be005c85c40198682116c01e804518ae01ac04b90b9004615440b84017817a116c01e8037006642f472780fd025611043ef80cd217d0006003803d002e0054000801b003201041cf803f215101066e681511bf500fe1cf91b3043a46a4823815f1d2203245ff80f91e6e12f47e582bb06f100660038017002a000401f801909f601043718f631be6485403392ad0f2a014452c80f91fe901467b192151d7a292c0ff8a5918020cb48b98c2118bd010601f80730dc6025c6f9403f807a014200dc001002a005c003803d007e010400d8051808a0274064886b1cb612445fd90d48037006437180511ec60aec03392ad0e1a1e543a18a4b065a015c600922d1d7a0a5400d806f17fe12ac05a84bd1409015e1818307107e45ca028c073012d01060008017000e00f46cd804100a100fe0008015002e001c01f839f23660e7c8d4918d007a42a40af82d31d2203e47e54001802a001c05891bf007a430c00c91f923da098c0008107182a0d048b040519be601440af80c71a8e03246ae4017800e47cc01e90d9006246bc907801923ae057c0008ec1000601bc5154007800e368c00b801480ab144c28d8122802f005c029c24321e5005e88b91192226014c18a80552202444400f80170ab63e8409085110b56062410a922b01ae398a00bd1012222116c22880570fd63e849d0801920fa223c0bc801722290156880911108b6151488b80550b56158c37c86d71f420e04252881921ca00641d0907c80ab444c88b85452222015402bd1012222116c21384510fc21f3c447850705f6445202ad1170a8a440422d856d1442161440c80ff0fc200e400c8e630f9e445483e81cf1669014e888910117722d242c2862b21e6116c010856d169215145dc8513220203d403f8e6280432d242da91112202158c37c8fa1222e272436b91150732005e15f90e4800f001c00e802100a6005c6d285711ae5005e00b805520320e7c80f40558ae2101487a4053a23a15c48114017809a406c80f85b10c8640847198017086e00242fe80d1264101362b880148043448c10e9028800f001c00ec4fb0029001e00e804d004200ec02980071b420e7c8784053a26a054c87d403b82a243fc2d880390dca272429482cf0df21baa010d0f9226208dc0104007832a1a1c010844d023643fc62c8d9f0bfa220c99080070b6216942958f050a8a0df420f84c721ee00ec24e87e90dd643f47ce829700aa17b437c86b903e204e451a8783143628b44b183d908c2117c2e593ec804343e46d49131004203cc055404da1ea448c6d28419223900760298059002a01346d686e12256116c89b8069003a44d405c84d92112151400c8818803b007422d9131032a015c022842b02f239bc8778017057e21b40e08fac80af116c03480190d320b5c877404d832a17f43bd888303e64c842a285850a26050c241804d224a01fc734404d884e050c3f484910b62001c24e86eb0df21b5c36786510cee0f8c02682dd05860e8416d81bf00ae22646d34059a21a440c2fe877b11064c842898e611e0e161400b814309221c42029c11b0029014613182611be501060198019002200fe0188dcc80470e0c31d4015804600c400a802b220d0056011804b004e0104015803f225e39a400a80630125012e0159112808300b4841802b805a008c01580450ec600b483e802b80a60144016803f0046017c015805900c2154403c9111222a010435c84ad00f612cc02d8e63010216640258447045a16bc0d5801e8097166422a82bd137a012c14e4081805602042238455057a1be436786d70db20e04041814b21c9020e1cc8353079a32040d7829c8103144c11686f90d9e1b643478363108d01ee011803f00a6014402f8061005a01e48888041095a445435c85510fda2924289822d08aa2bbc14e804b059e1b64401868f21ca210c32f838e80f301640158027094622349e588e308fa131c20f808924ca100c0764061a22e009c1298e6d00ba038202fc02304ea014202dc0151cc5014e0118053004e4402029ce612202008c0168051005641ec882888d27961d8c6d084551e0e09ac1284051a21a00fc0119119094621ac016804500a2154401580590f7a29243f688e30142115415e8513098e18242cc860709fe0cdc3fe922700f101460138e6d1e26005402f80fa808315446d1829b13a244543f38a6310c500b60168053223100b6011802d00ea01b40299130805b01440298023005a) (ReplayFast.packedGroup 6 0x4bc00690f5097a1e947ce4021802643bc02d9016801f00040098009001e3e6c877907700221c3400192270fbe007c876802721c2264c1cb808b097a124447290e6803f004c00c80010072144c00a88a30075003e0008013001200640078f85071600447d680bb000604947d487df07d23e72007c013001e0e2c84480130002298400dc7b9168e44da007c38b0032003c0a98014801f0004009802f03b64ab438687b9244e2d1c179800f1326068c1cb84bd09222394a02400f802643f2003c017002643940098007003e0e2c0048fa10002006c88b84b52221001e0099119000e008488791010012004c7d08001003200bc2a980310a26015487980250f7e398c22a800f103100c600480131f420064000802f121625d4879800f004a398a010c0132232002400c800116922ee400d8585222215b42318020800f004c0009119003241f400880030fbe001c01c801d0056144c88788a30e1643ca003c0130002001c88a82890175005e0098017006241f418a828b009500c6014801300ce01a403180311c0a04bc7194031802600649d38bff099a3b72014c0130032019c01880c91e29005e00c8017085600a4018c01300c639ba014c019085600a401680b6805301f42d88014802f004c0048019000200bc8728fa106a60a4401290f300361174252911680270184000802f007a011400c8013019201cc266925901de005c4ad803d0109004e01e800900023e34018909d0026256c22b908e802f00f40048f99002e3e32011c01924b200d433280f68037440401e802a801300fc01480230012011c0198eab23da0004130801b007a00bc02880ef062a010c23493b3011a11fa023c03f004600247318299005100fe0048029007e4464028800900320004879911108d209ac42d83690f0a144c3e98039222a2cd488b403f8012006c0148001062a2192014c0230012006c0288001005e00a401e801f01de00fc02b8265218100fe01e845680530024011801b022a0004017907d009200a41d0819b21ca0c0c000802f00a2008c0fa8009003621b400f4023804600040218013007d010e028800923320cac879403f8036002400f8023022a0004034802b007e41f488c8043030e443a021c00100320154227403f8046018419180448057013c880402380a2002400d8019000200f49b283030636439400f90f3002621b2004c019000200bc0048023000a00ac251844911c6111423e8019094618bc313808909d204dc0a888b0805700fc015802300e6014a015c001005e008c037803f01de002487f8009004601cc037805d02aa00aa01fc009004601cc037805d02aa0004017803d03ea43fc015ce6f18fe31ec78a910d000203ac22e870d00060e5c1288baf0e6e1f7c24984950982010c21a857d06ce10f2011c00900320004017802300fa032406985a90b461dd41b84023803600640158047093a008c2d4803f07c9008e00c8047094e006c0158121091e132420f85610046142a023c01b0056201c2b081210916132410a802b031a201a015c0090036011c24580b3098a18b4414816b0056002487f933700a701840224047a66e011401580090032128c03090fe805700ac4358047266e0112023c02b10d6006c000802f091613142468009008e02cc2ef8111016e0004009830500c24432023c02b100e21ac24584c9003600fe2b081210ec900de02c901a805700040048019005e1274255803700fa00ac0694037803212ac00d80b70922000400483970002004c9418001005e038a015c77507c9008e2c88214801300640118009002a16c499085630ac21bac20a4023822a07cc00a401b805600fc02f8045006e430c0608053023a006400080df013a42e400d82d90556210484e8013008e11743eb83ba8037017c01f90c3008a0004017803700a602740388209023a039c479801b097a0b84054884103924274056801308ba1cb401182ca80bf014c0008261006e0a5442c8785244609540088789051e4ab200dc07100360b844794053807e41f401b829500970074025400785d600040089115000e0c1c148922c80974464000910f22022d242a2840f222100de01f8001005600dc88c907d0022012c887910116922ee42a285132222118c3ce80528097012c015803f006e41f488c819500320d941a98e630532017c13a82fe80bf398c14c800118ca318400c90f300aa05843c4885b222100de015803f000200dc0198045215600c484e801308ba011c3eb870d08661a6c19c4037800200ac01f830d218500ae00c8037002e15c40154037807e017c0228075003201ac38c85b3195a12f49d1849100c200da035c0010022006403091231e2a4434033830501f643fa030c30d0001012e025806104520052030c03f0096017c022805b00ea006400090ef04c245540308f271d024d640ad8795072a451a030c00102f63c9a02fc019000200bc06480ae80b700640008017080a002c870839b21c5012e01f80570096430c0b98014809700fc02b805b0066012a02dc03f00ae46fc00a800122320984008811d23da47e408388ad08c60f6c8cc85450f0a3a7c11e91f70606191c924404b82e6012a02bd161211e00cc8724041830e43ca016c03d0ae200b201fc0291036001401f8019007a01d488c804104960a7c0e680ad00961bec5a040418082014612180148083))) (q (ReplayFast.packedGroup 4 0x487b83ed1cbd001600680070006004c00c8001005e00a40078045002200248918127030e43fc01a8023000a0282008c013221900260048001000e003c0228011001a00a4009801908a63204002845508ba4f2c87f400f801a00a4009801910d6128c87f8015001a001c0018013000213ec093822908ae061c01b4009802600247d6400d8006004c0008119003a00341d0907d221e05cc121802b062a0102006c0132231001e1d08003802e001c001800d00020064009807500da003c0ab802d21fd003600b80070032000c21580130012000400f90ef001a39bc7d6838b1822006a00fc017000e0064001842b00260024000802f003a008400f8f9f024a3e7413e8024803f000400c842b002600bc01381f500624ab480d801f221500c60008013005e07d495687b9004a406456490fc804b1c3491380130012000422e83971326206424884bd11ca030a010c0130032000401790e3202e397411a90e702a6438403290e8803f0e2c05340038026002400080031f3e438c83d8011255a1ee4007901b07162d1c885400f802601348864003801e0084001800d00ea0004009801902ae094c87f400d802640a2001c001002600348008011255a000c3c487df003e40941839371017500360098009003200040178075080a15c435d93a70736) (q (ReplayFast.packedGroup 1 0x54c093805921e1000600a8001000e003400182eb000a021409385fd2642144c2a288d9001a00140018127264215143bd801902a6001c17580850026) (ReplayFast.packedGroup 0 0x1d00060034002800b0026006400091032036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37623 : (runProg 6 (evenMask 217) (s37623,get4 s37623 0) p37623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h67 h74 h85 h115 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s37623 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,(R Z7398 u83 83),(R u1 Z4 1)⟩,⟨Z746,Z5259,(R Z7824 u54 54),Z746⟩,⟨(R u32 Z1638 32),(R Z6292 u61 61),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2428 112),Z6886,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z257,Z4733,(R (R Z7495 u83 83) u116 116),Z257⟩,⟨(R Z1041 u116 116),Z5453,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1899,(R (R Z6448 u61 61) u83 83),Z1899,Z1899⟩,⟨(R u119 Z2869 119),(R Z6991 u61 61),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z380,Z4914,(R (R (R Z7597 u37 37) u83 83) u99 99),Z380⟩,⟨(R (R Z1306 u81 81) u121 121),Z5768,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6632 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3264,(R Z7093 u123 123),Z3264,Z3264⟩⟩,⟨⟨(R Z587 u10 10),Z5100,(R (R Z7733 u37 37) u99 99),(R Z587 u10 10)⟩,⟨Z1466,Z6042,Z1466,Z1466⟩,⟨(R u48 Z2260 48),(R Z6788 u54 54),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3467,(R Z7305 u123 123),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R (R Z7417 u83 83) u116 116),(R u65 Z65 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5284,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z6324,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),Z6921,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z277,Z4762,(R Z7525 u116 116),Z277⟩,⟨Z1137,Z5566,Z1137,Z1137⟩,⟨Z1955,(R Z6540 u37 37),Z1955,Z1955⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7009 u37 37),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4957,(R (R Z7616 u83 83) u123 123),(R u65 Z447 65)⟩,⟨(R u74 Z1347 74),Z5833,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2158 u10 10),(R (R Z6682 u54 54) u123 123),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3325,(R Z7123 u54 54),Z3325,Z3325⟩⟩,⟨⟨Z632,Z5146,(R Z7752 u123 123),Z632⟩,⟨(R Z1516 u85 85),Z6090,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R (R Z2320 u37 37) u61 61),(R (R Z6809 u83 83) u99 99),(R (R Z2320 u37 37) u61 61),(R (R Z2320 u37 37) u61 61)⟩,⟨Z3519,(R (R Z7324 u37 37) u83 83),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3842,(R Z7448 u54 54),(R Z162 u3 3)⟩,⟨Z920,Z5352,Z920,Z920⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6372 u37 37),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2645,(R Z6941 u54 54),Z2645,Z2645⟩⟩,⟨⟨Z309,Z4799,(R (R Z7544 u37 37) u123 123),Z309⟩,⟨(R u119 Z1194 119),Z5659,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1995,(R Z6574 u99 99),Z1995,Z1995⟩,⟨Z3094,(R (R Z7030 u54 54) u61 61),Z3094,Z3094⟩⟩,⟨⟨(R u74 Z502 74),Z5036,(R Z7692 u54 54),(R u74 Z502 74)⟩,⟨Z1375,Z5871,Z1375,Z1375⟩,⟨(R u74 Z2182 74),(R Z6725 u116 116),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3378,(R Z7142 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z659,Z5178,(R (R Z7776 u99 99) u116 116),Z659⟩,⟨(R u96 Z1549 96),(R Z6136 u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2346,(R Z6839 u99 99),Z2346,Z2346⟩,⟨Z3579,(R Z7354 u37 37),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3864,(R Z7469 u54 54),(R u1 Z199 1)⟩,⟨Z992,Z5381,Z992,Z992⟩,⟨Z1826,(R (R Z6417 u37 37) u83 83),Z1826,Z1826⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6962 u83 83) u99 99),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R Z348 u67 67),Z4867,(R Z7578 u83 83),(R Z348 u67 67)⟩,⟨(R u96 Z1241 96),Z5707,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),(R Z6603 u37 37),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3182 u54 54) u61 61),Z7072,(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5069,(R (R Z7711 u37 37) u61 61),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),(R Z5994 u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2219,Z6765,Z2219,Z2219⟩,⟨Z3434,(R (R Z7161 u116 116) u123 123),Z3434,Z3434⟩⟩,⟨⟨(R u74 Z703 74),Z5211,(R Z7800 u37 37),(R u74 Z703 74)⟩,⟨(R u96 Z1599 96),(R Z6244 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R (R Z6858 u37 37) u54 54),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3642,(R Z7374 u37 37),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R Z7403 u37 37),(R u65 Z28 65)⟩,⟨Z761,Z5264,(R (R Z7832 u61 61) u123 123),Z761⟩,⟨(R u96 Z1644 96),Z6306,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),Z6891,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z261,Z4739,(R (R Z7500 u61 61) u83 83),Z261⟩,⟨(R u53 (R u21 Z1051 21) 53),Z5480,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6506,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2958,(R Z6995 u116 116),Z2958,Z2958⟩⟩,⟨⟨Z391,Z4923,(R (R Z7602 u83 83) u99 99),Z391⟩,⟨Z1322,Z5776,Z1322,Z1322⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6646 u123 123),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7099 u37 37) u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u74 Z593 74),Z5122,(R Z7738 u99 99),(R u74 Z593 74)⟩,⟨(R u21 Z1480 21),Z6058,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2274 112),Z6795,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3495,Z7310,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3764,(R (R Z7422 u61 61) u83 83),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5301,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,(R Z6332 u54 54),Z1723,Z1723⟩,⟨(R u112 Z2475 112),Z6925,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z287,Z4772,(R Z7530 u61 61),Z287⟩,⟨Z1141,Z5581,Z1141,Z1141⟩,⟨Z1959,(R Z6548 u116 116),Z1959,Z1959⟩,⟨Z3005,(R (R Z7014 u37 37) u123 123),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z486 74),Z5001,(R (R (R Z7621 u83 83) u116 116) u123 123),(R u74 Z486 74)⟩,⟨(R u74 Z1353 74),Z5841,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2165,(R Z6708 u61 61),Z2165,Z2165⟩,⟨Z3331,(R Z7128 u99 99),Z3331,Z3331⟩⟩,⟨⟨(R Z639 u9 9),Z5150,(R (R Z7758 u61 61) u116 116),(R Z639 u9 9)⟩,⟨(R u32 Z1521 32),Z6106,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2332,(R (R Z6813 u54 54) u83 83),Z2332,Z2332⟩,⟨Z3525,(R Z7329 u83 83),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z183,Z3849,(R (R Z7453 u37 37) u99 99),Z183⟩,⟨(R (R Z931 u81 81) u114 114),Z5360,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6384 u54 54),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6948,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z316,Z4815,Z7549,Z316⟩,⟨(R u32 Z1209 32),Z5669,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2017 119),(R (R Z6582 u54 54) u99 99),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z3103 u116 116) u123 123),Z7053,(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨(R u74 Z506 74),Z5052,(R (R Z7697 u37 37) u99 99),(R u74 Z506 74)⟩,⟨Z1385,Z5942,Z1385,Z1385⟩,⟨Z2193,Z6732,Z2193,Z2193⟩,⟨Z3390,(R (R Z7146 u37 37) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z665,Z5184,(R (R Z7781 u61 61) u99 99),Z665⟩,⟨(R u96 Z1559 96),Z6144,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),(R Z6843 u54 54),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3615,(R Z7360 u123 123),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3874,(R (R Z7474 u54 54) u116 116),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1002,Z5397,Z1002,Z1002⟩,⟨Z1834,(R Z6421 u83 83),Z1834,Z1834⟩,⟨(R u119 Z2821 119),(R (R Z6966 u54 54) u83 83),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z353,Z4875,(R (R Z7582 u83 83) u116 116),Z353⟩,⟨(R u96 Z1247 96),Z5733,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),(R (R Z6608 u37 37) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3191,(R Z7077 u54 54),Z3191,Z3191⟩⟩,⟨⟨Z541,Z5073,(R Z7716 u123 123),Z541⟩,⟨(R u32 Z1431 32),Z6004,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2238 u123 123),(R Z6771 u37 37),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3443,(R Z7170 u123 123),Z3443,Z3443⟩⟩,⟨⟨(R u74 Z714 74),Z5224,(R (R Z7805 u37 37) u116 116),(R u74 Z714 74)⟩,⟨(R u96 Z1603 96),(R Z6258 u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),(R Z6863 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3649,(R Z7378 u54 54),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3716,Z7408,(R u1 Z38 1)⟩,⟨Z768,Z5269,(R (R Z7840 u116 116) u123 123),Z768⟩,⟨(R u96 Z1648 96),Z6312,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R Z6895 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z265,Z4745,Z7515,Z265⟩,⟨(R u53 (R u21 Z1062 21) 53),Z5526,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨Z1924,(R Z6528 u123 123),Z1924,Z1924⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7000 u61 61),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z404,Z4930,(R (R (R Z7606 u37 37) u83 83) u116 116),Z404⟩,⟨Z1335,Z5785,Z1335,Z1335⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z6656 u54 54) u116 116),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7104 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u74 Z606 74),Z5137,(R (R Z7742 u37 37) u116 116),(R u74 Z606 74)⟩,⟨Z1502,(R Z6068 u99 99),Z1502,Z1502⟩,⟨(R u112 Z2281 112),Z6799,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3501,(R Z7314 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z152,Z3800,Z7437,Z152⟩,⟨Z894,Z5306,Z894,Z894⟩,⟨(R Z1734 u33 33),(R Z6344 u123 123),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2479 112),Z6932,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z294,Z4776,(R (R Z7534 u54 54) u99 99),Z294⟩,⟨(R Z1145 u85 85),Z5597,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1967,(R Z6561 u123 123),Z1967,Z1967⟩,⟨(R (R Z3020 u51 51) u57 57),Z7019,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z492 74),Z5015,(R (R (R Z7626 u54 54) u61 61) u83 83),(R u74 Z492 74)⟩,⟨Z1363,Z5857,Z1363,Z1363⟩,⟨Z2170,Z6716,Z2170,Z2170⟩,⟨Z3339,(R Z7132 u54 54),Z3339,Z3339⟩⟩,⟨⟨Z646,Z5155,(R Z7767 u61 61),Z646⟩,⟨(R u32 Z1531 32),Z6113,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,(R Z6830 u99 99),Z2338,Z2338⟩,⟨Z3542,(R Z7344 u99 99),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z187,Z3856,(R Z7458 u99 99),Z187⟩,⟨Z941,Z5369,Z941,Z941⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6398 u61 61),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2774,Z6952,Z2774,Z2774⟩⟩,⟨⟨(R Z323 u3 3),Z4848,(R Z7554 u116 116),(R Z323 u3 3)⟩,⟨(R u32 Z1216 32),Z5687,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2030,(R (R Z6594 u99 99) u123 123),Z2030,Z2030⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7059 u99 99),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u74 Z510 74),Z5059,(R Z7702 u99 99),(R u74 Z510 74)⟩,⟨(R (R Z1408 u83 83) u123 123),Z5966,(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨Z2203,(R Z6739 u99 99),Z2203,Z2203⟩,⟨Z3397,(R (R Z7151 u37 37) u61 61),Z3397,Z3397⟩⟩,⟨⟨Z669,Z5189,(R (R (R Z7786 u61 61) u99 99) u116 116),Z669⟩,⟨(R u32 Z1573 32),Z6160,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),(R Z6849 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3619,(R (R Z7364 u99 99) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3878,(R (R Z7482 u54 54) u61 61),(R u65 Z231 65)⟩,⟨Z1015,Z5406,Z1015,Z1015⟩,⟨Z1857,(R (R Z6428 u83 83) u116 116),Z1857,Z1857⟩,⟨(R u119 (R u115 Z2831 115) 119),Z6982,(R u119 (R u115 Z2831 115) 119),(R u119 (R u115 Z2831 115) 119)⟩⟩,⟨⟨Z359,Z4899,(R (R Z7588 u83 83) u99 99),Z359⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5744,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),(R Z6619 u37 37),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3208,Z7084,Z3208,Z3208⟩⟩,⟨⟨Z548,Z5081,(R (R Z7721 u116 116) u123 123),Z548⟩,⟨(R u96 Z1445 96),Z6018,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,Z6779,Z2242,Z2242⟩,⟨Z3451,(R Z7294 u83 83),Z3451,Z3451⟩⟩,⟨⟨Z735,Z5242,(R (R (R Z7810 u37 37) u54 54) u123 123),Z735⟩,⟨(R u96 Z1607 96),Z6268,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),(R (R Z6872 u116 116) u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3672,(R Z7385 u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3741,(R Z7413 u83 83),(R u1 Z45 1)⟩,⟨Z774,Z5273,(R (R Z7847 u54 54) u61 61),Z774⟩,⟨(R u96 Z1652 96),(R Z6318 u37 37),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),(R Z6900 u61 61),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z270,Z4756,(R Z7521 u61 61),Z270⟩,⟨(R u21 Z1101 21),Z5544,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1950 u54 54),(R Z6536 u99 99),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2985,(R (R Z7004 u54 54) u99 99),Z2985,Z2985⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4936,(R (R (R Z7611 u37 37) u61 61) u83 83),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1340,Z5813,Z1340,Z1340⟩,⟨Z2141,(R (R Z6668 u116 116) u123 123),Z2141,Z2141⟩,⟨Z3320,(R Z7119 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z622,Z5141,(R (R Z7747 u37 37) u61 61),Z622⟩,⟨Z1511,Z6074,Z1511,Z1511⟩,⟨Z2295,(R Z6804 u123 123),Z2295,Z2295⟩,⟨Z3509,(R Z7319 u61 61),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z158,Z3829,(R Z7444 u99 99),Z158⟩,⟨(R (R Z905 u17 17) u50 50),Z5322,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1749,Z6360,Z1749,Z1749⟩,⟨(R u112 Z2483 112),(R Z6937 u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z298,Z4789,(R Z7539 u37 37),Z298⟩,⟨(R u21 Z1159 21),Z5651,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1974,(R Z6566 u61 61),Z1974,Z1974⟩,⟨Z3054,(R Z7024 u116 116),Z3054,Z3054⟩⟩,⟨⟨(R u74 Z498 74),Z5028,(R Z7688 u99 99),(R u74 Z498 74)⟩,⟨Z1371,Z5862,Z1371,Z1371⟩,⟨(R u74 Z2178 74),Z6721,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3357,(R (R Z7137 u37 37) u99 99),Z3357,Z3357⟩⟩,⟨⟨Z652,Z5167,(R (R (R Z7771 u37 37) u54 54) u99 99),Z652⟩,⟨(R u32 Z1535 32),(R Z6120 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,(R Z6834 u54 54),Z2342,Z2342⟩,⟨Z3560,(R Z7348 u54 54),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3860,(R (R Z7462 u37 37) u116 116),(R Z191 u67 67)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5377,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1820,(R Z6409 u83 83),Z1820,Z1820⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6957 u123 123),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z335,Z4861,(R (R Z7560 u54 54) u61 61),Z335⟩,⟨(R u96 Z1229 96),Z5697,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),(R (R Z6598 u61 61) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3158,(R Z7067 u61 61),Z3158,Z3158⟩⟩,⟨⟨Z519,Z5064,(R (R Z7706 u37 37) u116 116),Z519⟩,⟨(R (R Z1412 u83 83) u123 123),Z5986,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨Z2208,(R Z6743 u54 54),Z2208,Z2208⟩,⟨Z3428,(R Z7156 u123 123),Z3428,Z3428⟩⟩,⟨⟨Z680,Z5198,(R (R Z7795 u61 61) u99 99),Z680⟩,⟨(R u32 Z1579 32),(R Z6168 u61 61),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R (R Z6854 u99 99) u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3635,(R (R Z7369 u61 61) u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z247,Z3882,(R Z7491 u83 83),Z247⟩,⟨(R (R Z1037 u83 83) u116 116),Z5416,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z6444 u83 83) u123 123),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2840,(R Z6986 u116 116),Z2840,Z2840⟩⟩,⟨⟨Z375,Z4906,(R (R Z7592 u54 54) u83 83),Z375⟩,⟨(R Z1301 u81 81),Z5751,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2076 112),(R (R Z6623 u37 37) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z3251 119),Z7088,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z562 u67 67),Z5088,(R (R Z7726 u54 54) u61 61),(R Z562 u67 67)⟩,⟨(R u96 Z1452 96),(R Z6026 u61 61),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),(R Z6784 u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3456,(R Z7299 u37 37),Z3456,Z3456⟩⟩,⟨⟨Z739,Z5250,(R (R (R Z7817 u37 37) u61 61) u123 123),Z739⟩,⟨(R u32 Z1629 32),Z6282,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),(R Z6881 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3684,(R (R Z7391 u54 54) u61 61),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3704,Z7400,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z747,Z5260,(R (R Z7825 u54 54) u123 123),Z747⟩,⟨(R u32 Z1640 32),(R Z6298 u83 83),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2429 112),Z6887,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z258,Z4734,(R (R Z7496 u54 54) u83 83),Z258⟩,⟨(R u21 Z1044 21),Z5455,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1901,Z6494,Z1901,Z1901⟩,⟨(R u119 Z2870 119),(R Z6992 u99 99),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z382,Z4915,(R (R Z7598 u83 83) u99 99),Z382⟩,⟨Z1307,Z5770,Z1307,Z1307⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6634 u54 54),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7094 u61 61),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z588 u10 10),Z5104,(R Z7734 u99 99),(R Z588 u10 10)⟩,⟨(R u21 Z1471 21),Z6046,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2261 48),Z6790,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3488,(R Z7306 u61 61),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3761,(R (R Z7418 u54 54) u83 83),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5287,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),(R Z6326 u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z6922,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z281,Z4763,(R Z7526 u54 54),Z281⟩,⟨Z1138,Z5573,Z1138,Z1138⟩,⟨Z1956,Z6542,Z1956,Z1956⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7010 u37 37) u116 116),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u65 Z449 65),Z4992,(R (R Z7617 u61 61) u83 83),(R u65 Z449 65)⟩,⟨(R u74 Z1349 74),Z5834,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2159 u10 10),(R (R Z6684 u54 54) u123 123),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3326,Z7125,Z3326,Z3326⟩⟩,⟨⟨Z633,Z5147,(R Z7753 u61 61),Z633⟩,⟨(R Z1517 u85 85),Z6092,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2326,(R (R Z6810 u37 37) u83 83),Z2326,Z2326⟩,⟨Z3521,(R Z7325 u83 83),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3843,Z7450,(R Z163 u3 3)⟩,⟨Z923,Z5353,Z923,Z923⟩,⟨(R Z1760 u97 97),(R Z6378 u116 116),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2646,(R Z6944 u123 123),Z2646,Z2646⟩⟩,⟨⟨Z310,Z4802,(R (R Z7545 u37 37) u61 61),Z310⟩,⟨(R (R Z1195 u83 83) u85 85),Z5660,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2001 u37 37) u55 55),(R Z6576 u99 99),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R (R Z3099 u116 116) u123 123),(R Z7034 u123 123),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩⟩,⟨⟨(R u74 Z503 74),Z5038,Z7694,(R u74 Z503 74)⟩,⟨Z1376,Z5879,Z1376,Z1376⟩,⟨Z2183,(R Z6726 u54 54),Z2183,Z2183⟩,⟨Z3384,(R (R Z7143 u99 99) u123 123),Z3384,Z3384⟩⟩,⟨⟨Z660,Z5179,(R (R Z7777 u54 54) u99 99),Z660⟩,⟨(R u96 Z1556 96),(R Z6138 u37 37),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2347,(R Z6840 u37 37),Z2347,Z2347⟩,⟨Z3591,Z7355,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3866,Z7471,(R u21 (R u1 Z200 1) 21)⟩,⟨Z993,Z5389,Z993,Z993⟩,⟨Z1828,(R (R Z6418 u37 37) u83 83),Z1828,Z1828⟩,⟨(R u119 (R u115 Z2818 115) 119),(R (R Z6963 u37 37) u83 83),(R u119 (R u115 Z2818 115) 119),(R u119 (R u115 Z2818 115) 119)⟩⟩,⟨⟨(R Z349 u67 67),Z4868,(R (R Z7579 u83 83) u99 99),(R Z349 u67 67)⟩,⟨(R u96 Z1242 96),Z5712,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),(R (R Z6605 u37 37) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3184 u54 54),(R Z7073 u99 99),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5070,(R Z7712 u116 116),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),(R Z5996 u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2228,(R Z6766 u83 83),Z2228,Z2228⟩,⟨Z3436,(R (R Z7162 u61 61) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u74 Z704 74),Z5213,(R (R Z7801 u37 37) u123 123),(R u74 Z704 74)⟩,⟨(R u96 Z1600 96),Z6250,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z6860 u37 37),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3644,(R (R Z7375 u37 37) u123 123),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3710,Z7404,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z762,Z5265,(R (R Z7834 u54 54) u116 116),Z762⟩,⟨(R u96 Z1645 96),Z6307,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),(R Z6892 u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z262,Z4741,Z7512,Z262⟩,⟨(R u53 (R u21 Z1052 21) 53),Z5488,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6510 u116 116),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2959,(R Z6996 u54 54),Z2959,Z2959⟩⟩,⟨⟨Z392,Z4926,(R (R (R Z7603 u83 83) u99 99) u123 123),Z392⟩,⟨Z1325,Z5777,Z1325,Z1325⟩,⟨(R Z2131 u97 97),(R Z6648 u123 123),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7100 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u74 Z594 74),Z5127,(R (R Z7739 u99 99) u123 123),(R u74 Z594 74)⟩,⟨(R u21 Z1483 21),Z6061,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2275 112),Z6796,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3496,(R Z7311 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3793,Z7434,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5303,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1727,Z6338,Z1727,Z1727⟩,⟨(R u112 Z2476 112),(R Z6926 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z289,Z4773,(R (R Z7531 u37 37) u99 99),Z289⟩,⟨(R Z1142 u85 85),Z5582,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1960,(R Z6550 u54 54),Z1960,Z1960⟩,⟨Z3006,(R (R Z7015 u37 37) u61 61),Z3006,Z3006⟩⟩,⟨⟨(R u74 Z488 74),Z5007,(R (R (R Z7622 u61 61) u83 83) u116 116),(R u74 Z488 74)⟩,⟨Z1355,Z5842,Z1355,Z1355⟩,⟨(R u74 Z2166 74),(R (R Z6712 u61 61) u123 123),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3333,(R Z7129 u37 37),Z3333,Z3333⟩⟩,⟨⟨(R Z640 u9 9),Z5151,(R Z7760 u54 54),(R Z640 u9 9)⟩,⟨(R u32 Z1522 32),Z6108,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2333,(R (R Z6816 u83 83) u123 123),Z2333,Z2333⟩,⟨Z3528,(R (R Z7330 u83 83) u123 123),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z184,Z3852,(R Z7454 u99 99),Z184⟩,⟨(R (R Z932 u81 81) u114 114),Z5362,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1770,Z6392,Z1770,Z1770⟩,⟨(R (R Z2650 u50 50) u51 51),Z6949,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z4816,(R Z7550 u123 123),Z320⟩,⟨(R u32 Z1210 32),Z5671,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,(R (R Z6584 u54 54) u99 99),Z2018,Z2018⟩,⟨Z3134,Z7054,Z3134,Z3134⟩⟩,⟨⟨(R u74 Z507 74),Z5053,(R Z7698 u99 99),(R u74 Z507 74)⟩,⟨Z1389,Z5954,Z1389,Z1389⟩,⟨Z2197,Z6733,Z2197,Z2197⟩,⟨Z3393,(R (R Z7147 u37 37) u54 54),Z3393,Z3393⟩⟩,⟨⟨Z666,Z5185,(R (R (R Z7782 u54 54) u99 99) u116 116),Z666⟩,⟨(R u96 Z1560 96),(R Z6146 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),(R Z6846 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3616,(R Z7361 u61 61),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3875,(R Z7476 u116 116),(R u65 Z221 65)⟩,⟨Z1005,Z5401,Z1005,Z1005⟩,⟨Z1837,(R Z6422 u83 83),Z1837,Z1837⟩,⟨(R u119 Z2822 119),(R Z6968 u83 83),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z354,Z4878,(R (R Z7583 u54 54) u83 83),Z354⟩,⟨Z1254,Z5740,Z1254,Z1254⟩,⟨(R u112 Z2064 112),(R (R Z6610 u37 37) u54 54),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3193,(R Z7080 u123 123),Z3193,Z3193⟩⟩,⟨⟨Z542,Z5077,(R Z7717 u61 61),Z542⟩,⟨(R u32 Z1432 32),(R Z6006 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z6773 u116 116),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3445,(R Z7171 u61 61),Z3445,Z3445⟩⟩,⟨⟨(R u74 Z715 74),Z5225,(R (R (R Z7806 u37 37) u116 116) u123 123),(R u74 Z715 74)⟩,⟨(R u96 Z1604 96),(R Z6260 u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R Z6864 u54 54),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3651,(R Z7381 u123 123),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3719,(R Z7409 u123 123),(R u1 Z39 1)⟩,⟨Z771,Z5270,(R (R Z7841 u61 61) u116 116),Z771⟩,⟨(R u96 Z1649 96),(R Z6314 u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),(R Z6896 u54 54),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z266,Z4749,(R Z7516 u116 116),Z266⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5529,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1937,(R Z6530 u61 61),Z1937,Z1937⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7001 u37 37) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z405,Z4931,(R (R (R Z7607 u37 37) u54 54) u83 83),Z405⟩,⟨(R u74 Z1336 74),Z5787,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2136,(R Z6664 u116 116),Z2136,Z2136⟩,⟨Z3317,(R (R Z7105 u83 83) u123 123),Z3317,Z3317⟩⟩,⟨⟨Z616,Z5138,(R (R Z7743 u37 37) u54 54),Z616⟩,⟨Z1504,(R Z6069 u37 37),Z1504,Z1504⟩,⟨(R u112 Z2285 112),(R Z6800 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3503,(R Z7315 u54 54),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z154,Z3823,(R Z7438 u116 116),Z154⟩,⟨Z895,Z5309,Z895,Z895⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6346 u61 61),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R Z6933 u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z295,Z4778,(R Z7536 u99 99),Z295⟩,⟨(R Z1146 u85 85),Z5603,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1969,(R Z6563 u123 123),Z1969,Z1969⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7020 u123 123),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z495 74),Z5017,(R (R Z7630 u83 83) u123 123),(R u74 Z495 74)⟩,⟨Z1368,Z5858,Z1368,Z1368⟩,⟨(R u74 Z2171 74),Z6717,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3341,Z7134,Z3341,Z3341⟩⟩,⟨⟨Z647,Z5157,(R (R Z7768 u61 61) u123 123),Z647⟩,⟨(R u32 Z1532 32),Z6114,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,(R Z6831 u37 37),Z2339,Z2339⟩,⟨Z3553,(R Z7345 u37 37),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3857,(R (R Z7459 u99 99) u123 123),(R Z188 u67 67)⟩,⟨(R (R Z958 u17 17) u51 51),Z5370,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6400 u61 61),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2775,(R Z6953 u116 116),Z2775,Z2775⟩⟩,⟨⟨(R Z326 u3 3),Z4854,(R (R Z7555 u116 116) u123 123),(R Z326 u3 3)⟩,⟨(R u32 Z1218 32),Z5692,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),(R (R Z6595 u99 99) u123 123),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3155 u117 117),(R Z7060 u37 37),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u74 Z511 74),Z5060,(R (R Z7703 u99 99) u123 123),(R u74 Z511 74)⟩,⟨(R Z1409 u123 123),Z5970,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2204,(R Z6740 u37 37),Z2204,Z2204⟩,⟨Z3399,(R Z7152 u116 116),Z3399,Z3399⟩⟩,⟨⟨Z670,Z5191,(R (R Z7788 u54 54) u99 99),Z670⟩,⟨(R u32 Z1575 32),(R Z6162 u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),(R (R Z6850 u99 99) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3620,(R (R Z7365 u54 54) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3879,(R Z7487 u61 61),(R u65 Z233 65)⟩,⟨Z1027,Z5409,Z1027,Z1027⟩,⟨Z1859,(R (R Z6432 u54 54) u83 83),Z1859,Z1859⟩,⟨(R u119 (R u115 Z2832 115) 119),(R Z6983 u99 99),(R u119 (R u115 Z2832 115) 119),(R u119 (R u115 Z2832 115) 119)⟩⟩,⟨⟨Z360,Z4900,(R (R Z7589 u37 37) u83 83),Z360⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5745,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),(R Z6620 u37 37),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3210,Z7085,Z3210,Z3210⟩⟩,⟨⟨Z557,Z5082,(R (R Z7722 u61 61) u116 116),Z557⟩,⟨(R u96 Z1446 96),Z6020,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),(R Z6780 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3452,Z7296,Z3452,Z3452⟩⟩,⟨⟨Z736,Z5247,(R (R (R Z7811 u37 37) u54 54) u61 61),Z736⟩,⟨(R u96 Z1608 96),(R Z6270 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),(R (R Z6873 u61 61) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3675,(R (R Z7386 u116 116) u123 123),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3756,(R (R Z7414 u83 83) u99 99),(R u65 Z62 65)⟩,⟨Z775,Z5274,(R (R (R Z7848 u54 54) u61 61) u123 123),Z775⟩,⟨(R u96 Z1653 96),(R Z6319 u37 37),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),Z6917,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z272,Z4757,(R Z7522 u99 99),Z272⟩,⟨(R u21 Z1103 21),Z5547,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1951,(R Z6537 u37 37),Z1951,Z1951⟩,⟨Z2988,(R Z7006 u99 99),Z2988,Z2988⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4940,(R (R Z7612 u83 83) u116 116),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u74 Z1341 74),Z5815,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2144,(R (R Z6670 u61 61) u116 116),Z2144,Z2144⟩,⟨Z3321,(R Z7120 u37 37),Z3321,Z3321⟩⟩,⟨⟨Z626,Z5143,(R Z7748 u116 116),Z626⟩,⟨(R Z1513 u85 85),Z6076,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2302,(R Z6805 u61 61),Z2302,Z2302⟩,⟨Z3510,(R Z7321 u83 83),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z159,Z3830,(R Z7445 u37 37),Z159⟩,⟨(R (R Z906 u17 17) u50 50),Z5330,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1751,Z6362,Z1751,Z1751⟩,⟨(R u112 Z2484 112),(R Z6938 u37 37),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z299,Z4791,(R (R Z7540 u37 37) u116 116),Z299⟩,⟨(R u21 Z1160 21),Z5653,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1976,(R Z6567 u61 61),Z1976,Z1976⟩,⟨Z3075,(R (R Z7025 u116 116) u123 123),Z3075,Z3075⟩⟩,⟨⟨(R u74 Z499 74),Z5029,(R Z7689 u37 37),(R u74 Z499 74)⟩,⟨Z1372,Z5865,Z1372,Z1372⟩,⟨Z2179,(R Z6722 u99 99),Z2179,Z2179⟩,⟨Z3359,(R Z7138 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z653,Z5168,(R (R Z7773 u37 37) u99 99),Z653⟩,⟨(R u96 Z1546 96),Z6126,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2343,Z6836,Z2343,Z2343⟩,⟨Z3561,(R Z7351 u123 123),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3861,(R Z7465 u37 37),(R Z192 u67 67)⟩,⟨Z989,Z5378,Z989,Z989⟩,⟨Z1821,(R Z6410 u83 83),Z1821,Z1821⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6958 u61 61),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z341,Z4862,(R Z7564 u123 123),Z341⟩,⟨(R u96 Z1232 96),Z5702,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),(R (R Z6600 u61 61) u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3179 u54 54) u61 61),Z7068,(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z522,Z5065,(R (R Z7707 u37 37) u54 54),Z522⟩,⟨(R u32 Z1414 32),Z5988,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2209,(R Z6746 u123 123),Z2209,Z2209⟩,⟨Z3430,(R Z7157 u61 61),Z3430,Z3430⟩⟩,⟨⟨(R Z694 u10 10),Z5202,(R (R (R Z7796 u61 61) u99 99) u123 123),(R Z694 u10 10)⟩,⟨(R u32 Z1580 32),Z6234,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R (R Z6855 u61 61) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3637,(R Z7370 u37 37),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z249,Z3884,(R (R Z7492 u83 83) u99 99),Z249⟩,⟨(R (R Z1038 u83 83) u116 116),Z5420,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z6445 u61 61) u83 83),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z6987 u54 54),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z377,Z4909,(R Z7594 u83 83),Z377⟩,⟨(R (R Z1302 u81 81) u121 121),Z5760,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2083,(R (R Z6624 u37 37) u123 123),Z2083,Z2083⟩,⟨(R u119 Z3252 119),(R Z7089 u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z563 u67 67),Z5091,(R Z7730 u123 123),(R Z563 u67 67)⟩,⟨(R u96 Z1456 96),Z6030,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),(R Z6785 u37 37),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3460,Z7300,Z3460,Z3460⟩⟩,⟨⟨Z740,Z5252,(R (R Z7818 u54 54) u116 116),Z740⟩,⟨(R u32 Z1632 32),Z6284,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2409 48),(R Z6882 u61 61),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3697,(R Z7395 u123 123),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3706,Z7401,(R u65 Z20 65)⟩,⟨Z748,Z5261,(R (R Z7826 u54 54) u61 61),Z748⟩,⟨(R u32 Z1642 32),(R Z6300 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),(R Z6888 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z259,Z4736,(R Z7498 u83 83),Z259⟩,⟨(R u21 Z1045 21),Z5459,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1906,(R Z6498 u99 99),Z1906,Z1906⟩,⟨(R Z2892 u116 116),(R Z6993 u37 37),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z385,Z4916,(R (R (R Z7599 u83 83) u99 99) u116 116),Z385⟩,⟨Z1312,Z5772,Z1312,Z1312⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6636 u54 54),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7097 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z590,Z5110,(R (R Z7735 u99 99) u116 116),Z590⟩,⟨Z1472,Z6048,Z1472,Z1472⟩,⟨(R u112 Z2269 112),(R Z6792 u61 61),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3489,(R Z7307 u83 83),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R Z7420 u83 83),(R u65 Z67 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5292,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),(R Z6328 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),(R Z6923 u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z282,Z4769,Z7528,Z282⟩,⟨Z1139,Z5574,Z1139,Z1139⟩,⟨Z1957,Z6544,Z1957,Z1957⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7011 u37 37) u54 54),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4994,(R (R (R Z7618 u54 54) u83 83) u116 116),(R u65 Z450 65)⟩,⟨(R u74 Z1350 74),Z5836,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2162 u10 10),(R (R Z6686 u54 54) u61 61),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3327,(R Z7126 u123 123),Z3327,Z3327⟩⟩,⟨⟨Z634,Z5148,(R (R Z7754 u54 54) u116 116),Z634⟩,⟨(R Z1518 u85 85),(R Z6094 u123 123),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2327,(R Z6811 u83 83),Z2327,Z2327⟩,⟨Z3522,(R (R Z7326 u83 83) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3847,(R Z7451 u123 123),(R Z164 u3 3)⟩,⟨Z926,Z5357,Z926,Z926⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6379 u116 116),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2647,(R Z6945 u61 61),Z2647,Z2647⟩⟩,⟨⟨Z314,Z4805,(R Z7546 u116 116),Z314⟩,⟨(R u32 Z1203 32),Z5666,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2006 119),(R (R Z6578 u99 99) u116 116),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z3100 u116 116) u123 123),(R Z7035 u61 61),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R u74 Z504 74),Z5040,(R Z7695 u123 123),(R u74 Z504 74)⟩,⟨Z1378,(R Z5923 u37 37),Z1378,Z1378⟩,⟨Z2189,(R Z6729 u123 123),Z2189,Z2189⟩,⟨Z3385,(R (R Z7144 u61 61) u99 99),Z3385,Z3385⟩⟩,⟨⟨Z663,Z5181,(R Z7779 u99 99),Z663⟩,⟨(R u96 Z1557 96),(R Z6140 u37 37),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z6841,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3613,(R Z7356 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3868,(R Z7472 u123 123),(R u1 Z205 1)⟩,⟨Z995,Z5393,Z995,Z995⟩,⟨Z1831,(R (R Z6419 u37 37) u83 83),Z1831,Z1831⟩,⟨(R u119 (R u115 Z2819 115) 119),(R Z6964 u83 83),(R u119 (R u115 Z2819 115) 119),(R u119 (R u115 Z2819 115) 119)⟩⟩,⟨⟨(R Z351 u67 67),Z4870,(R (R Z7580 u37 37) u83 83),(R Z351 u67 67)⟩,⟨(R u96 Z1244 96),Z5720,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),(R (R Z6606 u37 37) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3189,Z7075,Z3189,Z3189⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5071,(R Z7713 u54 54),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),(R Z5998 u37 37),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2236 u99 99) u123 123),Z6769,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3437,(R (R Z7165 u54 54) u123 123),Z3437,Z3437⟩⟩,⟨⟨Z705,Z5216,(R (R Z7802 u37 37) u61 61),Z705⟩,⟨(R u96 Z1601 96),Z6252,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),(R (R Z6861 u37 37) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3645,(R (R Z7376 u37 37) u61 61),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3713,(R Z7405 u116 116),Z35⟩,⟨Z763,Z5266,(R (R (R Z7835 u54 54) u116 116) u123 123),Z763⟩,⟨(R u96 Z1646 96),Z6308,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),(R Z6893 u37 37),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z263,Z4742,(R Z7513 u99 99),Z263⟩,⟨(R u53 (R u21 Z1057 21) 53),Z5505,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6512 u116 116),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2965,Z6998,Z2965,Z2965⟩⟩,⟨⟨Z401,Z4927,(R (R (R Z7604 u61 61) u83 83) u99 99),Z401⟩,⟨Z1329,Z5778,Z1329,Z1329⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6650 u61 61),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7101 u83 83) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u74 Z595 74),Z5132,(R (R Z7740 u61 61) u99 99),(R u74 Z595 74)⟩,⟨(R Z1489 u61 61),Z6062,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2279 112),(R Z6797 u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3498,(R Z7312 u37 37),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R Z7435 u99 99),(R u65 Z71 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5304,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1730,Z6340,Z1730,Z1730⟩,⟨(R u112 Z2477 112),(R Z6930 u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z292,Z4774,(R Z7532 u99 99),Z292⟩,⟨(R Z1143 u85 85),Z5583,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1962,(R Z6552 u54 54),Z1962,Z1962⟩,⟨Z3009,(R Z7016 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z489 74),Z5013,(R (R Z7624 u54 54) u83 83),(R u74 Z489 74)⟩,⟨Z1360,Z5848,Z1360,Z1360⟩,⟨Z2167,Z6713,Z2167,Z2167⟩,⟨Z3335,Z7130,Z3335,Z3335⟩⟩,⟨⟨(R Z643 u9 9),Z5152,(R (R Z7761 u54 54) u123 123),(R Z643 u9 9)⟩,⟨(R u32 Z1523 32),Z6110,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2335,(R (R Z6817 u61 61) u83 83),Z2335,Z2335⟩,⟨Z3531,(R (R Z7331 u61 61) u83 83),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z185,Z3854,(R (R Z7455 u99 99) u116 116),Z185⟩,⟨(R (R Z933 u81 81) u114 114),Z5363,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6395 u123 123),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6950 u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z321 u3 3),Z4821,(R Z7551 u61 61),(R Z321 u3 3)⟩,⟨(R u32 Z1212 32),Z5674,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2019 119),(R Z6592 u99 99),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3141,Z7057,Z3141,Z3141⟩⟩,⟨⟨(R u74 Z508 74),Z5055,(R (R Z7699 u99 99) u116 116),(R u74 Z508 74)⟩,⟨Z1398,Z5956,Z1398,Z1398⟩,⟨Z2200,Z6734,Z2200,Z2200⟩,⟨Z3394,(R Z7149 u37 37),Z3394,Z3394⟩⟩,⟨⟨Z667,Z5186,(R (R Z7784 u99 99) u116 116),Z667⟩,⟨(R u96 Z1561 96),(R Z6150 u54 54),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),(R Z6847 u61 61),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3617,(R (R Z7362 u37 37) u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3876,(R (R Z7478 u61 61) u116 116),(R u65 Z225 65)⟩,⟨Z1008,Z5404,Z1008,Z1008⟩,⟨Z1839,(R Z6423 u83 83),Z1839,Z1839⟩,⟨(R u119 Z2823 119),(R (R Z6969 u83 83) u123 123),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z356,Z4885,(R Z7585 u83 83),Z356⟩,⟨Z1255,Z5742,Z1255,Z1255⟩,⟨(R u112 Z2065 112),(R (R Z6612 u37 37) u54 54),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3206,(R Z7081 u61 61),Z3206,Z3206⟩⟩,⟨⟨Z544,Z5078,(R (R Z7718 u54 54) u116 116),Z544⟩,⟨(R u96 Z1440 96),(R Z6008 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z6777 u123 123),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3446,(R (R Z7172 u61 61) u123 123),Z3446,Z3446⟩⟩,⟨⟨Z721,Z5229,(R (R (R Z7807 u37 37) u61 61) u116 116),Z721⟩,⟨(R u96 Z1605 96),(R Z6262 u37 37),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,(R Z6867 u123 123),Z2401,Z2401⟩,⟨Z3653,(R Z7382 u61 61),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3733,(R Z7410 u61 61),(R u1 Z41 1)⟩,⟨Z772,Z5271,(R (R (R Z7842 u61 61) u116 116) u123 123),Z772⟩,⟨(R u96 Z1650 96),(R Z6316 u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),Z6898,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z267,Z4751,(R Z7517 u54 54),Z267⟩,⟨Z1095,Z5537,Z1095,Z1095⟩,⟨Z1942,(R Z6532 u61 61),Z1942,Z1942⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7002 u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4932,(R (R Z7609 u37 37) u83 83),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1337,Z5801,Z1337,Z1337⟩,⟨Z2138,(R (R Z6665 u116 116) u123 123),Z2138,Z2138⟩,⟨Z3318,(R (R Z7106 u61 61) u83 83),Z3318,Z3318⟩⟩,⟨⟨Z618,Z5139,(R Z7745 u37 37),Z618⟩,⟨Z1505,(R Z6070 u37 37),Z1505,Z1505⟩,⟨(R u112 Z2286 112),(R Z6801 u54 54),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3505,Z7317,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z156,Z3827,(R Z7442 u123 123),Z156⟩,⟨Z897,Z5311,Z897,Z897⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6348 u61 61),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),Z6935,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z296,Z4779,(R (R Z7537 u99 99) u123 123),Z296⟩,⟨Z1147,Z5624,Z1147,Z1147⟩,⟨Z1971,(R Z6564 u123 123),Z1971,Z1971⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7021 u61 61),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z496 74),Z5019,(R (R Z7631 u61 61) u83 83),(R u74 Z496 74)⟩,⟨Z1369,Z5859,Z1369,Z1369⟩,⟨(R u74 Z2172 74),(R Z6718 u83 83),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3351,(R Z7135 u123 123),Z3351,Z3351⟩⟩,⟨⟨Z650,Z5160,(R (R Z7769 u37 37) u99 99),Z650⟩,⟨(R u32 Z1533 32),Z6115,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,Z6832,Z2340,Z2340⟩,⟨Z3555,Z7346,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3858,(R (R Z7460 u61 61) u99 99),(R Z189 u67 67)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5374,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,(R Z6406 u83 83),Z1818,Z1818⟩,⟨Z2776,(R Z6954 u54 54),Z2776,Z2776⟩⟩,⟨⟨Z328,Z4859,(R (R Z7556 u61 61) u116 116),Z328⟩,⟨(R u32 Z1219 32),Z5694,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),(R (R Z6596 u99 99) u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7061,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z512,Z5061,(R (R Z7704 u61 61) u99 99),Z512⟩,⟨(R (R Z1410 u83 83) u123 123),Z5972,(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨Z2205,Z6741,Z2205,Z2205⟩,⟨Z3424,(R Z7153 u54 54),Z3424,Z3424⟩⟩,⟨⟨Z671,Z5193,(R (R (R Z7789 u54 54) u99 99) u123 123),Z671⟩,⟨(R u32 Z1576 32),(R Z6164 u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),(R (R Z6851 u54 54) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3632,(R Z7367 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3880,(R (R Z7488 u61 61) u123 123),(R u65 Z238 65)⟩,⟨Z1029,Z5413,Z1029,Z1029⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6440 u83 83),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u119 Z2833 119),(R Z6984 u37 37),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z366,Z4902,(R Z7590 u83 83),Z366⟩,⟨Z1281,Z5746,Z1281,Z1281⟩,⟨(R u112 Z2073 112),(R (R Z6621 u37 37) u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3211,(R Z7086 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R Z559 u67 67),Z5083,(R Z7724 u54 54),(R Z559 u67 67)⟩,⟨(R u96 Z1450 96),(R Z6022 u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),Z6782,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3454,Z7297,Z3454,Z3454⟩⟩,⟨⟨Z737,Z5248,(R (R Z7815 u37 37) u123 123),Z737⟩,⟨Z1624,(R Z6272 u116 116),Z1624,Z1624⟩,⟨(R u48 Z2405 48),(R (R Z6876 u54 54) u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3677,(R (R Z7387 u61 61) u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3758,(R (R Z7415 u37 37) u83 83),(R u74 (R u65 Z63 65) 74)⟩,⟨Z777,Z5279,(R (R Z7852 u61 61) u123 123),Z777⟩,⟨(R u96 Z1654 96),(R Z6320 u37 37),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),Z6918,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z275,Z4758,(R Z7523 u37 37),Z275⟩,⟨(R Z1121 u54 54),Z5548,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1953,(R Z6538 u37 37),Z1953,Z1953⟩,⟨Z2991,(R (R Z7007 u99 99) u123 123),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z443 65),Z4942,(R (R Z7613 u54 54) u83 83),(R u65 Z443 65)⟩,⟨Z1342,Z5816,Z1342,Z1342⟩,⟨Z2150,(R (R Z6672 u61 61) u116 116),Z2150,Z2150⟩,⟨Z3322,Z7121,Z3322,Z3322⟩⟩,⟨⟨Z627,Z5144,(R Z7749 u54 54),Z627⟩,⟨(R Z1514 u85 85),(R Z6078 u116 116),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2308,(R Z6807 u83 83),Z2308,Z2308⟩,⟨Z3512,(R Z7322 u83 83),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z160,Z3831,Z7446,Z160⟩,⟨(R (R Z907 u17 17) u50 50),Z5336,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1753,(R Z6366 u99 99),Z1753,Z1753⟩,⟨(R u112 Z2485 112),Z6939,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z300,Z4793,(R (R Z7541 u37 37) u54 54),Z300⟩,⟨(R Z1173 u55 55),Z5657,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1977,(R (R Z6570 u37 37) u99 99),Z1977,Z1977⟩,⟨Z3077,(R (R Z7026 u61 61) u116 116),Z3077,Z3077⟩⟩,⟨⟨(R u74 Z500 74),Z5030,Z7690,(R u74 Z500 74)⟩,⟨Z1373,Z5867,Z1373,Z1373⟩,⟨(R u74 Z2180 74),(R Z6723 u37 37),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3372,(R (R Z7139 u99 99) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z654,Z5173,(R (R (R Z7774 u37 37) u99 99) u123 123),Z654⟩,⟨(R u96 Z1547 96),Z6130,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2344,(R Z6837 u123 123),Z2344,Z2344⟩,⟨Z3564,(R Z7352 u61 61),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z194,Z3862,(R (R Z7466 u37 37) u123 123),Z194⟩,⟨Z990,Z5379,Z990,Z990⟩,⟨Z1822,(R (R Z6414 u83 83) u99 99),Z1822,Z1822⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6960 u83 83),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z346,Z4864,(R Z7565 u61 61),Z346⟩,⟨(R u96 Z1235 96),Z5704,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),(R Z6601 u37 37),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3180 u54 54) u61 61),(R Z7069 u83 83),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z531,Z5067,(R Z7709 u37 37),Z531⟩,⟨(R u32 Z1419 32),Z5990,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2212,(R Z6747 u61 61),Z2212,Z2212⟩,⟨Z3432,(R (R Z7158 u54 54) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z697 u10 10),Z5203,(R (R Z7797 u37 37) u116 116),(R Z697 u10 10)⟩,⟨(R u32 Z1581 32),Z6238,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R Z6856 u37 37),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3639,(R (R Z7371 u37 37) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z251,Z3885,(R (R Z7493 u37 37) u83 83),Z251⟩,⟨(R (R Z1039 u83 83) u116 116),Z5426,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R Z6446 u61 61) u83 83),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R Z2865 u55 55),Z6989,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z378,Z4910,(R (R Z7595 u83 83) u123 123),Z378⟩,⟨(R (R Z1304 u81 81) u121 121),Z5761,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2084,(R (R Z6626 u37 37) u61 61),Z2084,Z2084⟩,⟨(R u119 Z3257 119),(R Z7090 u54 54),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R Z564 u67 67),Z5094,(R Z7731 u61 61),(R Z564 u67 67)⟩,⟨(R u96 Z1457 96),Z6038,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z6786,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3462,(R Z7301 u116 116),Z3462,Z3462⟩⟩,⟨⟨Z741,Z5256,(R (R Z7821 u116 116) u123 123),Z741⟩,⟨(R u32 Z1633 32),(R Z6286 u123 123),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),(R (R Z6883 u61 61) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3699,(R Z7396 u61 61),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R Z7402 u99 99),(R u65 Z21 65)⟩,⟨Z749,Z5263,(R Z7831 u61 61),Z749⟩,⟨(R u96 Z1643 96),Z6305,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),Z6890,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z260,Z4737,(R (R Z7499 u83 83) u123 123),Z260⟩,⟨(R u53 (R u21 Z1046 21) 53),Z5473,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z1912,(R Z6502 u37 37),Z1912,Z1912⟩,⟨Z2946,Z6994,Z2946,Z2946⟩⟩,⟨⟨Z386,Z4921,(R (R (R Z7600 u54 54) u83 83) u99 99),Z386⟩,⟨Z1316,Z5775,Z1316,Z1316⟩,⟨Z2110,Z6644,Z2110,Z2110⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7098 u83 83) u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z591 u10 10),Z5116,(R (R Z7736 u54 54) u99 99),(R Z591 u10 10)⟩,⟨(R u21 Z1474 21),(R Z6050 u83 83),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2273 112),(R Z6793 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3493,Z7309,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R (R Z7421 u83 83) u123 123),(R u65 Z68 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5293,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,(R Z6330 u54 54),Z1712,Z1712⟩,⟨(R u112 Z2474 112),(R Z6924 u37 37),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z283,Z4770,(R Z7529 u123 123),Z283⟩,⟨Z1140,Z5576,Z1140,Z1140⟩,⟨Z1958,(R Z6546 u116 116),Z1958,Z1958⟩,⟨(R Z2998 u114 114),(R Z7013 u37 37),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u65 Z452 65),Z5000,(R (R Z7620 u83 83) u116 116),(R u65 Z452 65)⟩,⟨(R u74 Z1352 74),Z5839,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2164,(R Z6706 u61 61),Z2164,Z2164⟩,⟨Z3328,(R Z7127 u61 61),Z3328,Z3328⟩⟩,⟨⟨Z638,Z5149,(R (R Z7757 u116 116) u123 123),Z638⟩,⟨(R u32 Z1520 32),(R Z6098 u61 61),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2329,(R (R Z6812 u83 83) u116 116),Z2329,Z2329⟩,⟨Z3524,(R (R Z7327 u54 54) u83 83),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3848,(R Z7452 u61 61),(R Z165 u3 3)⟩,⟨(R Z930 u81 81),Z5359,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6380 u116 116),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2648,(R Z6946 u83 83),Z2648,Z2648⟩⟩,⟨⟨Z315,Z4807,(R Z7547 u54 54),Z315⟩,⟨(R u32 Z1206 32),Z5668,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2007,(R (R Z6580 u99 99) u116 116),Z2007,Z2007⟩,⟨(R Z3101 u123 123),(R (R Z7036 u61 61) u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R u74 Z505 74),Z5043,(R Z7696 u61 61),(R u74 Z505 74)⟩,⟨Z1380,(R Z5934 u54 54),Z1380,Z1380⟩,⟨Z2191,(R Z6730 u61 61),Z2191,Z2191⟩,⟨Z3388,(R Z7145 u37 37),Z3388,Z3388⟩⟩,⟨⟨Z664,Z5183,(R (R Z7780 u99 99) u123 123),Z664⟩,⟨(R u96 Z1558 96),Z6142,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),(R Z6842 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3614,(R Z7357 u54 54),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3873,(R Z7473 u61 61),(R u21 (R u1 Z206 1) 21)⟩,⟨Z999,Z5395,Z999,Z999⟩,⟨Z1832,(R (R Z6420 u37 37) u83 83),Z1832,Z1832⟩,⟨(R u119 (R u115 Z2820 115) 119),(R (R Z6965 u83 83) u116 116),(R u119 (R u115 Z2820 115) 119),(R u119 (R u115 Z2820 115) 119)⟩⟩,⟨⟨(R Z352 u67 67),Z4873,(R Z7581 u83 83),(R Z352 u67 67)⟩,⟨(R u96 Z1245 96),Z5727,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),(R (R Z6607 u37 37) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3190,(R Z7076 u116 116),Z3190,Z3190⟩⟩,⟨⟨Z539,Z5072,Z7715,Z539⟩,⟨(R u32 Z1430 32),Z6002,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2237 u99 99),(R Z6770 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3439,(R (R Z7166 u54 54) u61 61),Z3439,Z3439⟩⟩,⟨⟨Z706,Z5217,(R (R (R Z7803 u37 37) u54 54) u116 116),Z706⟩,⟨(R u96 Z1602 96),Z6254,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),(R (R Z6862 u37 37) u61 61),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3647,(R Z7377 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3715,(R Z7406 u54 54),(R u1 Z36 1)⟩,⟨Z765,Z5267,(R (R (R Z7836 u54 54) u61 61) u116 116),Z765⟩,⟨(R u96 Z1647 96),Z6310,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),Z6894,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z264,Z4743,(R Z7514 u37 37),Z264⟩,⟨(R u53 (R u21 Z1058 21) 53),Z5507,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6526 u123 123),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6999 u123 123),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z403,Z4929,(R (R Z7605 u37 37) u83 83),Z403⟩,⟨(R Z1333 u10 10),Z5784,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6652 u61 61),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7102 u54 54) u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u74 Z605 74),Z5133,(R Z7741 u37 37),(R u74 Z605 74)⟩,⟨Z1499,(R Z6066 u99 99),Z1499,Z1499⟩,⟨(R u112 Z2280 112),(R Z6798 u37 37),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3500,Z7313,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R Z7436 u37 37),Z141⟩,⟨Z883,Z5305,Z883,Z883⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6342 u123 123),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R Z6931 u61 61),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z293,Z4775,(R (R Z7533 u99 99) u116 116),Z293⟩,⟨(R Z1144 u85 85),Z5585,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1966,Z6560,Z1966,Z1966⟩,⟨Z3018,(R Z7017 u54 54),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z491 74),Z5014,(R (R (R Z7625 u54 54) u83 83) u123 123),(R u74 Z491 74)⟩,⟨Z1362,Z5849,Z1362,Z1362⟩,⟨(R u74 Z2169 74),Z6715,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3337,(R Z7131 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z644 u9 9),Z5153,(R (R Z7762 u54 54) u61 61),(R Z644 u9 9)⟩,⟨(R u32 Z1530 32),Z6112,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2337,Z6829,Z2337,Z2337⟩,⟨Z3536,Z7343,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z186,Z3855,(R (R Z7456 u54 54) u99 99),Z186⟩,⟨(R (R Z934 u81 81) u114 114),Z5368,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6396 u123 123),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6951 u37 37),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z322 u3 3),Z4843,(R (R Z7552 u54 54) u116 116),(R Z322 u3 3)⟩,⟨(R u32 Z1215 32),Z5679,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2025 u99 99),(R (R Z6593 u99 99) u123 123),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7058,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u74 Z509 74),Z5058,(R (R Z7700 u54 54) u99 99),(R u74 Z509 74)⟩,⟨(R Z1407 u83 83),Z5958,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2202,Z6737,Z2202,Z2202⟩,⟨Z3395,(R (R Z7150 u37 37) u123 123),Z3395,Z3395⟩⟩,⟨⟨Z668,Z5188,(R (R (R Z7785 u99 99) u116 116) u123 123),Z668⟩,⟨Z1572,(R Z6152 u54 54),Z1572,Z1572⟩,⟨(R u48 Z2360 48),(R (R Z6848 u37 37) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3618,(R Z7363 u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3877,(R (R Z7481 u54 54) u123 123),(R u65 Z227 65)⟩,⟨Z1009,Z5405,Z1009,Z1009⟩,⟨Z1843,(R Z6424 u83 83),Z1843,Z1843⟩,⟨(R u119 (R u115 Z2830 115) 119),(R (R Z6970 u61 61) u83 83),(R u119 (R u115 Z2830 115) 119),(R u119 (R u115 Z2830 115) 119)⟩⟩,⟨⟨Z357,Z4889,(R (R Z7587 u61 61) u83 83),Z357⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5743,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R Z6618 u37 37),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3207,(R Z7082 u83 83),Z3207,Z3207⟩⟩,⟨⟨Z545,Z5080,(R Z7720 u116 116),Z545⟩,⟨(R u96 Z1444 96),(R Z6012 u54 54),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z6778 u61 61),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3447,Z7293,Z3447,Z3447⟩⟩,⟨⟨Z724,Z5230,(R (R Z7809 u37 37) u54 54),Z724⟩,⟨(R u96 Z1606 96),Z6266,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R Z6868 u61 61),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3658,(R (R Z7383 u54 54) u116 116),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3735,(R Z7412 u83 83),(R u1 Z42 1)⟩,⟨Z773,Z5272,(R (R Z7846 u54 54) u123 123),Z773⟩,⟨(R u96 Z1651 96),(R Z6317 u37 37),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R Z6899 u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z268,Z4752,(R Z7520 u123 123),Z268⟩,⟨(R u21 Z1100 21),Z5543,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z6534 u99 99),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2984,(R (R Z7003 u99 99) u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4935,(R (R (R Z7610 u37 37) u83 83) u123 123),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1339 74),Z5804,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2139,(R (R Z6667 u116 116) u123 123),Z2139,Z2139⟩,⟨Z3319,Z7118,Z3319,Z3319⟩⟩,⟨⟨Z621,Z5140,(R (R Z7746 u37 37) u123 123),Z621⟩,⟨Z1508,(R Z6071 u37 37),Z1508,Z1508⟩,⟨(R u112 Z2287 112),Z6803,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3506,(R Z7318 u123 123),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z157,Z3828,(R Z7443 u61 61),Z157⟩,⟨Z900,Z5317,Z900,Z900⟩,⟨(R (R Z1737 u33 33) u50 50),Z6358,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),Z6936,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z297,Z4785,(R (R Z7538 u61 61) u99 99),Z297⟩,⟨Z1148,Z5649,Z1148,Z1148⟩,⟨Z1972,(R Z6565 u61 61),Z1972,Z1972⟩,⟨Z3052,(R (R Z7022 u54 54) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z497 74),Z5023,(R (R (R Z7632 u61 61) u83 83) u123 123),(R u74 Z497 74)⟩,⟨Z1370,Z5861,Z1370,Z1370⟩,⟨(R u74 Z2177 74),Z6720,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3352,(R Z7136 u61 61),Z3352,Z3352⟩⟩,⟨⟨Z651,Z5164,(R (R (R Z7770 u37 37) u99 99) u116 116),Z651⟩,⟨(R u32 Z1534 32),(R Z6118 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,(R Z6833 u116 116),Z2341,Z2341⟩,⟨Z3559,(R Z7347 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3859,(R Z7461 u37 37),(R Z190 u67 67)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5376,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1819,(R Z6408 u83 83),Z1819,Z1819⟩,⟨Z2780,Z6956,Z2780,Z2780⟩⟩,⟨⟨Z330,Z4860,(R (R Z7559 u54 54) u123 123),Z330⟩,⟨(R u32 Z1221 32),Z5695,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),(R (R Z6597 u61 61) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7066 u123 123),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z518,Z5062,(R Z7705 u37 37),Z518⟩,⟨(R (R Z1411 u83 83) u123 123),Z5974,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2206,(R Z6742 u116 116),Z2206,Z2206⟩,⟨Z3427,Z7155,Z3427,Z3427⟩⟩,⟨⟨Z679,Z5196,(R (R (R Z7790 u54 54) u61 61) u99 99),Z679⟩,⟨(R u32 Z1578 32),(R Z6166 u61 61),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z6853 u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3633,(R (R Z7368 u99 99) u123 123),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3881,(R Z7490 u83 83),(R Z244 u85 85)⟩,⟨(R Z1036 u83 83),Z5414,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z1866 u99 99),(R (R Z6442 u83 83) u123 123),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6985,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z374,Z4904,(R (R Z7591 u83 83) u116 116),Z374⟩,⟨Z1286,Z5749,Z1286,Z1286⟩,⟨(R u112 Z2074 112),(R (R Z6622 u37 37) u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7087 u37 37),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨(R Z560 u67 67),Z5086,(R (R Z7725 u54 54) u123 123),(R Z560 u67 67)⟩,⟨(R u96 Z1451 96),(R Z6024 u123 123),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6783,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3455,(R Z7298 u99 99),Z3455,Z3455⟩⟩,⟨⟨Z738,Z5249,(R (R Z7816 u37 37) u61 61),Z738⟩,⟨(R u32 Z1628 32),(R Z6274 u54 54),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),(R (R Z6877 u54 54) u61 61),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3680,(R (R Z7390 u54 54) u123 123),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3759,(R Z7416 u83 83),(R u65 Z64 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5280,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z6322,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),(R Z6919 u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z276,Z4760,Z7524,Z276⟩,⟨Z1134,Z5561,Z1134,Z1134⟩,⟨Z1954,(R Z6539 u37 37),Z1954,Z1954⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7008 u61 61) u99 99),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u65 Z446 65),Z4946,(R Z7615 u83 83),(R u65 Z446 65)⟩,⟨(R u74 Z1343 74),Z5819,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2153,(R Z6680 u54 54),Z2153,Z2153⟩,⟨Z3323,(R Z7122 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z628,Z5145,Z7751,Z628⟩,⟨Z1515,(R Z6084 u54 54),Z1515,Z1515⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z6808 u83 83),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3514,(R (R Z7323 u83 83) u99 99),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z161,Z3832,(R Z7447 u116 116),Z161⟩,⟨(R (R Z908 u17 17) u50 50),Z5337,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1756,(R Z6370 u37 37),Z1756,Z1756⟩,⟨(R u112 Z2487 112),(R Z6940 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z308,Z4797,(R Z7543 u37 37),Z308⟩,⟨(R u119 Z1184 119),Z5658,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1984,(R (R Z6572 u37 37) u99 99),Z1984,Z1984⟩,⟨Z3078,(R (R Z7029 u54 54) u123 123),Z3078,Z3078⟩⟩,⟨⟨(R u74 Z501 74),Z5032,(R Z7691 u116 116),(R u74 Z501 74)⟩,⟨Z1374,Z5870,Z1374,Z1374⟩,⟨(R u74 Z2181 74),Z6724,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3375,(R (R Z7140 u54 54) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z657,Z5174,(R (R (R Z7775 u37 37) u61 61) u99 99),Z657⟩,⟨(R u96 Z1548 96),(R Z6134 u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2345,(R Z6838 u61 61),Z2345,Z2345⟩,⟨Z3566,(R Z7353 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3863,(R Z7468 u116 116),(R u1 Z195 1)⟩,⟨Z991,Z5380,Z991,Z991⟩,⟨Z1824,(R (R Z6416 u83 83) u99 99),Z1824,Z1824⟩,⟨(R Z2784 u117 117),(R Z6961 u83 83),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R Z347 u67 67),Z4865,(R (R Z7566 u61 61) u123 123),(R Z347 u67 67)⟩,⟨(R u96 Z1238 96),Z5706,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),(R Z6602 u37 37),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3181 u61 61),Z7071,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5068,(R (R Z7710 u37 37) u123 123),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5992,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2214,Z6764,Z2214,Z2214⟩,⟨Z3433,(R Z7160 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u74 Z702 74),Z5208,(R (R Z7798 u37 37) u54 54),(R u74 Z702 74)⟩,⟨(R u32 Z1582 32),(R Z6242 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R (R Z6857 u37 37) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3641,(R (R Z7372 u37 37) u54 54),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z256,Z3886,(R Z7494 u83 83),Z256⟩,⟨(R (R Z1040 u83 83) u116 116),Z5448,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R Z1870 u116 116),(R (R Z6447 u61 61) u83 83),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2866 u54 54),(R Z6990 u123 123),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z379,Z4912,(R (R Z7596 u61 61) u83 83),Z379⟩,⟨(R (R Z1305 u81 81) u121 121),Z5764,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6628 u37 37) u61 61),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3260 u123 123),Z7092,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z565,Z5097,(R (R Z7732 u61 61) u123 123),Z565⟩,⟨(R u96 Z1458 96),Z6040,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),(R Z6787 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3465,(R Z7302 u54 54),Z3465,Z3465⟩⟩,⟨⟨Z744,Z5258,(R (R Z7822 u61 61) u116 116),Z744⟩,⟨(R u32 Z1636 32),(R Z6288 u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z6885,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3701,(R (R Z7397 u61 61) u123 123),Z3701,Z3701⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37623 ok37623)
