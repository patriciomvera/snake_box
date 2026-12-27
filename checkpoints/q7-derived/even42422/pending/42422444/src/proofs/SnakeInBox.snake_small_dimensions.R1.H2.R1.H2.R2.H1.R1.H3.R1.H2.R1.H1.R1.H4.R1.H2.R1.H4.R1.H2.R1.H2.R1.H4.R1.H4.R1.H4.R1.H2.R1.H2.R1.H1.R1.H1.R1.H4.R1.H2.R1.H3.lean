import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s19742 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 1157559254183215118) (lf 22541666230281) (lf 22541666230281)) (node (lf 9445588753034933305504) (lf 9224470993237368012814) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 13429734148749316948012) (lf 137455463252086) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 6346364587667236257808)) (node (node (lf 14631256222) (lf 1157560357721391178) (lf 14631256222) (lf 14631256222)) (node (lf 44535523139655) (lf 11408850980) (lf 44535523139655) (lf 44535523139655)) (lf 113643749955258445950812216) (lf 8855274917277769089064)) (node (node (lf 59927477723173) (lf 127550328700936) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108007568621101254) (lf 134151559610406) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3416479) (lf 9371900852629469298742)) (node (node (lf 8120639541) (lf 1098987168514752524) (lf 8120639541) (lf 8120639541)) (node (lf 1827025) (lf 16509747268) (lf 1827025) (lf 1827025)) (lf 3195211) (lf 9372062999808240975958))) (node (node (node (lf 43433863667727) (lf 141302814277668) (lf 43433863667727) (lf 43433863667727)) (node (lf 126457663258823) (lf 945849385739436054) (lf 126457663258823) (lf 126457663258823)) (lf 7986913395) (lf 9371864802941729341456)) (node (node (lf 1315079681447624741) (lf 17248911468) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5436465225) (lf 1107996566926999588) (lf 5436465225) (lf 5436465225)) (lf 68727731871803) (lf 9298140890235679752232)) (node (node (lf 97318524510351) (lf 1099005860212703240) (lf 97318524510351) (lf 97318524510351)) (node (lf 1794139) (lf 9224263843047671382058) (lf 1794139) (lf 1794139)) (lf 3490065) (lf 9150548933142830039098)) (node (node (lf 12685107371) (lf 1062977062656868364) (lf 12685107371) (lf 12685107371)) (node (lf 1925349) (lf 9003074066341757288518) (lf 1925349) (lf 1925349)) (lf 3514795) (lf 17247076360))) (node (node (node (lf 679959) (lf 1157554858015686698) (lf 679959) (lf 679959)) (node (lf 1044953874766045382) (lf 1044946171204288534) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 13724936103172250681396) (lf 7600770212876601507868)) (node (node (lf 126456052383911) (lf 129749619933192) (lf 126456052383911) (lf 126456052383911)) (node (lf 6107603027) (lf 1126034055449444388) (lf 6107603027) (lf 6107603027)) (lf 68727732084845) (lf 8855364991469339918380)) (node (node (lf 11879702697) (lf 135247849242636) (lf 11879702697) (lf 11879702697)) (node (lf 6241820749) (lf 9003056036550084984874) (lf 6241820749) (lf 6241820749)) (lf 3260711) (lf 8855401035659521736776)) (node (node (lf 12685058205) (lf 1125977980355657742) (lf 12685058205) (lf 12685058205)) (node (lf 62129453998121) (lf 9003074068540780544074) (lf 62129453998121) (lf 62129453998121)) (lf 3285391) (lf 141303082745864))) (node (node (node (lf 47832447000599) (lf 141303753916484) (lf 47832447000599) (lf 47832447000599)) (node (lf 128657491869899) (lf 16778215446) (lf 128657491869899) (lf 128657491869899)) (lf 13798705064518622036022) (lf 7600977379558972555294)) (node (node (lf 127555698294953) (lf 111055640756232) (lf 127555698294953) (lf 127555698294953)) (node (lf 16443416787) (lf 1125991174495567910) (lf 16443416787) (lf 16443416787)) (lf 1153061709118423230) (lf 9150512897748741242926)) (node (node (lf 1387172460931514421) (lf 93463052107788) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 8523604055) (lf 1098989367538040900) (lf 8523604055) (lf 8523604055)) (lf 3506497) (lf 9372062994310682837068)) (node (node (lf 466993) (lf 1107963581578117134) (lf 466993) (lf 466993)) (node (lf 8255266891) (lf 134154512400466) (lf 8255266891) (lf 8255266891)) (lf 3408249) (lf 1318924)))) (node (node (node (node (lf 1188989886728896521) (lf 1318934) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 178126521434181) (lf 108856349065238) (lf 178126521434181) (lf 178126521434181)) (lf 9298240007368016167084) (lf 7600761199080276983824)) (node (node (lf 10478164998020239958028) (lf 1157552661676752978) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 114912858300559) (lf 111055641018404) (lf 114912858300559) (lf 114912858300559)) (lf 136905641238713) (lf 7600959370658021179432)) (node (node (lf 103365905588394) (lf 1098987168514752520) (lf 103365905588394) (lf 103365905588394)) (node (lf 8120901717) (lf 9224480013630762303526) (lf 8120901717) (lf 8120901717)) (lf 3383707) (lf 8855419040162426601526)) (node (node (lf 12416639145) (lf 1044946171204288524) (lf 12416639145) (lf 12416639145)) (node (lf 1810641) (lf 1126035154961088580) (lf 1810641) (lf 1810641)) (lf 3457357) (lf 9298276025712291807322))) (node (node (node (lf 113811198828687) (lf 141303753916452) (lf 113811198828687) (lf 113811198828687)) (node (lf 44535120453701) (lf 1098971775351734294) (lf 44535120453701) (lf 44535120453701)) (lf 7986896979) (lf 7526974227183351070744)) (node (node (lf 160532187676709) (lf 16778535034) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027448525) (lf 1098993765584617508) (lf 14027448525) (lf 14027448525)) (lf 69827243499579) (lf 9372026945722454507560)) (node (node (lf 105015105904783) (lf 1126035154961088520) (lf 105015105904783) (lf 105015105904783)) (node (lf 138003542139091) (lf 111062083518506) (lf 138003542139091) (lf 138003542139091)) (lf 3375389) (lf 9150566947541339553850)) (node (node (lf 1532075) (lf 15838576652) (lf 1532075) (lf 1532075)) (node (lf 16443580645) (lf 9224471024023693590598) (lf 16443580645) (lf 16443580645)) (lf 3260771) (lf 10805084168))) (node (node (node (lf 1745049) (lf 1157560355573907498) (lf 1745049) (lf 1745049)) (node (lf 58829174317131) (lf 1126010965704917014) (lf 58829174317131) (lf 58829174317131)) (lf 139104664330421) (lf 7600977378459460927516)) (node (node (lf 31338833174565) (lf 765690004797243400) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668972429395) (lf 7748398214159633039398) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 68727329366109) (lf 9298140892434703007788)) (node (node (lf 11879686289) (lf 115454224138252) (lf 11879686289) (lf 11879686289)) (node (lf 14832853205) (lf 9224434979833511772202) (lf 14832853205) (lf 14832853205)) (lf 3195179) (lf 9372026963314640552008)) (node (node (lf 4228341807) (lf 9224119712466432475150) (lf 4228341807) (lf 4228341807)) (node (lf 1621361843598065704) (lf 135253487173706) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3482023) (lf 141303753916424))) (node (node (node (lf 1253401) (lf 1044943976006484038) (lf 1253401) (lf 1253401)) (node (lf 59928551710733) (lf 891803990382395428) (lf 59928551710733) (lf 59928551710733)) (lf 140204310192311) (lf 7379481348182792060968)) (node (node (lf 1342130966965370923) (lf 91264028819464) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 47834326425623) (lf 8560199068592405823526) (lf 47834326425623) (lf 47834326425623)) (lf 1056893) (lf 9150548926545760272430)) (node (node (lf 16443220149) (lf 11408850956) (lf 16443220149) (lf 16443220149)) (node (lf 17114587355) (lf 1062964968028782660) (lf 17114587355) (lf 17114587355)) (lf 3227973) (lf 9372062995410194464846)) (node (node (lf 1564833) (lf 111060204470286) (lf 1564833) (lf 1564833)) (node (lf 15906726091) (lf 9224471030620763357266) (lf 15906726091) (lf 15906726091)) (lf 3187075) (lf 141303753916428)))) (node (node (node (node (lf 42334217707533) (lf 141304022384662) (lf 42334217707533) (lf 42334217707533)) (node (lf 1468220762757857351) (lf 134148203511830) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 9298240007367613317292) (lf 6420241635954756255760)) (node (node (lf 270365) (lf 1126015366369067090) (lf 270365) (lf 270365)) (node (lf 122609439694991) (lf 134148203773988) (lf 122609439694991) (lf 122609439694991)) (lf 2056315) (lf 8855355982071061905448)) (node (node (lf 129754989961386) (lf 1107996566926999560) (lf 129754989961386) (lf 129754989961386)) (node (lf 14564384969) (lf 11409063978) (lf 14564384969) (lf 14564384969)) (lf 3178765) (lf 9372080996614564446262)) (node (node (lf 16711622837) (lf 1107996566926999564) (lf 16711622837) (lf 16711622837)) (node (lf 2105561) (lf 9076707920249398837318) (lf 2105561) (lf 2105561)) (lf 3391829) (lf 9372081028500401651824))) (node (node (node (lf 927837191354318991) (lf 17248337958) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 57729259986953) (lf 557078) (lf 57729259986953) (lf 57729259986953)) (lf 66528306159701) (lf 7527046284777389129752)) (node (node (lf 161631833489447) (lf 1157562559697469558) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027432137) (lf 1099005860212703268) (lf 14027432137) (lf 14027432137)) (lf 139105067032763) (lf 7527055302971760164908)) (node (node (lf 855780697969082510) (lf 91262015422476) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14967070931) (lf 8560235099588448108586) (lf 14967070931) (lf 14967070931)) (lf 3522845) (lf 9372062984415078187066)) (node (node (lf 4094124061) (lf 16375513100) (lf 4094124061) (lf 4094124061)) (node (lf 15638257863) (lf 9076743951245441122378) (lf 15638257863) (lf 15638257863)) (lf 3211625) (lf 108860308766728))) (node (node (node (lf 14295670941) (lf 141300800766020) (lf 14295670941) (lf 14295670941)) (node (lf 1486246157188956235) (lf 1062977062656868374) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 1117027413064843444) (lf 9372026939125384740892)) (node (node (lf 57727112224777) (lf 93461307113480) (lf 57727112224777) (lf 57727112224777)) (node (lf 14631485651) (lf 9076563787469136674854) (lf 14631485651) (lf 14631485651)) (lf 139105067245805) (lf 9298276000423524368428)) (node (node (lf 16174686353) (lf 765703198936973324) (lf 16174686353) (lf 16174686353)) (node (lf 16980353237) (lf 9076897056040585953322) (lf 16980353237) (lf 16980353237)) (lf 3359023) (lf 9371900864724097204300)) (node (node (lf 12819325103) (lf 8560054940210190172174) (lf 12819325103) (lf 12819325103)) (node (lf 8855486620552901755048) (lf 9224480033421971603530) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309941) (lf 10805084172))) (node (node (node (lf 12550660253) (lf 17248600134) (lf 12550660253) (lf 12550660253)) (node (lf 130306960629963) (lf 11140382756) (lf 130306960629963) (lf 130306960629963)) (lf 1144050661371592886) (lf 9297942731852075089960)) (node (node (lf 128654538801323) (lf 891806189405683720) (lf 128654538801323) (lf 128654538801323)) (node (lf 135804250415315) (lf 115459861659686) (lf 135804250415315) (lf 135804250415315)) (lf 2105597) (lf 9371864822732938641460)) (node (node (lf 12416639143) (lf 557068) (lf 12416639143) (lf 12416639143)) (node (lf 14967038111) (lf 1126015363751493700) (lf 14967038111) (lf 14967038111)) (lf 3162439) (lf 9372081013107238862932)) (node (node (lf 1548449) (lf 9003056021156922195982) (lf 1548449) (lf 1548449)) (node (lf 15772246187) (lf 9224471042715391262824) (lf 15772246187) (lf 15772246187)) (lf 3391869) (lf 141296773922830)))) (node (node (node (node (lf 1171471) (lf 141300532297764) (lf 1171471) (lf 1171471)) (node (lf 118211393167559) (lf 909818389160312854) (lf 118211393167559) (lf 118211393167559)) (lf 111225898279994892218925104) (lf 7895990169053459496976)) (node (node (lf 1319069) (lf 17248878696) (lf 1319069) (lf 1319069)) (node (lf 999913480378728590) (lf 13288128548) (lf 999913480378728590) (lf 999913480378728590)) (lf 69827377979451) (lf 9298086847040151207976)) (node (node (lf 25841409253391) (lf 1098993765584617480) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711885013) (lf 7453376411968333201450) (lf 16711885013) (lf 16711885013)) (lf 3211535) (lf 9150539925943575281722)) (node (node (lf 1414197357364871227) (lf 14093533196) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 9445732885817342951584) (lf 9224317901636362715206) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3318163) (lf 141302814277665))) (node (node (node (lf 82209907429036952849072136) (lf 909820594022334506) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 128107132035271) (lf 13288128534) (lf 128107132035271) (lf 128107132035271)) (lf 68727597867061) (lf 9372026936926361485336)) (node (node (lf 127005875364007) (lf 4563501064) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399313) (lf 16375513124) (lf 14027399313) (lf 14027399313)) (lf 1144052860663316666) (lf 8043699245025388494892)) (node (node (lf 7583703087) (lf 127550328324108) (lf 7583703087) (lf 7583703087)) (node (lf 16846119123) (lf 9076743933653255077930) (lf 16846119123) (lf 16846119123)) (lf 3309861) (lf 8855365006862502707272)) (node (node (lf 12685107381) (lf 1126034055449444364) (lf 12685107381) (lf 12685107381)) (node (lf 15503777959) (lf 9003056054142271029322) (lf 15503777959) (lf 15503777959)) (lf 3178861) (lf 115459526115336))) (node (node (node (lf 3691192343) (lf 141303082745924) (lf 3691192343) (lf 3691192343)) (node (lf 129207314784459) (lf 1099008059235991574) (lf 129207314784459) (lf 129207314784459)) (lf 69827109511255) (lf 7379481342685233922078)) (node (node (lf 1044936280432255142) (lf 137447140933640) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 12544308438262711230546) (lf 1044926379994939430) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9445872510601273245884) (lf 7600959373956556062766)) (node (node (lf 1523892) (lf 1044926379994693644) (lf 1523892) (lf 1523892)) (node (lf 6376087639) (lf 13288128580) (lf 6376087639) (lf 6376087639)) (lf 3473723) (lf 9298140910026889052236)) (node (node (lf 12819292319) (lf 9224137726864941989902) (lf 12819292319) (lf 12819292319)) (node (lf 1925227) (lf 9076843034835289964626) (lf 1925227) (lf 1925227)) (lf 3252619) (lf 115459526115340))) (node (node (node (lf 12483543196) (lf 1157554860163170378) (lf 12483543196) (lf 12483543196)) (node (lf 1062970472298815690) (lf 909820588183601188) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 66528440393833) (lf 9150404808059149271080)) (node (node (lf 24741897609229) (lf 11408850952) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571270) (lf 9076843010646034153510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3219847) (lf 8855337975369133785142)) (node (node (lf 16577388711) (lf 909835981346619404) (lf 16577388711) (lf 16577388711)) (node (lf 778329) (lf 1126027458379579460) (lf 778329) (lf 778329)) (lf 3342663) (lf 9371927891819419615318)) (node (node (lf 2105529) (lf 134149948997646) (lf 2105529) (lf 2105529)) (node (lf 68727060930605) (lf 137454792163436) (lf 68727060930605) (lf 68727060930605)) (lf 3383707) (lf 1062938032275816462))))) (node (node (node (node (node (lf 40133852274697) (lf 141300532297750) (lf 40133852274697) (lf 40133852274697)) (node (lf 46734412161093) (lf 9224480000436622770190) (lf 46734412161093) (lf 46734412161093)) (node (lf 13429788191944845393964) (lf 9224480056511715786868) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 7526956208386795044880)) (node (node (lf 1286173) (lf 1126010968322555978) (lf 1286173) (lf 1286173)) (node (lf 52232104534087) (lf 1098971775351734308) (lf 52232104534087) (lf 52232104534087)) (lf 113643749955258445145505848) (lf 9150422822457658785832)) (node (node (lf 59926403915789) (lf 557064) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951430) (lf 137450094542886) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3449251) (lf 8043744286519220420662)) (node (node (lf 8120639529) (lf 1107994367903711244) (lf 8120639529) (lf 8120639529)) (node (lf 2105567) (lf 16778215492) (lf 2105567) (lf 2105567)) (lf 3244363) (lf 9372081014206750490710))) (node (node (node (lf 1216014782356914191) (lf 141303082745892) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 126458200129735) (lf 1044928579017981974) (lf 126458200129735) (lf 126458200129735)) (lf 8255348851) (lf 9372026932528314974224)) (node (node (lf 1315079681447624741) (lf 1157562559026380908) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5436448841) (lf 1044950569250865188) (lf 5436448841) (lf 5436448841)) (lf 69827243696219) (lf 9371927866530652176424)) (node (node (lf 97318524477583) (lf 1126027458379579400) (lf 97318524477583) (lf 97318524477583)) (node (lf 67626072694859) (lf 7748542331546732412970) (lf 67626072694859) (lf 67626072694859)) (lf 3408153) (lf 9298122885732774887482)) (node (node (lf 12819325099) (lf 15570108428) (lf 12819325099) (lf 12819325099)) (node (lf 1925351) (lf 9076861042636729712710) (lf 1925351) (lf 1925351)) (lf 3162467) (lf 141296773742600))) (node (node (node (lf 1286297) (lf 11408850977) (lf 1286297) (lf 1286297)) (node (lf 127557846040777) (lf 1062960569982205974) (lf 127557846040777) (lf 127557846040777)) (lf 13724936101522781667380) (lf 7527055294175667142684)) (node (node (lf 126456052433063) (lf 98312) (lf 126456052433063) (lf 126456052433063)) (node (lf 7718215763) (lf 1126035154961088548) (lf 7718215763) (lf 7718215763)) (lf 68727732084829) (lf 9298086849239174463532)) (node (node (lf 11879702673) (lf 137447140933644) (lf 11879702673) (lf 11879702673)) (node (lf 8389369941) (lf 9076843012845057409066) (lf 8389369941) (lf 8389369941)) (lf 3309863) (lf 9150548940839411433544)) (node (node (lf 16980091061) (lf 9529753614) (lf 16980091061) (lf 16980091061)) (node (lf 66527500509225) (lf 9076861044835752968266) (lf 66527500509225) (lf 66527500509225)) (lf 3408241) (lf 1318920))) (node (node (node (lf 3691241495) (lf 141304022384708) (lf 3691241495) (lf 3691241495)) (node (lf 1679437) (lf 1126034055449444374) (lf 1679437) (lf 1679437)) (lf 13798732086116386258998) (lf 9372026940224896368670)) (node (node (lf 1400875) (lf 115454224138248) (lf 1400875) (lf 1400875)) (node (lf 1098999269854716114) (lf 7453376409769309945894) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1153061708849987774) (lf 9298086850338686091310)) (node (node (lf 1515701) (lf 909820588183601164) (lf 1515701) (lf 1515701)) (node (lf 8523604047) (lf 1107996566926999620) (lf 8523604047) (lf 8523604047)) (lf 3547567) (lf 9372081008709192351820)) (node (node (lf 96718788214909369626001440) (lf 8560181040999756775438) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8255266859) (lf 135254024044626) (lf 8255266859) (lf 8255266859)) (lf 3424633) (lf 2105356)))) (node (node (node (node (lf 1188989886728962057) (lf 2105366) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 178126521466949) (lf 111055640756246) (lf 178126521466949) (lf 178126521466949)) (lf 8855504637150434525356) (lf 6346391609265000529936)) (node (node (lf 14966579343) (lf 1157554860700041298) (lf 14966579343) (lf 14966579343)) (node (lf 114912858267791) (lf 115454224400420) (lf 114912858267791) (lf 114912858267791)) (lf 9445854497302812229816) (lf 7896107275837910876200)) (node (node (lf 1062952877965025450) (lf 945866977925742600) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8120901705) (lf 891806189405896746) (lf 8120901705) (lf 8120901705)) (lf 3211529) (lf 9150666024534118629430)) (node (node (lf 12416639129) (lf 1062960569982205964) (lf 12416639129) (lf 12416639129)) (node (lf 2105565) (lf 8707773038774536716358) (lf 2105565) (lf 2105565)) (lf 3277139) (lf 9372063002007264231514))) (node (node (node (lf 95668115996815) (lf 141298384797734) (lf 95668115996815) (lf 95668115996815)) (node (lf 48933166964805) (lf 1107978974740693014) (lf 48933166964805) (lf 48933166964805)) (lf 8255332435) (lf 6715326495137909162008)) (node (node (lf 1368103) (lf 17249026170) (lf 1368103) (lf 1368103)) (node (lf 14027448521) (lf 1108000964973576228) (lf 14027448521) (lf 14027448521)) (lf 114248139091603013227069530) (lf 9298275998224501112872)) (node (node (lf 105015105872015) (lf 945833992576417804) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832853203) (lf 9002920928561263624234) (lf 14832853203) (lf 14832853203)) (lf 3391773) (lf 9150666026733141884986)) (node (node (lf 16845856939) (lf 1099008059235991564) (lf 16845856939) (lf 16845856939)) (node (lf 16443613413) (lf 8560235117180634153034) (lf 16443613413) (lf 16443613413)) (lf 3309923) (lf 17247535112))) (node (node (node (lf 14295670937) (lf 1125993376136511530) (lf 14295670937) (lf 14295670937)) (node (lf 58829979623499) (lf 14093533206) (lf 58829979623499) (lf 58829979623499)) (lf 1135043461982748884) (lf 9371864809538799108124)) (node (node (lf 22542605918217) (lf 9529573384) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410953392339) (lf 8560054953404329705510) (lf 120410953392339) (lf 120410953392339)) (lf 68727329366077) (lf 9371927868729675431980)) (node (node (lf 16174686381) (lf 129749620129804) (lf 16174686381) (lf 16174686381)) (node (lf 14832853197) (lf 134151828045866) (lf 14832853197) (lf 14832853197)) (lf 3244331) (lf 9298276015816687157320)) (node (node (lf 8523341883) (lf 765690006542303246) (lf 8523341883) (lf 8523341883)) (node (lf 128108474212521) (lf 137452510462026) (lf 128108474212521) (lf 128108474212521)) (lf 3506545) (lf 141304022384648))) (node (node (node (lf 10330573028833030774806) (lf 1157552660871446598) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 59928551661581) (lf 909818389160312868) (lf 59928551661581) (lf 59928551661581)) (lf 135805189939383) (lf 7895990182247599030312)) (node (node (lf 102816082665643) (lf 909818389160312840) (lf 102816082665643) (lf 102816082665643)) (node (lf 65426781003799) (lf 111061815083046) (lf 65426781003799) (lf 65426781003799)) (lf 1056889) (lf 9150666020136072118318)) (node (node (lf 2007221) (lf 1107978974740693004) (lf 2007221) (lf 2007221)) (node (lf 14967070879) (lf 14093533252) (lf 14967070879) (lf 14967070879)) (lf 3260741) (lf 9372081009808703979598)) (node (node (lf 2105535) (lf 115458251046926) (lf 2105535) (lf 2105535)) (node (lf 15906726059) (lf 9224480037820018114642) (lf 15906726059) (lf 15906726059)) (lf 3219847) (lf 141304022384652)))) (node (node (node (node (lf 42334217805837) (lf 141298653020196) (lf 42334217805837) (lf 42334217805837)) (node (lf 179225630408775) (lf 135247849357334) (lf 179225630408775) (lf 179225630408775)) (lf 1974385) (lf 7600833256674315042832)) (node (node (lf 270361) (lf 1126015364221583442) (lf 270361) (lf 270361)) (node (lf 122609439662223) (lf 135247849619492) (lf 122609439662223) (lf 122609439662223)) (lf 69827377979507) (lf 9371864816135868874792)) (node (node (lf 129754989985965) (lf 1126010965704917000) (lf 129754989985965) (lf 129754989985965)) (node (lf 16711885015) (lf 1098971775351947306) (lf 16711885015) (lf 16711885015)) (lf 3244301) (lf 8855337977568157040698)) (node (node (lf 16711622825) (lf 1126010965704917004) (lf 16711622825) (lf 16711622825)) (node (lf 1777825) (lf 9224281872839343685702) (lf 1777825) (lf 1777825)) (lf 3490133) (lf 9372081032898448162936))) (node (node (node (lf 113261375897743) (lf 93469293445162) (lf 113261375897743) (lf 113261375897743)) (node (lf 57729259970569) (lf 134148203773974) (lf 57729259970569) (lf 57729259970569)) (lf 68727329415253) (lf 7527091320773662916632)) (node (node (lf 161631833538599) (lf 1476493320) (lf 161631833538599) (lf 161631833538599)) (node (lf 16174948557) (lf 1108013059601661988) (lf 16174948557) (lf 16174948557)) (lf 140204578660539) (lf 8043618180232095678508)) (node (node (lf 855780697969049742) (lf 4563582988) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967070923) (lf 8707809052178392956970) (lf 14967070923) (lf 14967070923)) (lf 3178789) (lf 8855355999663247949896)) (node (node (lf 4094074909) (lf 16509747212) (lf 4094074909) (lf 4094074909)) (node (lf 15638257831) (lf 9224317903835385970762) (lf 15638257831) (lf 15638257831)) (lf 3260777) (lf 141300532297736))) (node (node (node (lf 1745077) (lf 141301337702468) (lf 1745077) (lf 1745077)) (node (lf 1486246157188972619) (lf 15570108438) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1135041811574325428) (lf 9372080982320913285148)) (node (node (lf 128104984289447) (lf 111055640641544) (lf 128104984289447) (lf 128104984289447)) (node (lf 1744981) (lf 9224137740059081523238) (lf 1744981) (lf 1744981)) (lf 9445872513900345131196) (lf 9372062976718496792620)) (node (node (lf 12550856885) (lf 91264028819468) (lf 12550856885) (lf 12550856885)) (node (lf 14832803997) (lf 9224471008630530801706) (lf 14832803997) (lf 14832803997)) (lf 3457327) (lf 8855401037858544992332)) (node (node (lf 12819325087) (lf 8707628892800135020558) (lf 12819325087) (lf 12819325087)) (node (lf 9150634525732254580904) (lf 8707908153360427843666) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342709) (lf 17247535116))) (node (node (node (lf 14698143901) (lf 1157560357452955718) (lf 14698143901) (lf 14698143901)) (node (lf 1062970472298815690) (lf 1107976775717404708) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1117028512710705334) (lf 8855247895680004816936)) (node (node (lf 128655344107691) (lf 909820588183601160) (lf 128655344107691) (lf 128655344107691)) (node (lf 122609976631495) (lf 8707908129171172032550) (lf 122609976631495) (lf 122609976631495)) (lf 2105593) (lf 8855419039062914973748)) (node (node (lf 16577405111) (lf 134148203773964) (lf 16577405111) (lf 16577405111)) (node (lf 17114587343) (lf 1062977062656868420) (lf 17114587343) (lf 17114587343)) (lf 3211591) (lf 8855419057754612645974)) (node (node (lf 2105533) (lf 9076842997451894620174) (lf 2105533) (lf 2105533)) (node (lf 1126029664986939562) (lf 9224480049914646020200) (lf 1126029664986939562) (lf 1126029664986939562)) (lf 3416479) (lf 141296774184974)))) (node (node (node (node (lf 25840603766799) (lf 111061479538724) (lf 25840603766799) (lf 25840603766799)) (node (lf 127008023060679) (lf 11140382742) (lf 127008023060679) (lf 127008023060679)) (lf 132507057856721) (lf 9371765723749927010320)) (node (node (lf 1319065) (lf 1157559260223012968) (lf 1319065) (lf 1319065)) (node (lf 999913480378695822) (lf 1044946171204288548) (lf 999913480378695822) (lf 999913480378695822)) (lf 68727732068443) (lf 8855401018067335692328)) (node (node (lf 11142112670088899674126) (lf 1108000964973576200) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 14564368537) (lf 8707755008982864412714) (lf 14564368537) (lf 14564368537)) (lf 3244303) (lf 9298113878533520130106)) (node (node (lf 12685107371) (lf 1098993765584617484) (lf 12685107371) (lf 12685107371)) (node (lf 942187) (lf 8707908146763358076998) (lf 942187) (lf 942187)) (lf 3408225) (lf 2105377))) (node (node (node (lf 114910844559503) (lf 1157536166317735978) (lf 114910844559503) (lf 114910844559503)) (node (lf 128107668906183) (lf 1107994367903711254) (lf 128107668906183) (lf 128107668906183)) (lf 66528305913909) (lf 9372080980121890029592)) (node (node (lf 100067236446375) (lf 108856348868616) (lf 100067236446375) (lf 100067236446375)) (node (lf 16174948497) (lf 16509747236) (lf 16174948497) (lf 16174948497)) (lf 1135045110511911098) (lf 9150503889449974857772)) (node (node (lf 7583703081) (lf 129749620015116) (lf 7583703081) (lf 7583703081)) (node (lf 16846119115) (lf 9224317886243199926314) (lf 16846119115) (lf 16846119115)) (lf 3326245) (lf 9150512912042392404040)) (node (node (lf 12685107373) (lf 1126035154961088524) (lf 12685107373) (lf 12685107373)) (node (lf 1908841) (lf 9076843030437243453514) (lf 1908841) (lf 1908841)) (lf 3244397) (lf 141301337702408))) (node (node (node (lf 5838675991) (lf 1318980) (lf 5838675991) (lf 5838675991)) (node (lf 119860593524939) (lf 1108015258624950294) (lf 119860593524939) (lf 119860593524939)) (lf 69827109511223) (lf 7895990176750040891422)) (node (node (lf 127555161366694) (lf 91262015537160) (lf 127555161366694) (lf 127555161366694)) (node (lf 14564368595) (lf 1062940778772856870) (lf 14564368595) (lf 14564368595)) (lf 2089087) (lf 8855337970971087274030)) (node (node (lf 1523894) (lf 11140382732) (lf 1523894) (lf 1523894)) (node (lf 6376087631) (lf 945866977925742660) (lf 6376087631) (lf 6376087631)) (lf 3506491) (lf 9150666036628746534988)) (node (node (lf 17114325175) (lf 891790796243107854) (lf 17114325175) (lf 17114325175)) (node (lf 8255283307) (lf 9224416987425234813010) (lf 8255283307) (lf 8255283307)) (lf 3277175) (lf 141301337702412))) (node (node (node (lf 14631026844) (lf 13557309514) (lf 14631026844) (lf 14631026844)) (node (lf 129757137707210) (lf 945849385739436068) (lf 129757137707210) (lf 129757137707210)) (lf 66528440393817) (lf 9371765736944066543656)) (node (node (lf 59926403964965) (lf 1098971775351734280) (lf 59926403964965) (lf 59926403964965)) (node (lf 999917878962176198) (lf 129753513033766) (lf 999917878962176198) (lf 999917878962176198)) (lf 3252619) (lf 9150485880549023481910)) (node (node (lf 1107989974287311014) (lf 945864778902454284) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 106390194915959185433296928) (lf 15838576708) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375433) (lf 9150666042126304673878)) (node (node (lf 1450145) (lf 135249460641806) (lf 1450145) (lf 1450145)) (node (lf 62129722466349) (lf 9224480052113669275756) (lf 62129722466349) (lf 62129722466349)) (lf 3473791) (lf 1157554856136638478))))) (node (node (node (node (node (lf 40134926016521) (lf 141301337702422) (lf 40134926016521) (lf 40134926016521)) (node (lf 1459212463857270853) (lf 93461307228182) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 130307497500845) (lf 5829873768000938803216)) (node (node (lf 1279072875734892573) (lf 1157562556744679498) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 43435743043599) (lf 1125993373518610468) (lf 43435743043599) (lf 43435743043599)) (lf 113643749955257345633878072) (lf 9297996775047603634216)) (node (node (lf 130304007577771) (lf 945864778902454280) (lf 130304007577771) (lf 130304007577771)) (node (lf 5973401685) (lf 9076897053841562697766) (lf 5973401685) (lf 5973401685)) (lf 3482023) (lf 9298122883533751631926)) (node (node (lf 8120639513) (lf 1126008766681628684) (lf 8120639513) (lf 8120639513)) (node (lf 1826977) (lf 1108019656671526980) (lf 1826977) (lf 1826977)) (lf 3293515) (lf 9298239996915272777818))) (node (node (node (lf 1216014783430656015) (lf 2105380) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 126458200178887) (lf 1062942977795899414) (lf 126458200178887) (lf 126458200178887)) (lf 7852679251) (lf 9372080975723843518480)) (node (node (lf 160531650773029) (lf 17248977012) (lf 160531650773029) (lf 160531650773029)) (node (lf 7583965257) (lf 1062964968028782628) (lf 7583965257) (lf 7583965257)) (lf 69827243696187) (lf 9150666016837537234984)) (node (node (lf 105015105904807) (lf 1099008059235991560) (lf 105015105904807) (lf 105015105904807)) (node (lf 12765570287955625001034) (lf 8560199070791429079082) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3424537) (lf 9371909862027747311674)) (node (node (lf 1564859) (lf 1099005860212703244) (lf 1564859) (lf 1564859)) (node (lf 15705358564) (lf 135253218738246) (lf 15705358564) (lf 15705358564)) (lf 3195235) (lf 17247158280))) (node (node (node (lf 12147990681) (lf 17248370730) (lf 12147990681) (lf 12147990681)) (node (lf 1663051) (lf 13556596758) (lf 1663051) (lf 1663051)) (lf 139104933028021) (lf 7600842270470639566876)) (node (node (lf 1384489) (lf 134148203315208) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 765703200681836582) (lf 6107619411) (lf 6107619411)) (lf 68727732019293) (lf 8043744281021662281772)) (node (node (lf 16174686383) (lf 91262015537164) (lf 16174686383) (lf 16174686383)) (node (lf 6241820701) (lf 129753781469226) (lf 6241820701) (lf 6241820701)) (lf 3326247) (lf 9298122893429356281928)) (node (node (lf 12684992669) (lf 91268994875406) (lf 12684992669) (lf 12684992669)) (node (lf 1621361844068098088) (lf 9224434997425697816650) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3441009) (lf 2105352))) (node (node (node (lf 5838725143) (lf 945864784204152902) (lf 5838725143) (lf 5838725143)) (node (lf 59928551710789) (lf 1126035154961088534) (lf 59928551710789) (lf 59928551710789)) (lf 140204444672183) (lf 9372080983420424912926)) (node (node (lf 1342130966160048171) (lf 294920) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1761367) (lf 108862791794726) (lf 1761367) (lf 1761367)) (lf 2105473) (lf 9371873826633658515502)) (node (node (lf 16443187381) (lf 945849385739436044) (lf 16443187381) (lf 16443187381)) (node (lf 14967070935) (lf 1126010965704917060) (lf 14967070935) (lf 14967070935)) (lf 3178821) (lf 9150666037728258162766)) (node (node (lf 1564861) (lf 9002902898769591320590) (lf 1564861) (lf 1564861)) (node (lf 7181262891) (lf 137453047332946) (lf 7181262891) (lf 7181262891)) (lf 3449251) (lf 134148203487244)))) (node (node (node (node (lf 24740957921293) (lf 141303619682326) (lf 24740957921293) (lf 24740957921293)) (node (lf 1630279) (lf 129749620129814) (lf 1630279) (lf 1630279)) (lf 9298240007368015970476) (lf 7379409277394614468624)) (node (node (lf 999903581619609742) (lf 17248698450) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 122609439695047) (lf 127550328700964) (lf 122609439695047) (lf 122609439695047)) (lf 9445854497302006923448) (lf 9298059825442386935848)) (node (node (lf 129754184655018) (lf 13556596744) (lf 129754184655018) (lf 129754184655018)) (node (lf 8120901657) (lf 909820588183814186) (lf 8120901657) (lf 8120901657)) (lf 3227913) (lf 9372026953419035902006)) (node (node (lf 16711622839) (lf 13556596748) (lf 16711622839) (lf 16711622839)) (node (lf 1810593) (lf 111063962566726) (lf 1810593) (lf 1810593)) (lf 3293523) (lf 9298276037806919712880))) (node (node (node (lf 113260302041231) (lf 945847192018108454) (lf 113260302041231) (lf 113260302041231)) (node (lf 57729259987013) (lf 1125993373518610454) (lf 57729259987013) (lf 57729259987013)) (lf 2007157) (lf 7526983234382605828120)) (node (node (lf 30239724216359) (lf 1157560360539963508) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174948559) (lf 1062977062656868388) (lf 16174948559) (lf 16174948559)) (lf 114248065300118170422165562) (lf 9372062974519473537064)) (node (node (lf 7010555477762724118670) (lf 9529573388) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832853195) (lf 9076707904856236048426) (lf 14832853195) (lf 14832853195)) (lf 3473693) (lf 9298239979323086733370)) (node (node (lf 2056379) (lf 1108015258624950284) (lf 2056379) (lf 2056379)) (node (lf 134156258181349) (lf 8707809069770579001418) (lf 134156258181349) (lf 134156258181349)) (lf 3342691) (lf 108856349040648))) (node (node (node (lf 1482909) (lf 108862456250436) (lf 1482909) (lf 1482909)) (node (lf 12175328519692063703115) (lf 1108000964973576214) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 1135043461982748852) (lf 8855401011470265925660)) (node (node (lf 57727112241189) (lf 1107963581577674760) (lf 57727112241189) (lf 57727112241189)) (node (lf 14363033811) (lf 93469628776486) (lf 14363033811) (lf 14363033811)) (lf 114852675792889672658288700) (lf 9150666019036560490540)) (node (node (lf 11879653521) (lf 294924) (lf 11879653521) (lf 11879653521)) (node (lf 16980353243) (lf 135251339690026) (lf 16980353243) (lf 16980353243)) (lf 3309867) (lf 9372062992111659581512)) (node (node (lf 8523341871) (lf 7305676343195658960910) (lf 8523341871) (lf 8523341871)) (node (lf 9150666052579048063176) (lf 9076897073632771997770) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178869) (lf 141296773742604))) (node (node (node (lf 10330573028833030774792) (lf 1157554859894734918) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 100344827939109294114947084) (lf 945847186716147748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1144050661371723990) (lf 8855220874082240544808)) (node (node (lf 129205167038635) (lf 1062940778772611080) (lf 129205167038635) (lf 129205167038635)) (node (lf 65426780905495) (lf 9076707902657212792870) (lf 65426780905495) (lf 65426780905495)) (lf 1056881) (lf 9372080992216517935150)) (node (node (lf 1499191) (lf 115454224400396) (lf 1499191) (lf 1499191)) (node (lf 14967038159) (lf 1098993765584617540) (lf 14967038159) (lf 14967038159)) (lf 3293509) (lf 9298239993616737894484)) (node (node (lf 1548473) (lf 8707908115977032499214) (lf 1548473) (lf 1548473)) (node (lf 16846250187) (lf 129757942218856) (lf 16846250187) (lf 16846250187)) (lf 3244411) (lf 141296773808142)))) (node (node (node (node (lf 1207006484530069517) (lf 10805084196) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 179226167279687) (lf 137447141048342) (lf 179226167279687) (lf 179226167279687)) (lf 13577380161132188794928) (lf 7379481334988652527632)) (node (node (lf 270353) (lf 1157562557281550418) (lf 270353) (lf 270353)) (node (lf 999913480378728646) (lf 909835981346619428) (lf 999913480378728646) (lf 999913480378728646)) (lf 69827377979499) (lf 8855364989270316662824)) (node (node (lf 1433647) (lf 1062964968028782600) (lf 1433647) (lf 1433647)) (node (lf 14564384921) (lf 1107978974740906026) (lf 14564384921) (lf 14564384921)) (lf 3293453) (lf 9150485882748046737466)) (node (node (lf 16711622809) (lf 1044950569250865164) (lf 16711622809) (lf 16711622809)) (node (lf 2105553) (lf 115462009143366) (lf 2105553) (lf 2105553)) (lf 3539285) (lf 17247535137))) (node (node (node (lf 1187857) (lf 141298653233194) (lf 1187857) (lf 1187857)) (node (lf 99135754527527676485877768) (lf 135247849619478) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 64329148440629) (lf 9371765728147973521432)) (node (node (lf 100617059377319) (lf 91262015340552) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027432081) (lf 15838576676) (lf 14027432081) (lf 14027432081)) (lf 1144052860663447770) (lf 7527172396562072010796)) (node (node (lf 3288719401) (lf 108856348950540) (lf 3288719401) (lf 3288719401)) (node (lf 138003407855819) (lf 115460130095146) (lf 138003407855819) (lf 138003407855819)) (lf 3195173) (lf 9298077857433082495048)) (node (node (lf 8389107765) (lf 16778215436) (lf 8389107765) (lf 8389107765)) (node (lf 16577781959) (lf 8707908148962381332554) (lf 16577781959) (lf 16577781959)) (lf 3309929) (lf 111061479538696))) (node (node (node (lf 116560313417880) (lf 127554154201156) (lf 116560313417880) (lf 116560313417880)) (node (lf 120410416455883) (lf 1099005860212703254) (lf 120410416455883) (lf 120410416455883)) (lf 2023543) (lf 7379454321087469649950)) (node (node (lf 128105521160359) (lf 180232) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327135158341) (lf 891803990382641190) (lf 64327135158341) (lf 64327135158341)) (lf 9445872513900345000124) (lf 9372080991117006307372)) (node (node (lf 12483739828) (lf 891803990382395404) (lf 12483739828) (lf 12483739828)) (node (lf 16980353229) (lf 9224480015829785559082) (lf 16980353229) (lf 16980353229)) (lf 3391797) (lf 9150548943038434689100)) (node (node (lf 17114325179) (lf 93468018163726) (lf 17114325179) (lf 17114325179)) (node (lf 9150666052579047833768) (lf 127557442535506) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162487) (lf 141300532297740))) (node (node (node (lf 14698373277) (lf 1157562556476244038) (lf 14698373277) (lf 14698373277)) (node (lf 120960239378634) (lf 1125991174495322148) (lf 120960239378634) (lf 120960239378634)) (lf 1144050110474928310) (lf 7379517376979811090472)) (node (node (lf 128655344124075) (lf 945849385739436040) (lf 128655344124075) (lf 128655344124075)) (node (lf 135804653068499) (lf 127554489745446) (lf 135804653068499) (lf 135804653068499)) (lf 2105585) (lf 9372026952319524274228)) (node (node (lf 12819292327) (lf 135247849619468) (lf 12819292327) (lf 12819292327)) (node (lf 14966972575) (lf 1099005860212703300) (lf 14966972575) (lf 14966972575)) (lf 3260743) (lf 9150566962934502342742)) (node (node (lf 1515697) (lf 129751902421006) (lf 1515697) (lf 1515697)) (node (lf 1941613) (lf 134156257230956) (lf 1941613) (lf 1941613)) (lf 3506557) (lf 945844441963970574)))) (node (node (node (node (lf 43432789811215) (lf 141300800765988) (lf 43432789811215) (lf 43432789811215)) (node (lf 1035945575865450695) (lf 1125991174495322134) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1153054011597390000) (lf 7600959357463881646096)) (node (node (lf 1319057) (lf 1157560359734657128) (lf 1319057) (lf 1319057)) (node (lf 999912930287337614) (lf 13556596772) (lf 999912930287337614) (lf 999912930287337614)) (lf 68727732068411) (lf 9150548923247225389096)) (node (node (lf 11142112670088899641358) (lf 1126015363751493640) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14564270233) (lf 108863060230186) (lf 14564270233) (lf 14564270233)) (lf 3293455) (lf 8043744288718243676218)) (node (node (lf 1548475) (lf 1108000964973576204) (lf 1548475) (lf 1548475)) (node (lf 23757471850) (lf 9003056051943247773766) (lf 23757471850) (lf 23757471850)) (lf 3473761) (lf 2214690824))) (node (node (node (lf 936845490254913678) (lf 945849391041364010) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1044953874766045382) (lf 1126008766681628694) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 68727329169461) (lf 6346391615862070296604)) (node (node (lf 1035927981531660455) (lf 115454223941640) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1728595) (lf 16778215460) (lf 1728595) (lf 1728595)) (lf 1144052309766652090) (lf 9298077842039919706156)) (node (node (lf 7583703057) (lf 180236) (lf 7583703057) (lf 7583703057)) (node (lf 9224371956933029675210) (lf 8707908131370195288106) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162407) (lf 7896161336625625464904)) (node (node (lf 16980091067) (lf 78069889155086) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642313) (lf 9224416983027188301898) (lf 66528037642313) (lf 66528037642313)) (lf 3309933) (lf 127554154201096))) (node (node (node (lf 30238650343447) (lf 2105412) (lf 30238650343447) (lf 30238650343447)) (node (lf 128656686547147) (lf 16375513110) (lf 128656686547147) (lf 128656686547147)) (lf 66528440148023) (lf 7527091324072197799966)) (node (node (lf 127555698237606) (lf 93461307228168) (lf 127555698237606) (lf 127555698237606)) (node (lf 134705007206611) (lf 11140628518) (lf 134705007206611) (lf 134705007206611)) (lf 14093889002893577470046) (lf 9150485876150976970798)) (node (node (lf 1482805) (lf 1098969576328445964) (lf 1482805) (lf 1482805)) (node (lf 6376087583) (lf 1044946171204288580) (lf 6376087583) (lf 6376087583)) (lf 3350935) (lf 9372026965513663807564)) (node (node (lf 12819226783) (lf 1044913185855406094) (lf 12819226783) (lf 12819226783)) (node (lf 7315742795) (lf 129756465823826) (lf 7315742795) (lf 7315742795)) (lf 3309943) (lf 141302814277644))) (node (node (node (lf 119859250970780) (lf 17248632906) (lf 119859250970780) (lf 119859250970780)) (node (lf 129757137731789) (lf 1044928579017981988) (lf 129757137731789) (lf 129757137731789)) (lf 66528440393785) (lf 7379535391378320605224)) (node (node (lf 59926403964941) (lf 1107978974740693000) (lf 59926403964941) (lf 59926403964941)) (node (lf 1108007568621101266) (lf 9003074048749571244070) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3318163) (lf 9371846809433940754486)) (node (node (lf 8120639543) (lf 1062958370958917644) (lf 8120639543) (lf 8120639543)) (node (lf 1827037) (lf 1099008059235991620) (lf 1827037) (lf 1827037)) (lf 3457353) (lf 9372026971011221946454)) (node (node (lf 2105521) (lf 137448483930126) (lf 2105521) (lf 2105521)) (node (lf 68726792233005) (lf 135256305746036) (lf 68726792233005) (lf 68726792233005)) (lf 3506559) (lf 10805690382))))) (node (node (node (node (node (lf 40134926082057) (lf 141303082745878) (lf 40134926082057) (lf 40134926082057)) (node (lf 178125984563269) (lf 4563697686) (lf 178125984563269) (lf 178125984563269)) (lf 9298240007368016167116) (lf 6420169578360718196752)) (node (node (lf 10478164998020239958028) (lf 1044950573076250706) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 114912858300615) (lf 108856349327396) (lf 114912858300615) (lf 114912858300615)) (lf 136905775554793) (lf 9371783751342576058408)) (node (node (lf 130304812884139) (lf 1062958370958917640) (lf 130304812884139) (lf 130304812884139)) (node (lf 8120901719) (lf 9224471006431507546150) (lf 8120901719) (lf 8120901719)) (lf 3514795) (lf 9371909859828724056118)) (node (node (lf 12416639157) (lf 945866977925742604) (lf 12416639157) (lf 12416639157)) (node (lf 1810649) (lf 1126034055449444420) (lf 1810649) (lf 1810649)) (lf 3342667) (lf 9372026973210245202010))) (node (node (node (lf 1216014783430770703) (lf 141303619682340) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1646665) (lf 11408850966) (lf 1646665) (lf 1646665)) (lf 8255365235) (lf 6346382606463792283672)) (node (node (lf 160532187643941) (lf 17248993398) (lf 160532187643941) (lf 160532187643941)) (node (lf 7583965201) (lf 14093533220) (lf 7583965201) (lf 7583965201)) (lf 69827243630651) (lf 9298239969427482083368)) (node (node (lf 96218744414351) (lf 1126034055449444360) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 8707773023381373927466) (lf 121510733439179) (lf 121510733439179)) (lf 3473689) (lf 8855419042361449857082)) (node (node (lf 16845889723) (lf 1108013059601661964) (lf 16845889723) (lf 16845889723)) (node (lf 15906709733) (lf 137452242026566) (lf 15906709733) (lf 15906709733)) (lf 3228003) (lf 17247272968))) (node (node (node (lf 1482905) (lf 1157559256062263338) (lf 1482905) (lf 1482905)) (node (lf 50033081294923) (lf 1107996566926999574) (lf 50033081294923) (lf 50033081294923)) (lf 136905641074869) (lf 9371765730346996776988)) (node (node (lf 26940786663461) (lf 135247849160712) (lf 26940786663461) (lf 26940786663461)) (node (lf 7718264915) (lf 7305676356389798494246) (lf 7718264915) (lf 7718264915)) (lf 68727732019261) (lf 9150566939844758159404)) (node (node (lf 11879686313) (lf 93461307228172) (lf 11879686313) (lf 11879686313)) (node (lf 8389369885) (lf 9003074050948594499626) (lf 8389369885) (lf 8389369885)) (lf 3162411) (lf 9298239987019668127816)) (node (node (lf 16980091037) (lf 9076545759876487626766) (lf 16980091037) (lf 16980091037)) (node (lf 1621357445551554600) (lf 134153975529546) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3457393) (lf 141303619682312))) (node (node (node (lf 5838921751) (lf 1157540566243360838) (lf 5838921751) (lf 5838921751)) (node (lf 42336231399437) (lf 91264028819492) (lf 42336231399437) (lf 42336231399437)) (lf 136905775308983) (lf 6641611585233067819048)) (node (node (lf 1342130966965354539) (lf 135247849357320) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 65426781003847) (lf 7748542329347709157414) (lf 65426781003847) (lf 65426781003847)) (lf 1056895) (lf 8855401021365870575662)) (node (node (lf 1548469) (lf 1044928579017981964) (lf 1548469) (lf 1548469)) (node (lf 14967070927) (lf 1044950569250865220) (lf 14967070927) (lf 14967070927)) (lf 3195205) (lf 9372026966613175435342)) (node (node (lf 1564849) (lf 9224263827654508593166) (lf 1564849) (lf 1564849)) (node (lf 16846266603) (lf 9076897078030818508882) (lf 16846266603) (lf 16846266603)) (lf 3506553) (lf 141303619682316)))) (node (node (node (node (lf 42333143965709) (lf 141303753916438) (lf 42333143965709) (lf 42333143965709)) (node (lf 47834058006599) (lf 294934) (lf 47834058006599) (lf 47834058006599)) (lf 9298226494919463764140) (lf 7526983229984559317008)) (node (node (lf 270367) (lf 1157560358258262098) (lf 270367) (lf 270367)) (node (lf 113813078204559) (lf 557092) (lf 113813078204559) (lf 113813078204559)) (lf 9445854496202495295672) (lf 9371846801737359360040)) (node (node (lf 1062952877965025450) (lf 1098989367538040840) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14564384981) (lf 945849385739649066) (lf 14564384981) (lf 14564384981)) (lf 3293449) (lf 9372062982216054931510)) (node (node (lf 12416622761) (lf 1098989367538040844) (lf 12416622761) (lf 12416622761)) (node (lf 1777873) (lf 9002920943954426413126) (lf 1777873) (lf 1777873)) (lf 3342675) (lf 9372063014101892137072))) (node (node (node (lf 113261375783055) (lf 11141390374) (lf 113261375783055) (lf 113261375783055)) (node (lf 40136939708425) (lf 129749620391958) (lf 40136939708425) (lf 40136939708425)) (lf 68727597867123) (lf 7379454317788934766616)) (node (node (lf 161631296618535) (lf 1157562559563251828) (lf 161631296618535) (lf 161631296618535)) (node (lf 14027448465) (lf 15570108452) (lf 14027448465) (lf 14027448465)) (lf 139105067163867) (lf 9372080988917983051816)) (node (node (lf 855780697969082534) (lf 1107963581577674764) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 122610245066955) (lf 9224281857446180896810) (lf 122610245066955) (lf 122610245066955)) (lf 3490077) (lf 9298276008120105762874)) (node (node (lf 16845856939) (lf 1126029657402867724) (lf 16845856939) (lf 16845856939)) (node (lf 16577798375) (lf 115462277578826) (lf 16577798375) (lf 16577798375)) (lf 3178857) (lf 108862456250376))) (node (node (node (lf 1745053) (lf 141300532297796) (lf 1745053) (lf 1745053)) (node (lf 1486246156383649867) (lf 1126015363751493654) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 1135043461982617780) (lf 8855419025868775440412)) (node (node (lf 57727112241161) (lf 1125977980355592200) (lf 57727112241161) (lf 57727112241161)) (node (lf 14631469267) (lf 9002776811174164250662) (lf 14631469267) (lf 14631469267)) (lf 114852675792886373586534460) (lf 9372026947921477763116)) (node (node (lf 16174686377) (lf 135247849357324) (lf 16174686377) (lf 16174686377)) (node (lf 14832804045) (lf 137450362978346) (lf 14832804045) (lf 14832804045)) (lf 3326251) (lf 9372081006510169096264)) (node (node (lf 12819325111) (lf 7453250295785603809294) (lf 12819325111) (lf 12819325111)) (node (lf 9150666052579048063144) (lf 9224471026222716846154) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277173) (lf 93469293232140))) (node (node (node (lf 118759605141657) (lf 13288874054) (lf 118759605141657) (lf 118759605141657)) (node (lf 130306155323595) (lf 1044926379994693668) (lf 130306155323595) (lf 130306155323595)) (lf 1144050661371723958) (lf 9150368779262130241576)) (node (node (lf 102266259734699) (lf 93463052107784) (lf 102266259734699) (lf 102266259734699)) (node (lf 119311441748167) (lf 9224281855247157641254) (lf 119311441748167) (lf 119311441748167)) (lf 2105599) (lf 9371765743541136310324)) (node (node (lf 65424633159703) (lf 129749620391948) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114587351) (lf 1108000964973576260) (lf 17114587351) (lf 17114587351)) (lf 3342661) (lf 9372026969911710318676)) (node (node (lf 1548465) (lf 127552879132686) (lf 1548465) (lf 1548465)) (node (lf 16846250155) (lf 137454523727976) (lf 16846250155) (lf 16846250155)) (lf 3375485) (lf 88520215789582)))) (node (node (node (node (lf 1207006484530167821) (lf 17247535140) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 179226167328839) (lf 91264028819478) (lf 179226167328839) (lf 179226167328839)) (lf 13577380161131920359472) (lf 7527055287578597376016)) (node (node (lf 1319071) (lf 1157554862176436328) (lf 1319071) (lf 1319071)) (node (lf 936862535504150670) (lf 945864778902454308) (lf 936862535504150670) (lf 936862535504150670)) (lf 69827377979483) (lf 9150512894450206359592)) (node (node (lf 34637770743847) (lf 14093533192) (lf 34637770743847) (lf 34637770743847)) (node (lf 14564368585) (lf 1125993373518823466) (lf 14564368585) (lf 14564368585)) (lf 3326221) (lf 8855392020763685584954)) (node (node (lf 1531963) (lf 1062964968028782604) (lf 1531963) (lf 1531963)) (node (lf 1712289) (lf 9002956972751445442630) (lf 1712289) (lf 1712289)) (lf 3359067) (lf 141300800765985))) (node (node (node (lf 9346855575561) (lf 1157533967294447658) (lf 9346855575561) (lf 9346855575561)) (node (lf 99135754527527676485861384) (lf 137447141310486) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68727597867093) (lf 9150485864056349065240)) (node (node (lf 127005875314855) (lf 93461307031560) (lf 127005875314855) (lf 127005875314855)) (node (lf 16174948553) (lf 1099008059235991588) (lf 16174948553) (lf 16174948553)) (lf 1144052860663447738) (lf 7600977387255553949740)) (node (node (lf 3288719377) (lf 115454224023564) (lf 3288719377) (lf 3288719377)) (node (lf 14698569931) (lf 9002956957358282653738) (lf 14698569931) (lf 14698569931)) (lf 3227941) (lf 9371864833728054919240)) (node (node (lf 8389107741) (lf 1108019656671526924) (lf 8389107741) (lf 8389107741)) (node (lf 16577781927) (lf 127556905664586) (lf 16577781927) (lf 16577781927)) (lf 3342697) (lf 141300800765960))) (node (node (node (lf 2080579607) (lf 141302814277700) (lf 2080579607) (lf 2080579607)) (node (lf 129206509478091) (lf 15838576662) (lf 129206509478091) (lf 129206509478091)) (lf 69827109511283) (lf 7527046288075924013086)) (node (node (lf 101166882300070) (lf 134148203397128) (lf 101166882300070) (lf 101166882300070)) (node (lf 64327672045637) (lf 945847186716393510) (lf 64327672045637) (lf 64327672045637)) (lf 9445872513899808129212) (lf 7600878309163263246382)) (node (node (lf 1491124) (lf 945847186716147724) (lf 1491124) (lf 1491124)) (node (lf 16980353181) (lf 909835981346619460) (lf 16980353181) (lf 16980353181)) (lf 3359035) (lf 8855419052257054507084)) (node (node (lf 12819292335) (lf 9076563774274997141518) (lf 12819292335) (lf 12819292335)) (node (lf 9150666052578913616040) (lf 9003056058540317540434) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211639) (lf 141300800765964))) (node (node (node (lf 14698373279) (lf 1157552661139882058) (lf 14698373279) (lf 14698373279)) (node (lf 129756332400842) (lf 93463052107812) (lf 129756332400842) (lf 129756332400842)) (lf 2039929) (lf 8855256902879259574312)) (node (node (lf 1417261) (lf 1062942977795899400) (lf 1417261) (lf 1417261)) (node (lf 135804116164807) (lf 9003056034351061729318) (lf 135804116164807) (lf 135804116164807)) (lf 3187075) (lf 9372080995515052818484)) (node (node (lf 16577454263) (lf 137447141310476) (lf 16577454263) (lf 16577454263)) (node (lf 17114587295) (lf 1108013059601662020) (lf 17114587295) (lf 17114587295)) (lf 3293511) (lf 9298140915524447191126)) (node (node (lf 1515681) (lf 9003074035555431710734) (lf 1515681) (lf 1515681)) (node (lf 68727060930637) (lf 135255768875116) (lf 68727060930637) (lf 68727060930637)) (lf 3359103) (lf 1157540562485264398)))) (node (node (node (node (lf 43433863553039) (lf 115459526115364) (lf 43433863553039) (lf 43433863553039)) (node (lf 117661570236615) (lf 909820588183601174) (lf 117661570236615) (lf 117661570236615)) (lf 1153054011328954544) (lf 7600977371862391160848)) (node (node (lf 29140078370853) (lf 1157562558757945448) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465229) (lf 1098989367538040868) (lf 5436465229) (lf 5436465229)) (lf 68727732002875) (lf 9298122875837170237480)) (node (node (lf 97318524510375) (lf 1062977062656868360) (lf 97318524510375) (lf 97318524510375)) (node (lf 16711884953) (lf 9076689890457726533674) (lf 16711884953) (lf 16711884953)) (lf 3457297) (lf 8855401027962940342330)) (node (node (lf 16845873339) (lf 1126015363751493644) (lf 16845873339) (lf 16845873339)) (node (lf 1892581) (lf 129755660517446) (lf 1892581) (lf 1892581)) (lf 3490145) (lf 8657141768))) (node (node (node (lf 114361021759633) (lf 1157552658992398378) (lf 114361021759633) (lf 114361021759633)) (node (lf 118761216090310) (lf 945866977925742614) (lf 118761216090310) (lf 118761216090310)) (lf 13724936103172250681428) (lf 7526983236581629083676)) (node (node (lf 126455515512999) (lf 127550328242184) (lf 126455515512999) (lf 126455515512999)) (node (lf 63227757764691) (lf 1108019656671526948) (lf 63227757764691) (lf 63227757764691)) (lf 2072701) (lf 9371864818334892130348)) (node (node (lf 11879702701) (lf 134148203397132) (lf 11879702701) (lf 11879702701)) (node (lf 6241869853) (lf 127554758180906) (lf 6241869853) (lf 6241869853)) (lf 3211559) (lf 8043744296414825070664)) (node (node (lf 12685058221) (lf 9529638926) (lf 12685058221) (lf 12685058221)) (node (lf 66528037642281) (lf 129755928952906) (lf 66528037642281) (lf 66528037642281)) (lf 3342701) (lf 141302814277640))) (node (node (node (lf 47830836387863) (lf 141303619682372) (lf 47830836387863) (lf 47830836387863)) (node (lf 128657491853515) (lf 16509747222) (lf 128657491853515) (lf 128657491853515)) (lf 69826975260727) (lf 7600959365160463040542)) (node (node (lf 1044936280432255142) (lf 4563697672) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14832804051) (lf 1107976775717650470) (lf 14832804051) (lf 14832804051)) (lf 14093889002893308837950) (lf 7896134300734210031662)) (node (node (lf 64325524299813) (lf 1107976775717404684) (lf 64325524299813) (lf 64325524299813)) (node (lf 6376054863) (lf 13556596804) (lf 6376054863) (lf 6376054863)) (lf 3375425) (lf 9298276018015710412876)) (node (node (lf 17114325151) (lf 9530015758) (lf 17114325151) (lf 17114325151)) (node (lf 7315742763) (lf 9003074072938827055186) (lf 7315742763) (lf 7315742763)) (lf 3342711) (lf 141303082745868))) (node (node (node (lf 14631256220) (lf 1157559258209747018) (lf 14631256220) (lf 14631256220)) (node (lf 1695823) (lf 1062942977795899428) (lf 1695823) (lf 1695823)) (lf 66528306077785) (lf 8043618178033072422952)) (node (node (lf 59926672416805) (lf 1125993373518610440) (lf 59926672416805) (lf 59926672416805)) (node (lf 1108004270019068102) (lf 9076861025044543668262) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3350935) (lf 9371864823832450269238)) (node (node (lf 3825639465) (lf 13288128524) (lf 3825639465) (lf 3825639465)) (node (lf 1827033) (lf 16375513156) (lf 1827033) (lf 1827033)) (lf 3162443) (lf 9298276023513268551766)) (node (node (lf 2105505) (lf 9076897040647423164430) (lf 2105505) (lf 2105505)) (node (lf 13429788193594314408012) (lf 137455329034356) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 5756068777307456864272) (lf 17248141326))))))
set_option maxRecDepth 524288 in
private def p19742 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21aa380c4f509e60f5c277878f0c721aa43a483c30dff001c3df46fd87ee0ff436746f189ea13cc1ca839103fa07e406b823f07660f3235fc1a902b51a4e0d481588c97082c310ccb1014d14ee0b5844c80e314ec27784f10ec613d43ae81fd03e601c408986bf07f21f02038c1f903fa13bc378869301ae14ec278876309ea1d741ca81ff03e6044c01f86bf0c420fe464e87df001a00dc32587fb024e03bc038802a8de314ec27784f10ec613d43ae839503fe07f40f98113007e1afc31083f910461f7c04f800d0de2013432546ef80021efa33dcc210739191e1f7863589e213bc646461b873a303c127453b89ea13c40fe81f3081a14ec2f9c3ab1916042229dc61b02ba13c427a840d01ee13bc27987610ec61d741ca8391071607f40f985f3086e1d440848c8b073e0e9c171863508f20ef439b823d1856218429d88288c6b208462c88568be713d427784f30ec217cc3ae461b89e213bc27987610ec61bc42e18cae8be713c427a840d01ee07f40f98109104e322c1d3889b10be0ef41df85e3840e171e65880a48b8713cc27883ab0899104628285c6881b10441d0840c87af0f5c1cf83d48b231ecc3d5822d0f7d140e0fe81f901b1011627784f50e1a13c438885030dfe0fdc02288a08a07011423dc395071609f220cc21503c308240c1cc2d0ae102861c881f918e1011627784f30e1e13c43888cab008a0e7c1d383ab08de1e6444e889b08fa10dc21c847b0e021bbc028804b0c8e18d41a381b7014201b40c18522814313bc278871109e61c3c02283a719560eac44d84370e0210e43778391009618d41ca81fd03f23292022c4ef09e61c3c2788391071602840228309061a1c0431a82e300961132022c0a109e213bc279870f0e220e441c58045085a10dc1718700830714042958084808b32ac1fa84ef09e61c3c27a870d09e21c44272839503fe07f40228647068e06dc0c184cf03c217c428085c31965011627a8cab07ea13bc279870f0e1a139402284850bc6140c2e287070c36086e09e82a7083106d60da84ce808b06140c08635008a1bba0c1c1b7068e121426785e10be617c209dcc1301cd028627784f30e1e028433d8183057a13c4655871109ca1644380813b0436121421c86ef0dfa1c1c30d8001009618d2383c39503fe07f401f46fd89ea13cc3df8c4b079d086e27784f30e1e329c1ca8391060e0c2c38386fd074a086c11f413b89de13d4386813b19560fd4272839503fe07f42f185030b8a32ce20c82a7007e186a2c8c43706120d0c24282d90b22178262cc4fd041514ee10284fd8ade028e62a80a8814313d42788ca7080e098c20480f7195613cc062853b089611341d282d302ba028c1d980a1104913de62c80b081430284299853909ee13f429e856d041602c44154cb18a7231862cc856c8a7713bc279870f09ea03142788ca7080e098c20480f719561c4465883a5114a10dc65980a39042215c051853b18c2082a659c4f1194e13d420481f907661b62658c4ef09e61c3c2788711195f10e44524cad87720e92655c4ef09ea1c34279870f077e19ec1dd8ca983fa07e40704087836e021a653c3e907d60e8427a84f1072a0e2c0fe81f3021209d42084ca58486038437e80070cf5328e1038ca1873a159464fc5e90b45327642087df01f2208a0aac1a902a9326e0d6815a9933109c1ce48078082201a64bc1ad00f131061338c40992b13c42778c93867212d262dc54518b60852648c88d191f01044054c8d835612da645c4f509e20fac20346d9828e035a32fc7d10fa6080232cc65f003e007432c465f8cbe006c36c4c8981ae03841d980c28ab714bc0cc85070ab5321e1f983a48b2317cc2c8459f8a0e167c1bd4c85902e20541004c83870e090a0d3c1a7190305d40ad4c7f828e31f60df810898f7026c6388391040131e61f783a498ef0e9c1d24c75837e051c1004c73862e0ac4121431d81360c740374c71813601ba38dc39d0e3602ba28dc5d90a3531be1f8826098db0fbc63645578bf2155a636c1ab01e930762f9852a8d0717642f646818a8e16e62f485b88cfb13d427986830cfa0ef434045778b3215da27dc4fb183931ae08a80e898d304640744c67815e31960538c59989214f22a7c4f509e6316227fc4ff0a9d318e2a7820718c313fc2b74c5f84a630fe61f80e898bb13fc2a24c5b89fe15e228cc5eb0a31315e1428c568e1713d427983c107861c2a62cc3c107861dea62bc3dd1887310c1ce45838bb2160a62ac4ff0a75314e0548c519892151a2c6c5990b19313e00887de8b1717042c54c4d873a1c6e29f85eb0b491c6627984f10e3210e438d4c4b873e13d4279839507220ec411f83d6989317a429945118bd21442623c3dd188b30f41284c0f981e160a621c5ab0b0a094a620c251185e081a61fc54d0b0b16642c24c3d8b0a0e7427e85aa9877094c61cc217186f307c2c04c3584ca30ce1288c31841630be2bf8c2d8bd21592615c4f309de0bdc23644f98a9213e429f80ae985305bc0584c2781f62092612c2650415308e1ce82171843169460fc5eb0ae530762a580e698230e7460880e8983717642a54c1989f6305e2d3839c982b0bec2364c13873a30462a58c0f8bb2169a606c549181717ac29f4c0989e613c4277847108da054c1cf844c980f05e41db846e980b07f40fc80b501b1) (ReplayFast.packedGroup 6 0x9f41f4805d051e00bc09783b90442090c1d3832480bb0fd402184ef09e20e540fe81ff007e1894153813d012a001400c84f30f2613941c8823f0e9e0ef410d85cb0b42148442e8871045e00e2024cc5b0161011e09380f4800b13c427781ff072a07f4002803d0c49001600282d300c21fc43f984f109de012402787a30f9a18ec3298003000200342e38208800b01cc0308801046a001427884ef09e61e4c0ff838303fa07e40f5877108761bdc166808d0fda199402387a30c76000c000805d0e9e1abc388821901ae02d4241423580c21fcc039880109e213bc1c8838b099e1fda047c109010f09d4206406183fe0e440fc806f09e213bc31d84ef09e20e540fe81ff000a023c043803d0c4a0e0c0fc81eb011a199400d801d0dda1dac10c878306f2017c03087a50e2200040bd80b50d5d021e27884ef03fe0e440fc850709e213bc2798793008607fc1ca81fd03f200f40708086811f142402184f109de13cc3c9874f077a1efc2798005076213c4277822300861d3c1528793061608341de82350afa1724293807303fe0e441c181f903d60234332808f0a020bdc3e3806f0f9218ec23e806c8a1313c4277874f03fe0e541c881fd03f200f431280030a0f01bc31d45018f5601cc3e384f109de0e441c587bb099f0b8c16a8770890b0ed4615400589de13c41ca81fd03fe00f43128391072a08fc27a84f309e213bc1c5800507ae1bc41d3827d0e1a1d8a241c4f109de1dac3b486ec86f313cc27783af08d9021e312851f0d5d01ce2f980870a760e840394087810e14ea1aec3a9075e0e92002c04309e213bc1ca839103fa07e407082410d5e00143a740df89ea13c406f807080c313c4277873700c21e0a1adc5a10a5d0d661d8824282c313d427983b1079d0186030880e80e70e541c5807304f9028604380ed0749021e0fe81f30756044a039c4f509e20eac204404b808613cc2778731077e1a1a021c1610096010c3f3404b89de13d4025865109e613c4026804f089d010e02184ef09ea0e540fe81ff007e188c0b0838b009619441c887c7006e2004050863900061d2413a827d047e0fa4147826100e600b2021c4ef09ea0e540fe81ff007e188c0b0839103f217cc3e380430d5200043b0404389de13d42f98161010e010c3a4416189de13d4025865109e21e44279878f086e10e4380404389de13d41ca81fd03fe00fc311804b0ca21f1c00180430c71021e27784f5072a07f40ff803f0c46021c0f9839102c2090c08483cb191505860f981fd0225021e03884f509e213bc367840d0dfa313a025c4f109de13d43c884f30f1e0e540ff81fd03f207cc0f5803f18f6188c31c804b00e2003c3d0800300021d2435485f30fce10e437a808701bf103437e87de810f07f40f98ca918fe0f2c042cc8b0225012e1ca804b071609d2025c4f509de0214025876e810b13bc27984f50f1e07f40f581f303f231ec31c8185061a0e540ff803f0c4613c43c8809109ca0e4421b80870a02148c2f0806d090a000c1dd82430e91012e27784f503fa07ac0f981f9009631ec31c839503fe00fc31180850f0e0cdc06f8749000601043dd40df89e613c41ca83910716090c171805307521132042c4f109de13d43c881b7010613cc3c784e507220e0c0ff81fd03f207cc0f58321010a0de41ad835d06b21d9c331877d011a0a3c180845500fe1f0463d863901be06141dd83af090611bc2f081530a021bd42aa843902c102161908083010a01fa192c109081102160d4824509e213bc27a8791036e0d1c0488395071607f40f980850a5214bc28485070b2e17d419282bd099e043c367827d0a55133e27884ef09ea1e440db834709e61e3c272839107160fd4267842d086e0b8c3b7452b83e607f408484f509e201c420686fd1939012e02585010a5613bc27a84f10f2206dc1a385f181220212043c4ef09ea0e540fe81ff007e188c2f8852b09e21e440db8347012213cc3c784e5071610dc26783f5010e003c13e8070809713bc27a809109e61e3c291804b0c720c340c2806a809713bc27a87fb0dea012c0b5880c8ff713c427784f50f2213cc3c78439072a0e2c40685f30b8609f23e0c4f309de301a3d9c4f309de11ba3b4c01f0ffd1c063b780510de9037e1ca839103fa07e406f82410e01164e2838592809713c427784f50f2213cc3c7843708721dbc02586f48ec331c431c470f845a21841738852800b0f04002470789e613bc3a687690f02083c43841b5887206d2377c5910e0d1a3e27a84ef0d1e0ef43b0468f89ea13bc34787488a3f0efc37745058a0a147a383c84f10ae08c43d545d78bd6175a2c8c59104661c1a2f9c7b30be51bf627a84f109de1bf438787908f670ea429d479983fa07cc08986fd0e1914ee27984f10a75170e0b585c28dff32c410445f380e217cc05086fe8ec30f0c35446ff83fa07e407083950722090c27984f109de1c043b083f70f261d3c31d86af077a1bfa2f9c4f509e207f40f985f308191d861ca8391048613cc277889710b21f04119868f0e991d76430826511011a3e1df868e800b00143df475189e213bc279879309ea1e441ca839104861d3c1de80030f7d1cde27984f109de1e4c22e87828e1f0fec36a470d89e213bc27a8791072a07fc0fe81f3007e044c31286d500220fec3ef46fd89ea13bc37e4707845e)) (q (ReplayFast.packedGroup 6 0x148a253c4df0766226426f853f008a00641d1803d09be0ee41c1839505360bae17584a68a7f0ee41d984a48a5711e423044a789ea14ac25383c3077e1ce2253c4f509e61d941e0873a88b7033c05842eb8952090619b826082671b5c27984ef0dca116c37040b989e213bc19a84b4816f17042ed403d807a02dc1da88a7111a0bac40540b7807a0ee40fe83b103f20364022803d077202dc26183b507220e0c17e804500320ee40f581fd02660ec42538898816f00f41dc84de807b00f41db85a7008a00f41c1801907220edc17c81fd03d602e40988241016e16a2120c395076622641c88241090502e601e83a30171148e27985228a5713d4279852a8a670cec25a452590d622741738888807b0e441c182fb008a137c261801903d607f40998383072a0a6c0ff808d0a4a00640ff839503fa1b7c32d801d007a1862292c61710e112a625488708a4715f42cb866f077a19a2261c83102322112241c4f30986120a284c0fb01cd137e0228019074607f40f581330be5130e27985250a9e1422254c28510f9120e2928743077e1a2a238c0a9036b0e7464f8532817306a407a80b902b501163ff81b5008a0e8c235c1270be506d60da83b506f201121b0c4f309de010c3c583bf0d45073627a84f100861e1424c8726836b01141d184f109de323443888ab008a0de40d4815b08d601141bc83af094a140c44c851f10620e8c1cf84f509e613c4277847102da148c1b081b5022a02cc2a2855d0b5a073460480eb114a102421188a107b60e720e6c4a9093e120a0dac4ef09e611c41d7889908aa011407183a309e203d40a98c09114a06d42be85970ce2199c21c866e836b147c27a84f309ca073426f85f70bf617e42e485ef0aa6046c09c8135054a19cc35284c1098606d2291c51f0a461254249839d0b4a17ac2b9853f042a153c058450789e213bc28384a10e4a125c3914617911a0ba4405437983520de22f9c1a901e917b60b7880a8bcb302c2b345e19942082a283c4f109de141c38e45c7983217b22bec4f509e615f2254c4f30a06129433e84a907820efc38a45c5914e0bb440545a78b4e171c43945a78b8a169a2e3c86705d6200a2e2c2e705da2012292c4f50a4916a60fe81f9191202ea022c4ef074613c402285a1835a12da254c51f09ea13cc15284990cfa1cac1e18712854b13d427984f1095101161528391070601141dc83b7060216822d3c88f05d2203a2b2c577042d149634d854f0e81147e27984ef00861a3c29283c10e99011615281fd03d604bc02287ff076a0e8c147851f04c1011615280450aca11ac2d0c56d1921129e27a84f3094d15961d783a309e613bc1c8838308e20b9417d833704c2159412f4597877e0f0436e456590e209fc10b85710bd21594131885d0dde081a2bec6eb0cda0f0c36d404583d607e40bd82a5008a22aa2b6c33705a101161c18391060213c44388831114e202c176816f008a1c1424b8703066e010444645558ada081a253c6e90cd60efc373449f893e129c000454b8b520e72297c4f509e614bc38586f9077e1bea297c4f509e619dc33c83bd0ce9148662680b0854b211443e839507060a941da82950a4114a61f284f109de1b943718499092e317a290c3b7076a1ffc0fe81eb025e21c445583af076e22641f288310a4214a40b6846b18122294211839d0b4a17ac29f8325016114a629083b509e613bc1c8838308e2055c29482fa8a571a5434b83bd0d1114a6019807700a60b3a292c4f309de1a3c3564521876e20c41d783b5094a140c278815b08d61484192867d09321a64291820f0d190c960668824854b0f943ff82a5064a14a445385250172056c0cb80e90a9617642d38c991155149619283b907660e441c180330602129429288aa8a530ee41d983910706045401983011156229c252852587720ecc27a84f3113221c440582ed0a4a01dc168888d06461cfc3b983bd0ee914961dc84f509e6056c05b85210a46126438f8721077e19f2291c4f10d3e153c3a245218d1e1c1a152c8ab114e0f941d1839f09ea13c429085d90a960de40cb80e701ee10241524521884e305a28fc03300ee0de2284c3bd0d39141e3bb84990ef114062d6839c899f16941ce44a98f1a1a9c1e18746894b0e541c8823c894312a4250800086f307e40f5837889070e7423ec4a5093a000220bc26304a10de60bd815a864b0e541c183b905290c361168206854b1f8c07e88a0846b1f8c13488a084371acc24c86c8838f185c30f80210c1d037e3ac875707f21ae2042c479108d01ce32c861c80df0da4271406d838e135a030c2b106960e6202ec4ed082d0016224835109a9000e17082ce800313bc278839503fa07fc01f8625012a13cc3c9839103f201bc31d8185061a01842f2852500021d3c001806c800313bc27881ff03f20e44037863b00c21794292839503fa00fc31284f30f260c340c28095000a1abc000806c800b13bc278839503fa07fc01f862503f20e44037863b0ea208fc002805d07960e540fe81ff007e0e2c0fc81f301ae049c017828f035209d404280ee80c313bc278839503fa07fc01f86250ea20eec02184e50716171410d83f504fa1e643b1405d89e213bc0ff839503fa07cc01f862500ba042427784f10ec61b5400880de80bb0e540fe81ff007e001427884f507220e2c0f981eb04ea) (q (ReplayFast.packedGroup 6 0x14fa389c1ff182e0e7460d8c6101ca20d40228206836b03e40da454f845a153c109471182121032386c89b01a21f1a0b0c3a702c11c2e0c6848c8e0f0c5c187821c8e0b16ac60b43c588f20f12381c22707a1050e019802d028600fa36ac2d30da91c0617286fd85a60b3237dc11915b91b660ac81a70db61be436c837d09c51b2613286c8837f06fc09f82008df312f425b834d0db11bde3ed87d904011bd6190855e8de3305c2678c1b181603a433580b28ddf0b5422146ed88f21102375c26904ca254a2a0c0b70a811ba6142824e8dcf0b9c10a46e5855a0882371c083002d1b8607e80148dbf089c17282228d1f1a3c2c346dd876208822fcc2650bf11b6e25d84b703b601ba26cc4bd096a06f426c46d98386136236bc18d09151b5619082ce8d730b7416744fb89f614da311c623182e160c36a826504a20c841ce8c610d711b562d88a8e8c4716c431146cf982e0e742c18c610d930944362c3210d730b3c339c2d30415188e3118aa68bf319cc1ce827f18c217e22e5c339059d0b7e16f82ce8b270b642c985ca8b93089c2e446af86de0b42356c31105991aa625d84d903ca138a353cc490d1119a660b839d0b06318433442c18582082a352c39d050a1592351c515002d188e31186248d3f15dc10a469d8082282234dc0d3017d1a661d483a4894f129c2a64697840e005434ac5170add1a3e27f80e48aaf155c0cc468d808228e2344c0cb01491a1e02089be8cfb010450d4679823205bc0594677823202ca33ac67b042919ce132861a864b3284192419387a20f340c98313091519c607d85fa8cdf305c08c866d98360392335c19702da056a334c20b05820942333c11901c919960208a308cc708c410a465b850a30e4127419f833e0562329c19701cd19460ec808c8c7709a431cc037002918960208a0e8c4703ec2418c49015218760ae85c08c3305ac2e045c98b92088230bc0d1014917f606280a48bf7039c054855d832e15722fcc2210bef089c10345eb8186030408a80c501ca17a662880a48bb314e42a685d88bb713fc2ecc0a501ca175e0628115017d173e23c8461899e175c23045cd8b3e17f21ffc4bf08260ffa2e4c27f049d17060d681588b7709a412745b181f6166660b8c1b01ce065c0ac815d08e1158e0c3817a8abb05740ac44e9850a085a050c03d014101160ff804489bb063c63a408981220222240c4e709b9024e275848080d7024c03544cd89d2133220ac4ed082914c62b185308a2f157428b45158b321452287c5990a1d16262e485888aa717242a945af8b82173a2d5c5d90b75144e2ec85128b3b17ac2d8450b8bd6142a2cdc5e90b9915862f485ae873b16ac1ce437b8b3a0dea0f1c59b06f502562b081e28073025401c45ad87da148a037c4ef00dd0016278800480db13c403645a9831e1b6201fc09d007d023604b808c883f13d420f441d89ea10722afc3e504a1136627884d8891f13cc24744e389de138a246c4f30919122e279848a89c313bc27044d789e2135a26ac4f109a9134e27884d28a0f00f43d9446b83c606642ab855e87ab0334058437987c20f8c1ed8b26853b0f84173832318750a5e14e8381052d0c96132820683ff07fc3e083d5064907fe283837903fe0e441c181eb03520564180808d059a014403c4379864a0de401e8127017e11ac1d086f08aa317e42a845a589e213bc25a45a3983e14d2283c647070600f427984ef072230542d183f10a0d168e19281fd03e606a407981130b4300f427a84f3072a0e441d3823f0799141e1c58383067a0e4417c88ab0b4e06a428341b5836a0292241c5a307390c964388483064a1f0441844a5987a094c19084a505a1120e24185298c8e22aa252c2e51845120e19288310a520e541c1848307e206a412080f5024e0a6a241c529114e109c1928831072a0e441c1829510fa06a40ad830105a20c8425287ff0b8a120c1f58c57114112960ff839503fa049c01f802e89072264192883101ea129405a84828b2f30dc12945298a520e2c1c1849107e20cf41f5839105f213d4278888d0b4e228443e8507064603b43b9877707f21b122aac127018514a61c8838305f213d42788395111a226445385a70856165c23c88a50a7e0eac29488a1047a21741ce822d0b561d143a0859907ee15522cbc4f309e213bc3bf8781093206a4390457d992a22aa2b9c1e10425153e0c182068a8b05b40ab4325807a151427984ef08da11bc172816d113221c43e28325046201222a2c0ab06f114fe01e83a48a530f6c450452389e213bc299451d807a13cc27783910706305226fc2d50411130e1168204894f166428e43d5807a13d42798395072207f40fc80d7047e0f52099c2ed042d04b66138844807b04cc0fe81f9007a0ecc0704045906e20fc1168834807b04cc0fe81f9007a0ec406c403d808a137c1c1839500320a6c0fe803d02660e8c0fc8241094e04b41dd80d8894f0e8c175c4f109de1682099c13307662264099803d0a7e0ee41c18395008a006414d83a305d504ce291813307622262099c523094e00f40228019074613c4277839507060a6c1208c93025b0e0c1ca804500320a6c0fe81eb025a130c2548899075e04cc44088b10a522122099c383072a011400c829b03f207ac22a817b0265148e1dd81fd03d6129c0228019025a0e541c884c30486) (ReplayFast.packedGroup 6 0x124c1d2873101da1b4a230c1ff07c200f424a88a7093e1184418850118ba17b405844618186088c0b682e508c1127e0ff803d072a0e0c08a822105321c6c0938830892b07fc248838b0706121419e81ff090a00f427984ef111a0c8c1d286c70f1603b424f4417808a2282043c0a1077a021a0b0c3231119021e02280871141023e0ff8c86810f13cc2788045072a0e2c02582730ebd012e132885c808b012c022808f010e21dc050c85104661eda047c08f01420f8424a88aa81431684050804b03fa07e40f981eb190a08cc3d340a18e42023c1f584170096089c04381fd03f20e540b0804507060a64050812701b2168428f83610b8604542998501105631742d245c389e213bc2498c8d0ec514ce0508721011e0e540b0804507060a6409380870b42012c0fe81f901b20d84113851f07d609fc60b8583049e094c1318267092e14cc3f545a5819a02ba2d0c08711310d8611384f309e20a941e083bd0d5505860258227025f00f411040eb845a2172043c04b044e00f427a84f3074e0f32025c04b113203ac1318087074e13d401e84f3079e031402284f102c20f6420480f706c204bc2f183e510390d8642883e5106905860758263010e217427984f5007a0e9c1e780c5008a13c41b080f708120f9c10385691836160c455887d02c221121b0c0a1022a04bc63180e4825f178c40940eb89e613d401e83a7079e021c06284f1081a101c07b83d9108a028408a80e50a8e31240528824810f011427a84f1072a0e2c1f58087074e09d420340879132012e02280a1007a13cc27783bb06c204bc0ff83eb090a16842d2808708de30140258748810f04bc02280a109ea13c41ca838b01d6021a2d0c1ff090a0e2c1c18635067904be09783608ad70e2c1c182cb067904be3e0812e840b328410243bf87ca0efa291cc5d0b6d0d861b08523115514fe1d583a48a4b05b40ae81568a470f9c175449587ce01141ca838b04ea14ca1dfc68f049d012e1df804a825f04bc0504361892a0eec291404b809612841b04523872a0e4412143bf89ea13cc27885230942125c396872f077e1a12291c4f1039a127c1df86a1093219fa24fc4f309e21e2424c8728892b127c2118045014213d427984f109de148c2928851110220ec23c874b0e9a126424a8715073a03ac63087270819149642e808f07c2127c21184f309e213bc29284790e961d3424c81a90e2914961ce8c61040e099c3f4452381c6023e022808e893f0eec02285c310fe22b41f08427104e14042418c55185a217c27a84f1040e098c38687650819105e1d5803d080b0fac1d2416187c6028408a84f509e2039407480f70942105c20640b983fe2112022c4f309e213bc1ca83910a7e05840ff85a1047a15ac05c8491093e01141f1883f109211e43a584950e9902e62b5840507220e540b085a1047a14fc21683e907160e0c36f8523113e02e417182f90a4a1d1c39e452387d2148c05c88aa8a471b7c2b5816107220e542d0823d0a7e10b41c5838305c60be429185a70e79148e1c1856b0722058417c853f0b42101436f8395047a13cc16a85228dbf05842d085910809011602283e30e7515ae050816103fe1f04097c1fd03d604ba291c88f08f2169c3a1449f8a7e108c20281610b42028408a84f509e2127c20682630a46120c61682070e461c9407c87128a470114651449f82c207fc0fe81f3021110160b081ff09ea13c40fe81f30e22205c0b085a103fe20d429f80a1022a098c3e980f9093e1014431449f83fe20d421183e30e2505860b0885c880b0fa4291416187160e4429f842d0ed20b8c38e856b07d205841d380a10ede03dc20280eb0a66097c190803d093e0e7436f888c893f00f444682d50dbe14e441280a90e32127c3b3476f87d215ac0d480f28ed31da4147838303d6023419b807b0ed7013c167476987d209022b5c53f01420fa401e81fd03d604c41478221044a0974130822705ca098c19082070ad6162c164824111191d9e44f86170f9513f627e82068ecb03dc052453f914a0fa41d5853e8e4f098c1034533814213d427884ef081a03ac25b40a18eca02841d588a481431c84050874f114d058627884ef084614cc39340a188422094050876707d221140b087690a02315405280f90fc51da627884ef07c614cc45547658e3a1d9a295c4210a551b7e2c68c6105aa0b2436f82088593109416a82c881431d9c1f4803d074a03c4202825f01ee0e9c07a80a110ba209444c88a502c2029429c8c61066e223416a876504111d9e01e84f509e20e541c5808f07d60e941d38275081a03dc3f1887d10ba209444c826702c2029429c8c61040e1d9611987c48ec722bc393c421084a22c424288948bd317a407341618e42031439381608ec310442964751994208223a7c48519211d2644a804110211d1e44482d5113505860b088988e8b13dc0524741899e16741e4473f8926125c621473b90ea218c116889e8947124c60b449b8936128c000473987ca13c427782070ad231842c1839d0abe108c1908737896a22aa047c4f509e20e541c581fd03e6023a390c1ff09ea13c40fe81f30b420424206826311322094390872781a21f12392c1fd03f207cc0f58821190a08b440c472383fa07e40f981eb0fba1f54116865e8e4307fc422885d10e2226441287e301f208b42f1471d87d2)))) (q (q (ReplayFast.packedGroup 6 0xf3c06287c5104a1ffc07d80a50bd614d405a850b001200d4017417d810e13d401e84f3017221f414181ff03e607f4022810b079e031427888a1104a03ec36086c3014a0fdc1514089810e022401e84f509e622641e783cd018a089c0be4235810e022444c417d90e220c4405817d009205b40b78507114d05f6172817d0b890846213839c82fb00f427984ef08d903b602280ed1145037e27a84f101bd04be0fe81f903e607ac09782690cbe0994097c04510b2099c3ef4087810e08440fc81fd07960382043c17d10fa0844062817d008a0e541c58087075209cc20b823503e607f4022810b09e613c4452882510ba211413280fb0d7a04bc35d42a3849e09362c28538846b021c0be83a1007a0e541c181ff04420a6412680f1022a049c10883a9050603141d088a5106208d438d424d810e08440ff803d044209fc20b83a9050603141d084f109de03dc452882510ba029413285390a6e16142d5824d08060c842608736825f10e421b864a81d713cc278875f07f21aea06cc2670c35021e0438825042207f40fc80d9008a0a8c07b80eb108a03ec45040eb82fa0e840ff812f01d603c2151c283090631242fe8210850701141ee88a0847b3184104421182fa21f402288a110ba09941ca838b04e60844043889907ba13d427984f1104a0eb42418c49185a309410382d306c2113c0ae8471014e0fe41e1875a810f0114450817d10fa13d427984f1072a0e2c0fe81f310ba09cc1328071010e08f4213845711561d7c3ad864707f2042c35d423d8742024c21582eb1155021e42e804511420e541c881fd03e607fc11e85910216021c35a4235884a108c2be888c842305f443e804511420e8427a84f307520f5c42e88a5044e0994108842508421ce404980b88423217427a84f307ae089c0be887d008a2284132820718c20f741ce4203878202920becc8f02fa22320f1c5ab0801060602183f7000105f61d0817d066e097a0bec04508f5009e07484a7004d024e45384851119023e26086bc8113022420b887d009601141ca838b04f221c40ff81fd03e6011408783dd09e613c427287e3046a21143cd808f01fa01c414082830d7a1aec26084c908f211fc2e68480811f00f427984ef0c36093c2108581114e307c23682e50421022629d88a4810f13d4278873307f21cd2025c08709e213bc0e6804b0112011427a84f309e20e441c1851d05f2169c3bd877f11420fdc1c1804b0722147417c8089008a13cc1ca838b04e61d543878870810f021c455404b810e22ac6488417007a31e402583dd07be20ea025c03d18f2105c02588450c4621f2025c03d18f2105c044804509ea13cc2788395071607f40f9804b107609cc41a810b04ca1aec3af83f90eb5012e0258485114d012e01e8c79082e022402284f509e613c41ca838b03fa07cc025810b103a09cc07d86bb0d9a0fdc368404b8842105c113804b011e089c01e841700960eec11185030186229427984f109de112c22682cb02a612e2047c485007a07e40f5851f08be14bc05f817a809700f427984f109de0454111822104fe012c07480e5032e03ec25c82cb0896209a025c54d0b0a012c1274089810e02240478045007a31e4451408f8112038c04983bb03fa07e406c83c3077a011427a8395071609cc04786908127024c044c089064213c42778181008a00f464340938126089c01e8221077607f40fc80eb01c202fa075c3950706049c14c4085810a05f2049c0eb10e102261de80430112115c45380930776021c39d84ef012613c428e81cd867206060d684b882fb00f44588c791091024e04483bd0086115c04988a681430b2c17e409381120ef427a84f309e2024c22588a5085e10c43b64093890a0e441c5853b05c502260438045007a022443c88a318f2089c022803d10820f94049839d0b0a094c13f82208127011424f886c8113021c049808900960282047c087011e03b6442826510c5023e01e808f04ca31e441a408f807a023a049c03d07ba0f7c442808f98f220ea044cc450141021e27984f10922021c021841707b60a9424b8493098202240478093188a112c43f409389ea0e541c5804504e6120c6168757008600f427984ef05a615ac236875308b2082c430408f808a13d42798395071609e43ad4089882e0a940438043093213d427983fd01121cac3668045007a07f40f983a501da042a044c087054a105c1ed804301120d8c04780430e7e2142047c41704ca09ac3eb4089882e0a94049830b0546131427281e3011e307404440938f2a09943cb40898922021c20b8043054a125c26284c701261304044823304ca1eda044c043007a13d427984f109de214442f8269089602242b5846d0c9a11643ae409389ea193c044826b04d22142047c417054a131418584e50546167c26080870086125c24884f507220e2c1c1808f01260cf43ae845905fa1dca049c09300ea1daa049c417054a13040438043092e126424884f509e613c40e6875d08b21c7c2b5844b0e2e080c42f408f8bce1244022803d07160e0c22a809302fa0604230833d090a023a230c4f5039a1c240a986f2854b021c1dd822719520a92043c0a1044e0f041de808708c2011424a88a0893f01141168858892b0ef41fc83f7008a13cc1ca838b03fa07cc08582730d75118601e84f309de105c1fc846108fa) (ReplayFast.packedGroup 6 0xc64166456b8692021a29dc0a708760f22299c3dd0d9114be32981588a5b099416982cf0642311a294cc611849126e07d8c530935018603082608a4701044e04111839e04420ddc1bb06a9147e21286ee899b0f7431142f985f20d5209ec2a7027913261d784cc88c30ebc26440dd868e118206dc0dd03ea036a050c365014107ae1f681ea8a3b03f4097450983520202127c3e5049d12ce0ea84b2888f0c642234377877208920efc1df06ed141e1dc8222837f0c4c0df435787e203d2036c35700d9141611982088a070d4426b44f58872055a136c34104d913ce176821489e30d3426a44ef82720172259c4b309cb0da427044438906166c221441585ee0b4209ec13d082913761c28397053113361d48487079913261d48487079d11c61ed8470898f1d842f8446588ca138a234c15b08d20b42262c19d02b112a612182b705621032253c19b02b1128e07c80a4879712641e544a1845a19d224fc127017d111e0c88447091d126e1ef85088933088c1558224892f0e6c044449584be0aa4130412983520a0a090c129024202121acc159030e056a0fcc37f070208941ac821e81db0aa407682d103f20b3a124c2070492084a249c1030149121604e8097005912061cb838d074a0e9c13e405f8c5e017c32a447f866e219223ec09d012e0a3c016447b890e1132238c4c10846010a230c1b70999117e1d4848707a51176285805900151166169805488af08cc11687ae8873063c0c380c0882f08cc23c8209082e0f22088c19d0109043608681ef022110de1338696860704f4153805c85ff0c0c1bf82fe86ef0ddc0464431862e0c3c111442f86fa0e2414c40058386001220bcc610b690ff6147825c87f30ecc1e843f7876e0e921e5c24304450f0e1a684d68783076c27043bd8562320c13e439987e20e560eb81cf01e901861b280608723145c2df438b8466081a1c1c2d1059e0c3c180427b85520a6213bc27b071209da1b0c37309c10d6e117820686ab0ee4061420184020f2219ec33505a101861888060864b063429f848e86170d2c13a42f987e206ee1dc80f5017e03c607881cf031206ea175c0f5037603c2152c1d905470dc4046429783a60232141c3f101e506ee0a381bb010909e604b8099035201e2139c09d012e049c015425984c6082a11ac6a70a79086e204840b03860d5426a4205840a0ab420f8295052e05441ba802a840b0ab40a2841e840315dc2da41ff877208820fec3a3073e103c20482b3083d07e618781f386da021a0f5c33504bd07366058c1f042a117405841bf88ce1b5a0c0c3130919028618780a0825f0f7c072412d819e0f2429180b082170cd4167410586a60b3a076c34b069e0b3a075c3e718ed000600081be80c3000403040b580021372043c001073102160008200806b04140784001806a16b4000403d84c609fc12e4001806a021c01e8001008b0fc41d24001808a22844558087007a13cc27883db074a2114000808509822294226815d016a2094044c4fb01510216043803d074a22ac1ed8085008a07f40f9810b016a02241318042811313c435e87e304d62172038c20b18c21742021c70508050006043803d074a22ac02281fd03e6010c0858197010e00f41d288ab094202d40008159006a021445584f104360cdc446815d104a060445280710886028c2e9407185aa2172021c4a1006a011427781fd03e61264021807102160fe412c86ca810b22ac279803d09de0214237846d08fa10ac211849b082e00d4043803d074a0fc40f981fd008a042c04480b5806a0fc40964089810e13cc278888d114a112c22682cb02a61aca042c427114d012e3108208806b012c27884f3006a02d432381fd03e60114044808509ea1e341fd810f0da102d602584f3006a13d4042808907ee191c0fe81f3008a0ff408786cc8097021402580ec810b0e541c5804504e6012c0f981fd008a022401a84f509e61d6c0758529021500d6042874f0069021605a818110fa02241ee804b006a021c01e84f509e6021445888af0ec6218c0768479039a227a042c18110fa191c097808710fa02241ee804b007a13d427988a708ae188c0428835107e07361ce83cd18c217da0c0c0870a7505f600e801b077d05861f781af01e5037e2fa80b986b617c205ac045072a0e2c044827900e1024e282852c8113012c02288a30112222c27884ef03990226022880680e30604038404b872a0e2c0228035009609cc04384f5007a13cc1e68227079e0314248887d0706105c044885d04ca209404985e3057a0c8c07b833d01bd022642e804b10fa105c21384f309ea00f404383cd044e0f84192404b808a228401a8089057a024c21380b51132021c025887d07c213cc27888a5089621741698265040902d605a80350112121444c8087009621f41f08423098202e44248479099e152c2ce85af07921bb402284f309e207f40f9810b1026027c36840b98982108c01a808911320af443e83e10126152c2d786ed02ba1a4a044c38b09220e0c19e887d008a0e5413c80b9011210ac43e812f07c23112044c3e1008a13c40fe81f903e607ac44586f704d2022205cc16110f902d6248803d008a038c0438c868113094403887590b06128a01ac0350156022201ac39507060a5411a883102fa12a4022887d1142021c27a803d09e60f3411380b90506)) (q (ReplayFast.packedGroup 6 0x11f4404804108fe181a314c0e90a8e31242a68c611012026404d80410c26207c07c80a902ba015416985ad0f7105f6301863f0c06202404c809b00ae05f4307c00d0c51180e404809d012e026c30780570c05157e133855e8a6f07c40fd80f9021202a400d8537022a19b222bc1970c29017e1cb8393047e20241dd80cd08ae017c34540639012025c04d80630cba015c31940639012025c04d806300b218b224bc197092d18fe31f800d0cad19061d384048c27025c04c833700f516ee1ee85ba80bf025c04d805e8c2306ac0ad460d87ba1c4a304c0cb014d181e04b809900f5181607c873c838f1904634401d81f2125a00dc09d012e026400e81c700361ac400686428037006c00f8660809313fc33b866b18d1008606282270091007604e80970c12007430280130c1600843084605813a025c04c86070042181200ec0970132004400e800f0c791826304800f0c19182604e80990c26004c30444578cb2115c42640e587ca039232cc45710aa08c43d446458cce1906606867680e701cc42d4615812e026403c460d812e0264322801b0c8115f613c84d689c705bc3a244d783f607c4084445788ae1ef4117886880e70e5c1c2829b072608fc04e809710de1f0c3fe822f0cb201cc30a80210c1901ce04e809700e507661db847283a7074c0ec40bd876e02f2269c2d1059e0c3c1b68300891b0d941674181891a06042be414181820504061431b89a60f0c35c84d680df138c03786ae862b0c5418d82cc807f053401f4761861e0d44043475f838613523aec39f0746101a2f7c2b504e9155e2ab85ee8eb7073c0bd475982a60b3c028807e8c5f062c3174757831631c22fec2c3099d05860c381610bfa31b20b9c1730e9b058c0ab41a38196319a07ac3f10346049407a45a78b4e1d320fec3b303f9158e0ad856302b107160e280788eab0bfc17e8311044107660ec815a8227044c1f580f48ea706a4077474f83ae051404240ed874603b23a6c30f03e51d2e1a4830f06ca021a3a4c26704a11b9611c86e507991d1e07d89688d931b245df41eb87da07aa23dc3a908f51cce1d48732865b0f7c196471787be1c5a364c3dd0d911d0e5e3873f87ce09ce1d58cac837709cc0dd45e58bca141239ec0cd0e89011e13980468e772a7c1f28a8280c30a3c030464f851e0892130c3ed04c1078611681e10c9d1ce611680cd00911cde18784728e6b1cd458d83f117151cd61f583e916311076159814f08391cce243844a8e631cc45c983e516411cc61f183e116311cbe5d383e31639041e1f58107034203ca12fc3e904bd1cb61f18a608e570f94513472987ca0f84516472787ca2b9a392c11913d51c8e1f28b348e431344229471f87d614fa38ecb350e370f8c5f247198e322c8c1f08b3a8e330f8c1f28bb28e2f0f8c5fc4715865a0de45a44713977e0f845fc432d87c60f945e2425f850e0a340438271065a097a388ca6107c22912387c3e51489114638584508e1b1b7c2148a648e1309ac10344e186de1382030c22100c208921b0c36108d91c16131825a87fb121c228406188fa0a3c03083fc8def12fc22946f3890e11b2377c43900011bb60ea84e28377049c0dd46e787da0e9236fca4d084e293a31ac3dd1869080e13581030405176631a84728b2b0f942ca85d88da703ec07246d184ca0f742e446b58d6a0eac1d38b408d9b1b344f683a913ed1b361d583a713e11b061ee86c08b2b09942e445318a621652149c29307560e9c5ce429397360ea45d0428b85260a2c04346cb8a72172663085850b92081a364c3e516891b1e0f1820a8d8710a426646c187be2ca235ec47d0d790d8623981db06c11af61fe828f03fe01841bb4597831a123a2c4c2850b2e13a21bdc58906f51ace35983ab074e2ac2353c6a707560e9c52a46bb8d760eac1d38af68c9f08b432746a78d4e294235dcaf307522bf235acb3d07522d1a359cab707522ab232ac65507560e9c5eb46558caa2f4a355cb27074e2c92353c3a914b11a8635083a707522f02350cbb507562ee234bca7d07522a0a34ac5150a71197e07e865e8d231a5400b468f875625ba342c3ab074e2692051c103014519561d48bde8b8f195424141c5838a03ca256c5c7095919fe1d5894a8ceb0c8412f465f87be039a32acc2d0619098619d82608bb303ec2ec45558aaa2df41d38b748aab0ea41d58b7281e30574053404787420e7c0938555093e03c40234653817e030c0c480e08a77034429d4203873a305c2418c610b563124101820687f7185c1fd820683c7078c2b44203840610021fdc3fb078d193e1748214870f0df41c382fa8c9b089c17285068c8f0e840d1815b03ae03d231ac191091d18be18a8c708c4708cc068804a8c4305e464d40bd82f202f2256c4c10959186e06689ee8bfb075c00045f7871e0c022fac28d05e607e22f6c22f042917ae0e785ea8bcf0e7c2f345eb83a20d522f1c4b10bc5179e17784310599178e0de84d4892b034420b41f384c212540f945d389aa10322e8c1dd01191736154822084770bbc11d85068b8b06fc1eb45c382f2055a1e0c3c108e516b611782088b4f0d241a7825e8b4303342a0425387ca094a2c8c209185e094a2a0c16f0162150429540ed81da097a2a8c22d0429046e2a8811a8b0308240c186e683d70cd40f580ed81da0982192c3250afb) (q (ReplayFast.packedGroup 6 0xbdc10e44698d3e0842224c58709fe15fc62483df0ce10d6e2e18179076e0c9217cc1a90be60be4079416582ca05a4031406f8672172c2e081ad1936112425c81db08d201ba02ac16b02b20a6c02a8002851b0a34143807306320d6a134c5bb04d200dc2bf85110dc113ee0d4800089f315bc62a8567181613de05884e18a4a029a26ec11909f2199a26bc3b9017d0d4e19b825b051a0a1c16782d1052e0c3c1a98072891b084c2b98c1f0bf90a8e081863a83bb077415142ff86260c0424682fe8963237c54680cf14cd12b627985770421129653d8a8305aa29da242c4b107850bee1c0838f05f512061d58720888f03341b544398632111c385815686eb055c192c1b902b5004e197838106fa0904009825a85730e9c1d0839f037e0c920eac47308de075427041b98282030c21c81b880eb059c0cf4055859601d402a42ab884623ea016c2ab057200b20c2c22d030a1542014c3750052174223fc337065911f60b5815688b705ac22cc15902ae065c0b681c688af05ac2e1401b8846006a0ecc17903b10ad615a840a883f107c5f4842717cd107e2158429180504a60b1812886cf0ed417b822585a20b34112849906ce0d242188072806b0fac01a439b86321cda1ccc3af0de502ee09180ba872f10841ce439384d603f4201438d87b6108c256400182b200040ad435b859e0b3419382f100e50d5e1b8856c850709ac1ad4187884211e43a040e581f20392000c18706ae0a0c1cc8000870b054c36d40c1877203021bcc26b0bc10dae27b80a686c70b44166832105a618d214bc07b052e01fa183c1af073908f614284a4835f15dc6308215030b0b9437e8208809f172c19c81af009e01fa09ec26b020613f2096c3a1007b15dc6308213007a081a035c45b025a150c21d823c8013034411880a70a6a307c285859d042a002c00483c707920c1c0c2806b027a10442934143866e050c16843598e0214aa1a7c32b05bd00c601882d0830708b40c1830c82870e8419b81428307060c10a432d85a2050e0a182ce863f09a423842f982b20d64000411199360444349414f829e062403142eb83ca07bc09842e386ce0a62157c39b0cb50a6e17082cc85170d8c150859e832b065418f8c7084fb0d3c158807283a30bd416841b983720744031427987420e8c0c9403f855e00fa13ac23900e5097e18b86ac84ab1bfc05440b981720252125c33919361d642e041f986ce07e210dc3b906ee12641b3807283f708bc1428590825306a41ab8001025107de07c80a8838b0dac1b882d0834306840e241f3865a0de438a83dd165d07c621284e90ae215d460f8c2d0b16133c105824b059101861f6806083d7056c0ab85eb0372018a0f4c0cf082d001e00386ee82fb001c3b04161800e1d3a0a1c0070b4d048600381f281db001c0764111800e0582087c0070e9503a6003825e816b001c145409d800e07aa04dc007022102660038120812f001c1754087800e0be2000c0070001021600380b480e7001c0434063800e021202fc2d51865015e37c81588063001c1cf822506ce126416685e70ad5009e0b682e50a550096045814280471a5431c401b87b60e7200cc6c10d91003e0818616800f006c00783b103ee0ee40fd83b503d205ec0ab80970132325c003857d071a0e5c13e839f083e00640b5821a801f07a413c81fb000e003c04b809900f60954242813100e5006e00c800709020e341cb800704fa003c04b809900f609543098615003220241c9838503ee07ec04d83a507560b8c02a81530486038406082210082146c17d888700be207a00cc00f000e0e5c1c6801387d209f2007c38d072e09d4003400d85c205ac2294007800e025c04c8c96800f003400382790f9d0036003800f04f2212c41c83e1001a099c04c809b0c0e0c84128857f185a1854031815308b2082a007c007101209e430980411079003600382791065001e00387d1000e038c26b8809013a026c40a80f9001a015c0118600801b027404b80990cae18f4007860a800f115c3f08013000e21ec01280e309ae099c00d8027049e00342c3801909fe31aa013c09d012e09fc013860700620c8408a8c3f0abd009e07c87ee8037202404b809b0c62015c32b400d813a026430f86b7001a192200cc09d012e00ac26e40078026009407184d70fc2115c1c283970032001c08a82990035004607c84fb0945001e07184d7013a026404d80e9002215342a3827f18c23124013881b01f214dc251815d00aa0b4c3da8209006e001c3004027812e0264133817c804b0f941f188828023202404c809b01d2009c2a480570a32009401180110c1d008e04c809b0c4e003c31840138fc2115c404847d00260a6c07485490a32008c13f850d004a00dc02086130f71008e07181f103f607a4011825d07d204c408787f901fa09ac358402381c607ec0f4813100450a6e1f188090c260104448401388fe045423e87e100260a6a011c02300350a6e40480410046006c14d451b90120104309882c8a1b11f440480410537184c3fa402381c6135a009c27f08fa1f8422b8385072e0a6c08a87fd023220bc1dc8355017e05e406287c307260e1401b80130012089c283861305f9004e404809d0132026c286851b1836008c073860300ae004c2ff447d8fc2115c04e809708fe11f408a802a88ff0f8c454447d8c52) (ReplayFast.packedGroup 6 0x2502052c2d5060a105c034c0411165009e013899880631584624823301a214ec20b4027860a00c44d982e5004e0344066804700d20e7c0b68141116901a60a180690609009e01382cf065626cc0d780a512b605bc49e40a5835e00c418289a9004e26cc16782e5075607a4233893f12ba30a42a1853d18c231242b08213040e098c052421388ce08cc22741e988f214ac2ea85df0ac231741e480b112a608cc45a41af808e00c417982ef00e60c144d982e5073e05040b681af050e01a60348465031a092c1df89b4835f0e7c0238141060a26a44d981ff044e05b41d5818d0286092c4d88187049211e41ac83c881cb120c2808c4918ba13da034c0691351028621383e10a0101a61d589b0804f0b4c01882e513520eac1828027019a01a40508467127e23142f28c2881430c142d0893303d222ca013c9b30062011c05082d305e60bbc4d483ab13620c144d48047073e11e421080e5004e17742ea8c61189215842cd843f097e06bc45c80d10c2e0b7c1e283c901ee01cc20982270b9a10320d7c505118503960728952806300c402340e5892a22d2034c975136e231c119806b0c45011e023806901ca130c1d3829e830b11ac0afc5a30cc501a60348047030a057c0f5899c82bf01040f5894080d3011c10980470682011c034822d02be07cc0d7893683e70b542c041af88f2010417682011179057e4cd8059808224fa023c35f12e201a402c8047135626044db822d127e0bb40d78183083214e42da826305a60b3c05280d1089d029605380a5078e057407b841302b2057c206405992e20d7c02c898303e6108c12589ba83e726b41d389a7045a06bc1ce8143031a26441f2896a80b324f44bf81f3074e10844b8835f05da016425083970aee17b445f405985da050c1bd822d08f210640d782d30bba0b34167852b06ca0bfc02c8301062a0c4431b437b931206341f2896683e710844b8897d12760bb446085ed183e133c0c681f28403034411882010cc5002e02d800a86bf0d6c0c2c18512b50d662da85b318c202dc1ac8208830b06144bf421392f6010449a41cd873e0b44259846c830b0c140e683d50a8615dc6308213030a25c2109c305039a084c1a0c96d061b0104499421387aa14f42b08c490a86318462e80cd00d208b439c80a704120f1c1e484ed08761f944cd8213057e14020e6c1cd060b26a41d389a2853f010449c41cd92b625c40b68157019a05740538535039a25fa136c42307c6120a0e6c59d183e0e7c116855107920b9423b81cd08e626ca124c41d12c1084e2b78579045a084c10a830d049208241af829f04da0d04182837a892705b43a2427d88460e720f9c143049607ca034c3ab12760eac03482e1092501a6216844f00d205741d5849303030b3c1d583a902b209f40c044b7819a12dc27c85790309139e0b2819e8987010449d4069875610b449d83ab008e119c1198069092701044cb40698cfe11ac29a850b01a2002c034805488cf1a3c4b9444f91820eac46243bf87c60f844b141db85a20ebc0ed43a1835a170419d804d00fd059e0b384c4853b0a1414e429382b61d640ac424d85ee00c2072c995074e265a023c3a1089e093435d80470d9a0464072424d89261a842aa8267008e1b3435983bf08ce0a4c142818d0d6a128c126824e88cf1acc2aa84930d420efc273844e877f0e7c06280bf022a113c072c4930d42155413380470d9a1acc1cf83e501f203941df854d050a1724149404789261a84359839f09861aec02386b508ce14e42a683a1094614662eb80e488cf124c350855508ce099c1d0446798c2119c24986a109861aec02386b507ca15541cf85c9040e08bc1494511822a0392261c4c308cd14361f284f581f217ea261c44f09860a4c35980cb09261a842aa83a109cf0f941cf84e584ce1b2c25144c38d66032c25b8555045e124c35085790ade09242f682090a020b9416982bf059a195225bcc5d18aa13da253c5250161124e0a1865500821a9a233c46707520eac48f446792420e9c492444f831a1ad21d0c68513560ea44d0418d8742191c17c4181859a055c227818d08ce0602246c56f0a6512160818746804f0e7c0a080270061063e0c4818f02ad01ae0ae854500d509661698258804709ac081802309250c96626867683d70e7c1924141828213d40f5419f833e055c0b8806285230a44039441d87c60f945b243d387a610741e6445393be1bec5884431864e01ca1ccc167094d076e243839908e6076c2724319889a114c18c870a864b170c0bc83248693032c1b5421b869210c410d423f890e0ea41d7846107a60adc11f446f845a130c380821488d7034405341f185aa07c2232c4210b9d0ff6116848c8517139c14540258702009206fc1b701bd0e4e1ef86d285730eac15c438787be0e4a1b8c18f08c90d56122860c85f70ea41fe427d837a12120bfc31704f9057e1a685e2826b121c1d4844b03860ff201ac11f006904be07d85390a9a029405480e7025e05fc09a815f039211aa087c2fb021d0aee23a846f070e0bec1b8831300e503861f28aee81b7038406d818906a90ad615d82b48903033c55740df81ba0d1c06f436f86de1bb2232c14701c10da61d584d108960f9c2408c9b02a612ec25b836903b611921a5c34b06ca01ca27ec4b11202033447443ff8e660ffc26444b9876a))))) (q (q (q (ReplayFast.packedGroup 6 0xdd410d82f3065e091413f821905320ab40c9810582ea05c4082419383260672134c421158106764e1894d11ca09a455a41698772086c17982ef02d101f603e82b701c6091410d82ef07720dd4179842f053209ec156819d0eae01520cec175077207040ce81590ebe1034003808509ad0ade03e83b906ea086c17780e3048a08843ab805504a705d41dc81c104860e2415882b7033a05643af84a9000e0dc426b419d82e2067404d84d5081a051c09f80be83830eb41f98cac80fb0ee410d82f305de01f40b4c22101ab08e406a407d87720dd40ba817104360a9417982ef065e091410c8299055a01f436b810587520fe40698169098901f613f82ad07ae0314069819d098a05740e080a700fa14e4190825281ab041403940c189161b5c06a80c089230cac35c41058656041414b443f862a304c28c42c184921402097c43f04960444160812f07422eac598899509622d9a223c0f9088e0cea078c0f10b81119e1b48b2a85830104160443f8b8210fc64d42c182220b0219dcc170906306c62484f4858328c424b846706760b04459446786762342160c267091a129463082c0889f0f94588412f8222092c09743c987620bcc233431587ca1392097c12f041f19945b5412f874204bc19d88f5121612c445e412f8676130c097831507ca17040b58041096a235c212844f041d04be26884910b8212c40b584d9025e0ec43ce879f1182231436883c8825f0f943d689090f6204bc48344d981d622ea268c8f101d6170447b88b702ba05ac132810311f60b5462c44c3874212f602088d2858b133c6218c1f058a085a25ac66909670b0c1638c32896303e40d68267094a1234253c3210a2a1b8c03f448d8a9a14e4286435986b215dc630848d0bd90d660658358815b05b40ad8157032e05740568c1088e711cc36a84a587ca1d242bf8587189213fc27a449787422912127cc31049d066e0cd84290cf512560208a24866b19e4606833489270104522448d85ca1bf42d6447788420e6a0d1c3e503450d8e1ee836287570b942bf82cd185a19ca1b1c2650cb60b941b14319875605ac23e84d10631117e1d7845e82330464066847688f7108459c447788b216940ae8c64834704640d1436b82da05741b5447587ba17e2085c3ed04de03ac08544198082289a1c9c0490a010dce1ef8500867717041e38c9a84c30cec13083ed035a0e4c1b984bc8727326c0d686510101068e0d1815d08b100f6117803c870b0b4c1b484a486bf08bc01e83598a72150c1c243518c8a1064337433d85aa2d2a19ac1190725062e0c5817a84e303341ef835e8217042c19e833507da1054179827106a212ec1ac84b484a71614129447387ca03e413381e88463122c36b819102ad002e287857704620344005866282bf057c30b431386020c4c225446d82461a6a1b0c1790c210ca60b8821b034e01d4031803b06520b7a0c0c16b05c2060201dc2f305de01cc1b08123007600ba235c2ed094106be11784ac81cf099c07c8c1301ce15740d7446780e608e411143c782da0f1a22ec1d502b5113e1ce82c5048e1592224c425041f0e74630858d09be310c10782c8815b02b4053412f85aa14a409740cf819e148221fc16d087d10660b68418888f124c20c443f82ba111a21dc2670d9d10c606680e486df099407d844903d21b54128422386de088a20cc15702b6057424b43c987ba04ba1e3c15d06910f160d384e683d707ac1fb43bf85ce17b217dc16502b106f617d81bd08f507ce11781f28737032c2678483181631241c2c0b10a4a18221bdc3e301c90dbe1b0822081a7018c069817a86c30bbc05a429188da165c23a41bd837a140a144c2890521097612e83a304410d4e19b835304b50a361da828d06c10a7e14f899701f22a9214fc0fd053e25221a9c28f06a50d7e07d84dc86972ed454d8103131109c626c836f0d51022607d8088838f05bc0e3426f87621a62074c12107d203a412e412187d209c4137834b024103ae1d880ea83270e9c1d8841b03250d6617b836e868314c42f841c383860e1215dc5870919077e0ef82ba84370ee4166821b05a10cbe1db841505ee086c166404998ba0122076c33701d90c5602088d0839f13f425881cf01a22b6217fc2bd08561c3215cc42b008228da0f1c26b03c50a7e08180fb12c9078e0f18206849b0cbc21841e582fe0b3a0ebc691040d073e06584b08227075c0e781e703ca044c077424981f231542ed4187830e1934232421384ca100a0f4c20b18b215a40ae8c1b0a5d07360b58158835f02a462c853905a6161437a82ce83370b9c27440a586aa1c4c1ed8bca80d7108c4d840598846109c4db404b823e066c031404780362d3a013c94d008e26a41d5802700960164126899a8097012c499806b008225b2035c047049a009a025c047060a009c025806b049a24da035c047060a26a4013804b035e073403485b7014a0334119850500d614ec1a4845d0a69073602581af019a0eac1dd839f117a0bdc16681cd0a6a302c1ea816d02ae0e6c2ec41cd814e05740ab815905720732034cc5518ba01a20d7c1eb049a255a025c2d503d60104498804b046622ca052c5670ade302c62a8069819a13841ea404b8412159c60580cd094e012a013c305014a03440348026814b009c05289a900b30eac02c40a5804e0c3401380a50082) (ReplayFast.packedGroup 6 0x65c1ec81c6811b074c1ab808c810f01240438a708093013402480e982160ec419b83530286095c16782d105de0bcc074829702fe0f4c0288293046212243ad81568217042c1d882f7082a0b34193828d09721c1c165406d850e08e40ff4049809a13ec0268069028a046412c8271066e0d4c0a182cf05a21054131832d05a610e417782f30242082c1ec82970ade090c03680510092113413c427182320514043804d066e0d4c16782d1082a098c19682d305de048456883d915fe03ec0f44259823201a40268259066e0d4c168841505de04845f98b5504e22fea12cc119010e01a402682f91611046602684fb060a046421383e3072601340348087028a096450d4119809a01a4043814504b20c145f7831700d21cb408c4317810e01a450e4305809a01a40438145144e0966182825907c6109c19b8353059e098c16985e084b32c0c33c854318c20cdc1a98259059d0c165a78427159a2cfc06680e505ff0f6423f4145810e01a4026814509f62e0c17f83e305f22b7c08c8b7685ff2c5417cc337082905160438069009a13ec2298b111706109c1f18c11032e05640ad83370eb1021e12b804c80030ee41ba81710002012c043406987420136026806906ce2f2206dc423121d01360268069049627a40348455148a2bac0b780d71796109c59481c10649013610d82f307720dd4328817502e20bbc1ad814506b6092c02680da828b059c1a780d300c601cc26b81450c5e08e402a85c485d710845e74045828603b4022425782860d4c19b821b195a0b3c179825702fe07fa165c239049907061f18b2881b7060406d81c0833b12640ce83ca819f29f406788dc855b0fac089426f970a108c5c441a388422d4a034c24b00d104161f283e1162d0356198810480d30d9c03440a182de186c2904069814201a203cc693078e1afa034c069138601a40e1807913fe280c4f08423087624ba03cc069038601e406a818b8736232a06ac42104dd01a603480a180f2003605581cd08fa01540d2818a8007000c0068167078501a605081a300f203541568bfd00d22aea121c501009210c45a141a387c23002050c0790346079c15680a1084214040248a80834701e406a82ad056e068c0b782b70486039428080cd0092288a15bc3e507c22d3a0d1c1a308420c9429080cd167d068e5a581a30232109c5f842ad853201e214fc3a302250a6605580d685230f941f08a84814309145608a830e760124050406980d214042118bf302322d52034c04900d22d0a0d1c3250a4203345a040d5876201e40d1829114260354503429195760a640b7829f05220e9c2028ab908420c94540429f957210841ce8c610b0a14cc54741a387620a640d140d581aa0a661ec8c7706a9068e03c81a31462297c1d880d5848614041ce804918c2161429980d483470ec403c829f05320e9c20282ad17fa2d340d180490a02108c49442ad82de0ab423b8421064a23e2156cb4b0c8a0c9407c842713710a7e14f8b81076202ac0c480d716aa2d442118474853f0cd405580d7090a2d2c5a7831f12d10a665fb80ab02de2fd4210832501ae2d12148c16f01562adc210832501ae29fa121c421048509ee13c8b5308422d5213cc42708462d420f3c3e11579070e1f089fc82d31304109407983ce01e4197818102d105ee0b8817502f6070c0314169849609e40f38079048a036e1dc821b06ea0a94026817505e60bbc06d816903fd036e14c827b085e0ab406d427983ce091403c83b904360dd4152804d038109d623289f884df109c5004243884e298a0f3c24b00f2079c1da82f7082a0cc4166817305360b6c24783c10521079e56e807903ce08740c0c2e105360bbc0c041e781ae079c2418c2d04de0c8416782d30486082a137c0d703ce3114121c26712b506060c0847d02d6114211dcad1084e2b4a10ec219160a109c58342198846108458441f994ea109c53941ef95c2109c56f40d78352035c35f40c38772030c05f816d018a061a0f3c3e507c22b4a0cfc031090506761bf829880f30eec125807883270ee42ca418987ca0dba069c18901a5063e071829e82fb0df40be404b824a012a0bdc1a7033d04fe1b281f882630bfc36f410f875e1902060c3f1065902e6165810e801b06040064091812202e203ec2ef079101e603e80c100f22bd2089c6bf072a0be203cc3b906ea086c1528b3f009b06a4349804d00f103061b380c0820b06a434986bf00a2194403c40c180fa030408286bf1599041656681a901af044c2b140d5944e190452b40c187620dd40ba817104360bcc11d832f048a03540ff80d705320ab413780c107ae059c06940d584360bcc11d80d481af07fc14c82ad020a09e203ec07d15ea01f453883b1044a01f4098821905ee0bcc12283b101c60a6413d82ad01ae0ea434c83cd07a20fcc244813f02f6056c0ab81a502c905ee04d81cc827f079c0a3817b081a11140ab40d780fa04c412282f305320ab410c82f705de0ec41f282310dca0f5c062818f01ae079c2b181970bd203ec07c8304826304c41d882cd05a2087418b8331065609d2098c6dd05e60bbc06a40db81b60bac098813f0ba5036e26b80db03de051c2e9416982d207020bec34d02fa0b3a0b4c2430712064c26b80db028e07bc0b4419384860e241758131027e05a626a84a880fb01f455781690772)) (q (ReplayFast.packedGroup 6 0x9411c83a10032015c1ad8243046109060d383b303760dd40b88240848716c405bc42517f9015e17384290a0231542a580b7034e326c2e081ad02da05c40ae8463014e136c0628057074602fc091824180ea018a11dc35b076606ec0bd83748473186401242318082296a112c3df0b61088e1d08024843f013c34e421d86b60f140dd831884370cf422741e7873a15dc0f3421985a60b5423341e7969a23e41df8b10835f0b9c174894082bf0104515409b8082291a012c0850136079c10c8aa7166a00945d7813180b2266204dc08503ce0864074871d172a02141ad815f0262026c47a81af1671026e1ad808502be04c410d81ff084e108c20f891b039a026c0cb81bb002203445ec421b917a06bc4ce413186b6288449b813103fd057e59d8a4f123a267c5f5822f01f20bb410a815f0af22f6c1d9871d049108660f3835b010a2c3c5458b7112da2dbc21381fe83cf03a404281e7008210ac513893d03ff0f8c19d41f987c60b0204dc1cd013611f20f7c053175d01a615b806883cf010453041e5808228f20eaca3f16b62ec42358baa83a7010452441c796d6292c48b8be3035e2f9204dc1710135070648e8427123506ee1d9846c833b01040ce41a397060f8c588419f8082297a0cec72d144d05be0208a34819f01045058a13140a1b0c506402586b60ee4327828f03fe0c4401282fc809f039c074804f01d2039c54788e5157a067406781a9039a05ba0cec4fb01cd021609381130d7e1a4c3a983a302ea021424f418185a60b541b48a9e81cf03a412580e682df2ae4211816481cf03a455e80e7151e23940b284231572015623e829b0c5e01520b2c22f060d051e105821704c609fc12d4013866e0b3c168830f06020db4009414582ca055a0a1c3e90a7d04661d783e918ed042e0208a1081db121c0ea40e98c4a2a9a073cabd07c62a02037c69d152d000e0378002806f08b401b40e1873a15dc630846e806f12843808750804700dc0118103018a100421b84130e05035e1f781ba81a700b44b68193132d0306133866880b3099c1dc83e500b102d60208a1880fb038c03e408d873e0b02043c3b9087d01f600c874300d1016618a85c9018a153428884d680a70f845f240498cfa2bc2016c367011a014c024802d01820d3c1a983bd010d00b601680b500fa060412580d300b224445508bbb179a2f44068842306f50166016818100fa092c06980591566253c4738ac3157e099c1c58c2d04d90166016818100fa02d412580d307ca11cc46389bb00b20e6a069cb2d12d62d5413c83e1087502d603e8181005a034c12b80b481a701f40c0802d016a070402483b906520dd205aca7315a22be44af8b0508e62bb404e80c104321c5c1018afe80fb2e04016c049005a02d403e802d00a7014c06b40b5853e0892029c0490772049c24f8653028e1d4a016c08d005900c62138b86805b0d3c024803105a20b3409f82db016a01cc10f8053005a01dc0ac403180920b9417782f300e600c41a982b1010f03b41114031830200c406980e10496021c07380e90232042c5074119884e09a2085c16f09021482074c4770736109c5ff40e78496239446a816f0286243407c80e70e7a109c2108bf081c302ac0e780e1025e04640748427036a25c2070ca8d140e150454840d396220514097896916520adc21d8427034500c6018808d80920ec4112807d869e01f201dc3b106ea05c406980630246135a018c08d0062092c01d88db14ea299c53781f907c60e74630838b04c603841a98a6a81c310ec4a2403b849601241dc821b04ae067c1ba4031809200c414785f501da0cdc1a981e5044100c6046824b021600ec0c0821d01c214042418c55033a00c407c80e70c2e2ba2018c95d006225620cec8eb087622d2070c3e301c100ee02483b906ea086c177819d00920ee41ba817502e2086c248803b01360bea085c24b011a042c0e081ef039e06d44a941c180920ee41ba821b033f0bbc0c0819d84a60d3c111417f9272119449f4143918a119445f40a187ca2d7a046ca8100922c44046809d014223e40a18257159608ec0cf8ace82870f6435e8acc811b092c0a18b290092092c0c082b7069e02341dc821b06ea088c1778252828b251c0a2842704962a120a2ca790876092c14840e9825e0f8c1f2899301f203a20a1c427084206045a941218e52287a08cca3716f225dc0b7860482170f8c5c140e9977a292406684e281830fa406040cf83ce2a72060c049051e090201fc03f00550286248804901da0cdc1a9822318e60b3a046cac508762542043c3e500d101ee21382ea80db0ee40ce837680d307045e5404d800a1d72024c0491386013427d806d00d20124026808d066e03a420a8081065a27cc4eb819707b20334008892e80db01a4024804d066e095c20a89c680d301244e18069084e0124026806d066e0d4c07482cf04c60cb416983d90bc202844de406980d201244fe406d809a0124034806d00022712036c087138a275410d83e305de0bcc0368073049a0b7a036c3b906ea05c40b6821b05ca0a1c03681ff00f627ba043c257139101ee18e805504e90126026804900f60cdc20a8aba80f701340438049011a042c213833701da050c07482cf018201ec1d283d900a2055c22c816d019d042e043804d074201240468337018202041968a85142a) (q (ReplayFast.packedGroup 6 0x9c014c0231495009e0038023000203442bb802703de08445f240278046001c00080d10aee04440d68baf0e460e5c01381cd019d009e0e68b36804b18845f1400780462e5401380250046083c0988023041e2cd41dc81a9000e2f7436885bd039a014c5f28be102d2040c4cc4027804600045d740258002008c5d78111004a2e54107805900462662012cb3500471a1c1078023004a010401383e500520edc0bc8621050a0ff422e88d514c2294c2438323011a2972013c02902f21afc20c402386b6008c0208a3b041e008c013804b008201644a040298046067a013c0230002010401440238002083c032802305ce00940f8819b00820f9409081ad039a28a2012c0010925008e0118025008228e40008065041e009c2148069010e24f2012c023008228e4107800108522914361870f010e115401280eb12750096000870f077217040ae81ad00da140462a80a7018a009426b406580820194000811101850196071804b804601041ad8a5e80530d6c523402780022912011c04100460a7c51340238082009c5138a39000e083c0518001148a029452b88d5031a008c49e40278082289c01380070d19009e020868d0852083c0008111014a295c1ce86d1121a009c520400982b601940ab40018002083c004802900960e8438d8be317ca0edc0bc85c302b6057448b8197045e126c5ee83e902860fdc5f0812d04f9012e01483a117c6012c59a4089890e2cda014c4550052098438d81c680532cd407a83f1005217cc199811f0ba20684031817102520552004c001074200241ad8be2801300245ca8be50772109c0fc8998801302dc5ca40018002083c1d08097017a05e40ab815b02ba065c24d80d70112010408c88d50012294a06bc0e3033902f60208a5f00820b9c53083e308d208bc02088d4812f0e8404b804b0831025e000820f0082289c0d48a5f11aa07340f98a5c80530fc42f98509005231ba000c35b0d1a010452f820f074201042148001017a025c38b85b114ad02f652e8a6107c60b541dc893d0492163c2b784df0416089c131826b0a0e295c17283e90cea0b22000c0410002289a04bc3e904e5012e0bc83b701ea0fc422e815702b6064402580970179034e1f2890c81a30bb42748bae80cf2474211891880cb05740cb849a80b705e435282e500ce016c03281d9032a18aa005c457167623d459b8b310846002c1ce40cf850a0bb409986a50aee1084246899a811301040448a5681871c44061829d1489030e0cd8a48806b045407b8752800f0fac1dc81a9020e17cc0798035024a001c031817102a902de0008b3481470d8407583b307de1a640d583ef0db21842050c1c313d1026e31a84350031023616a81fa80fb121c2258135063501861f4847e80af274c26089d880770f640b2402384ce0a8c1c88022804f0344119839d0a02120c6308c550ac20fea012c02d03ba020409f875505fa0e3c171401981460aea007c02500ae0ee403080d7001e0fd41f3801903d603ac0a08cad02da05ec09184d7018a0534017827f175e1c8c01d807d011a009c02c847b01b102365b7818716cd01f65558187154500ee02b80250772018406b800f0e7e00641f38cad175e0fd45548b3701362db200cc025001e0f9c02b873f07ea035c1dc81eb01d60504656817b0246135c062814d005e09fc00c803b00fa023405082d50c3a192a050cb4b01370164013408d82160b541278a8080fb009402b83b901ae003c39f83e703d603ac0a08cad02f6048c00c803b07ea01d613380268077135c062844f007601d4212850118aa03c203ac041146500ee5468a9101862a4a00cc057004a003c1f383b9028207ac656817b0246135c06280eb0e7e0fd406b8061003200ec03a8b2d11e62cac10c84170d5501d603a82d51792243420b8bb680eb32b45e6807d08520234013403b80ae009400783e7077205040f5817b0246135c062816d01d61cfc06b806116ba2c345b08b630142061a00ccaa115362a244708a9f0302105a007c35b004a015c1dc806101ae003c00c803b16662eb45b4805901a500ee007802500ae035c59a8019001e009402b83b900c22ebc0c98b6a80332a9c007c01900ae009406b849500ae003c04d8019007601644d4403b808228ba00cc0570772009406b8061013601d401d8b11003210a45a6401980322cfc101896880eb015c04d800f004a1b0c0c9816e801f009402b83b900c2026c06b800f0077009402b81a700ea00ea04dc057004a0ee403080d7019d003e00c809b0852140462a800f0b620cec4c5400f964e258c592800f11e5015e02b812718da009202bc057172a009405b83e7047608741ad805701d2057c5f182ed17aa05fc23c8201122d05fe48c861d030902de02b8b3500ae2e541ad805717c6015c1ad8025016e057c111801902fe08e42108be082ff0bb40ea839d099a15dc5b4855117a5057e02b8a4a816f090401240578d1a0d6c05b815f016e009402b821f07420b9c214821d07ce08ec1ad85c102ba05fc0f3821b089e1cac0f08b3e82ff2c940c288f280af02dc02b835b02bd015e012821f0446006430c8056816f0d6c10f80250462088c0bf80b707ca2f2205bc35b07ce08ec10e817f016e0e7419d8577035e269c33188c682ff05fc020870e82ff10a419d82e7043a0f9c11d8c9b02da01040bf4231843e) (ReplayFast.packedGroup 6 0x4bc016806f011b0214014403d807a2b8c1f28ac681132b341f18b02810f1c9c5644085802a032c1ec808c802b0054035c3d90225005600a806b025e02bc00a80b700d701a417f806e802b01ac00a82ff001d01be0ce871c80d701ac1f288f880db092c007406b81a623ca00acacd00d62bc41f28aeb07c60052035c3e515d60f8c04e8b0280cb0214000405b805a1c640088b3a802b010400a403d8e6204bc54a401587422872009c423150500460148011002600541c980151196032c0da892c802b04bc00a845b00b50056215812f0a45004e0088007005a004c39286f0802700440148007005a04bc00980f906a227aa009c06508b624aa008c0290022001c09780130082021c02082c30856250c03d80f518c2082c524820904c60a3c113825c802704bc0168013073600f2009c12f005a005445e80670382004c03d83b502860a3c63089150442089c3844015805a032c2238998802700b445e81c11216099c03d83b50b9100460148011061a03e406b85988023001c0168b6a800f00540148007025e25fc0ff8ba6801b02f41ce4007802a001c037812f001a10ac0f2400d825e00340e68197120a032c008897a801b01b404b4007802a00340148055025e028407c801306a2001a009c12f014211cc03580f9066e0d3c00982d1059e0bc416982890e0a07a2035cb9308462e3a013c34105b100560068015009e009c1ce809307420e6c01e8041020d00f645e81ff1239009e0278015001a01ac013847d02da0e8401e807b012100f61d0808918c215dc065803d0bda16b43a283e9057e063a044c089122d009e03583a100ce032c013857718c200f42f685ad07d20afc061406b80aa0e84049807b00d502262158088812731842bb833705a20b3c17282d3028d02464da842b133101ee2a6853909e901ce21389b2804f14e4251806a802b0034027801500e604bc013842b03a5009e01381cd032e243406583590022261a013c12f00f6111c065802680f7264c211898e80e704bc4c681ff179500861d7848703b6117417282f505e205b4039841b0992008423040399326109c4c84015801a013c01c845b0122005403d804112790246097807b085603d44da407b807201540e68197122e032c0088998807301ec0798090802b120c624839d0b0a145407c81b501b2099c00a80170e921a2405480c7050200e419f81b3012617c2048c4cf181604bc05680b10166032406381170122030416289b105aa112412385e08123120c624839d0b0a14544cc80f904ce07fc00b87490152224c19f81b3012103ce2398165118501ee097807b01e603d613384b280f704bc03d812f08e601aa056c483189202b2033c0670856109449340ed935e108c4d5400d801a083a074c3af01d9035e09782b8801b035c07a800c81af041409780e8806309bc06b8030820f22cc0ff88d8820b038c08240f5849603a4071810501ea111c4b840e981c60414074839b120504160738a8680d701ac4da40f5815603140e7845f04be08fa079c425085626e2078c52d06f1035e21680d681d7108c26083db088503a65c180db88462dfa06ac17701a9035e210826e81ab06940ad4007800e279a068cb1708462c4a067c105083a2c32061cb951332245c1418bdc817b31842c282670d8a157a03ac26500e902de09783a1153902be1f28a80814b04bc01440a3965e108c59540a1930a108c4c040979732108c5cb408d8be606a408a80f3015e03dc11a408980822362043c8d5019606d449e407b97c2108c5f2406d885610945d440659336108c4cf405b884a10ac0208a62804701ec0114059805a0e0a029c3dd0425014601684d280970e240be404594da003e0078000805300a4074403b8a3a1a041c34029805a002e0278a988003002c0148001005a2a62014c001009d002e00080e8800f108c4f2400186b60004005824b004a277c00389fb014227f421381651195009e06d891280472f342118bd08017008c000824b0016001c1ad872d004e1cb423f83e914be298452b84270b61008e0008007001600a45138a4500760b94011402988fe0fc4513402794c229140148a5e80170d6c00580070002009c022824b00962f2423989b28097038c034804b08e608f421389b48097038c0348bcb084e059448640458016009c000824b000e2e04071806916be2e0c014c4270479002e1ad80070002002c0148b4d008a008c5e4404585ca00ee16680d505a100a6005800108fe0fc45a6400b800e0004176800b09d215c42bb8c2d0496008c15b858906420b3c16980290b5a084447f402985da0adc274857704222c5a011c6bf02260f6401185888017002c01380070002092c59481131796109c01d890c804f0094000400b96be000423f83f11621001e00580270002001c0168b1d08e625fa013c0070016000401681130d260fac0ae8b9f003225fa011c32105a200761528508801700040168b8d004e008c0038001005a0114397833708fe0b3c1f482d300162c7c2698ba304b603ec00e400b80160b3a013c001005a2e3422a8025805a004a011c24b0001007613181e88017170c0e88051052d001e000802d16b1000601189eb005200040118007004a009c5d781ef17c605e40ad81970b86057435f83b708ba08340ef805b001600744cc400b9676002c2118088804b009c0118024804f)))) (q (q (ReplayFast.packedGroup 6 0xcc401a80bf073e0e8c15a8294802b071403b8058800b000404181bb06b6054c14980150656001405f839f07460134017814902a217bc205404d80be00b4102829500ea0aa402682cc800b0004041835b02a600540408007005a31fc0a7814d005e0a5402f802d00ea0aa416680050819020e1ad815b0176053401a802f00ee0142040c1a519010116016806112f22a54016805f17260d6c5c88427005a001c0ff8b188033001c01682bd158e011400c895508e6018406b4075870217da037c075160500fe19b8b2e806b00fc019401d824604ac0314019800e00b4585801115a9001e032800700de312400e8c0b00521a4c35f815d02da02a401a80b2800f01540038065005204bc5c180db000f001c040805500ca00a4097802d02261a4c05083eb02ba00645cf400780aa0194014812f096e0d6400389210846248a003c08502e60e640878083000e02641d781730732015401480650156063434986bf01aa1d4c0ae806301ee16a40a583d1079e089c0df86fd04a9020e040805500ca00a409783630106099c076408585320192040c4fb010a013c5af808500ca02240638227016a03140438c55073212dc349815d02c602a407b82ad06960a7c04086be81130194044812f08462f2a044c06500aa1a4c35f815d02da0d24487408589f600b40328a95025e2e4c071805516ae2e3c21181130e6a25e403fc06f1892040c13580bd015210f4021406580ca19f403f8af0810702bc1d582ae80ff01fc02a8b0080ff256c0888b03084613ec57580b915b901c602a800e800703ec1fa80e300e22bac50b804115ae059c1258003021a09dc375831b15c2023c5804071942e0894038804107da2b5c570805500eb108c5804071942e010423f8ad680d3001427882ce808b01140168a6880bf04441d086190496017c008812f128e0e1453c8a7b150629dc21282670111017e125800f0c3217040ae81111602017c5338ad7158a254c21280cf03ed017e02f824b035a003c30c8b0107422bac03885c102ba0444133807512ae01fc25f80690a3d01fe1f384bb01b2101c0a58c7c80d3092c007861916020e84575805f04ce255c21285af0109017e12581ad001e1864580811107422bac2e0815d07ce01a40078a67158a254c0fb80f900be129c29c40718496003c30c85c102ba04441d083e704c6022c5758b0100d2299c562895303ee03e402f85390642145400b808300fd01a6007811107422bac2e0815d035a017c19084bb00fe12fc0418069008a01c44ab408b802204bc1c28a7b1506022c53b407180d22b2407c86a300f501a616a80710a3d017e00780690afe312407080e503ee255c02f895281cb003c022805f14cd0386564805f15890366207840905660c2a03fc1ad00fd035e57580111631034e05b88ee819f3124037408b884a0222040c753031a05841e840158662022c0404011802a0042006c015001901ee00a807a819b005407840cb802a12b2064c01501c1031e00a83068183005406040c3802a310205ec01506f102e600a843a816f00541cd40b5802a0392058c01503c502be00a86e8815b00543a440a7802a084204fc01507fd025e00a813a80bf005402f4095802a1b1a048c0151865023600a85c6808700540214089802a1782043c0150a01021600a854a80df0054241406d802a305a035c015080101a600a825080b700542014057884e014e00a8164807b00541ce401d802a133a00dc3af02320ea40e6816b0dce06f2003c24b005a016c03583af000e27e403483a9090e1c7c22e807d03b602e400e4007802a00044e2801113aa001c035805b021e27d2003c01500022714008824b007a276421184830b72006c1fa805700da00a44e5800701ca024c04f8053139d00f6000803c80db005400089c5002200b44e6803d807a1a4a035c001138a0054014818b00d200a41258079119e109c466405b80b600044e2405b80b601b4014802d00d6278a036c05b005201b44ee806b819a01aa036c029096e27ba02dc015002200b402d89cc80d700a435f836b0d2501a600a8001138a004401689cd0052272c1ac88c880b700540148011139612dc4e8403d82ba001c12589fc800f005401689c5000e00a421184c1003603ac2418501182e0e6c2bb82d30b36317434182cf059a110419082e506120e3425581970396056c0b6803d13b6085405880b307aa085c1508237018e046c2bd403d802a03ac16982cd059e0c841c6819702b605b42608423182e1a0c25581cb0906166c220830909d60b942808c5d1892006c2bb802d000e00a416b80a9014e03dc08080ff019200f4059811501dd00f642189cd012a08541458216806f00dc00ac015007a010403582b704961c8a01ec01500d61caa00ac05b007a00541ec8069011211fc0074069874200f202dc03d07b211fc0328015009100f600a803d00d6016c034824b010d01a6036805b80d601a201ec03d002a019405a403d80821c3c50f401580de00a40978015012200f4042808d00b502160378029025e0214067405b86b2025a01ec09100de00a4097803d011a1cc4020805a807b024403780ab07c2023401e806f005204bc016809780821c62048c06f005202441f083e3010a287a048c029025e01bc52480850e5101be046806f005204bc3978029025e068c00a802901960f641af406f8052) (q (ReplayFast.packedGroup 5 0x52010c01301fa09ac006847106e6025c05e80430a2e13fc16b84cb002e147400ac5f10392156a009c01506720cdc190800d000e004c066807f14f1004e21680070146026c0094015859e003413582d3041631841258007008d0036003800d16960b84006826b00460b3c166832105ca030c0108183002900861358023040e003463085690b0600bc1678321018616ac01083a9020604f402d815d0ded00861dd80070d2e0b3c00280070b96008419b807d014e2cb2011c00d000e08bc47d8023045a003413584bf004e016c081800701cd009e1678321000a16f42d58585015a00541d4802700fa12bc1ae4027804e0b3a011c22d001a008c2de85ab0b0a00c41678321015a00543998027804e01b2018c5bd0b0a00be167800706420cdc0568b2a804f001c2e58337005d008e0068007169608b40038b3f059e089c166836504d600b41d4809f062500860038339007d005600383371649003613582bd01fa003400a81d7002e08ac114822d0a2a15342de851d070e01ac1a181390b26017200ac00d04d60af400a83870b7a16fc63084ff040e197c11581b10041005606f81b701fa09ac01386e1002a008c0584027836e09ac2898569004d00560db826b002a009e1038023845600861a28026802b06dc1a2826b0ad2306c00a865e801b03f4135820b012a15a42898c1b0b561b8400b851d0cbe0e1c0db83470392003400ac49d011a131c181400d836e155c06e400580aa0034002835b004200440308aeb002a001c073847315b90036002835b008900160308015000e039c002800d084e017c21089b90042008c2398030801b017c0028031002a001c073805f00420014029800d1375014e00a800701ce017c0108005084626dc006c47300c2008a002c02100220184002800d15b900160b3800502e21d32006c06100b2017c4da801500a6008402f800d12250166010801500b207fc0274059802a014c4614045804200444ad40218042001c5884021802a001c010842d008a014602988f8809b001c56640218042001c5668071002a001c589804500a623ea022c02100be001c13d835b00dd004e0098a848043008400a800701ce12dc5884021800e2cfc02f8007008a0084025cb4f08462d2a010c045000e017c019801500be076c010804b05ba1cca01ac035162d011600a800701ce02dc47c4035884e2c52019cb4f084e2d32017cb2f084e2cb2015c8ff084e23f200ec00712d1005600a8011003300b40038b1c802b006402f8007010200540fa81ed02e20514084837502ae01a40fe4015808a09140b38005800202041ad802d00c600740028159002a00cc01580510292) (ReplayFast.packedGroup 4 0x4bc1f98015002e034a00ac12f0022004c0058007003a00541ac835d00550076009800700a1005609780110026001c1ac80148033062457d4017800e03441ae8034802b0aac47f400d8026001457d8add001a256a000c0010015004e00a800b00260ecc1ba40158016004c000c171000206ec0ba816700c5004e003802d163a00b40088ae48017005c00a8013000a00b41ad8b9f174a092c5d38427044a002a00bc0150022004c0168ae4802b0064009c017002a004c0028b7b044a013a00bc0150026005c1ad801115b9005e0098b81084e092c5c14015800e2c44009c0150026268a00ac013002a0074008801f00420994064824b002d00860088aeb04960d6c01c8036803f004c00e8011013a00dc00bc95b136a0d6c0394015800a001c5a280150022001457d4015849600141ad8015045a295c5fb80cb17f100560028bec80270014003800d0026013c1ad8025002a2ed42398b3c802b00340028007045a2d14006800500f611cc2bb8bc309e6290a009c013000a003457d4013801a00140038011009e12dc59e400d8026004407e800d04d611c40108015041602542b48513183616ac37080170a3a197c1c38137036e07240cc85590aa6104408e82a7003e153c277401581fa09ac21982d700760e1c2de85bf0a2a13fc00b865f0362))) (q (ReplayFast.packedGroup 3 0x3a40014005800a001c00b83f30026000c02780090022006c00a88ee8013004c000804f000a2c0c026800915fe2b6c02b88ec8007000c00640178002056c0058013000e003400883a1002e03a458880330031006e0088007001600040ad80e90026013c1ac8035016d005e00683a1000700440028007168a2d3c5a5800102ae05740ad819701d61b541c64001800200440038b110026013c0018001025e005c0038011003a012c00d800a803b004c00cc0930079005e01280028003000400640038026013c0008005002e013400c800315b50066000801715d60014009804f0032013200bc013009e002c00280070022) (q (ReplayFast.packedGroup 2 0x1c03280a5000a019a003c001000e238c0d481cd117a246403f82ad1229001e020800709f612f2003c0071165002e0058002800f03041338006801700a403c806480071064001400980020122003c2c705860242002c16b0d25000e59a8001801600040ad815700060ecc0dc4003849600040ad800b000a) (ReplayFast.packedGroup 1 0x8011000500060048001001d000e00080050082000c518400596d6000e001800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19742 : (runProg 6 (evenMask 217) (s19742,get4 s19742 0) p19742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h74 h75 h77 h89 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19742 := ⟨⟨⟨⟨⟨⟨Z158,Z6160,Z158,Z158⟩,⟨(R u96 Z1658 96),Z7171,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2757 u50 50),(R (R Z7851 u55 55) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z4736⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z6624,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨Z1978,(R (R (R Z7508 u55 55) u82 82) u119 119),Z1978,Z1978⟩,Z3075,Z5369⟩,⟨⟨Z1113,(R (R Z6842 u68 68) u98 98),Z1113,Z1113⟩,⟨(R Z2240 u75 75),(R (R Z7627 u55 55) u119 119),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3331,Z5692⟩,⟨⟨(R u32 Z1426 32),(R Z7006 u70 70),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z7764 u55 55) u98 98) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3663,Z5861⟩⟩,⟨⟨⟨Z320,(R Z6380 u82 82),Z320,Z320⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7336 u75 75),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u49 Z2895 49),Z4875⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R (R Z6676 u55 55) u119 119),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u48 Z2035 48),(R Z7544 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3115,Z5410⟩,⟨⟨Z1177,(R Z6871 u68 68),Z1177,Z1177⟩,⟨Z2295,Z7659,Z2295,Z2295⟩,Z3397,Z5740⟩,⟨⟨(R u77 Z1500 77),(R Z7022 u70 70),(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u113 Z2507 113),Z7788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3763,(R (R Z5956 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u9 (R u1 Z421 1) 9),Z6476,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R Z1869 u68 68),(R Z7371 u75 75),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R Z2968 u50 50),Z5065⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z6726 u68 68) u70 70),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u9 Z2090 9),(R Z7565 u82 82),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3163,Z5484⟩,⟨⟨(R u96 Z1232 96),(R (R Z6930 u70 70) u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2359 48),Z7675,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3503,Z5775⟩,⟨⟨(R u96 Z1557 96),(R Z7067 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2647,Z7809,Z2647,Z2647⟩,Z3823,(R Z6012 u68 68)⟩⟩,⟨⟨⟨Z522,(R Z6564 u98 98),Z522,Z522⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R (R Z7394 u55 55) u75 75) u119 119),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z3023 u51 51),Z5277⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R (R Z6798 u68 68) u82 82),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u74 Z2172 74),(R Z7596 u98 98),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3261 u119 119),Z5563⟩,⟨⟨(R (R Z1330 u10 10) u25 25),(R (R Z6972 u70 70) u98 98),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2407 48),(R Z7745 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3618,Z5815⟩,⟨⟨(R u32 Z1636 32),(R Z7135 u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u49 Z2698 49),(R (R Z7827 u55 55) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3859,(R (R (R Z6086 u55 55) u70 70) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R (R Z6278 u55 55) u75 75) u119 119),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7311 u75 75) u82 82),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2782,Z4760⟩,⟨⟨(R Z697 u10 10),Z6632,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z2007,(R (R Z7523 u82 82) u98 98),Z2007,Z2007⟩,Z3093,Z5374⟩,⟨⟨(R (R Z1142 u70 70) u82 82),(R Z6853 u68 68),(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R u48 Z2254 48),Z7632,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3341,Z5698⟩,⟨⟨(R u96 Z1444 96),(R Z7010 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2478 112),(R Z7768 u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3675,Z5866⟩⟩,⟨⟨⟨Z346,(R Z6396 u82 82),Z346,Z346⟩,⟨Z1819,(R Z7340 u75 75),Z1819,Z1819⟩,(R u49 Z2907 49),Z4912⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6698 u55 55) u119 119),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2058 112),(R Z7549 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3121,Z5414⟩,⟨⟨Z1188,(R Z6883 u68 68),Z1188,Z1188⟩,⟨Z2327,(R (R Z7663 u55 55) u119 119),Z2327,Z2327⟩,Z3451,Z5744⟩,⟨⟨(R u89 (R u77 Z1509 77) 89),(R (R (R Z7027 u55 55) u70 70) u119 119),(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u113 Z2550 113),Z7795,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3771,(R (R Z5990 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),Z6488,(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨Z1874,(R Z7376 u75 75),Z1874,Z1874⟩,Z2991,Z5157⟩,⟨⟨Z991,(R Z6736 u68 68),Z991,Z991⟩,⟨(R Z2104 u33 33),Z7571,(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3175,Z5501⟩,⟨⟨(R u96 Z1241 96),(R (R Z6952 u70 70) u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2375 112),Z7681,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3519,Z5785⟩,⟨⟨(R u32 Z1574 32),Z7106,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7813 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3830,(R Z6024 u68 68)⟩⟩,⟨⟨⟨Z565,Z6578,Z565,Z565⟩,⟨Z1934,(R Z7492 u82 82),Z1934,Z1934⟩,Z3044,Z5330⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z6808 u68 68) u98 98),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2204,Z7606,Z2204,Z2204⟩,(R u48 (R u32 Z3280 32) 48),Z5574⟩,⟨⟨(R u89 Z1340 89),(R (R (R Z6978 u55 55) u70 70) u119 119),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2430 112),(R Z7749 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3635,Z5836⟩,⟨⟨(R u96 Z1646 96),(R (R Z7148 u55 55) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2713 113),Z7831,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3866,(R Z6096 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z263,(R Z6292 u75 75),Z263,Z263⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7317 u75 75) u82 82),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2786,Z4799⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6650,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2018,(R (R Z7528 u82 82) u98 98),Z2018,Z2018⟩,Z3105,Z5386⟩,⟨⟨(R (R Z1146 u70 70) u82 82),(R Z6861 u68 68),(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨(R u112 Z2273 112),(R (R (R Z7648 u55 55) u98 98) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3372,Z5707⟩,⟨⟨(R u96 Z1452 96),(R Z7014 u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2482 112),Z7774,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3708,Z5871⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z6436 u55 55) u119 119),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1828,(R (R (R (R Z7358 u55 55) u75 75) u98 98) u119 119),Z1828,Z1828⟩,Z2949,Z4957⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6712,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2067 112),(R Z7554 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3141,Z5422⟩,⟨⟨(R Z1198 u119 119),(R (R Z6919 u70 70) u75 75),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u77 Z2334 77),Z7667,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3458,Z5751⟩,⟨⟨(R u32 Z1522 32),(R (R (R Z7031 u55 55) u70 70) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2604 113),Z7801,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3794,(R Z5995 u68 68)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R Z6540 u98 98),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7383 u75 75),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R Z2996 u121 121),Z5189⟩,⟨⟨Z1005,(R (R Z6767 u68 68) u75 75),Z1005,Z1005⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7576,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3189,Z5506⟩,⟨⟨(R u96 Z1247 96),(R Z6959 u70 70),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2386 112),Z7685,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3536,Z5801⟩,⟨⟨(R u96 Z1600 96),Z7112,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2677,Z7817,Z2677,Z2677⟩,Z3848,(R (R Z6062 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u77 Z647 77),(R (R Z6588 u55 55) u119 119),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1958,(R (R (R Z7497 u55 55) u82 82) u119 119),Z1958,Z1958⟩,(R Z3048 u121 121),Z5338⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6820 u68 68),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z2218,(R (R Z7614 u55 55) u119 119),Z2218,Z2218⟩,(R u112 (R u96 Z3306 96) 112),Z5624⟩,⟨⟨(R u89 Z1388 89),(R (R (R (R Z6997 u55 55) u70 70) u98 98) u119 119),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2434 112),(R Z7753 u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3642,Z5852⟩,⟨⟨(R u96 Z1650 96),Z7160,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2726 113),Z7841,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3874,(R Z6116 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z300,(R Z6368 u82 82),Z300,Z300⟩,⟨Z1796,(R Z7324 u75 75),Z1796,Z1796⟩,Z2866,Z4820⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6660 u55 55) u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z2027 u119 119),(R (R (R Z7535 u55 55) u82 82) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3109,Z5395⟩,⟨⟨Z1160,(R Z6866 u68 68),Z1160,Z1160⟩,⟨(R u112 Z2280 112),Z7652,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3384,Z5735⟩,⟨⟨(R (R Z1489 u13 13) u25 25),(R (R (R Z7018 u55 55) u70 70) u119 119),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u112 Z2487 112),Z7781,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3756,Z5930⟩⟩,⟨⟨⟨Z378,Z6462,Z378,Z378⟩,⟨Z1850,(R (R (R Z7366 u55 55) u75 75) u119 119),Z1850,Z1850⟩,Z2959,Z5053⟩,⟨⟨Z980,(R (R (R Z6721 u68 68) u70 70) u98 98),Z980,Z980⟩,⟨(R u112 Z2074 112),(R (R (R Z7561 u55 55) u82 82) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3154 u121 121),Z5476⟩,⟨⟨(R u32 Z1210 32),(R (R Z6926 u70 70) u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u77 Z2340 77),Z7671,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3495,Z5764⟩,⟨⟨(R u96 Z1546 96),(R Z7035 u70 70),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2617 113),Z7805,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3810,(R Z6002 u68 68)⟩⟩,⟨⟨⟨(R u9 Z515 9),(R Z6552 u98 98),(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1905,(R Z7389 u75 75),Z1905,Z1905⟩,Z3005,Z5225⟩,⟨⟨(R Z1037 u82 82),(R (R Z6778 u68 68) u75 75),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z2159 u10 10),(R Z7591 u98 98),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3210,Z5543⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6965 u70 70),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2402 48),(R (R (R Z7737 u55 55) u98 98) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3594,Z5809⟩,⟨⟨(R u96 Z1604 96),Z7117,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2681,Z7821,Z2681,Z2681⟩,Z3854,(R Z6074 u70 70)⟩⟩,⟨⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z6612,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R Z1974 u70 70),(R Z7504 u82 82),(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z3054,Z5360⟩,⟨⟨Z1101,(R (R (R Z6825 u55 55) u68 68) u119 119),Z1101,Z1101⟩,⟨Z2236,Z7621,Z2236,Z2236⟩,Z3320,Z5668⟩,⟨⟨(R u89 Z1401 89),(R Z7001 u70 70),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2457 48),(R Z7758 u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3651,Z5856⟩,⟨⟨(R u96 Z1654 96),(R (R Z7167 u55 55) u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2749,(R (R Z7845 u55 55) u119 119),Z2749,Z2749⟩,Z3881,Z6150⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,(R Z6260 u75 75),Z159,Z159⟩,⟨Z1723,Z7172,Z1723,Z1723⟩,⟨(R Z2759 u50 50),Z7852,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z4742⟩,⟨⟨Z671,Z6626,Z671,Z671⟩,⟨Z1988,(R Z7509 u82 82),Z1988,Z1988⟩,Z3077,Z5370⟩,⟨⟨Z1114,(R (R (R (R Z6844 u55 55) u68 68) u98 98) u119 119),Z1114,Z1114⟩,⟨(R Z2241 u75 75),(R (R Z7629 u55 55) u119 119),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3333,Z5693⟩,⟨⟨(R u32 Z1431 32),(R Z7007 u70 70),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2475 112),(R (R (R Z7765 u55 55) u98 98) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3665,Z5862⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R Z6384 u82 82),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7337 u75 75),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u49 Z2898 49),Z4900⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6688,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u48 Z2041 48),(R Z7546 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3117,Z5411⟩,⟨⟨Z1180,(R Z6873 u68 68),Z1180,Z1180⟩,⟨Z2312,Z7660,Z2312,Z2312⟩,Z3433,Z5741⟩,⟨⟨(R u89 Z1503 89),(R (R (R Z7023 u55 55) u70 70) u119 119),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u113 Z2511 113),Z7789,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3765,(R Z5960 u68 68)⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),(R (R Z6477 u55 55) u119 119),(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z7372 u75 75),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,(R Z2971 u50 50),Z5106⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R (R (R Z6727 u55 55) u68 68) u70 70) u119 119),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u9 Z2093 9),(R Z7566 u82 82),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3164,Z5486⟩,⟨⟨(R u96 Z1235 96),(R (R Z6931 u70 70) u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2360 48),Z7676,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3505,Z5776⟩,⟨⟨(R u96 Z1558 96),(R (R (R Z7091 u55 55) u82 82) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2648,Z7810,Z2648,Z2648⟩,Z3827,(R (R (R Z6014 u55 55) u68 68) u119 119)⟩⟩,⟨⟨⟨(R u9 Z524 9),(R Z6568 u98 98),(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1924,(R Z7396 u75 75),Z1924,Z1924⟩,(R Z3025 u51 51),Z5309⟩,⟨⟨Z1042,(R (R Z6799 u68 68) u82 82),Z1042,Z1042⟩,⟨(R Z2183 u98 98),Z7597,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z3262 u119 119),Z5564⟩,⟨⟨(R u89 (R u74 Z1336 74) 89),(R Z6974 u70 70),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2409 48),(R Z7746 u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3620,Z5816⟩,⟨⟨(R u32 Z1642 32),Z7139,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u49 Z2699 49),(R (R Z7828 u55 55) u119 119),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3860,(R (R (R Z6088 u55 55) u70 70) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R (R Z6280 u55 55) u75 75) u119 119),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7312 u75 75) u82 82),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2783,Z4769⟩,⟨⟨(R u77 Z765 77),Z6636,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z2010,(R (R Z7524 u82 82) u98 98),Z2010,Z2010⟩,Z3101,Z5376⟩,⟨⟨(R Z1143 u82 82),(R Z6856 u68 68),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u48 Z2259 48),(R Z7643 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3352,Z5702⟩,⟨⟨(R u96 Z1445 96),(R Z7011 u70 70),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2479 112),Z7771,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3703,Z5867⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6412 u98 98),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1820,(R Z7341 u75 75),Z1820,Z1820⟩,(R u49 Z2910 49),Z4925⟩,⟨⟨Z936,(R (R Z6700 u55 55) u119 119),Z936,Z936⟩,⟨(R u112 Z2061 112),(R Z7550 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3126,Z5415⟩,⟨⟨Z1191,(R Z6894 u70 70),Z1191,Z1191⟩,⟨(R u77 Z2328 77),Z7664,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3452,Z5747⟩,⟨⟨(R u89 Z1510 89),(R Z7028 u70 70),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u113 Z2553 113),Z7797,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3773,(R (R Z5992 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u74 Z501 74),Z6490,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1879,(R (R (R Z7379 u55 55) u75 75) u119 119),Z1879,Z1879⟩,(R Z2993 u121 121),Z5164⟩,⟨⟨Z992,(R (R (R Z6744 u55 55) u68 68) u119 119),Z992,Z992⟩,⟨Z2110,Z7572,Z2110,Z2110⟩,Z3176,Z5502⟩,⟨⟨(R u96 Z1242 96),(R (R Z6954 u70 70) u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2376 112),(R (R Z7682 u55 55) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3521,Z5786⟩,⟨⟨(R u32 Z1576 32),(R Z7108 u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2670,(R (R Z7814 u55 55) u119 119),Z2670,Z2670⟩,Z3831,(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R Z588 u10 10),Z6580,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1943,(R Z7493 u82 82),Z1943,Z1943⟩,Z3045,Z5334⟩,⟨⟨Z1070,(R Z6810 u68 68),Z1070,Z1070⟩,⟨Z2205,(R (R Z7608 u55 55) u119 119),Z2205,Z2205⟩,(R u48 (R u32 Z3283 32) 48),Z5581⟩,⟨⟨(R u89 (R u74 Z1343 74) 89),(R Z6980 u70 70),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u112 Z2431 112),(R (R (R Z7750 u55 55) u98 98) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3637,Z5837⟩,⟨⟨(R u96 Z1647 96),(R (R Z7154 u55 55) u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2714 113),Z7832,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3868,(R Z6100 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z267,(R Z6356 u82 82),Z267,Z267⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7318 u75 75) u82 82),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2840,Z4805⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6651,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2021,(R (R Z7529 u82 82) u98 98),Z2021,Z2021⟩,Z3106,Z5389⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R Z6862 u68 68),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u112 Z2274 112),(R Z7649 u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3375,Z5713⟩,⟨⟨(R u96 Z1457 96),(R Z7015 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2483 112),Z7775,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3713,Z5872⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6454 u98 98),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1834,(R (R Z7359 u75 75) u98 98),Z1834,Z1834⟩,Z2952,Z4993⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z6715 u68 68) u70 70) u75 75),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2070 112),(R Z7555 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3147,Z5459⟩,⟨⟨(R Z1199 u119 119),(R (R (R Z6922 u70 70) u75 75) u98 98),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u77 Z2336 77),Z7668,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3488,Z5757⟩,⟨⟨(R u32 Z1531 32),(R (R (R Z7032 u55 55) u70 70) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2605 113),Z7802,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3797,(R Z5996 u68 68)⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),(R Z6544 u98 98),(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z7384 u55 55) u75 75) u119 119),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R Z2997 u121 121),Z5192⟩,⟨⟨Z1022,(R (R Z6771 u68 68) u75 75),Z1022,Z1022⟩,⟨Z2136,Z7577,Z2136,Z2136⟩,Z3206,Z5507⟩,⟨⟨(R u89 Z1281 89),(R (R Z6961 u70 70) u98 98),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2387 112),Z7686,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3540,Z5803⟩,⟨⟨(R u96 Z1601 96),Z7113,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2678,Z7818,Z2678,Z2678⟩,Z3849,(R (R Z6064 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u77 Z648 77),Z6596,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R Z1971 u98 98),(R Z7499 u82 82),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R Z3049 u121 121),Z5348⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6821 u68 68),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z2226,Z7618,Z2226,Z2226⟩,(R u112 (R u96 Z3309 96) 112),Z5643⟩,⟨⟨(R u89 Z1390 89),(R (R Z6998 u70 70) u98 98),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2435 112),(R Z7754 u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3644,Z5853⟩,⟨⟨(R u96 Z1651 96),Z7161,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2731 u119 119),Z7842,(R Z2731 u119 119),(R Z2731 u119 119)⟩,Z3875,(R Z6132 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z308,(R Z6370 u82 82),Z308,Z308⟩,⟨Z1799,(R (R (R Z7328 u55 55) u75 75) u119 119),Z1799,Z1799⟩,Z2878,Z4848⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6664,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z2028 u119 119),(R Z7540 u82 82),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3111,Z5404⟩,⟨⟨(R Z1172 u55 55),(R Z6867 u68 68),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u112 Z2281 112),Z7655,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3385,Z5736⟩,⟨⟨(R u89 Z1497 89),(R Z7019 u70 70),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u49 Z2499 49),Z7782,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3759,(R (R Z5938 u55 55) u119 119)⟩⟩,⟨⟨⟨Z389,Z6464,Z389,Z389⟩,⟨Z1852,(R Z7368 u75 75),Z1852,Z1852⟩,Z2962,Z5056⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z6722 u68 68) u70 70),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u112 Z2076 112),(R (R (R Z7562 u55 55) u82 82) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3156 u121 121),Z5478⟩,⟨⟨(R u32 Z1219 32),(R (R Z6927 u70 70) u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u77 Z2341 77),Z7672,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3496,Z5765⟩,⟨⟨(R u96 Z1547 96),(R Z7036 u70 70),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2628,Z7806,Z2628,Z2628⟩,Z3813,(R Z6004 u68 68)⟩⟩,⟨⟨⟨(R u9 Z516 9),(R (R (R Z6554 u55 55) u98 98) u119 119),(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7390 u75 75),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3006,Z5229⟩,⟨⟨(R (R Z1038 u68 68) u82 82),(R (R Z6793 u68 68) u82 82),(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨(R u74 Z2166 74),(R Z7592 u98 98),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3211,Z5547⟩,⟨⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R (R Z6967 u55 55) u70 70) u119 119),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2403 48),(R Z7741 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3595,Z5811⟩,⟨⟨(R u96 Z1605 96),(R Z7128 u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2686 49),Z7822,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3855,(R Z6076 u70 70)⟩⟩,⟨⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R (R Z6614 u55 55) u119 119),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R (R Z1975 u70 70) u98 98),(R Z7505 u82 82),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,Z3055,Z5362⟩,⟨⟨Z1102,(R Z6826 u68 68),Z1102,Z1102⟩,⟨(R Z2237 u75 75),(R (R Z7623 u55 55) u119 119),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3322,Z5669⟩,⟨⟨(R Z1411 u75 75),(R Z7002 u70 70),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2471 48),(R (R (R Z7759 u55 55) u98 98) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3652,Z5857⟩,⟨⟨(R u96 Z1655 96),(R (R Z7168 u55 55) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2750,Z7848,Z2750,Z2750⟩,Z3884,Z6152⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,(R Z6268 u75 75),Z160,Z160⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7308 u75 75) u82 82),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2779,Z4751⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z6628,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1990,(R Z7511 u82 82),Z1990,Z1990⟩,Z3078,Z5371⟩,⟨⟨Z1125,(R Z6849 u68 68),Z1125,Z1125⟩,⟨(R u48 Z2243 48),Z7630,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3335,Z5696⟩,⟨⟨(R u32 Z1432 32),(R Z7008 u70 70),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2476 112),(R Z7766 u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3668,Z5864⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R (R Z6388 u55 55) u82 82) u119 119),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7338 u75 75),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u49 Z2901 49),Z4903⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6692 u55 55) u119 119),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2047 48),(R Z7547 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3118,Z5412⟩,⟨⟨Z1185,(R Z6875 u68 68),Z1185,Z1185⟩,⟨(R Z2317 u13 13),Z7661,(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3434,Z5742⟩,⟨⟨(R u89 (R u77 Z1504 77) 89),(R Z7024 u70 70),(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R Z7792 u55 55) u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3767,(R (R Z5968 u68 68) u75 75)⟩⟩,⟨⟨⟨(R u74 Z497 74),(R (R Z6480 u55 55) u119 119),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1871,(R (R (R Z7373 u55 55) u75 75) u119 119),Z1871,Z1871⟩,Z2985,Z5107⟩,⟨⟨Z989,(R (R Z6728 u68 68) u70 70),Z989,Z989⟩,⟨(R u9 Z2096 9),(R Z7568 u98 98),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3166,Z5494⟩,⟨⟨(R u96 Z1236 96),(R (R Z6946 u70 70) u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2361 48),(R (R Z7678 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3506,Z5777⟩,⟨⟨(R u96 Z1559 96),(R (R Z7103 u55 55) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7811,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3828,(R (R (R Z6016 u55 55) u68 68) u119 119)⟩⟩,⟨⟨⟨(R u9 Z525 9),Z6574,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1930,(R Z7397 u75 75),Z1930,Z1930⟩,Z3032,Z5312⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R (R (R Z6802 u55 55) u68 68) u82 82) u119 119),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2189,(R (R Z7601 u55 55) u119 119),Z2189,Z2189⟩,Z3264,Z5565⟩,⟨⟨(R u89 Z1337 89),(R Z6975 u70 70),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2428 112),(R Z7747 u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3632,Z5832⟩,⟨⟨(R u96 Z1643 96),Z7142,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u49 Z2700 49),(R (R Z7829 u55 55) u119 119),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3861,(R Z6089 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z6284 u75 75),Z261,Z261⟩,⟨Z1765,(R (R Z7315 u75 75) u82 82),Z1765,Z1765⟩,Z2784,Z4774⟩,⟨⟨(R Z775 u75 75),(R (R Z6640 u55 55) u119 119),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z2014,(R (R Z7525 u82 82) u98 98),Z2014,Z2014⟩,Z3103,Z5380⟩,⟨⟨(R (R Z1144 u70 70) u82 82),(R (R (R Z6859 u55 55) u68 68) u119 119),(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨(R u48 Z2261 48),(R Z7644 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3353,Z5704⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z7012 u55 55) u70 70) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2480 112),(R (R Z7772 u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3704,Z5869⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6422,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1821,(R Z7342 u75 75),Z1821,Z1821⟩,Z2946,Z4928⟩,⟨⟨Z941,Z6704,Z941,Z941⟩,⟨(R u112 Z2064 112),(R Z7552 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3130,Z5416⟩,⟨⟨Z1195,(R (R (R Z6897 u55 55) u70 70) u119 119),Z1195,Z1195⟩,⟨(R u77 Z2330 77),Z7665,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3455,Z5748⟩,⟨⟨(R u89 (R u77 Z1511 77) 89),(R Z7029 u70 70),(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R (R Z2574 u82 82) u98 98),Z7798,(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,Z3774,(R Z5993 u68 68)⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),(R Z6534 u98 98),(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨(R Z1892 u33 33),(R Z7381 u75 75),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R Z2994 u121 121),Z5179⟩,⟨⟨Z993,(R Z6746 u68 68),Z993,Z993⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7574 u55 55) u119 119),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3181,Z5503⟩,⟨⟨(R u96 Z1244 96),(R (R (R (R Z6955 u55 55) u70 70) u82 82) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2377 112),(R (R Z7683 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3524,Z5787⟩,⟨⟨(R u32 Z1581 32),Z7109,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2675,Z7815,Z2675,Z2675⟩,Z3842,(R Z6032 u70 70)⟩⟩,⟨⟨⟨(R Z591 u10 10),Z6584,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1948,(R Z7494 u82 82),Z1948,Z1948⟩,(R Z3046 u121 121),Z5336⟩,⟨⟨Z1077,(R Z6813 u68 68),Z1077,Z1077⟩,⟨Z2209,Z7610,Z2209,Z2209⟩,(R u48 (R u32 Z3284 32) 48),Z5586⟩,⟨⟨Z1360,(R (R Z6994 u70 70) u98 98),Z1360,Z1360⟩,⟨(R u112 Z2432 112),(R Z7751 u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3639,Z5848⟩,⟨⟨(R u96 Z1648 96),Z7158,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2724 113),(R (R Z7833 u55 55) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3869,(R Z6108 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z6362 u82 82) u98 98),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7319 u75 75) u82 82),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R Z2864 u55 55),Z4816⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6652,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z2024 u119 119),(R Z7531 u82 82),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3107,Z5393⟩,⟨⟨Z1148,(R Z6864 u68 68),Z1148,Z1148⟩,⟨(R u112 Z2275 112),(R Z7650 u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3378,Z5714⟩,⟨⟨(R u96 Z1458 96),(R Z7016 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2484 112),(R (R Z7778 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3715,(R Z5914 u98 98)⟩⟩,⟨⟨⟨Z353,(R Z6456 u98 98),Z353,Z353⟩,⟨Z1843,(R (R Z7360 u75 75) u98 98),Z1843,Z1843⟩,Z2956,Z5001⟩,⟨⟨Z967,(R (R Z6718 u68 68) u70 70),Z967,Z967⟩,⟨(R u112 Z2071 112),(R (R (R Z7557 u55 55) u82 82) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3152 u121 121),Z5464⟩,⟨⟨(R u32 Z1206 32),(R (R Z6923 u70 70) u75 75),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2338,(R (R Z7669 u55 55) u119 119),Z2338,Z2338⟩,Z3489,Z5759⟩,⟨⟨(R u32 Z1532 32),(R (R (R Z7033 u55 55) u70 70) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2615 113),Z7803,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3799,(R Z5998 u68 68)⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6546 u98 98),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1899,(R Z7385 u75 75),Z1899,Z1899⟩,Z2999,Z5198⟩,⟨⟨Z1024,(R (R (R (R Z6775 u55 55) u68 68) u75 75) u119 119),Z1024,Z1024⟩,⟨Z2144,(R Z7588 u98 98),Z2144,Z2144⟩,Z3207,Z5508⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6962 u70 70),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2388 112),Z7687,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3564,Z5804⟩,⟨⟨(R u96 Z1602 96),(R (R Z7114 u55 55) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2679,(R (R Z7819 u55 55) u119 119),Z2679,Z2679⟩,Z3850,(R Z6068 u70 70)⟩⟩,⟨⟨⟨(R u77 Z654 77),Z6600,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R (R Z1972 u70 70) u98 98),(R Z7500 u82 82),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,(R Z3051 u121 121),Z5353⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6822 u68 68),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2227,(R (R Z7619 u55 55) u119 119),Z2227,Z2227⟩,(R u112 (R u96 Z3310 96) 112),Z5649⟩,⟨⟨(R u89 Z1397 89),(R (R Z6999 u70 70) u98 98),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2436 112),(R Z7756 u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3647,Z5854⟩,⟨⟨(R u96 Z1652 96),(R (R Z7163 u55 55) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2734,(R (R Z7843 u55 55) u119 119),Z2734,Z2734⟩,Z3878,Z6142⟩⟩⟩,⟨⟨⟨⟨Z309,(R Z6372 u82 82),Z309,Z309⟩,⟨(R Z1812 u97 97),(R Z7331 u75 75),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R Z2890 u119 119),Z4860⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6668,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z2029 u119 119),(R (R (R Z7542 u55 55) u82 82) u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3112,Z5405⟩,⟨⟨(R Z1173 u55 55),(R Z6868 u68 68),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2286 112),(R (R Z7656 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3388,Z5738⟩,⟨⟨(R u89 (R u77 Z1498 77) 89),(R Z7020 u70 70),(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7784,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3761,(R (R Z5953 u68 68) u70 70)⟩⟩,⟨⟨⟨(R Z404 u68 68),Z6466,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R Z1865 u98 98),(R Z7369 u75 75),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2965,Z5058⟩,⟨⟨(R Z984 u81 81),(R (R Z6724 u68 68) u70 70),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2083,(R (R (R Z7563 u55 55) u82 82) u119 119),Z2083,Z2083⟩,(R Z3157 u121 121),Z5479⟩,⟨⟨(R u32 Z1221 32),(R (R (R (R Z6928 u55 55) u70 70) u75 75) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2342,Z7673,Z2342,Z2342⟩,Z3498,Z5768⟩,⟨⟨(R u96 Z1549 96),(R (R Z7058 u75 75) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2645,Z7807,Z2645,Z2645⟩,Z3816,(R Z6006 u68 68)⟩⟩,⟨⟨⟨Z518,(R (R (R Z6556 u55 55) u98 98) u119 119),Z518,Z518⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z7392 u55 55) u75 75) u119 119),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3009,Z5249⟩,⟨⟨(R (R Z1039 u68 68) u82 82),(R (R Z6794 u68 68) u82 82),(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨Z2168,(R (R (R Z7593 u55 55) u98 98) u119 119),Z2168,Z2168⟩,(R Z3232 u55 55),Z5548⟩,⟨⟨Z1307,(R Z6968 u70 70),Z1307,Z1307⟩,⟨(R u48 Z2405 48),(R Z7742 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3613,Z5813⟩,⟨⟨(R u96 Z1606 96),(R Z7131 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2687 49),(R (R Z7823 u55 55) u119 119),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3856,(R Z6080 u70 70)⟩⟩,⟨⟨⟨(R u77 (R Z667 u73 73) 77),(R (R Z6616 u55 55) u119 119),(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R (R Z1976 u70 70) u98 98),(R Z7506 u82 82),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,Z3056,Z5363⟩,⟨⟨Z1105,(R Z6827 u68 68),Z1105,Z1105⟩,⟨(R Z2238 u75 75),Z7624,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3326,Z5671⟩,⟨⟨(R u32 Z1420 32),(R Z7004 u70 70),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2472 112),(R Z7760 u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3656,Z5859⟩,⟨⟨(R u96 Z1656 96),(R (R Z7169 u55 55) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2754,(R (R Z7849 u55 55) u119 119),Z2754,Z2754⟩,Z3885,(R (R Z6154 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,(R Z6276 u75 75),Z161,Z161⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z7310 u75 75) u82 82) u98 98),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2781,Z4754⟩,⟨⟨(R Z695 u13 13),Z6630,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z2004,(R (R Z7522 u82 82) u98 98),Z2004,Z2004⟩,Z3080,Z5372⟩,⟨⟨Z1130,(R Z6851 u68 68),Z1130,Z1130⟩,⟨(R u48 Z2248 48),Z7631,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3337,Z5697⟩,⟨⟨(R u96 Z1440 96),(R Z7009 u70 70),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2477 112),(R Z7767 u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3670,Z5865⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6392 u82 82),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1818,(R (R (R Z7339 u55 55) u75 75) u119 119),Z1818,Z1818⟩,(R u49 Z2904 49),Z4906⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6696 u55 55) u119 119),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2050 48),(R (R (R Z7548 u55 55) u82 82) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3120,Z5413⟩,⟨⟨Z1186,(R Z6882 u68 68),Z1186,Z1186⟩,⟨Z2326,Z7662,Z2326,Z2326⟩,Z3436,Z5743⟩,⟨⟨(R u89 Z1505 89),(R Z7025 u70 70),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u113 Z2549 113),(R (R Z7793 u55 55) u119 119),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3769,(R (R Z5976 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),Z6484,(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,⟨Z1873,(R Z7375 u75 75),Z1873,Z1873⟩,Z2988,Z5137⟩,⟨⟨Z990,(R (R Z6729 u68 68) u70 70),Z990,Z990⟩,⟨(R u9 Z2102 9),Z7569,(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3167,Z5500⟩,⟨⟨(R u96 Z1238 96),(R (R Z6947 u70 70) u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2364 48),Z7679,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3517,Z5784⟩,⟨⟨(R u96 Z1561 96),Z7105,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7812 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3829,(R Z6020 u68 68)⟩⟩,⟨⟨⟨(R u9 Z528 9),Z6576,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1931,(R (R Z7491 u82 82) u98 98),Z1931,Z1931⟩,Z3035,Z5327⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z6804 u68 68) u82 82),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2203,Z7605,Z2203,Z2203⟩,(R u48 (R u32 Z3274 32) 48),Z5573⟩,⟨⟨(R u89 (R u74 Z1339 74) 89),(R Z6976 u70 70),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u112 Z2429 112),(R Z7748 u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3633,Z5834⟩,⟨⟨(R u96 Z1645 96),Z7144,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2712 113),Z7830,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3863,(R Z6092 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z262,(R Z6288 u75 75),Z262,Z262⟩,⟨Z1770,(R (R (R (R Z7316 u55 55) u75 75) u82 82) u119 119),Z1770,Z1770⟩,Z2785,Z4775⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6648,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2016,(R (R (R (R Z7527 u55 55) u82 82) u98 98) u119 119),Z2016,Z2016⟩,Z3104,Z5381⟩,⟨⟨(R Z1145 u70 70),(R Z6860 u68 68),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u112 Z2269 112),(R Z7645 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3357,Z5706⟩,⟨⟨(R u96 Z1450 96),(R Z7013 u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2481 112),Z7773,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3706,Z5870⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6434 u55 55) u119 119),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1822,(R (R Z7357 u75 75) u98 98),Z1822,Z1822⟩,Z2947,Z4942⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6708,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2065 112),(R (R (R Z7553 u55 55) u82 82) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3139,Z5417⟩,⟨⟨(R Z1196 u119 119),(R Z6899 u70 70),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2332,Z7666,Z2332,Z2332⟩,Z3456,Z5750⟩,⟨⟨(R u77 Z1512 77),(R Z7030 u70 70),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u113 Z2603 113),(R (R Z7799 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3793,(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),(R Z6536 u98 98),(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7382 u75 75),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z2995 u121 121),Z5183⟩,⟨⟨Z999,(R Z6747 u68 68),Z999,Z999⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7575,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3184,Z5505⟩,⟨⟨(R u96 Z1245 96),(R (R Z6957 u70 70) u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2385 112),(R (R Z7684 u55 55) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3525,Z5788⟩,⟨⟨(R u96 Z1599 96),Z7110,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2676,Z7816,Z2676,Z2676⟩,Z3847,(R Z6054 u70 70)⟩⟩,⟨⟨⟨(R (R Z616 u68 68) u75 75),(R (R Z6586 u55 55) u119 119),(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1953,(R Z7495 u82 82),Z1953,Z1953⟩,(R Z3047 u121 121),Z5337⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R Z6819 u68 68) u98 98),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2217,Z7611,Z2217,Z2217⟩,(R u112 (R u96 Z3300 96) 112),Z5597⟩,⟨⟨Z1380,(R (R Z6996 u70 70) u98 98),Z1380,Z1380⟩,⟨(R u112 Z2433 112),(R Z7752 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3641,Z5849⟩,⟨⟨(R u96 Z1649 96),(R (R Z7159 u55 55) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2725 113),(R (R Z7839 u55 55) u119 119),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3873,(R Z6114 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z6364 u82 82) u98 98),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7322 u75 75) u98 98),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2865 u55 55),Z4817⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6656,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z2026 u119 119),(R Z7532 u82 82),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3108,Z5394⟩,⟨⟨Z1159,(R (R (R Z6865 u55 55) u68 68) u119 119),Z1159,Z1159⟩,⟨(R u112 Z2279 112),(R Z7651 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3380,Z5734⟩,⟨⟨Z1466,(R Z7017 u70 70),Z1466,Z1466⟩,⟨(R u112 Z2485 112),Z7779,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3733,Z5922⟩⟩,⟨⟨⟨Z354,Z6460,Z354,Z354⟩,⟨Z1844,(R (R Z7361 u75 75) u98 98),Z1844,Z1844⟩,Z2958,Z5018⟩,⟨⟨Z971,(R (R Z6719 u68 68) u70 70),Z971,Z971⟩,⟨(R u112 Z2073 112),(R Z7558 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3153 u121 121),Z5473⟩,⟨⟨(R u32 Z1209 32),(R (R Z6925 u70 70) u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u77 Z2339 77),Z7670,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3491,Z5760⟩,⟨⟨(R u32 Z1535 32),(R Z7034 u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2616 113),(R (R Z7804 u55 55) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3800,(R Z6000 u68 68)⟩⟩,⟨⟨⟨(R u9 Z513 9),(R Z6548 u98 98),(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1900,(R (R (R Z7388 u55 55) u75 75) u119 119),Z1900,Z1900⟩,Z3000,Z5213⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R (R Z6776 u68 68) u75 75),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2153,(R Z7590 u98 98),Z2153,Z2153⟩,Z3208,Z5524⟩,⟨⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6964 u70 70),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2390 112),(R Z7733 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3589,Z5807⟩,⟨⟨(R u96 Z1603 96),Z7116,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2680,Z7820,Z2680,Z2680⟩,Z3852,(R Z6072 u70 70)⟩⟩,⟨⟨⟨(R u77 Z660 77),Z6608,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R (R Z1973 u70 70) u98 98),(R (R Z7502 u82 82) u98 98),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,Z3052,Z5359⟩,⟨⟨Z1095,(R Z6824 u68 68),Z1095,Z1095⟩,⟨Z2229,Z7620,Z2229,Z2229⟩,Z3318,Z5652⟩,⟨⟨(R u89 Z1399 89),(R (R Z7000 u70 70) u98 98),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2437 112),(R Z7757 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3649,Z5855⟩,⟨⟨(R u96 Z1653 96),Z7164,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2748,(R (R Z7844 u55 55) u119 119),Z2748,Z2748⟩,Z3880,Z6144⟩⟩⟩,⟨⟨⟨⟨Z310,(R Z6374 u82 82),Z310,Z310⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7335 u75 75),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R Z2891 u119 119),Z4868⟩,⟨⟨Z894,Z6672,Z894,Z894⟩,⟨(R u48 Z2032 48),(R Z7543 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3114,Z5406⟩,⟨⟨Z1175,(R Z6869 u68 68),Z1175,Z1175⟩,⟨(R u112 Z2287 112),Z7658,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3395,Z5739⟩,⟨⟨(R u89 Z1499 89),(R Z7021 u70 70),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u113 Z2506 113),(R (R Z7787 u55 55) u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3762,(R (R Z5955 u68 68) u70 70)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z6472,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z7370 u75 75),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R Z2967 u50 50),Z5064⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6725 u68 68) u70 70),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z2086,(R Z7564 u82 82),Z2086,Z2086⟩,Z3158,Z5480⟩,⟨⟨(R u96 Z1229 96),(R (R Z6929 u70 70) u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2352 48),(R (R Z7674 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3500,Z5774⟩,⟨⟨(R u96 Z1556 96),(R (R (R Z7064 u55 55) u75 75) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2646,(R (R Z7808 u55 55) u119 119),Z2646,Z2646⟩,Z3817,(R Z6008 u68 68)⟩⟩,⟨⟨⟨Z519,(R Z6560 u98 98),Z519,Z519⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R Z7393 u55 55) u75 75) u119 119),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3012,Z5269⟩,⟨⟨(R Z1040 u68 68),(R (R (R Z6796 u68 68) u82 82) u98 98),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u74 Z2169 74),(R Z7595 u98 98),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3236 u55 55),Z5560⟩,⟨⟨Z1325,(R Z6969 u70 70),Z1325,Z1325⟩,⟨(R u48 Z2406 48),(R (R (R Z7744 u55 55) u98 98) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3614,Z5814⟩,⟨⟨(R u96 Z1608 96),(R (R (R Z7133 u55 55) u98 98) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2688 49),Z7824,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3857,(R Z6084 u70 70)⟩⟩,⟨⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z6620,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨Z1977,(R Z7507 u82 82),Z1977,Z1977⟩,Z3066,Z5368⟩,⟨⟨Z1108,(R Z6828 u68 68),Z1108,Z1108⟩,⟨(R Z2239 u75 75),Z7625,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3328,Z5679⟩,⟨⟨(R u32 Z1424 32),(R (R (R Z7005 u55 55) u70 70) u119 119),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z7763 u55 55) u98 98) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3661,Z5860⟩,⟨⟨(R u96 Z1657 96),Z7170,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2755 u50 50),(R (R Z7850 u55 55) u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z4733,(R (R Z6156 u55 55) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19742 ok19742)
