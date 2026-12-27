import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s19846 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8855401042256591503444) (lf 1138821) (lf 1138821)) (node (lf 11879702697) (lf 1062964970310697042) (lf 11879702697) (lf 11879702697)) (lf 134704738771093) (lf 3326245)) (node (node (lf 783713206245908618) (lf 13557309514) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622837) (lf 137449289236506) (lf 16711622837) (lf 16711622837)) (lf 6241869853) (lf 3219847)) (node (node (lf 50029859676187) (lf 141303619682414) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 801725403449671706) (lf 1564857) (lf 1564857)) (lf 68727060930637) (lf 9371765730346996776988)) (node (node (lf 1499311) (lf 137448081277038) (lf 1499311) (lf 1499311)) (node (lf 130305886871693) (lf 1062947375842918450) (lf 130305886871693) (lf 130305886871693)) (lf 139654822838458) (lf 8043708253324154880046))) (node (node (node (lf 110511187370117) (lf 9372063014101892137072) (lf 110511187370117) (lf 110511187370117)) (node (lf 102816485367955) (lf 9932963860) (lf 102816485367955) (lf 102816485367955)) (lf 122060287959250) (lf 3350935)) (node (node (lf 10403094675) (lf 1157536165243994138) (lf 10403094675) (lf 10403094675)) (node (lf 138001528610987) (lf 129753781469226) (lf 138001528610987) (lf 138001528610987)) (lf 6376087583) (lf 7822122127965194256400)) (node (node (lf 8043492070650799079562) (lf 882786899952435220) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 178125984563269) (lf 9002956954059747770404) (lf 178125984563269) (lf 178125984563269)) (lf 111225898279994892218925104) (lf 9298239962830412316700)) (node (node (lf 96218878664843) (lf 1062930885450235924) (lf 96218878664843) (lf 96218878664843)) (node (lf 7583965263) (lf 945866979804856394) (lf 7583965263) (lf 7583965263)) (lf 69827243729007) (lf 7896134305132256542774))) (node (node (node (lf 11476787339) (lf 1157518572118163468) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460787) (lf 8707628896098669903892) (lf 134702859460787) (lf 134702859460787)) (lf 16711885013) (lf 3162451)) (node (node (lf 99516339626131) (lf 1157536166317735978) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 134153572876356) (lf 8389107741) (lf 8389107741)) (lf 663585) (lf 9372080975723843518480)) (node (node (lf 10551960982613844549658) (lf 90169081184292) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 119310502109321) (lf 9002893906963499352106) (lf 119310502109321) (lf 119310502109321)) (lf 138554908508340) (lf 9371864816135868874792)) (node (node (lf 95119232770189) (lf 765696608578125850) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948497) (lf 129750291824748) (lf 16174948497) (lf 16174948497)) (lf 3482023) (lf 9372080998813587701818))) (node (node (node (lf 112711552835723) (lf 17248190484) (lf 112711552835723) (lf 112711552835723)) (node (lf 1396149973103861810) (lf 1062930883302752276) (lf 1396149973103861810) (lf 1396149973103861810)) (lf 122610245066955) (lf 3408241)) (node (node (lf 7822230218758660702340) (lf 1157540566511796298) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819325111) (lf 16375513192) (lf 12819325111) (lf 12819325111)) (lf 66528037642281) (lf 8855401009271242670104)) (node (node (lf 29140078370853) (lf 107761267228740) (lf 29140078370853) (lf 29140078370853)) (node (lf 119860459298954) (lf 7453367409167124955186) (lf 119860459298954) (lf 119860459298954)) (lf 140754200232120) (lf 7527172396562072010796)) (node (node (lf 97318524510351) (lf 93468018786346) (lf 97318524510351) (lf 97318524510351)) (lf 64327135158341) (lf 3408153) (lf 9372081006510169096264)))) (node (node (node (node (lf 9463472261) (lf 9298239993616737894484) (lf 9463472261) (lf 9463472261)) (node (lf 11879686289) (lf 129751902437484) (lf 11879686289) (lf 11879686289)) (lf 134704470204565) (lf 3522857)) (node (node (lf 927837191354310794) (lf 15839010924) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1531963) (lf 115459727441956) (lf 1531963) (lf 1531963)) (lf 8389369885) (lf 3441021)) (node (node (lf 87421711769747) (lf 9396355084) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548473) (lf 1062934181703385114) (lf 1548473) (lf 1548473)) (lf 139104396091597) (lf 7896107269240841109532)) (node (node (lf 10920940896786848227364) (lf 90169349013516) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 8117504253868195217548) (lf 1098976173533069362) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 114852675792889672658419772) (lf 9150548926545760272430))) (node (node (node (lf 110512261177481) (lf 141303619682337) (lf 110512261177481) (lf 110512261177481)) (node (lf 102266662445202) (lf 9933078548) (lf 102266662445202) (lf 102266662445202)) (lf 1777753) (lf 3178821)) (node (node (lf 14161240211) (lf 1157559254988521498) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109979) (lf 137450362978346) (lf 138001260109979) (lf 138001260109979)) (lf 14967070935) (lf 7379481334988652527632)) (node (node (lf 8043618172539877081226) (lf 11409621034) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111478853765) (lf 90167873224740) (lf 117111478853765) (lf 117111478853765)) (lf 2007157) (lf 9371783745845017919518)) (node (node (lf 95669055742090) (lf 11007016996) (lf 95669055742090) (lf 95669055742090)) (node (lf 7583965257) (lf 1062960570653573194) (lf 7583965257) (lf 7583965257)) (lf 1056893) (lf 9371909859828724056118))) (node (node (node (lf 13624500363) (lf 1157562552583929868) (lf 13624500363) (lf 13624500363)) (node (lf 101716973625493) (lf 7231925398996240449556) (lf 101716973625493) (lf 101716973625493)) (lf 16711884953) (lf 3293523)) (node (node (lf 99516339658901) (lf 141298653577258) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091067) (lf 13556842570) (lf 16980091067) (lf 16980091067)) (lf 2105567) (lf 9371765728147973521432)) (node (node (lf 999903581619609754) (lf 945849389363642410) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 118760746287240) (lf 909820590599782442) (lf 118760746287240) (lf 118760746287240)) (lf 66528440148023) (lf 9371909852132142661672)) (node (node (lf 130303739125901) (lf 945846091231412260) (lf 130303739125901) (lf 130303739125901)) (lf 185823505580115) (lf 3326221) (lf 7822347338732888768584))) (node (node (node (lf 95118293049477) (lf 141297177133076) (lf 95118293049477) (lf 95118293049477)) (node (lf 104465954169010) (lf 1125981278891261972) (lf 104465954169010) (lf 104465954169010)) (lf 138003676356763) (lf 3178869)) (node (node (lf 1261056276323049492) (lf 141301337882706) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 12819292335) (lf 134156257230956) (lf 12819292335) (lf 12819292335)) (lf 1007725) (lf 9372026936926361485336)) (node (node (lf 160532187643941) (lf 111059802062922) (lf 160532187643941) (lf 160532187643941)) (node (lf 59928551710733) (lf 9002893911361545863218) (lf 59928551710733) (lf 59928551710733)) (lf 69827377979451) (lf 8855364991469339918380)) (node (node (lf 105015105904783) (lf 945853787812806706) (lf 105015105904783) (lf 105015105904783)) (lf 102762089264516544363790356) (lf 3522841) (lf 9371927886321861476428)))) (node (node (node (node (lf 10000375941) (lf 9150666042126304673878) (lf 10000375941) (lf 10000375941)) (node (lf 16174686353) (lf 137448483930222) (lf 16174686353) (lf 16174686353)) (lf 9002984002601856041108) (lf 3195187)) (node (node (lf 10035389090458612408332) (lf 16375881844) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 67623924883483) (lf 134151425392676) (lf 67623924883483) (lf 67623924883483)) (lf 14832853149) (lf 3383707)) (node (node (lf 102814874558603) (lf 90169484050468) (lf 102814874558603) (lf 102814874558603)) (node (lf 1515697) (lf 84670315085850) (lf 1515697) (lf 1515697)) (lf 131957301805228) (lf 8855364982673246896156)) (node (node (lf 11879653513) (lf 693631315811188748) (lf 11879653513) (lf 11879653513)) (node (lf 7449731147) (lf 909834884787814468) (lf 7449731147) (lf 7449731147)) (lf 139105067245805) (lf 9371765743541136310324))) (node (node (node (lf 900812294115631236) (lf 141300398620740) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64324987412517) (lf 7748371182666264117268) (lf 64324987412517) (lf 64324987412517)) (lf 5973385241) (lf 3162439)) (node (node (lf 29139004497941) (lf 141298250874916) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150619963546) (lf 11946229810) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14967038159) (lf 7896107262643771342864)) (node (node (lf 85837127663781805736280084) (lf 1114222) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 116561924366468) (lf 7748434245155675324458) (lf 116561924366468) (lf 116561924366468)) (lf 68727329169461) (lf 7896161313535881281566)) (node (node (lf 24741897609229) (lf 13557153866) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448521) (lf 1126010965705211978) (lf 14027448521) (lf 14027448521)) (lf 2105597) (lf 9372080996614564446262))) (node (node (node (lf 42334217707533) (lf 141298653839402) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859460757) (lf 9002812830075578630164) (lf 134702859460757) (lf 134702859460757)) (lf 67626072694859) (lf 3318163)) (node (node (lf 117110136316053) (lf 909824992068845618) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992669) (lf 13556957258) (lf 12684992669) (lf 12684992669)) (lf 1810593) (lf 8855337958876459368472)) (node (node (lf 270365) (lf 1098971776694517802) (lf 270365) (lf 270365)) (node (lf 5302231115) (lf 945849387618811946) (lf 5302231115) (lf 5302231115)) (lf 2039929) (lf 6862972516317008347180)) (node (node (lf 130303739076749) (lf 1125990076326559780) (lf 130303739076749) (lf 130303739076749)) (lf 120410819158163) (lf 3457297) (lf 9298113886230101524552))) (node (node (node (lf 6346382602072256233604) (lf 1157562553120800788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3825541145) (lf 97866870046746) (lf 3825541145) (lf 3825541145)) (lf 138003407790235) (lf 3252619)) (node (node (lf 101715094446217) (lf 1157562557281550418) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325167) (lf 966766) (lf 17114325167) (lf 17114325167)) (lf 909387) (lf 7379454319987958022172)) (node (node (lf 99517145063557) (lf 111059802177610) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724082885) (lf 8707773027779420438578) (lf 114912724082885) (lf 114912724082885)) (lf 8255135803) (lf 9372026947921477763116)) (node (node (lf 7583703087) (lf 1125997772907954226) (lf 7583703087) (lf 7583703087)) (lf 134704738771155) (lf 3440925) (lf 8855392031758801862734)))) (node (node (node (node (lf 13221666949) (lf 9372081014206750490710) (lf 13221666949) (lf 13221666949)) (node (lf 168229171789875) (lf 97866467393556) (lf 168229171789875) (lf 168229171789875)) (lf 5973401683) (lf 3391797)) (node (node (lf 7674566190327676371080) (lf 17249026170) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001394393243) (lf 107763548586026) (lf 138001394393243) (lf 138001394393243)) (lf 16980353229) (lf 7895891089861657165840)) (node (node (lf 120407194820747) (lf 9933226004) (lf 120407194820747) (lf 120407194820747)) (node (lf 2105521) (lf 882795694837497892) (lf 2105521) (lf 2105521)) (lf 69826572574799) (lf 8855401011470265925660)) (node (node (lf 828759099802157192) (lf 909804097925365772) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 999913480378728590) (lf 9003074065242245660740) (lf 999913480378728590) (lf 999913480378728590)) (lf 9445872513900345000124) (lf 9372062981116543303732))) (node (node (node (lf 10403029131) (lf 17248092278) (lf 10403029131) (lf 10403029131)) (node (lf 101716973740197) (lf 6567806583544469602324) (lf 101716973740197) (lf 101716973740197)) (lf 14564384969) (lf 3457353)) (node (node (lf 1243039680132513813) (lf 1125990077601628196) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094074909) (lf 11946344498) (lf 4094074909) (lf 4094074909)) (lf 17114587295) (lf 9298122862643030704144)) (node (node (lf 8117288054694580748428) (lf 84671523045402) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5436416069) (lf 7748515309948968140842) (lf 5436416069) (lf 5436416069)) (lf 139104664330421) (lf 9372080983420424912926)) (node (node (lf 97318390292645) (lf 1163374) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948557) (lf 9003074072938827055186) (lf 16174948557) (lf 16174948557)) (lf 3318163) (lf 7896161328929044070458))) (node (node (node (lf 95117487743115) (lf 141303083024492) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424759956) (lf 8707809040083765051412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 121510733439179) (lf 3473761)) (node (node (lf 117110136283269) (lf 1157562555134066738) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309039) (lf 134154512400466) (lf 4228309039) (lf 4228309039)) (lf 2105553) (lf 8855364980474223640600)) (node (node (lf 1319069) (lf 97865662578738) (lf 1319069) (lf 1319069)) (node (lf 120410282221707) (lf 93466408058922) (lf 120410282221707) (lf 120410282221707)) (lf 113643749955257345633878072) (lf 7600896322462261133356)) (node (node (lf 8707709976289488486540) (lf 93468018671658) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 119861130453138) (lf 3277077) (lf 9150666034429723279432))) (node (node (node (lf 7527046286980976582788) (lf 11409825834) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416639129) (lf 129752707727386) (lf 12416639129) (lf 12416639129)) (lf 9224371956933029609626) (lf 3449251)) (node (node (lf 972878685320454280) (lf 17247944808) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1056825) (lf 738675008666370074) (lf 1056825) (lf 1056825)) (lf 614443) (lf 9297915703657241051164)) (node (node (lf 98967322140804) (lf 129751499784300) (lf 98967322140804) (lf 98967322140804)) (node (lf 130305886871749) (lf 945853785262669874) (lf 130305886871749) (lf 130305886871749)) (lf 139654890217690) (lf 9150404811357684154414)) (node (node (lf 3288670225) (lf 111060204765258) (lf 3288670225) (lf 3288670225)) (lf 117112149942421) (lf 3178789) (lf 9371927887421373104206))))) (node (node (node (node (node (lf 1204357) (lf 9150548947436481200212) (lf 1204357) (lf 1204357)) (node (lf 11879702673) (lf 115458251276370) (lf 11879702673) (lf 11879702673)) (lf 134705007206597) (lf 3408169)) (node (node (lf 927828394321764490) (lf 17248632906) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416524441) (lf 93469494558756) (lf 12416524441) (lf 12416524441)) (lf 8389369941) (lf 3375485)) (node (node (lf 50031738724379) (lf 17247944814) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 882790196742488090) (lf 1564849) (lf 1564849)) (lf 68727060930605) (lf 9371783744745506291740)) (node (node (lf 12215238824) (lf 134149546360948) (lf 12215238824) (lf 12215238824)) (node (lf 130306155323589) (lf 97863917699122) (lf 130306155323589) (lf 130306155323589)) (lf 2072701) (lf 9298086850338686091310))) (node (node (node (lf 110512261111941) (lf 9372081028500401651824) (lf 110512261111941) (lf 110512261111941)) (node (lf 102816619585683) (lf 129752305074196) (lf 102816619585683) (lf 102816619585683)) (lf 14497276114) (lf 3408193)) (node (node (lf 12013707411) (lf 1157540563290570778) (lf 12013707411) (lf 12013707411)) (node (lf 138001528610971) (lf 11409408042) (lf 138001528610971) (lf 138001528610971)) (lf 6376054863) (lf 9371648630159615164432)) (node (node (lf 8043618172539944263826) (lf 81372988162068) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 178126521434181) (lf 90167336304676) (lf 178126521434181) (lf 178126521434181)) (lf 140753663525072) (lf 9372026939125384740892)) (node (node (lf 102815948431499) (lf 81373390815252) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436465169) (lf 9002956974950468698186) (lf 5436465169) (lf 5436465169)) (lf 1153061709118423230) (lf 7896161326730020814902))) (node (node (node (lf 13624270987) (lf 141296640262156) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 765693307895758868) (lf 99517816152213) (lf 99517816152213)) (lf 14564368537) (lf 3195219)) (node (node (lf 117108525670547) (lf 1157540564364312618) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107381) (lf 13154304068) (lf 12685107381) (lf 12685107381)) (lf 106390194915959185433296928) (lf 7822122132363240767512)) (node (node (lf 10551960982613844549658) (lf 90169081249828) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 118761216090308) (lf 9224254835848416624682) (lf 118761216090308) (lf 118761216090308)) (lf 1135043461982617780) (lf 7896161319033439420456)) (node (node (lf 130303739125925) (lf 84671925698586) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 1126029657402884204) (lf 1728595) (lf 1728595)) (lf 3514795) (lf 8855355999663247949896))) (node (node (node (lf 95117487743109) (lf 1157532866306408468) (lf 95117487743109) (lf 95117487743109)) (node (lf 1396180759832100919) (lf 9003074038853966594068) (lf 1396180759832100919) (lf 1396180759832100919)) (lf 138003676356819) (lf 3441009)) (node (node (lf 7822230220957683957892) (lf 141300801011786) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819325103) (lf 966760) (lf 12819325103) (lf 12819325103)) (lf 62129453998121) (lf 9298122867041077215256)) (node (node (lf 1315079681447624741) (lf 1098986070345678916) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119860593516682) (lf 7748515314347014651954) (lf 119860593516682) (lf 119860593516682)) (lf 2056315) (lf 7600977387255553949740)) (node (node (lf 11879702671) (lf 1125993374861443114) (lf 11879702671) (lf 11879702671)) (lf 46734814781461) (lf 3424537) (lf 8855365009061525962828)))) (node (node (node (node (lf 10000343173) (lf 9372026969911710318676) (lf 10000343173) (lf 10000343173)) (node (lf 16174686381) (lf 1126029658745159788) (lf 16174686381) (lf 16174686381)) (lf 9003002018649834406084) (lf 3391789)) (node (node (lf 1187857) (lf 17248911468) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 11006705700) (lf 32439015923739) (lf 32439015923739)) (lf 14832853205) (lf 3473789)) (node (node (lf 102815008792731) (lf 738667313829806092) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548465) (lf 84669778165786) (lf 1548465) (lf 1548465)) (lf 139104127393965) (lf 8855337961075482624028)) (node (node (lf 11879653541) (lf 93467883945996) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132620) (lf 909834883848290372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 114852675792889672658288700) (lf 9371909855430677545006))) (node (node (node (lf 110512261243017) (lf 141296640524300) (lf 110512261243017) (lf 110512261243017)) (node (lf 102266796662930) (lf 137448886583316) (lf 102266796662930) (lf 102266796662930)) (lf 5973401685) (lf 3260741)) (node (node (lf 14161436819) (lf 141297579900954) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 107764085456946) (lf 138001260044443) (lf 138001260044443)) (lf 14967070927) (lf 9371765723749927010320)) (node (node (lf 1286173) (lf 14093975634) (lf 1286173) (lf 1286173)) (node (lf 116561924391109) (lf 1125990074984284196) (lf 116561924391109) (lf 116561924391109)) (lf 68727597867093) (lf 7822320294045380313118)) (node (node (lf 102266125508746) (lf 11409670186) (lf 102266125508746) (lf 102266125508746)) (node (lf 5436416017) (lf 9224434997425697816650) (lf 5436416017) (lf 5436416017)) (lf 1056889) (lf 9371927874227233570870))) (node (node (node (lf 1155085) (lf 1319054) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 7453286327881157722132) (lf 134702591025317) (lf 134702591025317)) (lf 9150562459341049888920) (lf 3342675)) (node (node (lf 117108525703317) (lf 1157559256062263338) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685058221) (lf 129755928952906) (lf 12685058221) (lf 12685058221)) (lf 1810649) (lf 7600959361861928157208)) (node (node (lf 8191210140627843104910) (lf 93467616018474) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118761216090248) (lf 909820591136653354) (lf 118761216090248) (lf 118761216090248)) (lf 69826975031351) (lf 9372026945722454507560)) (node (node (lf 130304007577765) (lf 90169483788324) (lf 130304007577765) (lf 130304007577765)) (lf 185823505596499) (lf 3375377) (lf 8855365006862502707272))) (node (node (node (lf 112710479093893) (lf 141297177182228) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825655833) (lf 1098959680858652692) (lf 3825655833) (lf 3825655833)) (lf 138003407855819) (lf 3309941)) (node (node (lf 10330573028833030774804) (lf 1157554860700041298) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819292319) (lf 15838658668) (lf 12819292319) (lf 12819292319)) (lf 893003) (lf 9372062965723380514840)) (node (node (lf 160532187676709) (lf 1062960571861532746) (lf 160532187676709) (lf 160532187676709)) (node (lf 59928551661581) (lf 882803391418892338) (lf 59928551661581) (lf 59928551661581)) (lf 8389615675) (lf 7896161321232462676012)) (node (node (lf 12819226767) (lf 97866065182770) (lf 12819226767) (lf 12819226767)) (lf 102762974726248130400632852) (lf 3244315) (lf 9372026965513663807564)))) (node (node (node (node (lf 11074117765) (lf 9298239994716249522262) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 84672327663636) (lf 1466419) (lf 1466419)) (lf 9003002017000365523092) (lf 3277107)) (node (node (lf 79724190736521) (lf 17248977012) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916399648939) (lf 11006820388) (lf 103916399648939) (lf 103916399648939)) (lf 14832804045) (lf 5756068777307456864272)) (node (node (lf 120407060603019) (lf 97866065444914) (lf 120407060603019) (lf 120407060603019)) (node (lf 1515681) (lf 1125984577426145306) (lf 1515681) (lf 1515681)) (lf 138554371571884) (lf 7896161312436369653788)) (node (node (lf 12416524425) (lf 765688909446594572) (lf 12416524425) (lf 12416524425)) (node (lf 114912858300559) (lf 8707809066472044118084) (lf 114912858300559) (lf 114912858300559)) (lf 139105067245757) (lf 9371864822732938641460))) (node (node (node (lf 900812294652502148) (lf 17248092264) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 64324987297813) (lf 8707601874500905631764) (lf 64324987297813) (lf 64324987297813)) (lf 8120901705) (lf 3211591)) (node (node (lf 46731190542357) (lf 1157554857613033508) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224218816401005428890) (lf 129754318340146) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 17114587351) (lf 8855337954478412857360)) (node (node (lf 85837127663781805736280076) (lf 16375677044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 712777) (lf 801734199140040746) (lf 712777) (lf 712777)) (lf 1675405039931916340) (lf 9371927861033094037534)) (node (node (lf 59926403964941) (lf 14094024786) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948559) (lf 1098989367672602698) (lf 16174948559) (lf 16174948559)) (lf 2105593) (lf 9371864826031473524794))) (node (node (node (lf 42334217805837) (lf 141300801323082) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322458773) (lf 7453367392674450538516) (lf 134702322458773) (lf 134702322458773)) (lf 50033349713947) (lf 3375457)) (node (node (lf 99516339626117) (lf 141299190399026) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091053) (lf 137452510462026) (lf 16980091053) (lf 16980091053)) (lf 1777873) (lf 9298059816646293913624)) (node (node (lf 270361) (lf 93467616133162) (lf 270361) (lf 270361)) (node (lf 6107537483) (lf 9002956957358282653738) (lf 6107537483) (lf 6107537483)) (lf 66528440393833) (lf 8855220876281263800364)) (node (node (lf 130304812884109) (lf 801734201690177578) (lf 130304812884109) (lf 130304812884109)) (lf 119861130461395) (lf 3490065) (lf 8855401035659521736776))) (node (node (node (lf 7526974222789667537028) (lf 10805788698) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639529) (lf 111061009776666) (lf 8120639529) (lf 8120639529)) (lf 9224371956933029675210) (lf 3309943)) (node (node (lf 119307280490633) (lf 141303082745960) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325151) (lf 16778215534) (lf 17114325151) (lf 17114325151)) (lf 909355) (lf 7600815248872875294748)) (node (node (lf 99517413499013) (lf 1126010966644834378) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323595) (lf 909824988646293554) (lf 130306155323595) (lf 130306155323595)) (lf 140204713140411) (lf 9372062976718496792620)) (node (node (lf 3288703017) (lf 945866981952340042) (lf 3288703017) (lf 3288703017)) (lf 119311307530389) (lf 3473693) (lf 9150548944137946316878)))) (node (node (node (node (lf 13221798021) (lf 9372026973210245202010) (lf 13221798021) (lf 13221798021)) (node (lf 168229171806259) (lf 107762072190996) (lf 168229171806259) (lf 168229171806259)) (lf 7986667603) (lf 3424565)) (node (node (lf 7674638256168252850316) (lf 1157518573057687578) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015911276715) (lf 111062083518506) (lf 105015911276715) (lf 105015911276715)) (lf 14832738461) (lf 9297843639466133225488)) (node (node (lf 120409073901723) (lf 738671711876317204) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105505) (lf 909817292064899108) (lf 2105505) (lf 2105505)) (lf 69826572574767) (lf 9298122869240100470812)) (node (node (lf 1400875) (lf 945832894944395276) (lf 1400875) (lf 1400875)) (node (lf 999913480378728590) (lf 107760059269188) (lf 999913480378728590) (lf 999913480378728590)) (lf 9445872513899808129212) (lf 9372080995515052818484))) (node (node (node (lf 11476770955) (lf 141296774774796) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740181) (lf 7231889370199221420052) (lf 101716973740181) (lf 101716973740181)) (lf 16711885015) (lf 3539273)) (node (node (lf 86321931657363) (lf 1157562554194542628) (lf 86321931657363) (lf 86321931657363)) (node (lf 8389107765) (lf 137450899849266) (lf 8389107765) (lf 8389107765)) (lf 778329) (lf 9298239956233342550032)) (node (node (lf 8117414157133615939732) (lf 909817293809729572) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047028805) (lf 882798992432857130) (lf 7047028805) (lf 7047028805)) (lf 138555110105300) (lf 7895990182247599030312)) (node (node (lf 97318390292621) (lf 16375726196) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432081) (lf 1098993765584846930) (lf 14027432081) (lf 14027432081)) (lf 3350935) (lf 9371927876426256826426))) (node (node (node (lf 112709673787531) (lf 17248141422) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424645268) (lf 945837292990906388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 138003542139091) (lf 3514795)) (node (node (lf 6641530511650192507012) (lf 141300398358596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228309023) (lf 137453047332946) (lf 4228309023) (lf 4228309023)) (lf 1712289) (lf 7896161310237346398232)) (node (node (lf 1319065) (lf 1098976174741028914) (lf 1319065) (lf 1319065)) (node (lf 120410416439435) (lf 1062942977930657834) (lf 120410416439435) (lf 120410416439435)) (lf 136905641107641) (lf 8043618180232095678508)) (node (node (lf 8707709976289488437388) (lf 1062942980078141482) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1744981) (lf 3293461) (lf 9298239987019668127816))) (node (node (node (lf 113811198713999) (lf 11946696754) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622839) (lf 10335666202) (lf 16711622839) (lf 16711622839)) (lf 1810525) (lf 3473785)) (node (node (lf 7969822190145161560200) (lf 141304022384744) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1056817) (lf 8707628899397204787226) (lf 1056817) (lf 1056817)) (lf 1941613) (lf 7895981168451274506268)) (node (node (lf 98967590576260) (lf 1126029658342506604) (lf 98967590576260) (lf 98967590576260)) (node (lf 112713566560397) (lf 945853785665323058) (lf 112713566560397) (lf 112713566560397)) (lf 139654890217658) (lf 9371765740242601426990)) (node (node (lf 7583703081) (lf 1098989369283215434) (lf 7583703081) (lf 7583703081)) (lf 134704470319253) (lf 3195173) (lf 9298239990318203011150))))) (node (node (node (node (node (lf 1204363) (lf 9298122900026426048596) (lf 1204363) (lf 1204363)) (node (lf 16174686383) (lf 1126015365093998674) (lf 16174686383) (lf 16174686383)) (lf 121510330671253) (lf 3424553)) (node (node (lf 927837190414786698) (lf 17248698450) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622825) (lf 107763145932836) (lf 16711622825) (lf 16711622825)) (lf 6241820701) (lf 3391869)) (node (node (lf 50031738740763) (lf 141304022384750) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564833) (lf 9224281848650087874586) (lf 1564833) (lf 1564833)) (lf 62129722466349) (lf 7600959364060951412764)) (node (node (lf 1384489) (lf 78074721714188) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 1062947375977168946) (lf 130305886822541) (lf 130305886822541)) (lf 68727732084845) (lf 7896161322331974303790))) (node (node (node (lf 92919001391241) (lf 9372081032898448162936) (lf 92919001391241) (lf 92919001391241)) (node (lf 102266796671155) (lf 9933013012) (lf 102266796671155) (lf 102266796671155)) (lf 14899937495) (lf 3522881)) (node (node (lf 14161191059) (lf 141297579786266) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 134151828045866) (lf 102816351084699) (lf 102816351084699)) (lf 6376054815) (lf 7379409277394614468624)) (node (node (lf 8043618172539944263818) (lf 1098959682066612244) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 178126521466949) (lf 1062939679395774500) (lf 178126521466949) (lf 178126521466949)) (lf 140753663525040) (lf 9372062967922403770396)) (node (node (lf 102816082649227) (lf 1125981280233537556) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965261) (lf 111058057232458) (lf 7583965261) (lf 7583965261)) (lf 140754602934462) (lf 9371900852629469298742))) (node (node (node (lf 11476885643) (lf 1157554856002420748) (lf 11476885643) (lf 11476885643)) (node (lf 134702322573477) (lf 9002776801278559600660) (lf 134702322573477) (lf 134702322573477)) (lf 16711885001) (lf 3227987)) (node (node (lf 117110136283283) (lf 141298653528106) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107373) (lf 137452107808836) (lf 12685107373) (lf 12685107373)) (lf 1827033) (lf 7895909108658213191704)) (node (node (lf 1288081174635479071) (lf 1125990075923906596) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 972891882211803272) (lf 7748542331546732412970) (lf 972891882211803272) (lf 972891882211803272)) (lf 69827109511255) (lf 8855401018067335692328)) (node (node (lf 103915460059277) (lf 1125984578768420890) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033618231379) (lf 134148338385006) (lf 50033618231379) (lf 50033618231379)) (lf 3547567) (lf 9298077857433082495048))) (node (node (node (lf 95118293082253) (lf 1157540562887917588) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639155) (lf 1098959680724385812) (lf 12416639155) (lf 12416639155)) (lf 138003676356811) (lf 3482023)) (node (node (lf 7822230220957885309060) (lf 141300801060938) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819325087) (lf 16778215528) (lf 12819325087) (lf 12819325087)) (lf 66527500509225) (lf 9371909843336049639448)) (node (node (lf 1315079681447624741) (lf 107761267294276) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1679437) (lf 882803390479368242) (lf 1679437) (lf 1679437)) (lf 8523849851) (lf 8855355984270085161004)) (node (node (lf 12819226795) (lf 882803393029505074) (lf 12819226795) (lf 12819226795)) (lf 64327135158293) (lf 3473689) (lf 9298086866831360507980)))) (node (node (node (node (lf 11074084997) (lf 9372081013107238862932) (lf 11074084997) (lf 11074084997)) (node (lf 11879653521) (lf 134149948997742) (lf 11879653521) (lf 11879653521)) (lf 8117540287063797563540) (lf 3457327)) (node (node (lf 10035389090458612408332) (lf 1319022) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 67623924949035) (lf 129753378816036) (lf 67623924949035) (lf 67623924949035)) (lf 14832853197) (lf 3506557)) (node (node (lf 102814874558611) (lf 765688911594078220) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548449) (lf 1062934181837635610) (lf 1548449) (lf 1548449)) (lf 138554573168844) (lf 9298059818845317169180)) (node (node (lf 12416524453) (lf 9396092940) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898083468) (lf 909834884250943556) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 114852675792889672121417788) (lf 9298239972726016966702))) (node (node (node (lf 756688309946753156) (lf 17248141448) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1482805) (lf 693635713857699860) (lf 1482805) (lf 1482805)) (lf 8120901719) (lf 3293509)) (node (node (lf 945853788618653843) (lf 1157562553523453978) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 7010609527555859234970) (lf 111062620389426) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 17114587355) (lf 7600959357463881646096)) (node (node (lf 15944730714125) (lf 1114216) (lf 15944730714125) (lf 15944730714125)) (node (lf 112163609419908) (lf 7231925411090868355114) (lf 112163609419908) (lf 112163609419908)) (lf 68727597867061) (lf 8855337962174994251806)) (node (node (lf 102266259726474) (lf 11946541106) (lf 102266259726474) (lf 102266259726474)) (node (lf 7583965201) (lf 1098989367538335818) (lf 7583965201) (lf 7583965201)) (lf 1056881) (lf 9372026953419035902006))) (node (node (node (lf 24740957921293) (lf 2105486) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025301) (lf 7748434233061047418900) (lf 134702591025301) (lf 134702591025301)) (lf 1794139) (lf 3391829)) (node (node (lf 99516071190661) (lf 141298653642794) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685058205) (lf 13556891722) (lf 12685058205) (lf 12685058205)) (lf 1810641) (lf 7822320290746845429784)) (node (node (lf 999903581619609742) (lf 1062942979675488298) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 972891882211803272) (lf 9224281857446180896810) (lf 972891882211803272) (lf 972891882211803272)) (lf 1684415537923154006) (lf 9372062974519473537064)) (node (node (lf 130304007577741) (lf 90169483837476) (lf 130304007577741) (lf 130304007577741)) (lf 120410953392339) (lf 3408145) (lf 9371873840927309676616))) (node (node (node (lf 112711552835717) (lf 1157559254585868308) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639543) (lf 90170288537626) (lf 8120639543) (lf 8120639543)) (lf 120410684874907) (lf 3342709)) (node (node (lf 1261056277933719577) (lf 141301337931858) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 17114325175) (lf 137454792163436) (lf 17114325175) (lf 17114325175)) (lf 892971) (lf 9372080980121890029592)) (node (node (lf 99517413531813) (lf 111059802112074) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114947084) (lf 7748542335944778924082) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727731871803) (lf 9298122878036193493036)) (node (node (lf 855780697969082510) (lf 97866065231922) (lf 855780697969082510) (lf 855780697969082510)) (lf 102762974726248130400518164) (lf 3375389) (lf 9372062994310682837068)))) (node (node (node (node (lf 13221601413) (lf 9372026971011221946454) (lf 13221601413) (lf 13221601413)) (node (lf 32439284441139) (lf 90169885884436) (lf 32439284441139) (lf 32439284441139)) (lf 9003002018649834291348) (lf 3309875)) (node (node (lf 97316511015049) (lf 1319030) (lf 97316511015049) (lf 97316511015049)) (node (lf 138001394393267) (lf 137449960325156) (lf 138001394393267) (lf 138001394393267)) (lf 16980353237) (lf 7379382255796850196496)) (node (node (lf 120409073885339) (lf 129751902650476) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105529) (lf 7748515306650433257508) (lf 2105529) (lf 2105529)) (lf 1135039063399170220) (lf 8855392004271011168284)) (node (node (lf 97318121808009) (lf 7748434228663000907788) (lf 97318121808009) (lf 97318121808009)) (node (lf 122609439694991) (lf 945863681269973060) (lf 122609439694991) (lf 122609439694991)) (lf 139105067180253) (lf 9371873829932193398836))) (node (node (node (lf 900812294652559497) (lf 141303082975340) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93091568025198314593337380) (lf 738671710131486740) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8120901657) (lf 3260743)) (node (node (lf 46732801155093) (lf 1157559255659610148) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 11946278962) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 17114587343) (lf 9371864802941729341456)) (node (node (lf 85837127663781805736230924) (lf 16778330234) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179226167328840) (lf 801734199542693930) (lf 179226167328840) (lf 179226167328840)) (lf 1675407238955171892) (lf 9372026940224896368670)) (node (node (lf 59926403915789) (lf 1163368) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448465) (lf 115456103743570) (lf 14027448465) (lf 14027448465)) (lf 2105585) (lf 8043708259921224646714))) (node (node (node (lf 1207006484530167821) (lf 141301338194002) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 6936804533563976614036) (lf 8707745989688981749780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 67626072694811) (lf 3408225)) (node (node (lf 117108525670533) (lf 141299190448178) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341815) (lf 129756465823826) (lf 4228341815) (lf 4228341815)) (lf 2105561) (lf 9371864807339775852568)) (node (node (lf 270353) (lf 882803392626851890) (lf 270353) (lf 270353)) (node (lf 120410416455883) (lf 9224317886243199926314) (lf 120410416455883) (lf 120410416455883)) (lf 113643749955258445950943288) (lf 9297942734051098345516)) (node (node (lf 6936768500368374268044) (lf 909820592747266090) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 117661972979858) (lf 3522833) (lf 9298122893429356281928))) (node (node (node (lf 7527046280383705464964) (lf 17248239642) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8120639513) (lf 115459056353306) (lf 8120639513) (lf 8120639513)) (lf 8191345281055680184474) (lf 3408249)) (node (node (lf 828750302635262088) (lf 17247879272) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516153) (lf 16375529588) (lf 516153) (lf 516153)) (lf 1007691) (lf 7822176177757792567324)) (node (node (lf 98967590600869) (lf 115457848623186) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912724082829) (lf 9002920932959310135346) (lf 114912724082829) (lf 114912724082829)) (lf 139105067032763) (lf 9372080991117006307372)) (node (node (lf 3288702993) (lf 111060204716106) (lf 3288702993) (lf 3288702993)) (lf 121510330785989) (lf 3490077) (lf 8855419053356566134862)))) (node (node (node (node (lf 7231862348606289805445) (lf 9372063002007264231514) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102816619602099) (lf 111060607123476) (lf 102816619602099) (lf 102816619602099)) (lf 122060287959250) (lf 3359031)) (node (node (lf 7674638256168252850312) (lf 1157522971104264218) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001528610995) (lf 115460130095146) (lf 138001528610995) (lf 138001528610995)) (lf 6376087639) (lf 6198808649475800924176)) (node (node (lf 120409073868947) (lf 765693309640589332) (lf 120409073868947) (lf 120409073868947)) (node (lf 9445588753034933305504) (lf 9224281854147646013476) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 69826438094895) (lf 9371909845535072895004)) (node (node (lf 3959791659) (lf 9933275156) (lf 3959791659) (lf 3959791659)) (node (lf 122059751022734) (lf 1126007667170328644) (lf 122059751022734) (lf 122059751022734)) (lf 9445872510601273245884) (lf 9371846809433940754486))) (node (node (node (lf 13624254603) (lf 17248124940) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025331) (lf 7748398204264028389396) (lf 134702591025331) (lf 134702591025331)) (lf 14564384921) (lf 3391821)) (node (node (lf 99516071190675) (lf 1157522972178006058) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009373) (lf 115461874925636) (lf 4094009373) (lf 4094009373)) (lf 761937) (lf 9372026932528314974224)) (node (node (lf 8117414157133615939724) (lf 945846090828759076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12101532535098593321028) (lf 8707746001783609655338) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 138555110105268) (lf 9371765736944066543656)) (node (node (lf 130304007577771) (lf 1163382) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948553) (lf 1126015363751723090) (lf 16174948553) (lf 16174948553)) (lf 3416479) (lf 9372026955618059157562))) (node (node (node (lf 95118293049483) (lf 17248141430) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 9002956945263654748180) (lf 1499191) (lf 1499191)) (lf 138003542139083) (lf 3539297)) (node (node (lf 7822122132367603810436) (lf 1157554859760517188) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243487) (lf 15838576744) (lf 4228243487) (lf 4228243487)) (lf 9445732885817342951584) (lf 8855392002071987912728)) (node (node (lf 1319057) (lf 909834885995774020) (lf 1319057) (lf 1319057)) (node (lf 119860593524939) (lf 1062942978467528746) (lf 119860593524939) (lf 119860593524939)) (lf 140754200461496) (lf 9297996777246626889772)) (node (node (lf 1360121175547961386) (lf 93468018720810) (lf 1360121175547961386) (lf 1360121175547961386)) (lf 48933972369477) (lf 3326229) (lf 9372026963314640552008))) (node (node (node (lf 113810124955787) (lf 17248436274) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622761) (lf 134150754304026) (lf 12416622761) (lf 12416622761)) (lf 6241869901) (lf 3506553)) (node (node (lf 1269787) (lf 1157559260491448428) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 765696606430642202) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8389533805) (lf 9371720694350722990108)) (node (node (lf 1433769) (lf 134149546344558) (lf 1433769) (lf 1433769)) (node (lf 130306960629963) (lf 9002956961756329164850) (lf 130306960629963) (lf 130306960629963)) (lf 1144052860663316666) (lf 7822320302841473335342)) (node (node (lf 7583703057) (lf 111060204830794) (lf 7583703057) (lf 7583703057)) (lf 134704738771141) (lf 3260709) (lf 9372062995410194464846))))) (node (node (node (node (node (lf 9799024772) (lf 9371909876321398472788) (lf 9799024772) (lf 9799024772)) (node (lf 11879686313) (lf 9530359912) (lf 11879686313) (lf 11879686313)) (lf 134705007206549) (lf 3457321)) (node (node (lf 927837191354318991) (lf 2105448) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622809) (lf 111061680865316) (lf 16711622809) (lf 16711622809)) (lf 8389369933) (lf 3416479)) (node (node (lf 1270064576834273307) (lf 1157562559563251828) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 2105535) (lf 945840591525789722) (lf 2105535) (lf 2105535)) (lf 68726792233005) (lf 7822320292945868685340)) (node (node (lf 1333096279248805924) (lf 78074721779724) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 8707854109071898132676) (lf 97864454619186) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 114852675792889672658419804) (lf 8855401021365870575662))) (node (node (node (lf 110511187435657) (lf 141303082745889) (lf 110511187435657) (lf 110511187435657)) (node (lf 100067639189650) (lf 134150351650836) (lf 100067639189650) (lf 100067639189650)) (lf 14899929298) (lf 3547567)) (node (node (lf 12013756563) (lf 1157554856941944858) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 11409473578) (lf 138001260109995) (lf 138001260109995)) (lf 6375989279) (lf 9371720687753653223440)) (node (node (lf 8043618171440365453450) (lf 10335879194) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111747322053) (lf 1098968476817408036) (lf 117111747322053) (lf 117111747322053)) (lf 140753663295664) (lf 9372080982320913285148)) (node (node (lf 102266259734699) (lf 10335928346) (lf 102266259734699) (lf 102266259734699)) (node (lf 5436448785) (lf 1062960570116702282) (lf 5436448785) (lf 5436448785)) (lf 2105473) (lf 8855401025763917086774))) (node (node (node (lf 13624369291) (lf 1157559254048997388) (lf 13624369291) (lf 13624369291)) (node (lf 134702322573461) (lf 765693308432629780) (lf 134702322573461) (lf 134702322573461)) (lf 14564270233) (lf 3277139)) (node (node (lf 86321931657349) (lf 1157554858015686698) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685107357) (lf 115462277578826) (lf 12685107357) (lf 12685107357)) (lf 1827025) (lf 7895981166252251250712)) (node (node (lf 855771900802187406) (lf 801734201287524394) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 114362699776136) (lf 8707773023381373927466) (lf 114362699776136) (lf 114362699776136)) (lf 69827109511223) (lf 9298122875837170237480)) (node (node (lf 130304812884139) (lf 909817294212382756) (lf 130304812884139) (lf 130304812884139)) (lf 185823237144659) (lf 3383707) (lf 9371864833728054919240))) (node (node (node (lf 112711552868493) (lf 88520618999828) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292339) (lf 81371780202516) (lf 12819292339) (lf 12819292339)) (lf 122610245001371) (lf 3506545)) (node (node (lf 1253401) (lf 1157559258209747018) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 15838593132) (lf 17114325179) (lf 17114325179)) (lf 909421) (lf 9298239960631389061144)) (node (node (lf 160531650773029) (lf 945866981549686858) (lf 160531650773029) (lf 160531650773029)) (node (lf 42336231399437) (lf 882803390882021426) (lf 42336231399437) (lf 42336231399437)) (lf 69827377979483) (lf 9371864818334892130348)) (node (node (lf 11745452175) (lf 909824990793777202) (lf 11745452175) (lf 11745452175)) (lf 64327135043605) (lf 3490073) (lf 9371900864724097204300)))) (node (node (node (node (lf 13221568645) (lf 9371927891819419615318) (lf 13221568645) (lf 13221568645)) (node (lf 16174686377) (lf 9530425454) (lf 16174686377) (lf 16174686377)) (lf 9003002018649834406036) (lf 3162419)) (node (node (lf 1225023082331373585) (lf 2105454) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 67623924949019) (lf 11006754852) (lf 67623924949019) (lf 67623924949019)) (lf 16980353243) (lf 3539325)) (node (node (lf 120407060603027) (lf 1163400) (lf 120407060603027) (lf 120407060603027)) (node (lf 2105533) (lf 1098962979259269146) (lf 2105533) (lf 2105533)) (lf 138554573168812) (lf 9371864809538799108124)) (node (node (lf 11342749833) (lf 9396142092) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 9002920942854914785348) (lf 1695823) (lf 1695823)) (lf 114852675792886373586534460) (lf 9372062977818008420398))) (node (node (node (lf 900803498022609028) (lf 141297177395220) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 29140480991253) (lf 7231862348601457147924) (lf 29140480991253) (lf 29140480991253)) (lf 8120901717) (lf 3342661)) (node (node (lf 1220629) (lf 1157518573728776228) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 115460666966066) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14967070879) (lf 7822320286348798918672)) (node (node (lf 85837127537679366701088780) (lf 15838806124) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 116561655931012) (lf 7453286339975785627690) (lf 116561655931012) (lf 116561655931012)) (lf 66528305913909) (lf 9371864810638310735902)) (node (node (lf 1417261) (lf 13154500676) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 111058594152522) (lf 14027448525) (lf 14027448525)) (lf 2105599) (lf 9372062982216054931510))) (node (node (node (lf 42333143965709) (lf 141297580097562) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460773) (lf 801722104914788372) (lf 134702859460773) (lf 134702859460773)) (lf 67626341195859) (lf 3424597)) (node (node (lf 117108257235077) (lf 1157562554597195818) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980091061) (lf 134153975529546) (lf 16980091061) (lf 16980091061)) (lf 2105565) (lf 7896107267041817853976)) (node (node (lf 270367) (lf 93467616067626) (lf 270367) (lf 270367)) (node (lf 1663051) (lf 8707809052178392956970) (lf 1663051) (lf 1663051)) (lf 1684412239320891446) (lf 9372080988917983051816)) (node (node (lf 130304812884133) (lf 90169483903012) (lf 130304812884133) (lf 130304812884133)) (lf 118211795902611) (lf 3440913) (lf 8855392028460266979400))) (node (node (node (lf 112711552966797) (lf 141297177247764) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639541) (lf 93468823470106) (lf 8120639541) (lf 8120639541)) (lf 138003407855771) (lf 3211639)) (node (node (lf 10330573028833030774804) (lf 1157559258746617938) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819226783) (lf 16375513198) (lf 12819226783) (lf 12819226783)) (lf 1007727) (lf 9371657643955939688476)) (node (node (lf 95119098552453) (lf 1098989368880562250) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344827939109294114897932) (lf 909824988243640370) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69827243499579) (lf 9298140892434703007788)) (node (node (lf 1450033) (lf 97866065297458) (lf 1450033) (lf 1450033)) (lf 119311307530437) (lf 3391773) (lf 9372081008709192351820)))) (node (node (node (node (lf 11074183301) (lf 9372062999808240975958) (lf 11074183301) (lf 11074183301)) (node (lf 168228903354419) (lf 93468420816916) (lf 168228903354419) (lf 168228903354419)) (lf 1761367) (lf 3326259)) (node (node (lf 114908697059465) (lf 2105462) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001394393259) (lf 97867943788586) (lf 138001394393259) (lf 138001394393259)) (lf 14832803997) (lf 7600743184681767469072)) (node (node (lf 102815008776339) (lf 9530572910) (lf 102815008776339) (lf 102815008776339)) (node (lf 1450145) (lf 9002893903664964468772) (lf 1450145) (lf 1450145)) (lf 8523751535) (lf 9150539909450900865052)) (node (node (lf 101716168319113) (lf 801717707405148172) (lf 101716168319113) (lf 101716168319113)) (node (lf 122059751022794) (lf 1062957271581818948) (lf 122059751022794) (lf 122059751022794)) (lf 139105067180221) (lf 9372026952319524274228))) (node (node (node (lf 9597722763) (lf 141303619846260) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 9002749779680795328532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14564384981) (lf 3424585)) (node (node (lf 1243039680132481045) (lf 141298250989604) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107771) (lf 134152364916786) (lf 8389107771) (lf 8389107771)) (lf 14966972575) (lf 8855391997673941401616)) (node (node (lf 6936696433977169445004) (lf 738675010411200538) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1646665) (lf 801734200079564842) (lf 1646665) (lf 1646665)) (lf 136905641074869) (lf 9372062969021915398174)) (node (node (lf 90673421238059478307602444) (lf 15838855276) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432137) (lf 1062964968163213394) (lf 14027432137) (lf 14027432137)) (lf 3187075) (lf 9298086856935755857978))) (node (node (node (lf 86321394720907) (lf 17248141416) (lf 86321394720907) (lf 86321394720907)) (node (lf 9002857885867424759972) (lf 9002920916466635718676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 67626072629275) (lf 3440993)) (node (node (lf 117110136348821) (lf 141299190513714) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228341791) (lf 14093762642) (lf 4228341791) (lf 4228341791)) (lf 1777825) (lf 7822347312344609701912)) (node (node (lf 1319071) (lf 945853787410153522) (lf 1319071) (lf 1319071)) (node (lf 113813212455051) (lf 1062942977796407338) (lf 113813212455051) (lf 113813212455051)) (lf 113643749955258445950812216) (lf 9371765739143089799212)) (node (node (lf 8707709976289488486564) (lf 945849389766295594) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119860996235410) (lf 3178773) (lf 9371909869724328706120))) (node (node (node (lf 7527046286980775231620) (lf 17248321572) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639157) (lf 10335617050) (lf 12416639157) (lf 12416639157)) (lf 9224371956933029675162) (lf 3424633)) (node (node (lf 972878685320454292) (lf 141303619682408) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 466993) (lf 16778215542) (lf 466993) (lf 466993)) (lf 1007659) (lf 7895963154052764991516)) (node (node (lf 94569275629700) (lf 9127706728) (lf 94569275629700) (lf 94569275629700)) (node (lf 121509793849541) (lf 909824989183164466) (lf 121509793849541) (lf 121509793849541)) (lf 140204578660539) (lf 7896026214343152943150)) (node (node (lf 7583703085) (lf 1062960572264185930) (lf 7583703085) (lf 7583703085)) (lf 134704470319301) (lf 3359007) (lf 9298140911126400680014)))) (node (node (node (node (lf 92918464454789) (lf 9372081016405773746266) (lf 92918464454789) (lf 92918464454789)) (node (lf 100617462112403) (lf 115458653700116) (lf 100617462112403) (lf 100617462112403)) (lf 122060287959250) (lf 3473719)) (node (node (lf 7674638256168252833928) (lf 1157532866709061658) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015911211163) (lf 11409358890) (lf 105015911211163) (lf 105015911211163)) (lf 6376087631) (lf 7379400270195359711248)) (node (node (lf 120409073868939) (lf 801722106659618836) (lf 120409073868939) (lf 120409073868939)) (node (lf 1613893) (lf 945846089083928612) (lf 1613893) (lf 1613893)) (lf 62129856946281) (lf 9371927859933582409756)) (node (node (lf 102816082665643) (lf 801722107062272020) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465225) (lf 1098986069137719364) (lf 5436465225) (lf 5436465225)) (lf 2089087) (lf 9371864823832450269238))) (node (node (node (lf 10403045515) (lf 1157509776025010188) (lf 10403045515) (lf 10403045515)) (node (lf 103915996995749) (lf 765693307493105684) (lf 103915996995749) (lf 103915996995749)) (lf 14564368585) (lf 3490125)) (node (node (lf 117108257235091) (lf 1157532867782803498) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107757) (lf 13154238532) (lf 8389107757) (lf 8389107757)) (lf 729169) (lf 9372062961325334003728)) (node (node (lf 8117414157133615890572) (lf 1062939681140604964) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 114912455598217) (lf 882798992835510314) (lf 114912455598217) (lf 114912455598217)) (lf 136355885252788) (lf 9371846801737359360040)) (node (node (lf 103915460059301) (lf 16778379386) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399313) (lf 129749754937448) (lf 14027399313) (lf 14027399313)) (lf 3449251) (lf 9372062984415078187066))) (node (node (node (lf 112710479093899) (lf 141304022548602) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508531) (lf 81371243282452) (lf 65424767508531) (lf 65424767508531)) (lf 121510733373595) (lf 3285391)) (node (node (lf 7822230220957885309074) (lf 1157562556342026308) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8523341871) (lf 901224) (lf 8523341871) (lf 8523341871)) (lf 66528037642313) (lf 9298113859841822457880)) (node (node (lf 1351717) (lf 1062957273326649412) (lf 1351717) (lf 1351717)) (node (lf 113263389532298) (lf 1098971775486558250) (lf 113263389532298) (lf 113263389532298)) (lf 1153058410180837560) (lf 9371783753541599313964)) (node (node (lf 11879702699) (lf 1098971777097170986) (lf 11879702699) (lf 11879702699)) (lf 51132995625029) (lf 3375385) (lf 9372062992111659581512))) (node (node (node (lf 113811198828687) (lf 17248583748) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622745) (lf 10335731738) (lf 12416622745) (lf 12416622745)) (lf 8389369947) (lf 3187075)) (node (node (lf 32437673631771) (lf 141303082827884) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 7748434236359582302234) (lf 1564861) (lf 1564861)) (lf 8389501005) (lf 7895990175650529263644)) (node (node (lf 1499305) (lf 9127772270) (lf 1499305) (lf 1499305)) (node (lf 121509793849485) (lf 945853786202193970) (lf 121509793849485) (lf 121509793849485)) (lf 138555311210682) (lf 8855337970971087274030)) (node (node (lf 11879702701) (lf 1126010967047487562) (lf 11879702701) (lf 11879702701)) (lf 119311307415701) (lf 3309861) (lf 9372081009808703979598))))))
set_option maxRecDepth 524288 in
private def p19846 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x115422b88e08cc316bc2d987af04ea054c2f080ea8b7713040578c4f09f616bc2d987af0b6a1eb42d887b10b4e136418d83190b761c040a88489058212fc2c782f704e609d4342868d0e7a1b242de85c30cc217d4290813507520eb4025879d0d5600ac04f45bb898202bc62784fb0b5e16cc3d785a70b76156433a867d0b7a170c34285e7184e1b24628c15301dd312e0fe83ad0a41309e2d885af0f62169c06580c90f4a1e4424188db8576163a2ddc27504de1b240648790898300842da85b10a1a143c2d784cf06360c3c26085bb0e0201bc09f45bb989e13ec2d785b30f5e16d43d685b10f62169c26a831b062a1224160858f097e1a1417b827304ea16f439e86c90cc203ec290802b07521e72260c5af0b661ebc2d887b109aa133c294852b081e1e9225fc2c1091215642c78675097b1a1c34240218b6a16c4286850f189e13ec2d785b30f5e1eb43d885a7099e0c6c18785bb0e7a09cc0fd84c1015e236c01085590cea19dc2de85bf0d0a198c29084bd075a163c35582c100ce3142010c4bf02be130405785b50b62143428785af0b661ebc26a84cf06360c54216842f086610d43d487a50f3a1b241e7832701f6105401080070f1e018411581a3189512fe46d85af0b6a1eb42dd873d03f616cc3d78273189e13ec2d38c5d097e156246dc4c1015e16d42d8850d189e16bc2d987af0f6213542678315061e14a4295852d0f4a1e4420a825b06f22f9c46284f911c513062d785b30f5e16ec39e8273078616c462787b10b4e309c46d8c5f098220ca302c4d906360c6462c44c18b5e16d43d681fb0b661ebc1398c4f09f6169c0c486050c0e16fc2e086630bca148426083a9075a03bc3ce86ab004e1b2262fc5a70b6216bc3d885b30f5e313c1e185bb0e7a09cc61388db0b6a1eb40fd84fb097f12fc29086630b7e18140c44c5d8b5e16d43d681fb0b661ebc1398c4f0cf61704303818898b3019c04f4c278a5610bc241855907d6309c33a48db8b6a16c428683650a1e06bc62785af0b661ebc3d887a510d20fec1fc88f711b614b41928c538c5e2fec0b545bb8b6a16c428683650a1e06bc62785b3030a16ec29d853d07b60fdc116816582da05923bdc5ff0c03194431645bb8b5e16cc3d78c530f3a10cc2da87ad075216c42878c4f0f620c541878c590f2230740b680ab04b608ac05788f70a561e9406880d70d921dec38041659162236c0b286010b760c923bdc5b10b5e1ec416084890b661ebc13a81530b6a143c0b68c4f09f61eb42d380ef0bc2178c2de85bf0bde198c09a8521009607c43bd8c4a98b316bc2d987af0b62313c3d8852d11ed314e2d785b50b62143c2868c59189e16cc3d787b1062a23dc2968791183a02ac629822a98b316cc2d884d909aa316262dc50d18b314ec193834298a716d42d88319062a143c286816d0332008c00381a300c222ea627c5af0b6a1eb42d987af09be1e742d88c4f0a1a314c1938c5498af19e43444c558b6216bc3d885b30f5e1e94295889298a716bc2da87ad0b661ebc26f8bc70f3917a62e285e898a304fc3804c4f8b5e16d43d685b30f5e137c3ce84d909aa0d0c2da85b10a1a16bc3d685b30f5e137c3ce83270a75313609d80a7000d312e2d885b506320c3c0ea850e9893231c42281b11165311e2da85b10a1d3116267831b061e04fc050813c8ef7067c3bd4c43808a001a620c2a9014e08aa61fc03f000d30f6119816a987716d42d8850c987316bc25a84dc82271244089813c985b081c61645ab8b5610b424e84c2985730ac09a4111860e13240a5410d822204340034c37859a0564060810f0275049630c8236824704940028122985f0ec42558c33185e13741aa8c35887e0cc2619c48b091a0cc2618c62305f930be1d88398985b05b40cc4c2b898617bc34386549853056424d806f0279309e343864c8c7f196c31f4c2586aa11d2338c6870c31191622285608bd7191433885ea98470a7413382249843102412b4c1f853a099c11548bb840e0b2c0b681d4917322e445d831c8c37056c07c84d5063917c609a82370be219e430d4c1d82da0b2c12b4c1b8596081c18e40f582b603d20a3c157028d3066193834c982f12642ce4c1585c20ab2609c249182306340bc40f982b603e2607c2a70359303634386608c93192429a85b90cd5302e129817a8fff16d42d885af0ffe146c3fd4c09899e132405580a708ed301e26c84cf000e003c004838c980b135426483f9084a0f525fec5b50b662ff22ddc5bb0c5d300e00681769803003c1964bff801e001a5fec4e309ca20425fdc5bb0c012fe62da85b117c92fde00a837b06612fd61f083c917e70c945f8c6290c812fbe00c800697cf16d42d88be697db03645f5c0c5000d175e33f85d697d3194432446478cbe191a5f3c1c30a1d2f961bc850c97c70d640034be18796086c32486510c292f7e05a886c97bb13542678017003610525edc01b02f12f6609680b897af0fdc29d4bd584622f345e9c16b17a3183c5e7c67f0bf11e3e2d985b1062a0c3c29e878f04a92f3611882188f1f16cc2d883fb0a75184e32f86128a97152c3c747558b6616c4122853c8ea716d42d887550ea52f2600a8bc88c5319fc314478d806e024c04247558b6a16c428285070f191d4e3aa85010ea52f2e0048bc9806e001a319c6810c652f1e26c84d50685) (ReplayFast.packedGroup 6 0x17841b7802b0daa10d407746638c7616bc2d987ed0b6a1fac27e84df0f8e13843a086390d6a30ec2d887ef099e0c6c18787670a06211447e804d0e1e04fc330c253002e05ea31dc5af0b661fb42da87eb09fa137c3e384e10e8218e435a8c3b0b621fbc267831b061e14b429587930fce05b40b8876703121c3c06b813e8c73136418d83190052027a31bc0fb0da918262df85cf011d13f661d85af0b6a1fac2d887ef09fa23ca2e2c77b02cd16ee2d985af0fda16c43f78315061e14a4296852b0f261f9c12d80af01ae034438786d502a212241608135086a09d425fc0ef085b17bc34385e08817158c2d785b10fde133c264830f060e0ac423c87b30ada1fa219ec319061e0cf40b9800903b50cf626c831b06320c3c003833d02da00c402c809b0082076219ec319061e076c01d81d6831304ac0d78503009a01e4422416590620cec41941258ab20cf433d86650c71033e2d985b10a7900862da85b30b6216bc2d384d5099e1ec43d687af019e1e741d4843309be19840b281250d92054c13a80210eae07dc28185210cc616fc2f1863701de102c19e40218b5e16d43d685b30f5e033c3ce84df004216c43d881890b75102e18f80af082906262d785b30f5e0494364827502a6033c3ce84330b6a1eb40c480670d5607f407c840a831316bc2d987af0b621ec4216852d0f22049436482750b6a1eb4067879d09be10cc1d4802109b2133c18c830f071a076c18f815f02da0cf439e863b03f606242e28608885b16bc2d987af024a1b2413a81650b6a1eb4067879d09be10cc1d480210b621ec42d384d9099e23f42ac85010cf61e7c2e08639067a12fc18f838c824b19842d785b50f5a16cc3d780cf0f3a137c21980210b621ec42d38319061e1eac3d28607015e034406587910e020aec1378559085a19d40ed85bd02be04923d2c6610b5e16cc3d785b10f6214b43d287908f5716bc2da87ad0b661ebc067879d09be00842d887b10eae140c47947a581a2181a25fc04b0b5e16d43d685b30f5e033c3ce84df08660ea42d382750ab219dc2df842d02a6173c38080650d5607f4048442d809616bc2da87ad0b661ebc067879d09be10cc2d887b10b4e12fc21685010d56019c3cf460789aa0c6c18a80f682cb14a433083db0b5e16d43d685b30f5e033c3ce84df086600842d887b109b2133c47985030a021d5c3cf8607071a012c03386ab085a09cc137873d02ca1e42303c5af0b6a1eb42d887b1004216cc3d780cf0f3a137c47985010f3e140c3ab85290cc210cc26a831b062a1024303804b00ce1aac21682750f49181e2d785b50f5a16cc3d780cf0f3a137c43485b10f62008447985030eae1354267831b06320c5418781db027e1c0430387a581ee1b22303c15f0b5e16d43d685b30f5e033c3ce84df0866169c13a80b10ab21e4433d816d0b821cf430381fb031119862d785b30f5e16c43d887a50a5618f644984c18b6616c429d4487807a001a216c5af0b6a1eb41d681fd02aa16cc3d785a70ab219dc2df85cf01190dbe26c84d50695033e01085af0b661ebc2da87ad0b621ec426c84d506320c5406784e10e7a0dbc41a834d0332140c28087570f3e05b419387910a8614b441b436f8b5e16d43d685b30f5e033c270873d0b621ec43d5802b0052008c36486ab02a60eb4216879f090e1404260804b012217342de863d06de0c7c5e344c18b5e16d43d685b10f62140401084cf06360c641878845009e01443808757188a04f462181d8885b16bc2da87ad0b661ebc06784e10e7a00a4355802b0d92008c47087ab00421364267831b061e10b41c6838b064e13043308757009a1c046228c27827a1ea602380068cc316bc2da87ad0b661ebc270873d004216c418c830f03b631540b68542898316c42d787b10b661ebc3d2852b004216d43d68319061e211442385030a861d5c0b681da885b16bc2da87ad075a16cc3d7843502a6012c1c3c09101f3173c2df85e301d9033e01085af0b661ebc2da87ad0b621ec426c84d5099e309c28185010eae1e7c07c8c4f0cc20e1c1c6803d0096019c03786ab0e0205540fe84890582102c2e685bd0bde04cc09a80af0982103421684350f521b241e78c07019d03e62d785b30f5e135418a827511c203e43644c4f8b5e16cc3d787a50b621ec42958c4f0a7620da627c5af0b661ebc3d2842f0b621ec429585a70ab219ec2e086070cee16fc2e785b50f5a309c280879f0a061d5c0108319061e1eac20581db02be23dc0c4854302da1cf2205c04b00ce1aac0aa840a984f008447946318c5218c2470c27304ea1cf401586c88f5707ec0fe873d00521aaa067c0210b5e16d43d685b10f62136426a84cf06360c5407d8835019e02fc2818501000e1d5c3cf80610719198601085af0b6a1eb42d887b1064e16ee3cf850111e5130607e80210b5e16cc3d785b50f5a16c43d885a709b21354267831b061e02bc20a813b0a521c042ac84bf025a19dc28185010b7e1d5c3cf85cf071a019c35581fd08170eb404840218b5e16cc3d785b50b621354267850d004213042178433086a1e943ce86c9064e102c20680d10a79130601085b50b62143427d85af0b661ebc3d885a709aa133c26484c1015e16ec294852b0a5a1e943c8840b01a2035c1bc86c90e02054c24482c10cc216f42f786850262163407e84750f56)) (q (ReplayFast.packedGroup 6 0x10c4064848307b602bc2d384cf09921c9406e82c1014202940858c2b08ea205c24e881c818f03242d985af00fa30ec24180af018e1c9416081130a621e6405e80cd000e136426781430712011c08c8043109d050e2d785b30b6a2084025806100b604d43b986bf0be607dc1d68091023f17042e841138b6616bc61d807d018e1c9416080c909060f6c05785a709b2133c2c7868d0b8617d409a813100960e2408980bd019a001c08cc0fd0b6616bc18d83590086207408881010e6d044e2d985b10a86224a063c4d9099e0c6c18780bb018e001c02f8389008e04f2064c5b30b5e05440a987250dd617c406488290a621e6203ecc3b07b616cc2d784d906360c6400c8385065e19ec03e815302aa1bac35f8027013d01f62d985af0cf600641ed8c3b070a120c05784d509920c6c187807d097610ac40b810b05ea03f420f83d7000e0464089811f0e6e1c943df82d7058204c42f685c70bee050a17ac5af0cf616cc03e842b102e042c1ed8c3b06f2133c26482f5180a11d217ac10b09aa13241eb841e856f1a442fb410b89aa1324052841e80fb16cc2d7867b0b6a208461d837900320c7c24185a709b2132415b810b00fa130c1d083970ff901f661d831f00320de433d82b705ea16cc2d784d90992028403e881d02321cdc25387fd187e0e6208cc0a10232001a03ec5b30b5e1364264849f09421ff439b839900fa001a17ac483015e16cc2d785a7099e132417a881d08ea11e41e1856307d2163462b864e85eb16cc2d784c906360c1c25081490e6d042e24180af0b6616bc2d384cf0992194c32a86570b8e16f42df85f70bde193434285e307da0fa42c685310786158c3cc8473103a15b422a8451089e1efc09888a10e4a042c06487370dd6050417a80ea856f16cc2d7830f05820adc15f87250f7e1dcc0868c288cf70f6c61d8379063e120c05785b30b62169c295842f07da193c2df86890b0e14ec27a88e68ceb0064198467181de10b409a466f8c2218b6340866e86df0dbc26045b9807204421b7c1b709b213541a18065036e0dbc61d80cf07f60f6c005825301a203140198185045a0cf410a88dd11d622cc0b485f90bfe16dc2dc86410c5a0cce1e3833306450dbe03285b50b62059428684d509b20d141b788348a03132426a841d0b5e0dbc3eb88eb083623fa1b7c5b50b6216bc3f085010fb908562da85b10b5e08541b788228cc716cc2d882470a79058e0b186378ef60c8a30cc4e50e95182e270873e8be316cc2d880cb0192150a2ddc6eb0a921b922c4c5b10b5e16cc41285b51046136426a834d0a0b1f8426f8832881716cc2d8853d01ae14ea1b7c5050ee908562da85af042908de2d984d509b20d142d781650fbd08d62da85b30b5e20843a587dd09ca20ca10ac5010a0e1dc2061c5b30b62030c0608542836f102426041898a92225a07cc52d17bd027618a830f18420952045c3250ef605a2032c5b30b5e1fb42da87eb00ca1d04270888680cb16cc2d787ed0b6a1fac045806506320c540cc809d0f8e137c443409d98760c3c18c806503b616bc02585b30fda16d43f5802900561ad436a815503fa0eb4048843504ea03e2045c065187616bc2d987ed0b621fbc2da87eb099e0c6c18c8315061e1d9c28188f309be13843e38741033200a401186b503121c3c0458c49188a310c09e408b8b6a16bc3f586b5075a30ec2d887ef0ece140c41382bf03ee01942d3804b00ea16ec048803b007a00e42e6840b0b7a1a142c4406586de004c032817706de07042d985af0fda16d43f580650e82138461d88c509da23ca032c36f0096057c2d785b30fda16c43f785b50fd6169c03287c70752137c045876702da1e4c29680cf11ed022e0fb8503057e06dc2908c0d0c1501961b7804b02be16bc2d887ef0b6a1fac03280290d6a05540fe83ad012217342de860b01161e4c0b687670a060afc0db408b8b5e019401586d500521ad42d987ed0b621fbc296821480cb0dbc00985af0b661fb42d887ef09aa133c18d8315061e0194294852d0a561e4c3f3816d00f2035c09d840f04b200e4055800680f3136418d831900f201dc01b809c80cb0dbc009804b02be16cc2d787ed0b621fbc26c84d506360c6418a808b0d6a027401b80650e1e01dc24482c102da1e4c1378235015e02c431b423582a217c2032c36f187616bc2d887ef0b6a1fac03287670a0620d2045c36f002630ec2d785b10fde16d43f584cf06360c3c045823502da1d9c03c80750a0600e447e8253027508d62da85af0fd60eb40fe815506de012c0af85b30fda16c43f784d506360c543c982bb04de085436a80fb015e08da10ac5b30b5e1fb413785b10fde0aec1b7801302be133c18d8315061e0c1c33180af01621c3c09d80390ce216f430c8235042604343d9821504d20082338c5b30b5e1fb413785b10fde0aec2da87eb03fa05542d3862305fa043400387b302120b5c39746638b6616bc3f6826f0b621fbc15d85b50fd60eb40fe815506de012c0af8237846e186431dc5bd09fb1734046436f82be16cc2d787ed0b621fbc2da87eb09b21354267831b061e13f426f84e10f8e1d0431c86b50c760554331816d0f260aec1b7813f0e1e0d2c137802b0daa10d405880ef046e19c42f0436f8b6616bc3f6826f0b621fbc15d85b50fd613843a084df0f8e02bc11b86190b7a) (q (ReplayFast.packedGroup 6 0x276012882a80f303ec37440578b5e16d40a885b31042178402b86e9086a09d407640578b5e16d402b87970b6616c426a831b062a03dc06580d10a76224a02ec40900b9015e2d785b50b6620842f080570dd2135418d831500f202bc07b40798b5e16cc2da88210b62208c29685e100ae1ba41168079019e21b203cc5b10b5e16d441185b3104214b4116802506320c5418783070c36224c005854306de102405f805d8232001a02cc0251079015e1378151086a02c407540258b6216bc2da88230b66208402580250dd2054c21a827500ae1e5c17a81d70b5e16d407c8735004a1ba40a984cf06360c3c02c813b01fa00e4086805d000e1ef4341810f05ae171c40d85f700bf12840a040598b6216bc2da88230b66208402b87970a5a075c02c80070186224a02ec5b10b5e16d441185b31042015c3cb852d0576075c2d38039021a001c3de810f103611fc2b6858a80b316c42d785b5104616cc41080570f2e14b402e805f0ee21454032836f00b1015e2d785b5061e015c267831b03ae01e404e8133000e00e409d8723007a00ec29480f90e6a012c05e8021043a21d407f87bc826702ac10f841f00410276449807900ae075c2d785b501f21cd42d888230b66208426a84cf06360c3c295880b081e02ac003803902761c8c04e80ff02021ef440d821d079a0fa4010409d914a154c455405780f2075c2d785b30b6a208401286e904ea10d40a9804b0b62208c05780a3013a001c07785e10bc616f42df85ef0b9e03a4391805d00ae017c3b886bd00ca07d41d3809080f301e4227813480f301e45e381328287054c33841358b5e16d42d9849f104104ce0eb8025006608d204ec5b10b5e16d4411848909061c8c06b880a80f316bc2da8315013a30741878257031e12742d88823070a01e44058483026501e62d885af0b6a208c3b882bf015e075c01286e902a6012c06280d7000e1c8c03c805b091204d419386bd0bde1f740fa86870285127e44988870aa6225a04ec49d015e061411685af0b6a0094374852904a60dbc1b2809d0b5e16cc2da882104ea10d40a985b1104603ac43e887710fe178404585bd02d2120c32685f907d616dc1e1860f083e085a04ec5b30b62027429d449d862a0c3c12a8259031e0e14227c3c5089d107e2d785b30b6a208426a84c9083d11ce2d985b117ad113e2d785b5004216cc41085b109aa132429d83f7083f10741f4c18910290f1618a830704d10e162d785b509b213541a681650fb908de33c85e283af004c0eb40f984da08dc1cc8007002209b42d785b5046e0e6400380150026009437485b1104616cc41084d5099e0c54187838501f10e66264831b060e029c0a44385846e1d540ebc319062a00240cc80150012136426a81d6846f0c541838269046d0b6e00882b78142001a11bc02104da16bc2d985b510420adc00382370a920b6c40a42f58e46122405884bf01d10b6e26a84c908490ade2d785b30b6a208426a84c906360c1c44b8549102a1084054814884db0c6c01b85b88213133c18d830f021204ea11bc8d70b6a16bc18a830f0026004412a88b710de08bc3cb41f7862a0c3c12b80a304b503e620a825b101603e43cb41f38ada206a0ebc3450469061e055825882c3178c33c85ce829b202c06b8796826702bc2d785b30b6a208401286e904ea10d40a9804b0b62208c44980eb0a5614b42f0880b0f2e16f406b85ef01d21c8a065c5b10b5e16d441185b3104214ac296880b01a21e5a05ec5b10b5e16d441182c1091205442d384cf09920b6c05e81330bda17d42e385c30bee1a340a0858b0942158c23c881a817b0b6c2d785b30b6a208413685b110460b0424485a7099e13241878307020203fc40d87bd08f20ab42b182130b16098434180bb8d221872012c319062a0c3c183861b0012012c012800706360c5426a80f7015e16c42d785b5104616cc41085a7099e132418380a1014a02fc05e80bb0292202c3cb85430e461cd4241852b057620a407488a90bea04042e1881b0d1a11dc2b1858a804b0c6c18a84d501ee02bc2d885af0b6a208c2d9882109920c1c01b814d0e6a009439180cb0be2017c02e880b00ca14543b8852b00b3141c47e4025829e00e401d804b0b6216bc2da88230b6620842d3830f09120b0407485ef0b7a180c31180590ee200943a5827303e60bf416d82d700421ef460a821d030e05843cb40258b5e16d401580250fba1af40fa814280b316c42d785b5104612240a7804b01d217bc2de85cd00760c64187805900c21af403283a7012207e43a5818f1876075a0a1c3ab02a213f208cc5b50b5e1364267831b061e0e241ac8043008e206c09e81110e461cd4080884e8227196c2f3410b8086001a074c2c10269033605283d4818f14b446d407d80fa14ac1ed863c818316d42d780c109be1862060c5b50b5e182c3ee407d80fa031c06040c9856e194a060c0c90b5e16cc2da88211876120c26c84c9046e002c066838101820e841d687fd0d7e024c1cc40cd8b5e16cc37584310b6a20841ed84d9099e0e2407480a50216033440b83a10ffa22141aa83c5103903a6267831b061e309c06e40cd815e16cc2d785a709920c6c18380a10216052440b8737094a03a426185e30cf2195a060c5b30b5e30ec02583810022033402f80070182030c3cc8531112503362d785b30dd6) (ReplayFast.packedGroup 6 0x16c42d785b3104a00942d380270dda10d407d84e10e9e00a436081fd075a02442ab804f0fde0c9c40680b301ae2192027c151009e0e1a048c025075a07f42d885af0b66209421a81510cee19f433c865b0b9e179c04880ef009e02cc3f78327101903ee2d885af0b66209401386ed086a03660a885290b4e156433e865b0bce03b2013c47302a214a42d885af0b66209401285a7004e00ac360874f03fa0eb427088e901ae155433b853b0cf20c9c2e787ef009e024206bc5b10b5e1354264841b083a2062030c3a909be10cc092405b80c2198c082800b18161e3c2d885af00c20dbc0db80d701b2012c05785b3099e1324080840b007a09b402d872708ea1ce436080fb103d04162d885af09b213541a587e102ca030e2048019065d0186030866306de16c42d984d9099e13042048389020216c42d7831b099e132418783070092010c1ac8047055a052c09e87c10afa030c393406186de00440308103800e028c05280f8820314f45f6853a81f700941d681fd02aa1204080812f0c7617ba07cc5b10b5e16cc41284d509920c54183842104d220640c4802081d3079c04440d980720b6a05ec5b50b6202f403240d789b2133c623838c819f16cc2d785ba80fb01f438f8703020a1bba03ec07d0e5204043dd40c5908622940968868817f02fc062828f052222f2062c8cf05162362061c5af00fa02fe44d88ad051a227202ec5b50b62019428a821500b901f608180ff0e6501762d78319061e21140ec805780ae1a8c02986a680af013c02886fc804b0c3c01284cf063616bc2da80570e4604fc09a836f00ba002c09e8c450b62208c26c8007017e011c08c838b081201f4405405d8186031401285af0b6a015c3918c45061e133c18d813f0b6216cc06780d700ba150a06bc5af0b6a015c391830f004a133c18d813f01ae1302067c5b30b62034c06a85428187030c41b40c7827a00fc6228006818b16bc2da831b004a030c267830f00ae1c8c09f836f106d030e1878025099e0c6c2d785b500ae1c8c09f85b1104616cc410852b0a5a053205ec515042a211204ec42f02a209d405980ef085a04c203cc00b000d0166187831903aa16d42d880650a2a085462440578b6216bc2da8823058212240a880250b6620842d38319062a0c3c02b85bd0bde1a1403c805909f6031c2c7858d0f2e14a429581f704b6202c05780d9026203f404e877103aa001c2b185b10b5e16d441184cf099201240d180bc813b16c42d785b5104612240a880570b7a17bc18a80790b4e16cc410868500b213ec0638797061e0b042c7852904b602bc074852b101603640fb80c3004a136418d8319035e013435e809b013a001a02cc059018a16bc2da8025061e0c6403c81db0ee2133c26c80c307160c6c02681b3036a1af4457809b0092079c0d440c58b5e16d4012830f063201e40ed8771099e1364061838b00ae16f434285b110460b0424485b31042169c18d80c7108a163c6248797009a14a402481f70d7a301c04f40c380f200942da85af06320c3c0328c3b03b61dc410a8053108901e62d885b5018601e428640bd8f7a11e40f940798b6a16bc2d888230b66208416080570b7a1a1424485a7018613ec2c7852b101614a40638797017a01e4006802509aa133c193811917d61052061c0bd00ae16f432685b10b5e16d44118489004a16cc41084d9099e03141c6831f064e202c295842f01860fb2065c049000d031602b85bd00f2032c032800d004a16d42d785b1104616cc41084d5099e0c6418a830f019e14a42968797018a02bc2078259015603e44228585042a001c42481d9034615ea07cc0250b6a16bc26c831b06320c3c027805301f103162d785b50b62208c2d98821019e14b43cb807900ae16f40658065001a17bc2448151004a136418d8319061e03a4430804f00a6031407cc6bd0ee2026c0ec80eb8082001a067c5b10b5e16d441182c100ae16f434284890b4e163c274858a8197019434285b10b5e16d441182c1091216cc41085a7101614ac217858f019619342f7848902a203a41b583ec819716d42d780c38166030a05fc4fb09b2133c18c830f008a011c0ec838b042a019205ec0bd017d030e374831b062a02bc26a80f6817f16d42d785b31042030444340bd831e01e204ec5b10b6a009426c84cf0086143c1c5407980ae16f42f785b10b5e16d4411848902a200942d9882109b20c6c18c809f0d7a02f4294852d0f2e0274074804d0ee205b411a80250b5e16d426c83190636027c35e85b1104612240a880570b7a17bc05e8529013a03a4027806500f2202c26a8c18813b16d42d780791016136418c831b004a027c35e84d5099e02bc04e80bf082902f62da85af00ae16f403c880b09b20c6418d8025013e1af434285ef0b62208c16084890b4e13542c5858f09f602f404e834d017f0c9c032804f105502762d785b506360c5426a80af01f61ba4058879709b20c64012809f0d7a08d404e816d009a1dc205ec5630b5e16d426c83190636009404f86bd0b62208c160848902a2133c26480e90262013c07e8065071a20bc20483f908ee23bc22a881a80f316bc2da84d906320c6c012809f0d7a1a1432685ef0b62208c160848902a216cc41085a7099e14ac217858f09f601e407483ed009e0c7c1c6806480f316d42d784d506360c5405780b300f1)))) (q (q (ReplayFast.packedGroup 6 0xc3c183885f05620a443a8875f0a3a1d6202bc5b50b5e015c3a9851d0a361da203ec047109e0c6c08884cf061e00f409e80230b6a16c42d78319060e076428683590af2217c158807d0b422172072c33b0641037e01184f901a903660c7817681af1d6c2b4876e80470104024803b004616bc2d8857b0346136426785b50b62143c1c584c91076214c42c83690736216c1c880e48047012402088530082008c1c8885a80470124264804109b20e6c42d8049099e011426484790082217c01d8049008a00142d985af062a0c3c06b845708a2228c06c83d707f211cc45480df00461ff42c2852d114e1e545f3825a81bf16c42b785670ffe1edc0d2878281b3115c41f85b109b2133c1c4889f06ce01942b387e481af16d42d885af0fea1fdc3fc851b0ad21e040d287b481ab16d42d880d5118e143406c8379118213c446440d581be03544648319061e13ec0ec884109b2133c26488c107160da406b839701cb01942da85b10fc6038e28c87630a061f9206cc0d901bf00dc42840d9917e16d42d884d9099e0c64187884101aa23041c483670a1a231c0ec88c5117e16d42d884d909aa0d0c19d87c50ec2140c3e140d78722232206ac04310a103262a988ca818f0544059827101dd031606a82d100b102fe2d681fb09c6148205ec209013502d625685a481631de42a58788813b0d1c269834881230edc24684dc80bf0efc04d405b8a7212542cc405982b204fa028c2c10b19013e072800301bd012e21c84b107621372015c4c301920512014c0a507f60f5a013c43d01ed008e2d785b100461bb4303804b005600a402080268047012c01580290082013c01180278016040a011c04b005600a40208023004e01444368007001a0242027c023004e16c42d7831b09aa133c18780af082a013c09f81188057008c2c440298052013c015804b006e16c42d7830f060e0b6c02d8006809f00ac02580370b6216bc012831b099e0c3c0278093000e1b0402c815503fa0eb404787270b9604ec0868109021e1a4407e87c10e72207c2fb82d700bd013e2d885af0056012c01b804f0e4e0164003404f804e0c5418785af0b62135401184cf082a20342d98825009e14bc3cd8259063600ac02580371899013e01388368057008c0048013002203e2014c023004e16c42d78319061e00a4015800d001607540488775116a211c0d888ca8057133c26c802300560e2402580430b6216bc1878307000e3114393804f00b2016e05182ad0f8215ec05f40598046009c2d885af09aa133c20a880d00a202cc02d40518b6216bc01384d50046133c20a880d0b66209418a830f10da218c29783e10f36061c432404f8046009c2d885af0b66209418d84d5099e0c5418780fd014e028407b841504b21bb4406879b090a0ae404e402b809600a42d885af0636133c18c830f0fde30ec0ec8775017a0164029800d018e1c9a014c5b10b5e16d418d84d906320c3c04f86c1005200ac28681d8805716bc2d887ef0eea014405e402989b2008c267838d09f600942d785b109b20c6418d809f0d820eb40fe8155004616cc41285a709aa0d143f084df189603643334023804e16c42d785b3104a009418d84d909aa133c18a830f009e02c4406842f110e137c27087e10e9e0d2c01480230056035c00386c10dda05541d6808f04ea174433285e501de02bc05a80b30f361c9c12c80a7027502c6443804f004e16c42d785b3104a009426c84d5099e137c27087e10e9e0d2c19383290052035c01587ef000e1b0437683a502aa09d421a808f0baa174431386650cba179407780af081e0f3c1e88819103e11f42d5404f809616c42d785b3104a009418d84d909aa133c1878037007e010409e872702a2013c26f84e10fc21d3c1a5802901ae00ac36086ed075a09d421a808f0ba219942f280ef016602c4076880d0f360c9c0b6805c809f16c42d784cf009600dc187831b007e04f43938041000a000418c810510862314062804f07f2038c12188b103aa0402027c04b0086238c01f88a50b6216bc26784c911d211d4027412583ce06b208cc80d01661c9a082c8d3009616c42d7830f060e00fc02082ad114a231414587c0820306c43ba40fb8b8a0c8a07cc02701f1012e025882c81f3024441b404b8b6216bc2d98825004a215c26f84e10fc21d3c06b802b00521bb4360815304ea10d41d683870b5e16c401285b3104a215c270874f031e012c01285af0b6216cc412885709be1f84270874f00521b041d6802b0dda10d413a815301ae03b407786090bc503b601385b10b5e0c6c2678315061e02bc09f825b0e4e02c43cd40d98cb6174c04740d7804a16c42d781fb03fa1d3c01486c08123009c2d885af0b66209426a84cf062a0c3c12d84150f3614bc40640618cb6174a02dc6070dd900e60a980ec804f16c42d785b3104a0094013850509aa009c26c834a804f0c3c02d84cf0636009c09f813b0072002400380a9014e03e2013c0270b5e16c42d98825004a136426a806109be0d0c3f040618b6216bc2d9882500c210d413a80d90e4d018618d831500b613542d785b10121009e2d785b100b614a42d98825004a169c18d84d5062a0c7c01387e100c209d4048c0f70dd9013e229881e804f16bc2d8872709b213541a585b10b5e16cc412802704e609d43a7802b0dd9009e239805b0a52) (ReplayFast.packedGroup 6 0x4362d8859c821316bc2d241058b661582081c5b30abd04062d9855c81f316bc2d140ef8b62166a076c5b10b31022e01d808a81d3124461b40e385a230a206fc04906c5035e17e86270c4901d601b809300e9035602080e88193010409240c1821a0d8a045c1c90355007e0cc801f010101961bd835e80bb154c2a7402588da0d8a011c2a50455008642685af0b6200842bc80c900460c6c26c831903ce06a40328007004a11ac02e8119010a00340e0809e804b032401085af0b6215ec15383c50992032401085af0b6215ec15584cf0af211d40118065000e079c0d4831b06320c54183818302de0092032c0c903ce00842d785b10af60aac2bc802306361324183806508d601740764065819216bc2d880210af60a9c18a830704d203242d785b1004215ec155857903ce1324267847503060194045818f1071022e06480210b5e16c42bd82ab0636132404540b197a20862032c0c903ce060c2d785b1004215ec1558579004606a444784c9099e11d426a841d000616d42d9831b09b20c6405880c117ce063c0e0834b013e02141aa832d02ca0194280851b020615143ec40658b6a019428d87c2818303242d785b1004215ec15585790992133c23a831b01170c6418a8307004b06640a480230192079c0d485af0b6200842bc857b06320c3c040812f0126076a010c0c900460c541878307004200940f380c1035206b4157808b04d2008c00384d50992060c0b78425020a0462045c021060e0c541348021004a03240f380230352030400380d5035a0a2418780d70b6a16cc2d88319062a060c0c2816f0332002c004800f04aa076c29e850d06ca13bc18c8315061e0c1c4788871120e22e446f88d9045e0f9404540d789aa132420e89051206235447a88ed0836044406b825d02fe2f842b380de81af240c26a84c9083a16cc2d88319062a0c3c0c1816f0332002c12a853d01dd030601080c9004616cc2d884d909aa132418c8315061e0c1c0f381a9035a06bc157811d014202a408b841d078a02240408183072e06141b080670c0a18e40c7825503b614f45fc889701de030447d88f110e2241c45c88df11b208bc1f2833b02c5030644385a1021e0442010c021004b217c277885a8043008405580c9004616cc2d8831b09b213542648319061e0c1c0f380d5035206b400382a501f20e5c01283551876030410e8425029214f41ea808117ba033e03181da81830c541138183067a30b2012c4c9004202ac26a80d68043032401184cf099200846048477054a06b40c0822a80431354264841d0b5e1364010885f10b60e7442e88550202168420d880e8043132406480230b6616c418d84d9060e079c0d481ad054a03e41cb83610042042406a800702fe08740a488990a7a0204302800b004a23e40718902804b1354264841d01de03044434021804603240d684d509921074109819b0b6616c41118221014614f43038897016203bc010851b021e040a010c0250042033c0f882d904d6077430686650c3e0982097c0230b6a16c4286850f06aa067c0444119804616d42d8831b09b2133c2648319061e0e5c0428063013e076c00783890a19043608d80888203008c226845106c6214a064c5b30b6216bc26a84cf061e0c1c064857b0af2043442888c51192233408082ad025e04c400180a3044608841cc853d081e0462098c8cd1186106c26a84c9083a232446280d5018204440c08517020504be2d785b1119215e423584f11181040646688c9118a16bc2d885790af6008c26a84c908e2046c237805d11861074044841b0302040208cc4d50992107426784750b6a16c426c810f02020d54286833106860444081851f111504462d985af004a205c26f87d68203008c2d9808902fa040408185190f42151c3f941038b6a16cc40885470f4d03be26a84cf081e16cc47a88ed10d6240408783e50aa6200a060c10902fe043c06080ef0a36040a087c41b1109040e2da81028213008c00385b30b6213542678319062a0c3c113818302e20422086c4f3111d03e6011831b09920c1c076c1490111032607680f91192233c2da85b30b6216bc26c84d506320c3c46685a1004a231428f88c70a1a143c1bc8381117e0d0c0ea833b018205b43ef853d0191040e3a28bfd0fa5038e08180c18b6616bc01280c101c6138c3ef41098332002c007840d0a76096a077c5b50b6603ba082c46d07b1040e2d08896820316cc2d78025102e13843a440f989ee2262077c7890e7613843c340ed8b6a16cc2d885af09b2135407688cf1182232402e88c5119a0e442d080250ffa147c26f8553118e1f3462d88ca81db13e444140e38b6616bc060874c816316cc2d780b081bf16c43a38bfd0fa902c605880df0a8e15143bb40df8b5e16cc05880210a921e2a06bc42507b1035601184d909aa0d0c5ff834a80fb004c0bb4057802a0cb2011c0570046010c02ec4d909920e5a011c05700fa008c06a85b50b6216bc18d84d9099e0c64187830710a600f4023835706b6026c41d813d109e14342bc81d910b2217c158805d03660a4406b85670eb901f626c84c9069e0e5a02bc0df00ae010c01180d509e6239202bc0df004603542da85b10b5e0c6c26c84cf06320c3c18381ed10b6214c01e8047013620ec09e807d0a1e21640d9805701da15e41ac805d01c61d92076c84f0b5e)) (q (ReplayFast.packedGroup 6 0x14d627389f68a670d541e941c5807607120e9c1d3039a0ad2272cbcf0c5205140b4832309ca14ca0f8c1f10a69141e0b685068adf122c24983608adb114c282456988c210922b3c0a5133915861538274882711ac16882bb85760d8a208c4130996104221ec2ab0b0107160e2843c8abf0a3c22a8be086ff0dfc18e452b889a14aa2aec0b9187a04ac0d7807680bf063c02f407d85c601f21e6c04907990b6e16d835e8a970ebc2a5450386f2140a218c1e5086102662018098885f077c217402f801200ba216c04108591086020842085eb011417a405189120142081c44102050d6e022835a8ab302ac1ea40f985ce03e2034c49700d1155e14180f68aab01241b0454b87620cb22a4c3f707aa000c1974545858a0c0c14d81d484ff123c07640d184fe034412c44e1802607440bb426386220c2c27040bb8072098c05d85de811f0dc419683b106bd01863338061011d150e0e181a68a6f08c432483c68a6300f41b0452f8a1615fa296c03d07020d82295c36506c1149e20d823483ff07fc0ed45258a4a28dc1f18b168a4b0f841f28a2e8a4712440974103850214dc08144038412027a1fec3fd08060c72290c37906c114761b083af06c5146e2c8857e8a330ecc08c405b8a22016c2894517848a15020f4c1e903c20ad228ac53b05021502284c0a7045209dc1154507845e0d360b58219035e0a240d542bb875e0aec1ec834d07ad14161f183c8829306c45ec816b029217f2281c3c509560d82280c5910afe15ec17880b489fb09140bc44e397a60862270c21d04a901ee1da807a89bf004c0e8817a89bb11541e544d9805a00cc1df80bc884f09dc0bc416182c2023a211c427098a108a02bc37b00ad073e0e781cb056913561f084cf878e2fc4191405f801a017c13f817880bf00b402f831a81df123c07744c9835200040bb43b7835606b40df81b903ca0ad2101c1c1035206ac1db807c80f7080c03d809a81f312b42bb80f889870bc4173833c89831114220813a89770ba4170833c88f30bc423c44a180360124250817b02ee06ac16184ba85b7006c198836105b610fc255848b07620c72048c4a90121126e0e1851280fb004c0e0807d093a126c0bd44a5835606a40bb817b09420b0c252449b8586126a25fc2ab0afd12ee1a281a9094b0b8c24dc2010569016624d8058894305ec13e817687230f241c881fc893f00340cb8178893b0704009807d04fa05ea240c3bd023111fe006818f02ee0b2c0bc447d837e0c2c0d5800102f60b3c1fd4479896a0422239c1930305118e19d832288af11ac1ec4451835a0b140d4409188720242227c3890a21071e0e3843d852e06aa21ac1ad0352081c16282b488670f9c191443183060b840d6442f837206a20adc15d02b600340c7802c885b05740ab842183ce020220fc01901b9016e00d82cf0a12016c198441d8a1e1444167849901d9102e1d9820502310fee28983f98a1e0fb61dc8118869b10dc258831c85a311ac1b040cf85ca12bc08d812480eb08240674073806e024c004807500e60b4409a4099813e0264101834c87d3010c1b043cf887604121e6c1ad03520b1410481da878b0de41af43b7807606a417181aa8577123424983d68043008415d4273804209ca0f9c02103e5024601080908097008402543a9804230ba0b8c02102e10c7601084dc856b008418e42b385660bfc15a43a788360cd2087c119021e08141d2c1bd03510e6e300866a873314d41e4839197d219aa1c3c1d707910e160b6821886df06bc0d4436b87c2061a1b4c25902f500be049802e86b70aac0d54357803605da03ac00900e90d3602081a88697114c1e44349808602221a3c04708da0d821a2c04903550cf602481ac80cb00f4032407d838201f2194c01906590c6e006818f0065036600680d8863305b45e6431598a60c82187c185035e059a183c1c9007606a217ec4bd01890bde02282ab03590bd615281ac846f11342bc414184f6041209fc155028204fc08f8237011e0bdc6284133826604bc16680e085b7006c19642d988de02a41eb42d7897a30c2160c2ad0b010aee16581ff06390ae629c857e85630f8429a42a388360f1a14cc24b02f10a56055822a852315fc2bd82ed01690a362c085790592043213ac0ab045109b613683d684e7116c23184dc84df0fdc1ea826d80060cc2130c24d0a7d095e181831104d108d61f283c682c7058c317421f87220cd210ac093006107f62a9853283ef0a5411441f3853207ca0fac24b182107ce151831c83e3051430741dd830a059a0ebcbe90bfd06d611781b4836f0f8c0c341b597a6085a0d9c3e1078d069615480a70451062600d817a830f2fcc1e3417d88a60f2a060c047018100960238024818f10c406340518b5201420b8c27d183502360aa808c82df16a42c3416d8c42185a0b2c6210bb9058e31085c8829b19442ed414b8cf2193a0a4c65f0bb1051633f866882831964261413f8cae130a062c6550985023e0aa808e817f0ea405f406980d2031205ac5af0169016e2d8805a827b16cc32240bd82ba02f202fc15d00bd009e0ad80268277006c19741398b62305a09bc0171825027e0ae809e8133057404c413582b204ea04dc15d013504ce0ac81388263056409b412f82b204f2092c157029104662da8526822316d4292410f8b6a148a07bc15b01ed) (q (ReplayFast.packedGroup 6 0x106c1878ae10676133c03b81c907b600140e3821301fa0f0c0568891126626ec0f380c903520a840de82b508e603c413b804f0a46038c1b040fb80ee00140e3830f15ea16442808289054226f4571842d03ce078419d81af037a0ad407d83db0a2903ee22a80fb02da061410d837f84ba060a1b6c1af0a25056e23f815b031e03640dc856a8573104429c837f05710ce61c98564866f150429d822d0aa2085c337854e8667001428081c70b220a842a0824d056a0c160ef83a483bb1644289407783ba01dc30483e315ca0cec191862b0c8e0f1c20d8af680ef07742fa84f700ee0c1419984e909ea2a1c565888109490c1603b8305066713d454d4305867208bc1f1834d0c9618bc199407780ee0db427784e915ce2a3c44684a480ef0ce41f1822f08aa05945fd816d043215c428286410c520c94191833700ed039e1f1822f060901de1b28003000a08bc1a6859d02d602dc05c8185035e014c073812b00ee00cc486456b88620ad219cc1dd09de17da187c3e104620c161a6845483bb077418784f315e507761878aa9067203f418781dd15e62a54273830515d9157e50884f113fd077618789bf061e03f419c800503ce03240ee8451055e0b942fd8ae515ee0354319833b071e0e9a0eec00503b91156317864b000a14aa187c4ef061e115419c860507c61414320862906460cec5c1430f89ee13a4277830f01fa0ce42b58aa2861f13dc2778aa309de11540028af108360f2c2af864104ba2f3c4dc81e703060c3c0d4430d861a2a2a2b5ca8f060a2b9a0eec0c903ce11440d482af035e07742184565821e1432182c005094a070c18244ff912a2bac2528a9289232ba423dc891094a2a4219cc33908ef197c554836d89de2a8a19cc33915ee13bc57843398c420ce405186228673029c00283e306d20e3c19c841b078e190c31983a7067629da19cc00506d20e3c1f1834f0786108c053841b036e0f1c1b286430aaa18cc25583a708ee0ce423d856f091e12444028713025a13fc1b6863f0d1a01442b2856b100e03e43dc466195d6140457a45f58bea13bc2f4443d887a0bda312cb1d09de2c6a26fc62509ea2c4a1a9c3e30c9618bc2828353064903a6296838103a203a426f465f89e613dc579465d8b22196e28d857b07f602d618180b48cb313e42788b348caf13e427a8aa88cab2acc0518a2283c306a40f083fa8c37164430d46538702144a0e4c1c9011614b41c086518aea144a327c4f109f22d42326c4f909e22a8a25ac5910be212d42bc4501800a14040d6461b8a8214f42b7861a8c930f8411881fd069a19b22f8c5910be2146a1b4c3e306be0d8c1b2844d06d117762c8854089b72d2c2798bae89a317745a3444f959a13cc54d436997e61412038c005094a01c426d810e861b2b7457084a5038619844334071863e000c00284a5038601c2182c305061a0abc0d5407189a2136c038844e8627000c25281c3061a0c4c1b446458c8a2d542778b508c8b13dc2798bbc8c7b13dc2798bc28c772d342778b488c7318e427a84f1178518e65d584ef174d189e4e284ef1385189627884ef16091296001800503861292311ca2b09de2892310c62109ea13bc566462195a6187e2788af28c3b13cc27c8acc8c3711042064619821215e230bc4e71761178e1f183c90bc60c921a6c00517f605b41a6460d9562028c510460b952e028c50b45df8bbe2b5a304ca81014228aa303cab9014628a2302ca2501462ad2301ca7f014e2ae22f4c5e9156917e653f80a11451178e22685e28bef28940508a7a8beb2a040538aba8be72ab40518a1c8be315e42f7c2e70211126628e83610afe093e24c838c8383080c0e0807082f7093c0bd45ed85020f3a2e6c5cd0146029c50945e9814e29ea2f3ca7d0142289a2f2ca15014229b22f1c3650aa9178653d80a915ad177e0528a248bbb13cc5d345db85162c1a2ecc4f116a117561f38a3c8b7f13ac2df45d388e214b22e8c4f109f22d6a2e7c47106c10bbe1c082ee887b11e4238843c8b9313b42738a428b7f13b42df452b864a14ac1e4416382c602ac2e4456d8c56191c2b645cd8b9a2862018c211041e00c22e6c0a114e1172e17281248b93058c0528a188b8f2a240548a6c8b8b0a840d645c3953a029450b45c1942e028453745bf89ce2d222dac62908c516ce2da80a50b6516f651080a114ed16ee50e80a114e516e650a80a5151116de56a80a914f116d650980fd015216ca1a5c3e10695058e55780a3143d01560b180548b67287c0508a748b6312dc092458d87c60f842c645a387c6168a2d7c3e307c2298a2d5c231051606c427145a78bd21a3a2d2c231045e2912231c3e108c5168e1f08a448b4311c41b1459d845e05a2283cbfb0a0d166e27384e9173916662cc8b3d09e62e5a2ccc4e709da2cfa2c7cb0b09ce2c222c6ca2701462ada2c5ca790142288a2b3c22f0acd155e04980030aad16261f38bb88abb0a9c0d54557805e155c018415982b200b2223c4e709e62d3a09cc1390afd020e002808285df000c00282330ab9020e049878d01060bbc092415981ea03dc223803080e305640ae8070882b10dc20a458785d20082074c0e900ed0dfe05a857a826b045409a42e185c20ad21bac37506fd04d616381348b0b16144fc84f313a9161627884f913b915f64fa84f1140d15de27384ef1415) (ReplayFast.packedGroup 6 0x36e06d80e1092e04ba1b4c26508e50d4e024829b03ca06b21a8c049076d0ce61338182866f00040d44333809206a218dc24502e906e60c581b8862f02042d8808483bf0f0408c41b98372077c26443138a8214ec222830f85020412186c2d3092a03b215dc2bb06c10246048832e8573147461c836284bf09dc13d853c81230cc404883d6844b0f842ea421f896e0e7210ac43d0255034e129817880d701ac06980588407061c26841c9869e137a02fc31100bd0706276863c830f13ac2e84147808e173a095c0470b410446004821481ff0b1415640fb8b2215e2073c03b040501de325862f0a55013e03b804f07c6039c21384f115bd039e03b84f115e101de02783e300ee2b242138ad0809f013c03b85bb09e217da03bc04f00ee17341f186030836133c19d8ab1014e29da03bc0e701f60f8c03b804f000a13cc07f841b084e06dc1b285cf161503fe07880e781f60f8c08880fb00ee013c073800507c602bc10980ff0836109c0db83650b9e061c2c740ff8a9a2bac109818681cf03ec1f1812b01ce03ec1f1822f08aa2fec0b680fe81cf03ec1f180e702572a4c2138a8a81cf01dc07d83e3000a08bc22a80e706d22fec0b6859d02d6085c10c8185035e09741448aa30306139c23c840b154216041aa851081ff05ac0ce821881f7013c07d85c109e617da07dc04f01f6162c27385f681f7013c03b80fb038612941ad887281f701dc00281c7009e084c2f2830f0bce16442fc85bd0392109a027c0fb009e0f8c27380fe809f013c07d84e70c0903ee095861d01f504ae07d812b07c600141b4838f09e62b7c578833b064618c41d3412b825603ea074c003000a03a2095c04f09e6181207fcaf1084e2b7a07dc04f01fe03ec3058a9b08a614143218633154e2a7c551841b0676087a07dc07701f6001415c804f01f6001400181c101fe051c09583e30ada0c94191836706762632095c8d1094a2dc207dc0ff01f603fc07ec64d153503ee095807701f600142ae81af181e0a9c0648181044a08b44d4816b17f60d4c4d840fb878603f407d812b809e17cc278860481ff03fc027812a81ff01dc07f800504be0ae61538c0f0aba070c44483b7030208e4112425f81fe01dc0278147015e061c1f1831a830f070c2528313062e16441fd41478caa21ec25240ff809e03fc095c60b07c60446553841b061a2a7a07fc07701fa00141e1831f04be02bc1f18111054e303c21180c903ca06040a38225045a061c20d83c70c82175c05c812b057203fa0c3c3e300ee061c5fd84548223044412f431b95d6109c5c0430d8676133a12fc077009e001432a8607038e106c306833b099e0f6c2c685910a02150429d82a7050221ec199825481ff1ee438980ff0e61061e002855d035e0a9c27f8c3d0cc1013e027821302230f0c07e80fb815e02b2072c1c300e31644287404f809e01c4326404f80e2013c2274071830e013c072807109d613c412f40718836000c00283c3063e10bc564842707c22b3c0fa815b00e2044404e837f159503960c3841b009e03ec0be86430c8218cc31484f115be0cec0728351074d03ee1098077000a2a1c5648acd0c92109c2738acf07b62b2c0e3859101f5097e0388ae683c32b342738aca830f013c09ecaf109e22b42027c30d009e000c0c381f503c2097c03b84ed09e62b7c57384270b220f6c29d8105027a112418d893084bf01dc294841b0ac6000c54f81f515460ce42738591084e0f6c1ef83dd066e14ec12f83ce884f0cec19ac41b099d0c360f08187061a13cc20d8adf066a2bba186c41b154a0cd454f404f830e013c11bca8309e62a3a0f0c15f030f000c00283c3063e08dc20d818709f60c340f0842f03ea04440ad809d125a0dfe19d89310a3e108c3e941e1830e013c0f0430d830e08dc20d804f03c2148c186833587c20f1c2da8640861b000c00289bb1266079c0c7815b084e060a0f0c4e7151d061e0c3804f151a000c00281e103ea056c49741e1846e061c027841b09220f841e386410c52118c56e418780ee08dc0278005030e14a42c8850105420c3419d81e1038610bc1fd41e180ee164420d8005135210b40f381e106fe0f6c267418780ee08dc20d804f000a11ec1f08187078e0d9432083610c52118c54581c30ca206aa11bc04f066a08da2a6c4e715e10cd627d84fe809f0cd402784ed0a2b139c551404f809e0cd455084f315cd0ce627984e715410cd602783390a2a0cd429bc9b909ce26da19ac077000a10b40f380c903520a8419a8add0a47139c56f433580ee106c002833b099e0f6c1bf857506c20d8c1b2838f01ca18c419a437f8a820cdc0b8837e8a2b0c3c0278aef09ce2ba219cc04f046f2bc42738aea809f01dc2b184fb009e0ce420d85150a52164429183db07be0f742a083370a7608b412f855105020f3c14582190c2218543168be90a9a0f2c2cf8236879f2a7c08283cf027a0cec22487d50d9e05bc2d38c508a4701dc2c88005030e0d941af850d0a26082c28c4515809e14541f084d68a2b0ce420d804f08aa061c5fd836509ae08c429b816b06db160c1b644d7954a13cc5774339809e057e55380f189e62bc2027c15f042601dc00281c7009e164407881c987b603ee2a0853b0502095408284d7066503c603b804f01f6106c2c88005030e133c1b2833b136a0ce41af404f81f6))))) (q (q (q (ReplayFast.packedGroup 6 0x754061825302e6052c101811e839b26540968a4c82df03ec2c8857b0bba0134165853b050211c415481f3018607340a540f9870203e4066847482a310ac062c5a9090603120a5c4cb09a60e2209dc57f0af612b423a84cb02090456105811881f30b2c0e881d3053a0952062c0c5097a05ba06bc2f10041021e105811909a60412026c5dd0b2214ec140810503ba035c07d85dd0b2215ec161850f077201340028221023a0e6a026c5910a76111422484c503ba035c07d848d0af601341e1850f0bba021c123851705520a7423a823d07020de41ac820f042200d4046c01d000d021e2c8853b088a077406b80fb0bba15ec161804d0502021c0008481011a030e061813b04a902360ee848d0b22143c1dc808c810f131424682c30786143c1dc8281010e09540bb820f03e62f8c23a408788921314246808708ea0e0409940d78b2214ec07c81dd0b22143c1dc83290be1021e2348115063a112406e404d8b22196c2c8853b050e01342c8850f03ba0ee404383030231021e2ee82470586164429d850f03ba0a0415a820506da0ee42468087023a045420f8386810f0ab41cd830700020014099404d8bba0b0c2c8853b0a1e013420b81dd0502129406b855905520a7415a82050422050c20b8086828712342558c24810f15641bf80871365035e0ee85dd0b2214ec28784a505860a0412a830f0982035a09ac4a3073e16a417e411f815a2f8a06bc48d07720464107817709c20004046c38908e20e6a026c5910a76177414081050bba164429d8251094a164429d843b088a112421481dd091a143c1dc84fb0a52158c07c857b026a04640f7820f040a08440a88405011a1db437187470d721c6c138804d057a02cc0a1408d8b5205bc344868b0d1e052c08f83eb011a1b1437d86f70dfe054c15f827101ae0b7c38e408d81661b3c3638699009a0eac0464151900a0544403876b0e861e1436d87130b520afc13882df05ae0142252c28106db041426285f084a30db42ee824704a207742c8850f077214ec2f8848d063a1124222843b0186033407c857b070e11d41ac839a880b1214241871a87370464181810f05590e1e246811d022a11c406e8011071103e607c865c86db07742c8850f077214ec194c4c509490c3e2c8853b061e177217dc439025e1582120c045054a0bd417d81aa847b08f412082b483e30a2c11881f1179908ce1bc8c35080903a61bc83c50a0603a2045c23306da022a074c67506520ec41cd408b870e30f2009c03d002603a4003407d811601f418344bb85420ad225cc03701260c5a240c01100260952196c591065a0774240850c81230014000809080d301140348006894f129c50f83e71579129e1f283e1143505460aa81510d411296082831102310a1e2248287020911ee4b0892307ce25f2112c225094a2d4a166ca4d14a20f8452440ef8aea03ba035c2cd00d510ce19d843288170cec20541038882040c0a0822688df0fdc1eb43fd88f6010c1fe8393078910d6021841287330fd418e423387ca08cc1cc426384c60b82201c49306390efe123822684870f84213417f848605fa1a1cac709d62b5211cc26504710b8616182e0833f067c11080fe85b30804188830308690b1e0f1818284c30a9c094c22905b208aa090c55b0802098202cc12902420b1c02c42bb808e11b415d42d984ee0cf41a284bb0041087610e829081a7005c06940338092104a016c033005a0efc1a14069808a0b64237835b055601a409341338266037217dc0a70452142401042f985e6100a159c2af05660b8c0d4426d87ea09b2162c2c9056904fe09f82f905f605860b08c5083b30b1415a82a103b10bf60a8848905fa01421d1c0030659053e0a783a3094e00aa201c4b902490eee1dd84028a0b0b0c17182b482ff05fc0bc4501878a14841d48404897f11c425f442d891606fc0dc8353085a0ad227fc3b507b913464a084d112b1137e5678a8704622ab2268c23112f9132631b816a895f149458a8b2107ce28c222ec45d06c108961128b3907ca28ea252c5a3168112861178a5c892f29542d78a5887ab0b14156830303a9032e24880ca832706440c982b486130c244ad8233123d0c26118822f124902461fb809081b70c2413e80da812302441ea4157800a0212048c15701210e6e0ab839a8573055c15c42bb82ae0aea1a8c15706a104be0ab812e85c3055c170449182ae1292073c15701cd104e0ab841286eb055c1ba41d382ae074a1fec15707f90ede0ab83b6839f055c0e741e982ae07a221ac157086901f60ab807c8917055c25042db82ae0b6a010c157004109ce0ab827283e7055c0f9404b82ae012a1d4c157075105c60ab8170863b055c18e42b582ae0ad2240c20b0901100e033840288f7010c281447986f20f14000832c88c7003c085420388ae11ac002836282bb16fc1014157909622340ae815709e6108443c4455838605da21ec2a7045510e61538294885f13ac31c440b87c6133a202c37906590ffe0ed81a887370ffc202831c83fb0e6c0fe40278506009a11cc18d0472102c0bc442d831a08e45ed417f82fe089a205c003044d0f7e21c834287bb083404f40ed859e03b21e7c5910a790f061dd838886ff12bc09242b780160ada134c0c9054a09a2170c27705c104be13b855d0b0e303a070c5910a3615ec256848b08e9) (ReplayFast.packedGroup 6 0x12c197406f89620e7202bc471028e04ac0a182ab05ee0d6c03f806f0245005600a83a900ad023e00a808e842f013c542406b808e029c035413982720a320a1c143028d01ae035800682870bdc1ad8143097d084e0e382b503d20e92106c379078a14842ba85190a19082e51983db005612ba01ec03d04160d7c1b1846506e9082e01e839502260dd422e41f387c6141c03b41ef86e2124c1bc846b03de001404441ef88d611bc22b81ef09660a32083c5eb020d075623181d50745062602180e90311069e1fe802a82e72fec03b411f801e1402047c08f00ae00541bd8065075214c2047c03d00ae2fdc032808f023d05be0b781e90b8904e608482ff05ce04e2041c083084a07ca097ca73025e05cc0de81a715f22c0427c8afd04662c442fb822f069a192c151852707b6082a0e4c409005505ce0b98a73037a2c2c27c8afd160e2c4420d8939138601040758079001e28b42058b02837b13c4539412f94e6084c09784f10bd104be106843d025e01044d341a794ea05ce53981c914e608341278a7702e60f0c2788b031272003c4e185e101d505ce1e1817309e217820b9c173034e0cec27889c31272085c0f3804106ce06a403c81af145a08bc18a41a789e22c020b9c2a7015610e42b08c1f030209940d38173056a06f4119424f89e22be2106c20d14e5085e4c88217127108f6097843c846713c42758b0c842f2f2c4e14211845e085a106c4f109f22bf2105c02b161d04be153812f0451080e1ed802a83ff08e40e7831a824f307c0934021831e0364010818283ab0d040ea411186c214741274089871a0e2c1fb83ef05720a32041c3af080501ce18c864a805f02244d14027815202942ab8111005e132c2628027088601cc29980828177086416a80ba83f70ecc1de847883f30fdc137804b065507de5f2852103ee1442089c393022502362aa808d067907de169827e83a7116413640e187ea038418e836103a600141ec41f384e60f4a094c0ab025107be21b839883bf005424341dd8afe0146028857883ab0cfc18e41d3895212c41ae41d187060cfc60041cb87ee00aa070c46101c106961be83730639015609680550641067e24b819f17260f945cc419f87c616220c8c18b031a0ad20c4c04306f208cc290833118660ff4207417f815610d2050c0a10c7213a430b417385260b2c0d3416f856a07a40208161812a0c5a0aac3e10669049e11e813e80d7000c00082a9034a051c238806b024d054e0c882c682a3011c0548412829f06f40d340098012121a0a5c2e30589050e169850b03fd04d60328393026903ee18180fa828302cc113413f83ee089c13282b4827714741b0837d063904d60028bf700ae019408fc56f087e044e1ca831c81ff2fdc1bd83d10aa903ee106831681f308bc058859c81df001404984b905ca0202071c0df01aa033c06440e188b20c7206ec3db0056089206bc53d0a8211040a040c785d6049201bc037035a07140f440c5802e028c0bf40c381c200aa05dc26b0175021e294808680b7016c0c440bf81520aea05ac2e3033d02ce13e8c2c8047029c01140a1869e10ba04dc3b107bd023616480ee811308bc4e64087859a0f941f38b6280c308440ef404d85e20b8c2bd402b809a00ac2ee85910a760a040434051896617ba01cc0fb096617c201ac57f095a15ea010c2e3004100ae2c8850d0bba0134165853b050213ec2948563020a0a1c2f6831309a61314214808d01ae037405a80a1070204ac0718089005600e401a811f02120c0c26181d504a6249c484812d123100e60b884c3117500ae071802b00c2054c01c809b017e0144251839f018a02cc35d40518e2201443fd40b382a6128c0628721090a02cc09f40bf8e32204c028c0c70b4e014204dc6b70e2a202440087f1075616a404d403984e202fc33381130071018607c83ab00c21b0c36e86df0db61b5c2d6809b89460bf2030c3ab02aa018437386e101fe1b62030c3ab03f2018405f402b81c600ac07c86cd0da61b3c36886cb02aa04d2044c20901360ad402182f3011102862ee85910a760a0402682cb0186134c26580a107120b9c0e9402b82a6038c09d82f900561f3c35787c90fa21df439585ad0912050a015c485016600ac35987db0f961dfc39685a902870b740a7402b8b5a050c35486ad0d4a0e8416e86b102a6128c015414383f609c41d6816082771a7c38587050e121c3409a8706816b17742c8853b0502023408284c50bde02d209ac3ad01ff128c0a840b58b22143402685dd0a2e14ec2f68281011a035c08284c509960b2c2bf80ff07020cf405a81d4823f1bcc378869d0dea1bdc37c84a3073e055406240ff8ab211d410e8c4081f31a6434986970d2a04d434d40dd8b220c4c2ee853b0bda0a1c14081050a1a03e42bf83550142156409d8291188102862ee804d0596164429d82810186052c0e8848100de095406680dd014204ea07cc08d0b2214ec2ee8281020a13142f7408d8b2214ec2ee8281020a131426984cb062617b4286804d0af603ec0b780f9011a0d540a18549071102362ee85910a760a04026850d0bda041426584c50af603ec189816f01f20a1c08f8303039606f4103820901fe00d42ac8247044211d45f283590119047e2ee85910a760a04026850d0bda041426584c50af603ec189816f01f20b2c15a82a1053a)) (q (ReplayFast.packedGroup 6 0x18c061806d025a0504027817100ce041c0f38333035e0cf40028451009e02041578431030a13bc5818b9b0836059c0eb84dc8103001418281e7066606bc19e828908a2045c08e829f0102155415a8bd50a1611cc12f8ac080cf079c002845106660cf40dd8067055e0c0421882e501260662033c1e706660cf408b811d0842019c2aa414180da04b40a08062825b04b403141c1809e2a620b8c4ef16cd05060278ac480db018c027806d155205042778b3e8283018c0368aa900060624277817080db13dc036411b89da2b9a036c063009e000c56281890381018e036806303ed01b6036811b0281033e02081e7062e13fc1ee80cf01a90506105806380c6042c00581f900460504085800b126907e60858063001601b400f812483ef008c105414189ee24a2036c03f00c601e403689308103079c06a8421076a0202047c28504f6060a036c063007e01e4277893480c711dc03180238082079c01180c90352114414d831704120ad413284730282060a031c477023601b45128477018601b403181f909ea2b32031c0eb0082079c19e8333011e018c22881f7053e06bc00e82b508e609740da8ab480db01b42778a2a83f32bcc036c47700da046e00f862080db11dc075804103ce06a40d78451019213bc0fc829f03ee0ad431081e7011e018c00e847304ba06d455d401f8082079c085833d08a20abc180830308620b9400f406383ce0ccc19e806300da108408d8554811f118c047420f8bb22d12105c6570571081e20d840a824b049449841df973a13dc59f41d5824a05c60e08aa2826b2d442768bb6824b13bc2798aa8813f0cec4b44081810213fc04f8257030501c613e819902e2096c1078070818f077c09a81d3018d033e2638124818301040f381a901920a8403482d107760c5a025c435026a012a03fc07f00b10116022823c81330dec03285550a96117c23381d50739023e02281e70192023c0608393013210840678521040d07e60618055015608dc0fc820a8123024411b8055018602ac0fc4091935208dc06180550156077c1544055951e13c41058091018608dc13489a91516001403480c903ce0a840d48317150e06bc19d8005063e0f0c168836500ce085c2dc8055131109a610580c3046e00cc543420b89de2a52103c1e7008207dc1494091950a0244278823701862a1c07fc03301fe012a048c4f1012107de064829f0082079c0d48311040e09a40c1409184162a1c11b80c3150a02440fb420b841626a211ec0a908da009428e839d09620f62105c23701860b3c0abc0410192079c1998451017e0abc180830308620b940cc81db0127024c21040c382ae2ca411e8157163e082c58d80c31646109c275828c847b055c10582a31635082e0ab8b2902ae030c58f8237009e0124591842712820f8c03c8a3482af030c166815683f308f44d441df80920d4c08581e701c60ccc17a8451062e0e4c1048063013e0da415a415782ae27240ab80c3046e07e40ef84e700920c7c4e7891100f2272c105842683f3055c27789d082af2a241678a93046e030c20d80e315160e3c19d8427074e0f8431a8a910c8e139c27783cb151a2a5422684b48187030c54740c78192079c15282c481872a1416781570185021609a805780ae00140f38333079a1144040808503b60e5416c80c70305055e4d48237025b074c09a8107800a079c06483cd0102055c08b82e50b61030e54282370186041c096804103bf13c44e3412d97fe13c449d410783f201245ff81df17de24f44a1841b1222246c48580c9025a0a2416a844d020e0f2a16ac0490a42139c49f41f980922ffc0ef8143126d030e542823705aa07e400780eb01850b5611b804917fe13bc4a240c38186271a169c39301310b3e2788a86859b013c544403987b20f5c01c81dd092a1052146cb2507b60f8414642cb825601fc023814708e20162061c4f513a100c6007802b065a030c193803107d907e64a284f51275044e021811306c5074e001800503121402048c3790122074c0fc40e186f2003c0e880e1066107de02481f703f6043a0fcc1f907890b160218333067a0f342a28316834b010c08981a506bd09fe5328a6900562982105c3e3041507a60f4827e858714d44fc42bf89e213ac5c241fd83fa0c9215ec97309de25b2154c2a90c4906560ca8c028577139c5b842b9857218ec2798bb0857313dc31d42ad83860cdc22a429d869e0a72154c4f1054713d4595429d89ea157a149c45107fd0a0e1328267027e0ad4167821c84eb06e415a823f052609d2129c4eb09e22822070c3ef01c1080618f825283df028c0f741f786f207da07dc20101f5036e14180da842701041094217842e171a09fcc1f027d09461bc851283a70ddc0e9408b87ca022a120c28904a206a2011c02304820ba417a429183622f52146c02b164d0a1e052807880d302a4034427f808206b2139c20312f908ce1ed823284e300fc5ff426f87b60f940158b8e84db13c4275897884d72ea42738bae84a70b3404383e316f909460d78bd4849f25b4273896a8187030c1ea8070848f24a45e5898a838b0d9c5fa4037838a12ec01b423d808208f2119c94d0056254201ac59105560bdc01a857b02121644026410d8af6123c08641ef848e0efc2c880d682470f8c1f08a56809711ac002800305a20d8c0f7837707a6) (q (ReplayFast.packedGroup 6 0x303c05d80eb01920a84109808f060e0074053803f01bb13c44ac40bb8116079c17b812f008203ac06482a104260a2405d807908e6097410d8be10c2a114c5f48113078d02ee0f3809101920a84109808f060e01040d481af0512007404380a7849a0f3a045c1e705ee04bc0208c0f012206a40d780c905122ffc5f78071010e031c2ff8be912b605f411a8a4a810f2f544b784f112f901c60f380c90542084c047804108a2164412f853d00e2060a005c01103ce018c0208c0f01d6106c04283050192083404580a7010e02ec19d840b02aa2944005895a8177079c0208c0f1561021e0f380c90542084c0478041181e2d945b4855312aa01e420880870846200a053c0630022021404580410192079c04881a9035e0a245ea809500da029c03c8a26814f018c008808b1265025602080c9060a0834560408b80820324182820d03ce03ac18382a108a202e42c8805d0039021600880810116021413584eb09e22f02042c063009e0214561408b8102004403181e70082303c06482a105120bdc228808b025e02340c9818304ba025415f80a385762dca04ac41b17c2114c0f0408d84da093a045c0630192079c17b8057010a03bc027896109ce257a040c063002201d60f380410352032415082f708a203ac035c075062d01760c980790306098c06b401180ba004454e405d802213cc56b405383c60582008c01100a6017407e804f03a62a6202ec11500a7004401880dd0c3900460298aa700a6018c008808d0102024421180fd0836042c021805d17d20f2c1e3844d154a24a4290800b094d017620d80430bfe19cc02e822d02d606bc03581e3050608ac045850507f608ec1408573044a104440388030a8e1e8a035c22d02d20614021806b183e060c05d828280bb106c0358043183e08a4113813f04ba078c18b820900c2022c2888365154a01741b58b3a811b0574008805300c62a9c04a841b0086023423180790b32028c05384e708162d5a04ac06b0086307c09381e3062e025404640bb83c60c5c04a892880a70044048803100a61872040cc1f024e00ac2c881ef0616040c29e821d02a601c4163405380c6014c07884f30102028e5778adf04862afa040c04301d2118c290837912660204512408b8a4215d41284081889a022a029c04300d6049c2c880b9034e186c10e80fb058d00460838aaf020e00440618a9d00a6028a033c1c90159014e0018067010213b40298189051613b402980bb09e6177a05dc22f04321854307814d179e13cc0b58bbb172a06c41f382ef1335020600180630236062408d80050b6602bc04085d309e62c1a033c0630006001403381890172164405d8081035e194a08dc4ed0b6d045e5b384f116c1041e08380fd0022041c0e080030312045628a8aa0820f1874008803101bb074c279804f157d00c6279811a802300c4008820f00620044051c64f09e62e82039cb7b09e22db201fcb6116ee2dd40aa833b16dd00c601886590062004459784f316e500c6326803080332e3c5c58019172100c60088a9b0022028c0618063007e04bc145803109b613cc20d8b8d01ba2eb403981b281bb00ac1ed81148063018c097828b1792037401884f313320a445d6403f81460044031803f020e037403c811309b613cc5c68115884e2e92089c3db0056048c1378a52820f09c406ec4f312d9028e008815c8033106c02e40118022006405140b78016255a051cb3109e62dea00cc10b0022030c05b80190016028a05cc02b0802101c049c1a508ca044a00cc019153a02e40048092818f0c240b540b980c6010c040c081036213cc4cd40818176020405c822f02d617fc2798601172a10cc5dd40bb8056186c2b7840d045a13140b585f10bfa11c4309821909e6176a05cc4f314b502de008804317fe028e4a4809389e625d2040c4f3176901de128811517c9019e276805389e62eda00cc4470269004600c80110216031c029800b0145014e03384f300a5019e5278b83040e2e1a029cb33166e081c51c4011818600640858063020e019c27d805300220024040807680a713ec021809300a6002c03bc9531296106c19d842709aa08ca029c0dd00ee05940b680b700a6264a05bc33b084e133c5238419045e084405d80b680a701dc0b28a3f16b208bc036841b0172014c0db40938102002c279897712fe0cec213815504e5020627d80430ac613cc040822f07c601b403b819d0709020652f8a670676109c0aa83db04fd01b611783e302e605aa033c0670012024a033c10b00da019c005808c80cf010c03180a7045e0f8c03b816517f605b42ce8211030a09740c182cb00ce2f64123406d821601b4005808080db13b4279806d014e081c5df410780322a642798abe819f13cc55a40c796ce13cc59640a78b9229042798a608033010c5ff823700c60064051c94709e6256200cc10b0032010c5ff8093034e1484226837901461694053894b123a25441f28390814f2d7c0458a46814713cc4be808b1245024e040808d929a139c4a7408189da13cc4bc406d978213cc5ae406780ce2c342768afc80cf13cc2738afa80c7018c56d84ef15ad018e3108063009e001403380a3014e030c03681e706a60cf419980c7062e11441118221035e082415a818308e6023c0c280cf07760c1c2aa808d089a14f40b385ff17d20f242cd819e80cf) (ReplayFast.packedGroup 6 0x26cc025805d80ba277427b8a1080bb13cc27789e28097013c024805c803f019400f804b00ce280c27889f280cf019c034802b07b615f419d8427064618ac32383c908a627f2034c2530585019e02b857d07c208c419d815509ca19041a589fc80af27ec2788a0c803f0194487805700ce007c50184f313ad007e027800900d200ac2c883db003e08b40358a0709e62762035c33b084e13244c381b113c101a6035806913b101ae27989c3141a16ac4c240698676277c0aa89e080cf26cc0248065121e013c02ec01900f2267202bc90f00ca017402b8a0309ce280202bc049009e006403c8057134501964d78015802a26b2031c0a90f51005600a805589e226e200ac015121e26c4007805500c6026402e406380aa017402a8143007b15dc4dc4015921e00f400a89b0807b26c44878537007a018c4e184f31381018e487800f0a6e0de419883db03a201dc2c1803d00c626144ee81b109ee0a2c0f884e3142228340e4802e80c7243c01e806189e626aa02ec05d141213b44ee405d80ba13cc4ed405d89da26aa02bc4e713410156023850080a711c425a812a809706f44e14015802a002201fc049068a0fec16482b2807b012408f4037808e0ada014c4ef09e225ca013c4e909ce260200fc53d01ae1104082828503060c0418881ec803b27a402789e4802b0014032837b002a0d8200cc04903e5004600c801f002100660088019004e002c02a8029006e0d3c0548003000a007432681e7035a071c150816f062e064c239809704f200b426285cb072e035200ec0110032009c005801d005100de00580a9014a001401b81cb0c9a079c0d681c703520a240b781af08e62f5412e81b5144d00de005801d815200140c381e7035a11440d482a10039009e01b802700220d3c00c803d01b9009e008834f003200dc013803d83ce01040d682a10352114400580eb00d201ac020807917fe2f2c0f381ad054201a401c831708b615d403083c10a19009e0088019006e01540f38041035a0a2403a803f004e13c426840378c9a0042014c93109e2004200fc4f115690066008861f09ea00460088019155a004400c801f00aa00a40f38041035a00fc0d48289035e2f5456740278162009a014c0110032113a00fc0110c420066005804300aa0064235804b086a0b442968363096a007c01480cf152d00a605282d106ca05441e184d700522a6455382310b862a7c1f381fc805308c42798abf144a29ec4c783e70291007e0218363072a079c19e83330542142c30c401980322aec2778ab48033002c00c80a9014a015402183c308ee079c19e833308a20a240d782af086206140b385fd0c26007c27780f90bbd007e10c822f1455006623b800b017e007a008c01900220154051815d0192079c0208240804f01040f3836f02d5004629480108033006456780118016010c008846b05a20d8c28e83950106132c09c401980320784005846b02a2012c21a804305a200a41b1851d072a020c26583f1071a0f4c0ee809b0876164c013853f0182095418081090581006605080118016055c0ea400b80c600440f380410192114417b8c0f0542002c0618019006e0c1c109808f007a00fc02e8b7f16f22df42a98067015e058a01fc0c90542084c0f3859100e2097c239403d8022079c01b80190016030c0318041181e06a40d780c90512074c01f807317aa2e8c2788bba806f0064008800b00c6079c0208c0f0352032415082f708a200744ab800b0022030c0f3804100c603240d48019035e0a241a18057007a06ec01b805317aa2eec5ea84e71771014e0f38041181e0bdc09080ac803b03bc02981da8033004400580c300c6079c0208c0f035206bc06482a105ee11440758081060a0c1c1098019011e007402e8b7f16f22df42a980b700cf2d8c57f8131040210440e6871680bb079c02081a9035e03241448bd515b100761448bff17de083406385fd0c2601cc5ea84a10431002e031801103ce010460781a9035e0324150828905ee0214109808f00160074027805d16d62c645ea8b9f014e02b202ec01d001600440f3808500820c140318c0f035206bc0648289041a00fc048805d170e13c45bb403f83ce018c0208c0f05ee019a00ec00b0022079c042830700c6010460781a9035e032414482f700320074048803f025e01745c48b6b16ee265c22981c480bb2f545d984f1178900fe0f38041181e00640d481af01920a240488ab917aa2e7c036898300f229aa00ec04101920c14106813c80330174038400b8022079c03180c905420214109808f0082303c14482f70836002c027801d025e00fc08b808708e602b412e80a704362f8430884530c5a0062043c1e7012201040d481af01920a24043807183ce03241508213011e029c038403f80c600440f382f7010a002c00e8041181e00fc05680af156a13c42f9403f80c6079c17b801d025e106c04880c90542084c02081a9035e0a24607803f08e602b412e81c904362f843078453179e137c0b5403f83ce024402081a9035e03241448087039201c200ec04f03ce018c0208c0f03a62aac04881e70082018c0d481af01920a2460782f7015a02e45ea80948017106c008808503ce018c0208c0f0016022c05d801d156a0174278803e80bb079c02080c9054211442c8805c803b018c00880850836002c04581e70082)))) (q (q (ReplayFast.packedGroup 5 0xb406880cd0ad20f5a002c065047200140268125001a017c27e817904ce015c010822b052a007a026c005031e0492002c065047203140028067031603d40348c23183e02cc12280ab03a60fec0808423082202742ca844b01260132034c18b039e06442cb83fa80cf019400280c5047203d403381cf03fe0d5c0ba81770202027411f8003056a108c208844b009a0b1c10e859501250136026892880cf019460f80ab03a60ce40f58037009b13cc48b4005818a08e4009800d031e036402f8339183e01340ac80050a1601ec1af40658c9a113a02fc239039e036202ec969013e090c19a820312dd008e0058011001202ac011400f801e062200ec0ff0039010e02181a508b204ea02ac1c309160d14199804901ca186c102824b0a0901460068051039e05ec02a403d837e00f2028c1970531007602482d108d61474088857f003a01441e9404580920aac2388498804b0124022846d068e01fc012405b89a603da02cc92112c6149c4b2405786f20054198830d00b5015615a81cf0329007e00f804f0c8900de01b8a9880970de416d40038002000c209401981e602942658018804f009c4bd84ef12f1011e00b824901b605e201fc41d02320fb426680ed093500f60ec81e8806300c408a4037809e2a7201ac10d0b0100ce11c8274805f017c004401180220022005c00b00110076249808880330fcc0994009806600740048019005e26c412989ab015600d2017c0ab005d00d621c82a7050606040a74033806a26e200cc055136226cc00c819b0066017200cc033003200d450789dd0092106c027891700f2268c2058a06806b13bc4df40338012006400e804f005f09844d54019803226ba00fc1df09e613bc5a14019803e00644878049023e14da00acbe503f601da004c091135a002400a80668013005402e80150012243c0248287008a00f4182803f035e011431389bf09de0a3c01784e2802b26b400a801980aa26c200ac015001226bc00c801f9356007627989b8803311ac2aa836501be012428e806f07a60f6c192862f0066159c1a64009803200244f884ef13d9002600a8019003a007c48789ed00d604ac0a38471075e087c0044019803e0194487803500ce006450184ef1409006602e80370032269427789a2806b26cc032890f003e011c2c28065121e007c023835b035e01a401a805704620f84264833b0af9011e023812b028e11c428e839d096e002402789b2801300dc023800900b1007e0328015121e007c4f689e9003a012c27989d2809727b4025806b89e2279a025c04900f2267c4f7841b081627aa00fc065121e007c0258067853a157c27789f88097) (ReplayFast.packedGroup 4 0x12400a8914801f06e400f8350800f06e4245800703b20d42003c0490036001c216800f026e0854056400f81ce0072000c011000a06e4000800f003e0eda007c011031a00040028013003206e404681c3092201f41ad81ab02ea0d5c023824b07f615d401c800f09e225744b8805d12cd003e23d800e80030014008801300320004010818d08aa0232010c0050022004c00c81b9003e00842a1808c804300140dc81e5056a11f4046401f852e12ea00cc015007600bc006818f08aa06e406c847f0342068c15a818305da00d40698020802b056c073802e8027004400280410372079c06480e70352070c01e808d08e60b8424f4011800a0026004804100160bec008400580620194002800b001211dc0bf8010801f25fc4b08977084e25d2002c065000a003c49884f31251003e009800d031e11fc06c8179003203841bc800f002a0cc426c853901a100660c7800d01b2004c00c805103ea034c00f802103d6060c1758349072a010c1f8802b08ed007e0c780d3001a07d406c80130042042c00f8053015900860ac84d900b602f200cc18f001a03640bc847f002611dc00c802d09e6008401b810a805b00840858abf009e2b5a010c15f00c22bbc56f8abf04862b5a00cc15108d6006412c8039005e09dc23980b50a5e0fa200cc019014a)) (q (ReplayFast.packedGroup 3 0x2400280490002001c0078011031e11fc006815b00c600bc0648431055d00460008026801f001c00480050092000424880cb0386005c1998345004a0b8c15782c90936143c1b9810e80130014094829b0066001e01180048007000401482bd09ea2602000c00500120014000800f031a08e40dc8049000e115415681c30096000c006801703ce0d140ba8055051208b41fd85831256004410c89128023001430a860f0c022fa40a280590562178c4924007800e0014000849d001d001e0028001001e06341808049000e00440f38045030609dc0718317093e0b4a008c0050002012400a801109ce245a008c0050002) (q (ReplayFast.packedGroup 1 0x1e00380050092000400580090022063c0ad800d02f200bc13b81e7030500260dc81c306660d14004814b031a05d4125803e8013070c1fc849a800f) (ReplayFast.packedGroup 0 0x1c00280230002070c06c80028003001c00080a0800f001400380e70045))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19846 : (runProg 6 (evenMask 217) (s19846,get4 s19846 0) p19846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h53 h57 h75 h83 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u35 (R u3 (R u1 Z92 1) 3) 35)
  have u7 := (R u35 (R u3 (R u1 Z101 1) 3) 35)
  have u11 := (R u35 (R u3 (R u1 Z103 1) 3) 35)
  have u19 := (R u35 (R u3 (R u1 Z104 1) 3) 35)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u83 Z2605 83) 113) 115)
  have u119 := (R u115 (R u113 (R u83 Z2614 83) 113) 115)
  have u123 := (R u115 (R u113 (R u83 Z2616 83) 113) 115)
  have good : Claims4 f s19846 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5839,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1232 96),(R Z7153 u7 7),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2178,Z3496⟩,⟨⟨(R Z347 u67 67),(R (R Z6262 u11 11) u75 75),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1452 96),(R (R Z7306 u11 11) u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2352 48),Z3868⟩,⟨⟨Z622,(R Z6692 u119 119),Z622,Z622⟩,⟨(R u96 Z1644 96),(R Z7440 u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2748,Z5137⟩,⟨⟨(R u115 (R u83 Z980 83) 115),(R (R Z6880 u4 4) u119 119),(R u115 (R u83 Z980 83) 115),(R u115 (R u83 Z980 83) 115)⟩,⟨Z1960,(R Z7718 u116 116),Z1960,Z1960⟩,(R (R Z3157 u117 117) u121 121),Z5561⟩⟩,⟨⟨⟨Z182,Z5870,Z182,Z182⟩,⟨Z1286,(R (R (R Z7182 u11 11) u75 75) u116 116),Z1286,Z1286⟩,(R (R Z2238 u75 75) u123 123),Z3613⟩,⟨⟨(R u65 Z437 65),Z6320,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1507,(R (R Z7338 u11 11) u75 75),Z1507,Z1507⟩,(R u48 Z2405 48),Z4761⟩,⟨⟨Z666,(R Z6754 u4 4),Z666,Z666⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7549,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2866,Z5188⟩,⟨⟨Z1071,(R Z7048 u7 7),Z1071,Z1071⟩,⟨(R u48 Z2038 48),(R Z7799 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3222,Z5681⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6056,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1340,Z7233,Z1340,Z1340⟩,(R u112 Z2280 112),Z3697⟩,⟨⟨Z491,Z6464,Z491,Z491⟩,⟨(R u32 Z1535 32),(R (R Z7359 u11 11) u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2469 48),Z4903⟩,⟨⟨(R Z747 u11 11),(R (R Z6802 u4 4) u119 119),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1859,Z7649,Z1859,Z1859⟩,(R (R Z2997 u114 114) u121 121),Z5389⟩,⟨⟨Z1127,(R Z7070 u7 7),Z1127,Z1127⟩,⟨(R u112 Z2076 112),(R (R Z7844 u119 119) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3335,Z5752⟩⟩,⟨⟨⟨Z283,(R (R Z6172 u11 11) u75 75),Z283,Z283⟩,⟨(R (R Z1381 u11 11) u19 19),(R Z7283 u119 119),(R (R Z1381 u11 11) u19 19),(R (R Z1381 u11 11) u19 19)⟩,Z2332,Z3827⟩,⟨⟨Z509,Z6604,Z509,Z509⟩,⟨(R u96 Z1599 96),(R (R (R Z7385 u11 11) u75 75) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2646,Z5043⟩,⟨⟨Z894,(R (R Z6844 u4 4) u119 119),Z894,Z894⟩,⟨(R (R Z1922 u97 97) u117 117),Z7689,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R (R Z3103 u116 116) u123 123),Z5464⟩,⟨⟨Z1177,(R (R Z7116 u7 7) u123 123),Z1177,Z1177⟩,Z2144,Z3433,Z5788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5848,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1241 96),(R (R Z7163 u7 7) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2182,Z3515⟩,⟨⟨(R Z352 u67 67),(R (R Z6274 u11 11) u75 75),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1466,(R (R Z7313 u11 11) u75 75),Z1466,Z1466⟩,(R u48 Z2364 48),Z3876⟩,⟨⟨Z645,(R (R (R Z6715 u4 4) u11 11) u75 75),Z645,Z645⟩,⟨(R u96 Z1648 96),(R Z7474 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2774,Z5151⟩,⟨⟨(R Z1015 u4 4),(R (R Z6918 u11 11) u75 75),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1972,(R Z7730 u123 123),Z1972,Z1972⟩,Z3180,Z5574⟩⟩,⟨⟨⟨Z186,Z5942,Z186,Z186⟩,⟨(R (R Z1305 u81 81) u121 121),(R (R (R Z7186 u11 11) u75 75) u123 123),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,Z2242,Z3632⟩,⟨⟨(R u65 Z450 65),Z6340,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1511,(R (R Z7342 u11 11) u75 75),Z1511,Z1511⟩,(R u112 Z2428 112),Z4816⟩,⟨⟨Z670,(R (R (R Z6767 u4 4) u11 11) u75 75),Z670,Z670⟩,⟨Z1753,(R (R Z7562 u119 119) u123 123),Z1753,Z1753⟩,Z2946,Z5267⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R (R (R Z7054 u7 7) u11 11) u75 75),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u48 Z2047 48),(R Z7810 u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5697⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6100,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1347,Z7238,Z1347,Z1347⟩,(R u112 Z2287 112),Z3704⟩,⟨⟨Z497,(R Z6480 u119 119),Z497,Z497⟩,⟨(R u96 Z1549 96),(R (R (R Z7371 u11 11) u75 75) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2475 112),Z5001⟩,⟨⟨(R Z773 u75 75),(R Z6822 u4 4),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z7663 u119 119),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,Z3009,Z5407⟩,⟨⟨Z1131,(R Z7088 u7 7),Z1131,Z1131⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3380,Z5761⟩⟩,⟨⟨⟨Z290,(R Z6212 u116 116),Z290,Z290⟩,⟨(R (R Z1409 u75 75) u123 123),(R Z7289 u119 119),(R (R Z1409 u75 75) u123 123),(R (R Z1409 u75 75) u123 123)⟩,Z2337,Z3842⟩,⟨⟨(R (R Z587 u4 4) u11 11),(R Z6632 u116 116),(R (R Z587 u4 4) u11 11),(R (R Z587 u4 4) u11 11)⟩,⟨(R u96 Z1603 96),(R (R Z7389 u11 11) u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u53 (R u49 Z2686 49) 53),Z5053⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6857 u4 4) u116 116),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1934,Z7694,Z1934,Z1934⟩,Z3109,Z5484⟩,⟨⟨Z1188,(R Z7121 u7 7),Z1188,Z1188⟩,Z2158,Z3439,Z5810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5857,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1247 96),(R (R Z7169 u7 7) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2186,Z3555⟩,⟨⟨(R Z379 u4 4),(R (R Z6282 u11 11) u75 75),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1486,(R (R Z7317 u11 11) u75 75),Z1486,Z1486⟩,(R u112 Z2378 112),Z3881⟩,⟨⟨Z652,(R (R Z6734 u4 4) u7 7),Z652,Z652⟩,⟨(R u96 Z1652 96),(R (R Z7484 u119 119) u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2783 u114 114) u117 117),Z5168⟩,⟨⟨(R u83 Z1021 83),(R Z6942 u119 119),(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u35 Z1989 35),(R Z7746 u123 123),(R u35 Z1989 35),(R u35 Z1989 35)⟩,Z3189,Z5597⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z5992 u4 4),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1316,Z7208,Z1316,Z1316⟩,(R u48 Z2255 48),Z3642⟩,⟨⟨Z471,(R Z6380 u116 116),Z471,Z471⟩,⟨Z1516,(R (R (R Z7347 u11 11) u75 75) u116 116),Z1516,Z1516⟩,(R u112 Z2432 112),Z4862⟩,⟨⟨Z694,(R (R (R (R Z6775 u4 4) u11 11) u75 75) u119 119),Z694,Z694⟩,⟨(R (R Z1763 u97 97) u114 114),Z7636,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,Z2965,Z5292⟩,⟨⟨Z1101,(R (R (R Z7060 u7 7) u11 11) u75 75),Z1101,Z1101⟩,⟨(R u112 Z2061 112),(R Z7814 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5707⟩⟩,⟨⟨⟨Z263,(R Z6124 u7 7),Z263,Z263⟩,⟨Z1352,Z7245,Z1352,Z1352⟩,Z2312,Z3756⟩,⟨⟨Z501,Z6502,Z501,Z501⟩,⟨(R u96 Z1559 96),(R (R (R Z7375 u11 11) u75 75) u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2480 112),Z5017⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6826 u4 4),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u53 Z1874 53),(R Z7669 u119 119),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3052,Z5420⟩,⟨⟨Z1140,(R Z7094 u7 7),Z1140,Z1140⟩,Z2116,Z3395,Z5772⟩⟩,⟨⟨⟨Z294,Z6232,Z294,Z294⟩,⟨(R u32 Z1430 32),(R (R Z7296 u11 11) u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2341,Z3854⟩,⟨⟨Z605,Z6652,Z605,Z605⟩,⟨(R u96 Z1607 96),(R (R (R (R Z7393 u11 11) u75 75) u119 119) u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u53 (R u49 Z2693 49) 53),Z5078⟩,⟨⟨Z923,(R (R Z6861 u4 4) u123 123),Z923,Z923⟩,⟨Z1951,Z7707,Z1951,Z1951⟩,(R u53 Z3125 53),Z5505⟩,⟨⟨(R u32 Z1210 32),(R Z7127 u7 7),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2165,Z3454,Z5819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7177 u11 11) u75 75),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u35 Z2191 35),Z3564⟩,⟨⟨Z401,(R (R Z6292 u11 11) u75 75),Z401,Z401⟩,⟨Z1502,(R (R Z7333 u11 11) u75 75),Z1502,Z1502⟩,(R u112 Z2388 112),Z4745⟩,⟨⟨Z659,(R (R (R Z6748 u4 4) u11 11) u75 75),Z659,Z659⟩,⟨(R u96 Z1656 96),(R Z7529 u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2795,Z5179⟩,⟨⟨(R Z1041 u116 116),(R Z7012 u119 119),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z2025 u99 99),Z7760,(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3207,Z5651⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6024 u4 4) u123 123),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1335,Z7227,Z1335,Z1335⟩,(R u112 Z2273 112),Z3656⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6398,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),(R (R (R Z7351 u11 11) u75 75) u123 123),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2437 112),Z4892⟩,⟨⟨Z719,(R (R Z6789 u4 4) u119 119),Z719,Z719⟩,⟨(R u35 Z1819 35),Z7645,(R u35 Z1819 35),(R u35 Z1819 35)⟩,Z2991,Z5312⟩,⟨⟨Z1122,(R (R (R (R Z7064 u7 7) u11 11) u75 75) u119 119),Z1122,Z1122⟩,⟨(R u112 Z2070 112),Z7824,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3326,Z5732⟩⟩,⟨⟨⟨Z276,(R Z6152 u7 7),Z276,Z276⟩,⟨Z1356,Z7273,Z1356,Z1356⟩,Z2326,Z3761⟩,⟨⟨Z505,Z6532,Z505,Z505⟩,⟨(R u32 Z1577 32),(R (R Z7380 u11 11) u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2484 112),Z5032⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6835 u4 4) u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1906,(R (R Z7676 u116 116) u123 123),Z1906,Z1906⟩,Z3078,Z5456⟩,⟨⟨Z1145,(R (R Z7112 u7 7) u116 116),Z1145,Z1145⟩,(R (R Z2135 u97 97) u121 121),Z3417,Z5783⟩⟩,⟨⟨⟨Z299,(R (R Z6246 u11 11) u75 75),Z299,Z299⟩,⟨(R u96 Z1445 96),(R (R Z7302 u11 11) u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2345,Z3861⟩,⟨⟨(R Z616 u75 75),(R (R Z6668 u116 116) u123 123),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1638 32),(R Z7407 u119 119),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u53 (R u49 Z2700 49) 53),Z5086⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R Z6874 u4 4) u119 119),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1956,(R Z7712 u116 116),Z1956,Z1956⟩,(R (R Z3152 u117 117) u121 121),Z5529⟩,⟨⟨(R u32 Z1218 32),(R (R Z7148 u7 7) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2171,Z3488,Z5831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1235 96),(R (R Z7154 u7 7) u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2179,Z3509⟩,⟨⟨(R Z348 u67 67),(R (R Z6264 u11 11) u75 75),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1456 96),(R (R Z7308 u11 11) u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2360 48),Z3873⟩,⟨⟨Z628,(R (R Z6696 u119 119) u123 123),Z628,Z628⟩,⟨(R u96 Z1645 96),(R Z7449 u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2749,Z5147⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),(R (R Z6881 u4 4) u123 123),(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z1962,(R (R Z7719 u116 116) u119 119),Z1962,Z1962⟩,Z3158,Z5564⟩⟩,⟨⟨⟨Z183,Z5871,Z183,Z183⟩,⟨Z1292,(R (R Z7183 u11 11) u75 75),Z1292,Z1292⟩,(R (R (R Z2239 u75 75) u99 99) u123 123),Z3615⟩,⟨⟨(R u65 Z440 65),Z6324,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1508,(R (R (R Z7339 u11 11) u75 75) u119 119),Z1508,Z1508⟩,(R u48 Z2406 48),Z4767⟩,⟨⟨Z667,(R (R Z6760 u4 4) u119 119),Z667,Z667⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7553 u116 116) u119 119),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R (R Z2887 u116 116) u119 119),Z5189⟩,⟨⟨Z1076,(R (R Z7049 u7 7) u119 119),Z1076,Z1076⟩,⟨(R u48 Z2039 48),Z7800,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3260 u123 123),Z5687⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6080 u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,(R Z7234 u119 119),Z1341,Z1341⟩,(R u112 Z2281 112),Z3699⟩,⟨⟨Z492,Z6468,Z492,Z492⟩,⟨(R u96 Z1546 96),(R (R (R Z7360 u11 11) u75 75) u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2471 48),Z4914⟩,⟨⟨(R Z748 u7 7),(R (R Z6804 u4 4) u123 123),(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R (R Z1865 u99 99) u116 116),Z7651,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R Z2998 u114 114),Z5397⟩,⟨⟨Z1128,(R (R Z7078 u7 7) u119 119),Z1128,Z1128⟩,⟨Z2083,(R Z7845 u119 119),Z2083,Z2083⟩,Z3337,Z5757⟩⟩,⟨⟨⟨Z285,Z6196,Z285,Z285⟩,⟨(R (R Z1385 u11 11) u19 19),Z7284,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,Z2333,Z3828⟩,⟨⟨Z510,(R Z6608 u116 116),Z510,Z510⟩,⟨(R u96 Z1600 96),(R (R (R (R Z7386 u11 11) u75 75) u116 116) u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2647,Z5045⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z6845 u4 4),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1923 u97 97) u117 117),Z7690,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3105,Z5473⟩,⟨⟨(R u83 Z1180 83),(R Z7117 u7 7),(R u83 Z1180 83),(R u83 Z1180 83)⟩,Z2145,Z3434,Z5792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5849,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1242 96),(R Z7166 u7 7),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2183,Z3528⟩,⟨⟨Z353,(R (R Z6276 u11 11) u75 75),Z353,Z353⟩,⟨Z1483,(R (R (R Z7314 u11 11) u75 75) u116 116),Z1483,Z1483⟩,(R u112 Z2375 112),Z3877⟩,⟨⟨Z647,(R Z6717 u4 4),Z647,Z647⟩,⟨(R u96 Z1649 96),(R (R Z7475 u116 116) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2780,Z5153⟩,⟨⟨(R u83 Z1016 83),(R (R Z6920 u11 11) u75 75),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1974,(R Z7742 u116 116),Z1974,Z1974⟩,Z3181,Z5576⟩⟩,⟨⟨⟨Z187,(R Z5956 u4 4),Z187,Z187⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z7187 u11 11) u75 75),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,(R u48 Z2243 48),Z3637⟩,⟨⟨(R u65 Z452 65),(R Z6344 u123 123),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1512,(R (R Z7343 u11 11) u75 75),Z1512,Z1512⟩,(R u112 Z2429 112),Z4848⟩,⟨⟨Z671,(R (R (R Z6772 u4 4) u11 11) u75 75),Z671,Z671⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7563 u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2958,Z5270⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R (R (R Z7056 u7 7) u11 11) u75 75),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u48 Z2048 48),Z7811,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5701⟩⟩,⟨⟨⟨Z247,(R (R (R Z6106 u7 7) u11 11) u75 75),Z247,Z247⟩,⟨Z1348,Z7240,Z1348,Z1348⟩,Z2292,Z3706⟩,⟨⟨Z498,Z6484,Z498,Z498⟩,⟨(R u96 Z1556 96),(R (R Z7372 u11 11) u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2477 112),Z5013⟩,⟨⟨Z774,(R (R Z6823 u4 4) u116 116),Z774,Z774⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z7665 u123 123),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,Z3018,Z5414⟩,⟨⟨Z1134,(R (R Z7089 u7 7) u116 116),Z1134,Z1134⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3392,Z5764⟩⟩,⟨⟨⟨Z291,(R Z6220 u119 119),Z291,Z291⟩,⟨(R u32 Z1419 32),(R Z7290 u123 123),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2338,Z3848⟩,⟨⟨(R Z588 u11 11),Z6636,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1604 96),(R (R (R Z7390 u11 11) u75 75) u123 123),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u53 (R u49 Z2687 49) 53),Z5055⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6858 u4 4),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1943,(R Z7695 u123 123),Z1943,Z1943⟩,(R u53 Z3114 53),Z5488⟩,⟨⟨(R u83 Z1191 83),(R (R Z7122 u7 7) u116 116),(R u83 Z1191 83),(R u83 Z1191 83)⟩,Z2159,Z3445,Z5813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,(R (R Z7173 u11 11) u75 75),Z1254,Z1254⟩,Z2187,Z3559⟩,⟨⟨Z380,(R (R Z6284 u11 11) u75 75),Z380,Z380⟩,⟨Z1497,(R (R (R Z7318 u11 11) u75 75) u123 123),Z1497,Z1497⟩,(R u112 Z2385 112),Z4733⟩,⟨⟨Z653,(R (R Z6737 u4 4) u7 7),Z653,Z653⟩,⟨(R u96 Z1653 96),(R Z7485 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2785 u114 114) u117 117),Z5172⟩,⟨⟨(R u83 Z1023 83),(R Z6976 u116 116),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z2007,Z7749,Z2007,Z2007⟩,Z3191,Z5624⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z6008 u4 4) u116 116),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1327,Z7210,Z1327,Z1327⟩,(R u48 Z2259 48),Z3644⟩,⟨⟨Z472,Z6384,Z472,Z472⟩,⟨Z1517,(R (R Z7348 u11 11) u75 75),Z1517,Z1517⟩,(R u112 Z2433 112),Z4864⟩,⟨⟨Z695,(R (R (R Z6776 u4 4) u11 11) u75 75),Z695,Z695⟩,⟨(R u35 (R u3 Z1774 3) 35),(R Z7637 u116 116),(R u35 (R u3 Z1774 3) 35),(R u35 (R u3 Z1774 3) 35)⟩,(R (R Z2970 u50 50) u57 57),Z5306⟩,⟨⟨Z1105,(R (R (R Z7061 u7 7) u11 11) u75 75),Z1105,Z1105⟩,⟨(R u112 Z2064 112),(R Z7815 u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5724⟩⟩,⟨⟨⟨Z267,(R Z6140 u7 7),Z267,Z267⟩,⟨Z1353,Z7249,Z1353,Z1353⟩,Z2313,Z3758⟩,⟨⟨Z502,(R Z6512 u116 116),Z502,Z502⟩,⟨(R u96 Z1560 96),(R (R Z7376 u11 11) u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2481 112),Z5019⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6827 u4 4) u123 123),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u53 Z1879 53),Z7670,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3054,Z5427⟩,⟨⟨Z1141,(R Z7107 u7 7),Z1141,Z1141⟩,(R (R Z2130 u97 97) u121 121),Z3397,Z5775⟩⟩,⟨⟨⟨Z295,(R (R Z6234 u11 11) u75 75),Z295,Z295⟩,⟨(R u32 Z1431 32),(R (R Z7299 u11 11) u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2342,Z3856⟩,⟨⟨Z606,(R Z6656 u116 116),Z606,Z606⟩,⟨(R u96 Z1608 96),(R (R (R Z7394 u11 11) u75 75) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u53 (R u49 Z2694 49) 53),Z5080⟩,⟨⟨Z926,(R Z6862 u4 4),Z926,Z926⟩,⟨Z1953,(R Z7708 u119 119),Z1953,Z1953⟩,Z3135,Z5507⟩,⟨⟨(R u32 Z1212 32),(R Z7145 u7 7),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2166,Z3455,Z5825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5865,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7178 u11 11) u75 75),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u35 Z2203 35),Z3566⟩,⟨⟨Z403,Z6304,Z403,Z403⟩,⟨Z1503,(R (R Z7335 u11 11) u75 75),Z1503,Z1503⟩,(R u112 Z2389 112),Z4749⟩,⟨⟨Z660,(R Z6750 u4 4),Z660,Z660⟩,⟨(R u96 Z1657 96),(R Z7542 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2796,Z5181⟩,⟨⟨Z1042,(R Z7018 u119 119),Z1042,Z1042⟩,⟨(R Z2027 u119 119),(R (R Z7764 u119 119) u123 123),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3208,Z5652⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6032 u7 7),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1336,Z7228,Z1336,Z1336⟩,(R u112 Z2274 112),Z3660⟩,⟨⟨Z486,Z6400,Z486,Z486⟩,⟨(R u32 Z1532 32),(R (R Z7352 u11 11) u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2457 48),Z4899⟩,⟨⟨Z720,(R Z6798 u4 4),Z720,Z720⟩,⟨(R u35 Z1821 35),(R Z7646 u116 116),(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R (R Z2993 u114 114) u121 121),Z5334⟩,⟨⟨Z1124,(R (R (R Z7065 u7 7) u11 11) u75 75),Z1124,Z1124⟩,⟨(R u112 Z2071 112),(R Z7827 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3328,Z5746⟩⟩,⟨⟨⟨Z277,(R (R Z6156 u7 7) u119 119),Z277,Z277⟩,⟨Z1359,(R Z7274 u119 119),Z1359,Z1359⟩,Z2327,Z3763⟩,⟨⟨Z506,(R Z6548 u116 116),Z506,Z506⟩,⟨(R u32 Z1578 32),(R (R Z7382 u11 11) u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2485 112),Z5036⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6836 u4 4),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1912,(R Z7678 u119 119),Z1912,Z1912⟩,Z3094,Z5459⟩,⟨⟨Z1147,(R Z7113 u7 7),Z1147,Z1147⟩,Z2136,Z3418,Z5784⟩⟩,⟨⟨⟨Z336,(R (R Z6250 u11 11) u75 75),Z336,Z336⟩,⟨(R u96 Z1446 96),(R (R (R Z7303 u11 11) u75 75) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2348,Z3862⟩,⟨⟨Z617,(R Z6672 u116 116),Z617,Z617⟩,⟨(R u32 Z1640 32),Z7429,(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2734,Z5096⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6877 u4 4),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1957,(R Z7714 u119 119),Z1957,Z1957⟩,(R (R Z3153 u117 117) u121 121),Z5531⟩,⟨⟨(R u32 Z1219 32),(R Z7149 u7 7),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2172,Z3489,Z5833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1236 96),(R Z7157 u7 7),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2180,Z3510⟩,⟨⟨(R Z349 u67 67),(R (R Z6268 u11 11) u75 75),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1457 96),(R (R Z7310 u11 11) u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2361 48),Z3874⟩,⟨⟨Z634,(R Z6700 u119 119),Z634,Z634⟩,⟨(R u96 Z1646 96),Z7467,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2750,Z5149⟩,⟨⟨Z989,(R (R Z6897 u7 7) u119 119),Z989,Z989⟩,⟨Z1969,(R Z7723 u119 119),Z1969,Z1969⟩,Z3163,Z5566⟩⟩,⟨⟨⟨Z184,Z5872,Z184,Z184⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R (R Z7184 u11 11) u75 75) u119 119),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R (R (R Z2240 u75 75) u99 99) u123 123),Z3619⟩,⟨⟨(R u65 Z441 65),(R Z6328 u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1509,(R (R Z7340 u11 11) u75 75),Z1509,Z1509⟩,(R u48 Z2408 48),Z4774⟩,⟨⟨Z668,(R Z6761 u4 4),Z668,Z668⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7557 u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z2888 u116 116) u119 119),Z5191⟩,⟨⟨Z1082,(R Z7052 u7 7),Z1082,Z1082⟩,⟨(R u48 Z2044 48),(R (R Z7804 u116 116) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3262 u119 119) u123 123),Z5692⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6084,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1342,Z7235,Z1342,Z1342⟩,(R u112 Z2285 112),Z3701⟩,⟨⟨Z495,(R Z6472 u116 116),Z495,Z495⟩,⟨(R u96 Z1547 96),(R (R Z7361 u11 11) u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2473 112),Z4915⟩,⟨⟨(R (R Z749 u7 7) u11 11),(R Z6805 u4 4),(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨(R Z1866 u99 99),Z7660,(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z3005,Z5404⟩,⟨⟨Z1129,(R Z7081 u7 7),Z1129,Z1129⟩,⟨Z2084,(R (R Z7849 u119 119) u123 123),Z2084,Z2084⟩,Z3339,Z5759⟩⟩,⟨⟨⟨Z287,Z6208,Z287,Z287⟩,⟨(R u83 Z1388 83),(R Z7287 u119 119),(R u83 Z1388 83),(R u83 Z1388 83)⟩,Z2335,Z3830⟩,⟨⟨Z511,(R Z6616 u119 119),Z511,Z511⟩,⟨(R u96 Z1601 96),(R (R (R Z7387 u11 11) u75 75) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2648,Z5046⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6846 u4 4) u123 123),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1924,(R Z7691 u116 116),Z1924,Z1924⟩,(R u53 Z3107 53),Z5477⟩,⟨⟨(R u83 Z1185 83),(R Z7118 u7 7),(R u83 Z1185 83),(R u83 Z1185 83)⟩,Z2146,Z3436,Z5794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5852,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1244 96),(R (R Z7167 u7 7) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2184,Z3540⟩,⟨⟨(R Z377 u7 7),(R (R (R Z6278 u11 11) u75 75) u119 119),(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1484,(R (R Z7315 u11 11) u75 75),Z1484,Z1484⟩,(R u112 Z2376 112),Z3878⟩,⟨⟨Z650,(R Z6719 u4 4),Z650,Z650⟩,⟨(R u96 Z1650 96),(R Z7479 u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2781 u114 114) u117 117),Z5155⟩,⟨⟨(R u83 Z1017 83),(R (R (R Z6926 u11 11) u75 75) u116 116),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1976,(R Z7744 u119 119),Z1976,Z1976⟩,Z3182,Z5582⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z5960 u4 4) u7 7),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1307,(R Z7198 u119 119),Z1307,Z1307⟩,(R u48 Z2248 48),Z3639⟩,⟨⟨(R Z455 u75 75),Z6348,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1513,(R (R Z7345 u11 11) u75 75),Z1513,Z1513⟩,(R u112 Z2430 112),Z4860⟩,⟨⟨Z676,(R (R (R (R Z6773 u4 4) u11 11) u75 75) u116 116),Z676,Z676⟩,⟨(R (R Z1761 u97 97) u114 114),Z7633,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,Z2959,Z5273⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R (R (R Z7057 u7 7) u11 11) u75 75),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u48 Z2050 48),(R Z7812 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5704⟩⟩,⟨⟨⟨Z261,(R (R (R Z6108 u7 7) u11 11) u75 75),Z261,Z261⟩,⟨Z1349,Z7241,Z1349,Z1349⟩,Z2295,Z3708⟩,⟨⟨Z499,(R Z6488 u123 123),Z499,Z499⟩,⟨(R u96 Z1557 96),(R (R (R Z7373 u11 11) u75 75) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2478 112),Z5014⟩,⟨⟨(R Z775 u75 75),(R Z6824 u4 4),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1870 u116 116),Z7666,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R Z3020 u51 51) u57 57),Z5416⟩,⟨⟨Z1137,(R (R Z7091 u7 7) u119 119),Z1137,Z1137⟩,Z2110,Z3393,Z5767⟩⟩,⟨⟨⟨Z292,Z6224,Z292,Z292⟩,⟨(R u32 Z1420 32),(R (R Z7293 u11 11) u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2339,Z3849⟩,⟨⟨(R (R Z590 u4 4) u11 11),(R Z6640 u119 119),(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1605 96),(R (R Z7391 u11 11) u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u53 (R u49 Z2688 49) 53),Z5056⟩,⟨⟨Z920,(R (R Z6859 u4 4) u119 119),Z920,Z920⟩,⟨Z1948,Z7705,Z1948,Z1948⟩,Z3115,Z5497⟩,⟨⟨(R Z1198 u119 119),(R (R Z7124 u7 7) u119 119),(R Z1198 u119 119),(R Z1198 u119 119)⟩,Z2162,Z3451,Z5815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1255,(R (R Z7174 u11 11) u75 75),Z1255,Z1255⟩,Z2188,Z3560⟩,⟨⟨Z385,(R (R (R Z6286 u11 11) u75 75) u123 123),Z385,Z385⟩,⟨Z1499,(R (R Z7319 u11 11) u75 75),Z1499,Z1499⟩,(R u112 Z2386 112),Z4741⟩,⟨⟨Z654,(R (R Z6743 u4 4) u7 7),Z654,Z654⟩,⟨(R u96 Z1654 96),Z7524,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z2786 u114 114),Z5174⟩,⟨⟨Z1027,Z6985,Z1027,Z1027⟩,⟨Z2018,(R Z7750 u119 119),Z2018,Z2018⟩,Z3192,Z5631⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6012 u4 4),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1329,(R Z7211 u119 119),Z1329,Z1329⟩,(R u48 Z2261 48),Z3647⟩,⟨⟨Z475,Z6392,Z475,Z475⟩,⟨Z1518,(R (R (R Z7349 u11 11) u75 75) u119 119),Z1518,Z1518⟩,(R u112 Z2435 112),Z4875⟩,⟨⟨Z697,(R (R (R Z6778 u4 4) u11 11) u75 75),Z697,Z697⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),(R Z7639 u119 119),(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,(R (R Z2971 u50 50) u57 57),Z5309⟩,⟨⟨Z1114,(R (R (R (R Z7062 u7 7) u11 11) u75 75) u116 116),Z1114,Z1114⟩,⟨(R u112 Z2065 112),(R (R Z7819 u116 116) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5727⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6144 u7 7),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1354,Z7252,Z1354,Z1354⟩,Z2314,Z3759⟩,⟨⟨Z503,(R Z6520 u119 119),Z503,Z503⟩,⟨(R u32 Z1573 32),(R (R Z7378 u11 11) u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2482 112),Z5028⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6829 u4 4),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1899,Z7672,Z1899,Z1899⟩,Z3074,Z5429⟩,⟨⟨Z1142,(R Z7110 u7 7),Z1142,Z1142⟩,(R (R Z2133 u97 97) u121 121),Z3399,Z5777⟩⟩,⟨⟨⟨Z296,(R (R Z6236 u11 11) u75 75),Z296,Z296⟩,⟨(R u32 Z1432 32),(R (R Z7300 u11 11) u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2343,Z3859⟩,⟨⟨(R Z612 u75 75),(R (R Z6660 u116 116) u119 119),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1628 32),(R (R (R Z7395 u11 11) u75 75) u123 123),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u53 (R u49 Z2698 49) 53),Z5081⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6865 u4 4) u119 119),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1954,Z7709,Z1954,Z1954⟩,Z3141,Z5508⟩,⟨⟨(R u32 Z1215 32),(R (R Z7146 u7 7) u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2167,Z3456,Z5828⟩⟩⟩,⟨⟨⟨⟨Z87,Z5867,Z87,Z87⟩,⟨Z1281,(R (R Z7180 u11 11) u75 75),Z1281,Z1281⟩,(R (R Z2236 u99 99) u123 123),Z3572⟩,⟨⟨Z404,Z6308,Z404,Z404⟩,⟨Z1505,(R (R Z7336 u11 11) u75 75),Z1505,Z1505⟩,(R u48 Z2402 48),Z4752⟩,⟨⟨Z663,(R Z6752 u4 4),Z663,Z663⟩,⟨(R u96 Z1658 96),Z7545,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2807,Z5182⟩,⟨⟨(R u53 Z1051 53),(R (R (R Z7037 u7 7) u11 11) u75 75),(R u53 Z1051 53),(R u53 Z1051 53)⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z7765 u119 119),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,Z3210,Z5671⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6040 u11 11) u75 75),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1337,Z7231,Z1337,Z1337⟩,(R u112 Z2275 112),Z3672⟩,⟨⟨Z488,Z6452,Z488,Z488⟩,⟨(R u32 Z1533 32),(R (R Z7355 u11 11) u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2462 48),Z4900⟩,⟨⟨Z721,(R Z6799 u4 4),Z721,Z721⟩,⟨(R Z1844 u4 4),Z7647,(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R (R Z2994 u114 114) u121 121),Z5362⟩,⟨⟨Z1125,(R (R (R (R Z7066 u7 7) u11 11) u75 75) u123 123),Z1125,Z1125⟩,⟨(R u112 Z2073 112),(R Z7829 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3331,Z5749⟩⟩,⟨⟨⟨Z281,(R (R Z6164 u7 7) u123 123),Z281,Z281⟩,⟨Z1360,Z7275,Z1360,Z1360⟩,Z2329,Z3764⟩,⟨⟨Z507,Z6552,Z507,Z507⟩,⟨(R u32 Z1580 32),(R (R (R Z7383 u11 11) u75 75) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2487 112),Z5038⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6840 u4 4),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7680 u123 123),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R (R Z3100 u116 116) u123 123),Z5462⟩,⟨⟨(R (R Z1169 u7 7) u19 19),(R (R Z7114 u7 7) u119 119),(R (R Z1169 u7 7) u19 19),(R (R Z1169 u7 7) u19 19)⟩,Z2138,Z3420,Z5785⟩⟩,⟨⟨⟨Z341,(R (R Z6252 u11 11) u75 75),Z341,Z341⟩,⟨(R u96 Z1450 96),(R (R Z7304 u11 11) u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2350 48),Z3863⟩,⟨⟨Z618,Z6680,Z618,Z618⟩,⟨(R u32 Z1642 32),(R Z7430 u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u53 Z2736 53),Z5101⟩,⟨⟨(R u115 (R u83 Z969 83) 115),(R (R Z6878 u4 4) u119 119),(R u115 (R u83 Z969 83) 115),(R u115 (R u83 Z969 83) 115)⟩,⟨Z1958,Z7715,Z1958,Z1958⟩,(R Z3155 u117 117),Z5544⟩,⟨⟨(R u32 Z1221 32),(R (R Z7150 u7 7) u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2176,Z3493,Z5836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5842,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1238 96),(R (R (R Z7159 u7 7) u116 116) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2181,Z3512⟩,⟨⟨(R Z351 u67 67),(R (R (R Z6272 u11 11) u75 75) u116 116),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1458 96),(R (R Z7312 u11 11) u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2362 48),Z3875⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6708,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1647 96),(R Z7470 u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2754,Z5150⟩,⟨⟨(R (R Z1010 u4 4) u19 19),(R (R Z6899 u7 7) u123 123),(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨Z1971,(R (R Z7728 u119 119) u123 123),Z1971,Z1971⟩,Z3179,Z5573⟩⟩,⟨⟨⟨Z185,Z5934,Z185,Z185⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z7185 u11 11) u75 75),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R (R (R Z2241 u75 75) u99 99) u123 123),Z3620⟩,⟨⟨(R u65 Z449 65),Z6332,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,(R (R (R Z7341 u11 11) u75 75) u123 123),Z1510,Z1510⟩,(R u48 Z2410 48),Z4812⟩,⟨⟨Z669,(R (R (R Z6764 u4 4) u11 11) u75 75),Z669,Z669⟩,⟨Z1749,(R Z7561 u119 119),Z1749,Z1749⟩,(R (R Z2891 u116 116) u119 119),Z5192⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R (R (R Z7053 u7 7) u11 11) u75 75),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u48 Z2045 48),(R Z7808 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3264,Z5694⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6092,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,(R Z7236 u123 123),Z1343,Z1343⟩,(R u112 Z2286 112),Z3703⟩,⟨⟨Z496,Z6476,Z496,Z496⟩,⟨(R u96 Z1548 96),(R (R Z7370 u11 11) u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2474 112),Z4960⟩,⟨⟨(R Z771 u75 75),(R Z6818 u4 4),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R Z1867 u99 99) u116 116),Z7662,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,Z3006,Z5406⟩,⟨⟨Z1130,(R Z7087 u7 7),Z1130,Z1130⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3341,Z5760⟩⟩,⟨⟨⟨Z289,(R Z6210 u116 116),Z289,Z289⟩,⟨(R u83 Z1397 83),(R (R Z7288 u119 119) u123 123),(R u83 Z1397 83),(R u83 Z1397 83)⟩,Z2336,Z3831⟩,⟨⟨Z565,Z6620,Z565,Z565⟩,⟨(R u96 Z1602 96),(R (R (R Z7388 u11 11) u75 75) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u53 (R u49 Z2682 49) 53),Z5052⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6856 u4 4),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1931,(R Z7693 u119 119),Z1931,Z1931⟩,Z3108,Z5480⟩,⟨⟨(R u83 Z1186 83),(R Z7120 u7 7),(R u83 Z1186 83),(R u83 Z1186 83)⟩,Z2156,Z3437,Z5801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5856,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1245 96),(R (R (R Z7168 u7 7) u119 119) u123 123),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2185,Z3553⟩,⟨⟨(R (R Z378 u4 4) u7 7),(R (R (R Z6280 u11 11) u75 75) u119 119),(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨Z1485,(R (R (R Z7316 u11 11) u75 75) u119 119),Z1485,Z1485⟩,(R u112 Z2377 112),Z3879⟩,⟨⟨Z651,(R (R (R (R Z6732 u4 4) u7 7) u11 11) u75 75),Z651,Z651⟩,⟨(R u96 Z1651 96),(R Z7483 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2782 u114 114) u117 117),Z5164⟩,⟨⟨(R u83 Z1018 83),(R (R (R Z6928 u11 11) u75 75) u119 119),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1977,Z7745,Z1977,Z1977⟩,Z3184,Z5585⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5964 u4 4),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1315,Z7205,Z1315,Z1315⟩,(R u48 Z2254 48),Z3641⟩,⟨⟨Z459,Z6356,Z459,Z459⟩,⟨Z1515,(R (R Z7346 u11 11) u75 75),Z1515,Z1515⟩,(R u112 Z2431 112),Z4861⟩,⟨⟨Z693,(R (R (R Z6774 u4 4) u11 11) u75 75),Z693,Z693⟩,⟨(R (R Z1762 u97 97) u114 114),Z7635,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z2962,Z5284⟩,⟨⟨Z1095,(R (R (R Z7058 u7 7) u11 11) u75 75),Z1095,Z1095⟩,⟨(R u112 Z2058 112),(R (R Z7813 u119 119) u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5706⟩⟩,⟨⟨⟨Z262,(R Z6112 u7 7),Z262,Z262⟩,⟨Z1351,(R Z7244 u119 119),Z1351,Z1351⟩,Z2307,Z3710⟩,⟨⟨Z500,Z6492,Z500,Z500⟩,⟨(R u96 Z1558 96),(R (R Z7374 u11 11) u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2479 112),Z5015⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6825 u4 4) u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1871,Z7668,Z1871,Z1871⟩,(R (R Z3023 u51 51) u57 57),Z5417⟩,⟨⟨Z1139,(R (R Z7093 u7 7) u123 123),Z1139,Z1139⟩,Z2113,Z3394,Z5770⟩⟩,⟨⟨⟨Z293,(R Z6228 u123 123),Z293,Z293⟩,⟨(R u32 Z1426 32),(R (R Z7295 u11 11) u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2340,Z3852⟩,⟨⟨(R Z591 u4 4),Z6644,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1606 96),(R (R (R Z7392 u11 11) u75 75) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u53 (R u49 Z2692 49) 53),Z5072⟩,⟨⟨Z921,(R Z6860 u4 4),Z921,Z921⟩,⟨Z1950,(R Z7706 u116 116),Z1950,Z1950⟩,Z3121,Z5501⟩,⟨⟨Z1201,(R (R Z7126 u7 7) u123 123),Z1201,Z1201⟩,Z2164,Z3452,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7176 u11 11) u75 75),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2189,Z3561⟩,⟨⟨Z386,(R (R (R Z6288 u11 11) u75 75) u123 123),Z386,Z386⟩,⟨Z1501,(R (R Z7332 u11 11) u75 75),Z1501,Z1501⟩,(R u112 Z2387 112),Z4743⟩,⟨⟨Z656,(R (R (R Z6744 u4 4) u7 7) u119 119),Z656,Z656⟩,⟨(R u96 Z1655 96),Z7528,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u53 Z2789 53),Z5175⟩,⟨⟨Z1029,(R Z6990 u123 123),Z1029,Z1029⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z7759 u119 119),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,Z3193,Z5649⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6020 u4 4),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,Z7212,Z1333,Z1333⟩,(R u112 Z2269 112),Z3654⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z6396 u123 123),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),(R (R Z7350 u11 11) u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2436 112),Z4885⟩,⟨⟨Z718,(R Z6779 u4 4),Z718,Z718⟩,⟨Z1818,(R Z7641 u123 123),Z1818,Z1818⟩,Z2988,Z5311⟩,⟨⟨Z1121,(R (R (R Z7063 u7 7) u11 11) u75 75),Z1121,Z1121⟩,⟨(R u112 Z2067 112),(R Z7823 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3318,Z5730⟩⟩,⟨⟨⟨Z275,(R (R Z6148 u7 7) u116 116),Z275,Z275⟩,⟨Z1355,Z7269,Z1355,Z1355⟩,Z2315,Z3760⟩,⟨⟨Z504,(R Z6528 u123 123),Z504,Z504⟩,⟨(R u32 Z1575 32),(R (R (R Z7379 u11 11) u75 75) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2483 112),Z5029⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6832 u4 4),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1901,(R Z7673 u116 116),Z1901,Z1901⟩,Z3075,Z5453⟩,⟨⟨Z1143,(R Z7111 u7 7),Z1143,Z1143⟩,(R (R Z2134 u97 97) u121 121),Z3412,Z5778⟩⟩,⟨⟨⟨Z298,(R (R Z6240 u11 11) u75 75),Z298,Z298⟩,⟨(R u96 Z1440 96),(R (R (R Z7301 u11 11) u75 75) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2344,Z3860⟩,⟨⟨(R Z614 u75 75),(R Z6664 u116 116),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1636 32),(R (R (R Z7397 u11 11) u75 75) u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u53 (R u49 Z2699 49) 53),Z5082⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R (R Z6870 u4 4) u116 116) u119 119),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1955,(R Z7710 u123 123),Z1955,Z1955⟩,Z3147,Z5526⟩,⟨⟨(R u32 Z1216 32),(R Z7147 u7 7),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2170,Z3460,Z5830⟩⟩⟩,⟨⟨⟨⟨Z179,Z5868,Z179,Z179⟩,⟨Z1283,(R (R Z7181 u11 11) u75 75),Z1283,Z1283⟩,(R (R Z2237 u75 75) u99 99),Z3577⟩,⟨⟨Z405,Z6312,Z405,Z405⟩,⟨Z1506,(R (R (R Z7337 u11 11) u75 75) u116 116),Z1506,Z1506⟩,(R u48 Z2403 48),Z4758⟩,⟨⟨Z664,(R Z6753 u4 4),Z664,Z664⟩,⟨Z1712,(R Z7548 u119 119),Z1712,Z1712⟩,Z2841,Z5186⟩,⟨⟨Z1070,(R Z7042 u7 7),Z1070,Z1070⟩,⟨(R u48 Z2035 48),(R Z7766 u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3211,Z5679⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6044,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1338,(R Z7232 u116 116),Z1338,Z1338⟩,(R u112 Z2279 112),Z3677⟩,⟨⟨Z489,Z6456,Z489,Z489⟩,⟨(R u32 Z1534 32),(R (R (R Z7358 u11 11) u75 75) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2465 48),Z4902⟩,⟨⟨Z723,(R Z6801 u4 4),Z723,Z723⟩,⟨Z1857,(R Z7648 u119 119),Z1857,Z1857⟩,(R (R Z2996 u114 114) u121 121),Z5381⟩,⟨⟨Z1126,(R (R (R Z7067 u7 7) u11 11) u75 75),Z1126,Z1126⟩,⟨(R u112 Z2074 112),(R (R Z7833 u116 116) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3333,Z5751⟩⟩,⟨⟨⟨Z282,(R Z6168 u7 7),Z282,Z282⟩,⟨Z1364,(R (R Z7279 u116 116) u119 119),Z1364,Z1364⟩,Z2330,Z3823⟩,⟨⟨Z508,Z6568,Z508,Z508⟩,⟨(R u32 Z1581 32),(R (R (R (R Z7384 u11 11) u75 75) u116 116) u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2645,Z5040⟩,⟨⟨Z883,(R Z6843 u4 4),Z883,Z883⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7685 u123 123),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R Z3101 u123 123),Z5463⟩,⟨⟨(R u83 Z1175 83),(R Z7115 u7 7),(R u83 Z1175 83),(R u83 Z1175 83)⟩,Z2141,Z3432,Z5787⟩⟩,⟨⟨⟨Z346,(R (R Z6256 u11 11) u75 75),Z346,Z346⟩,⟨(R u96 Z1451 96),(R (R (R Z7305 u11 11) u75 75) u123 123),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2351 48),Z3866⟩,⟨⟨Z621,(R Z6684 u123 123),Z621,Z621⟩,⟨(R u96 Z1643 96),Z7437,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u53 Z2742 53),Z5109⟩,⟨⟨(R u115 (R u83 Z971 83) 115),(R (R (R Z6879 u4 4) u119 119) u123 123),(R u115 (R u83 Z971 83) 115),(R u115 (R u83 Z971 83) 115)⟩,⟨Z1959,(R Z7716 u123 123),Z1959,Z1959⟩,(R (R Z3156 u117 117) u121 121),Z5547⟩,⟨⟨(R u96 Z1229 96),(R Z7151 u7 7),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2177,Z3495,Z5837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19846 ok19846)
