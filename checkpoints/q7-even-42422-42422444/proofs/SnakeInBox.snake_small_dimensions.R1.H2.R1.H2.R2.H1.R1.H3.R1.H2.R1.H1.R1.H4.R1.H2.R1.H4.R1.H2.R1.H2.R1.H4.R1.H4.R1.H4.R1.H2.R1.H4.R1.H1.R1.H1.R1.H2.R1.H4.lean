import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s23519 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 9372081028500401651824) (lf 22541666230281) (lf 22541666230281)) (node (lf 135801968418967) (lf 2416082956) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973286937) (lf 1125984577426128922) (lf 5973286937) (lf 5973286937)) (lf 3391773)) (node (node (lf 1253401) (lf 111061479538708) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 1108019656671526924) (lf 16980091067) (lf 16980091067)) (node (lf 8523603999) (lf 1098969576329019430) (lf 8523603999) (lf 8523603999)) (lf 7600743184681767469072)) (node (node (lf 270353) (lf 891803996489564198) (lf 270353) (lf 270353)) (node (lf 48933166964745) (lf 93461307228180) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772278959) (lf 945866979670638666) (lf 15772278959) (lf 15772278959)) (lf 9297933715856727310360)) (node (node (lf 12819226791) (lf 2416082952) (lf 12819226791) (lf 12819226791)) (node (lf 14027432081) (lf 7453250300183650320406) (lf 14027432081) (lf 14027432081)) (lf 2056315) (lf 8043555122140730982430))) (node (node (node (lf 1171471) (lf 115459526115336) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 801725399422943244) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694811) (lf 945849385739436068) (lf 67626072694811) (lf 67626072694811)) (lf 3457359)) (node (node (lf 50031738740763) (lf 945844442500841494) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 765690004797423630) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 7748542331546732412970) (lf 1827037) (lf 1827037)) (lf 9371648630159615164432)) (node (node (lf 100617059377319) (lf 1157540564364312618) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416455883) (lf 93465736462356) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880275) (lf 1126035154961088620) (lf 16577880275) (lf 16577880275)) (lf 7895918118056491204636)) (node (node (lf 16174686377) (lf 1107970178647539720) (lf 16174686377) (lf 16174686377)) (node (lf 133055538430163) (lf 945838392368316438) (lf 133055538430163) (lf 133055538430163)) (lf 9372081034555501002938) (lf 9371783745845017919518))) (node (node (node (lf 1187857) (lf 97867339808780) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 891803990382395404) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 1107994367903711268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424613)) (node (node (lf 85837127663781805736280084) (lf 141297579819034) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 765690009226657806) (lf 1564857) (lf 1564857)) (node (lf 1982698) (lf 7748524321546269409330) (lf 1982698) (lf 1982698)) (lf 7527046280379342618640)) (node (node (lf 3892674603) (lf 945864784204152902) (lf 3892674603) (lf 3892674603)) (node (lf 1695823) (lf 1126010965704917012) (lf 1695823) (lf 1695823)) (lf 136905641074869) (lf 8043564128240474112028)) (node (node (lf 29140480991253) (lf 909820588183601160) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 1098962979258662938) (lf 48934106587207) (lf 48934106587207)) (lf 1153060609606975676) (lf 8855274919476792344620))) (node (node (node (lf 46182978256917) (lf 747686058359308302) (lf 46182978256917) (lf 46182978256917)) (node (lf 7010609527555859234970) (lf 909835981346619404) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853149) (lf 1126035154961088548) (lf 14832853149) (lf 14832853149)) (lf 3473789)) (node (node (lf 86441664369572614550798358) (lf 141300532297764) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1679561) (lf 1125977980356362254) (lf 1679561) (lf 1679561)) (node (lf 16846250187) (lf 9224471013028577312818) (lf 16846250187) (lf 16846250187)) (lf 6346382606463792283672)) (node (node (lf 12617883818) (lf 1108000967859552338) (lf 12617883818) (lf 12617883818)) (node (lf 13893197967) (lf 9076491721079005593622) (lf 13893197967) (lf 13893197967)) (lf 135805995245751) (lf 7600977378459460927516)) (node (node (lf 65424633258023) (lf 1098989367538040840) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 9076599809669085937690) (lf 118211661586583) (lf 118211661586583)) (lf 2105597) (lf 9371783754641110941742)))) (node (node (node (node (lf 21991843299337) (lf 137449759055994) (lf 21991843299337) (lf 21991843299337)) (node (lf 7010591510958326464662) (lf 134148203380748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885015) (lf 765703198936973348) (lf 16711885015) (lf 16711885015)) (lf 3359031)) (node (node (lf 31337759285257) (lf 134151224066068) (lf 31337759285257) (lf 31337759285257)) (node (lf 12684992669) (lf 765690004797292558) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 7453286339975785627690) (lf 14967070879) (lf 14967070879)) (lf 6198808649475800924176)) (node (node (lf 1319057) (lf 1157540564095877158) (lf 1319057) (lf 1319057)) (node (lf 14564270279) (lf 115454224138260) (lf 14564270279) (lf 14564270279)) (node (lf 131957100495022) (lf 1107996566927278154) (lf 131957100495022) (lf 131957100495022)) (lf 9371864807339775852568)) (node (node (lf 3288719405) (lf 7247921160) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 7453286328980669349910) (lf 1728595) (lf 1728595)) (lf 69827243499579) (lf 8043591150937750011934))) (node (node (node (lf 43433863667727) (lf 135250735710216) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622761) (lf 91262015537164) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139091) (lf 1125993373518610468) (lf 138003542139091) (lf 138003542139091)) (lf 3473751)) (node (node (lf 49481915809819) (lf 1098966829831716886) (lf 49481915809819) (lf 49481915809819)) (node (lf 17114325179) (lf 945833992576598030) (lf 17114325179) (lf 17114325179)) (node (lf 1826977) (lf 9224281857446180896810) (lf 1826977) (lf 1826977)) (lf 7526983229984559317008)) (node (node (lf 12215238823) (lf 1157559256062263338) (lf 12215238823) (lf 12215238823)) (node (lf 119860593524939) (lf 891810587452260372) (lf 119860593524939) (lf 119860593524939)) (lf 16309182643) (lf 9297870667660967264284)) (node (node (lf 31889461510195) (lf 97859890610184) (lf 31889461510195) (lf 31889461510195)) (node (lf 51132995624981) (lf 1107967979624955926) (lf 51132995624981) (lf 51132995624981)) (lf 2072701) (lf 8043735266125826129950))) (node (node (node (lf 82209907429036952849072140) (lf 141301337702412) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 94905178124558541550665770) (lf 909820588183601164) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869909) (lf 1098989367538040868) (lf 6241869909) (lf 6241869909)) (lf 3457393)) (node (node (lf 990895282853224602) (lf 91262015537185) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548473) (lf 7748434229762512535566) (lf 1548473) (lf 1548473)) (node (lf 195720855257124) (lf 7748542335944778924082) (lf 195720855257124) (lf 195720855257124)) (lf 9371720687753653223440)) (node (node (lf 128654538801323) (lf 1157559257941311558) (lf 128654538801323) (lf 128654538801323)) (node (lf 43435743043599) (lf 134148204101652) (lf 43435743043599) (lf 43435743043599)) (lf 1117027414004367540) (lf 8043600157037493141532)) (node (node (lf 134702591025331) (lf 1107978974740693000) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003799) (lf 9224119719063502241818) (lf 65426781003799) (lf 65426781003799)) (lf 14093889002893577470014) (lf 9371864818334892130348))) (node (node (node (lf 47832447000599) (lf 909815644944941070) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224218816401005428890) (lf 1126008766681628684) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353229) (lf 765703203366191142) (lf 16980353229) (lf 16980353229)) (lf 3383707)) (node (node (lf 105014032031887) (lf 17247862820) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 765694402843820052) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 9002920943954426413126) (lf 68727060930637) (lf 68727060930637)) (lf 7895909108658213191704)) (node (node (lf 34637770743847) (lf 141303619682412) (lf 34637770743847) (lf 34637770743847)) (node (lf 8191291231262545068174) (lf 801723200399769622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1117028513516011702) (lf 9298122869240100470812)) (node (node (lf 93696104730989123407855638) (lf 1098993765584617480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 891797395863027738) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3482023) (lf 8043618185729653817398)))) (node (node (node (node (lf 24740957921293) (lf 88521021014024) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651826838) (lf 891795194289242124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711884953) (lf 945847186716147748) (lf 16711884953) (lf 16711884953)) (lf 3440961)) (node (node (lf 84628054252200188107194376) (lf 88520752660502) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341807) (lf 675618016679084046) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 9076599818465178959914) (lf 17114587343) (lf 17114587343)) (lf 6715317483540607893520)) (node (node (lf 3557138469) (lf 1157560355305472038) (lf 3557138469) (lf 3557138469)) (node (lf 1712329) (lf 137447141048340) (lf 1712329) (lf 1712329)) (node (lf 13577380161132188794928) (lf 1098993765584830546) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 6420178592157042720796)) (node (node (lf 3288670225) (lf 82470620020744) (lf 3288670225) (lf 3288670225)) (node (lf 6040485971) (lf 7453376400973216923670) (lf 6040485971) (lf 6040485971)) (lf 69277487677498) (lf 7527109338470707314718))) (node (node (node (lf 42884040736783) (lf 88520752545804) (lf 42884040736783) (lf 42884040736783)) (node (lf 16711622825) (lf 111055640756236) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066907) (lf 97863783039012) (lf 122610245066907) (lf 122610245066907)) (lf 3375457)) (node (node (lf 119857371906203) (lf 88521021095962) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819226783) (lf 1125977980355772430) (lf 12819226783) (lf 12819226783)) (node (lf 1810593) (lf 9224317886243199926314) (lf 1810593) (lf 1810593)) (lf 6346436645261274316816)) (node (node (lf 26940786663433) (lf 909824992068845618) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 1098976173398310932) (lf 1679437) (lf 1679437)) (lf 68727597867061) (lf 6641602571436743295004)) (node (node (lf 102816619602099) (lf 7248052232) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564368595) (lf 9224480004834669281302) (lf 14564368595) (lf 14564368595)) (lf 68727732019261) (lf 9298140884738121613342))) (node (node (node (lf 114361021759633) (lf 135250735710220) (lf 114361021759633) (lf 114361021759633)) (node (lf 138001394393267) (lf 1107978974740693004) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241820749) (lf 1098993765584617508) (lf 6241820749) (lf 6241820749)) (lf 3375481)) (node (node (lf 17044242358287) (lf 93469293232164) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 891790798793261070) (lf 1515697) (lf 1515697)) (node (lf 16711753897) (lf 9224281861844227407922) (lf 16711753897) (lf 16711753897)) (lf 8043618164838932889616)) (node (node (lf 24741897609229) (lf 945866983227408458) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 1126035154961088532) (lf 14027448519) (lf 14027448519)) (lf 66528440148023) (lf 7822257242551085383708)) (node (node (lf 1098981675520925874) (lf 97863783038984) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 103367511432038939215052822) (lf 765696606296424474) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17114816759) (lf 8855401020266358947884))) (node (node (node (lf 47282624069655) (lf 1098966829294845966) (lf 47282624069655) (lf 47282624069655)) (node (lf 8389107771) (lf 1126010965704917004) (lf 8389107771) (lf 8389107771)) (node (lf 6376087631) (lf 891803992932794406) (lf 6376087631) (lf 6376087631)) (lf 3539327)) (node (node (lf 8191075032088930599054) (lf 141303619682340) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5771952199) (lf 84664811470868) (lf 5771952199) (lf 5771952199)) (node (lf 68726792233005) (lf 9002956972751445442630) (lf 68726792233005) (lf 68726792233005)) (lf 6862900447727854010392)) (node (node (lf 97318524510351) (lf 1126034058066739316) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436448841) (lf 82470620135446) (lf 5436448841) (lf 5436448841)) (lf 66528440393817) (lf 9298140883638609985564)) (node (node (lf 135802102669491) (lf 137447141638152) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 909811794372542490) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3457297) (lf 8043735281518988918842)))) (node (node (node (node (lf 24191134990349) (lf 97867339808776) (lf 24191134990349) (lf 24191134990349)) (node (lf 3825639465) (lf 1107967979624251404) (lf 3825639465) (lf 3825639465)) (node (lf 52232909905947) (lf 1125991174495322148) (lf 52232909905947) (lf 52232909905947)) (lf 3547567)) (node (node (lf 1269787) (lf 801729254424723478) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 7305604285601620901902) (lf 4228309023) (lf 4228309023)) (node (lf 778321) (lf 891806191956049962) (lf 778321) (lf 778321)) (lf 7600761199080276983824)) (node (node (lf 29689901285415) (lf 891806193365336106) (lf 29689901285415) (lf 29689901285415)) (node (lf 49483258363979) (lf 91266713174036) (lf 49483258363979) (lf 49483258363979)) (node (lf 16846332147) (lf 9224471030620763357266) (lf 16846332147) (lf 16846332147)) (lf 7379409283991684235292)) (node (node (lf 11879702673) (lf 909811792090447880) (lf 11879702673) (lf 11879702673)) (node (lf 133605361377491) (lf 909809595349286934) (lf 133605361377491) (lf 133605361377491)) (lf 140204578791643) (lf 8043618172535514284062))) (node (node (node (lf 113260302041231) (lf 91270269943820) (lf 113260302041231) (lf 113260302041231)) (node (lf 67624059232283) (lf 135247849357324) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003407855771) (lf 909835981346619428) (lf 138003407855771) (lf 138003407855771)) (lf 3490145)) (node (node (lf 1286173) (lf 909815645750247450) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 9002758783581515202574) (lf 516145) (lf 516145)) (node (lf 2105553) (lf 9076897056040585953322) (lf 2105553) (lf 2105553)) (lf 8043537100045640073232)) (node (node (lf 1400875) (lf 1098976176418750514) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802504204) (lf 1126008766681628692) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 139104664576213) (lf 6715398554930970476572)) (node (node (lf 133053390684339) (lf 945847186716147720) (lf 133053390684339) (lf 133053390684339)) (node (lf 16443449557) (lf 891797393312612378) (lf 16443449557) (lf 16443449557)) (lf 114852675792889672658288700) (lf 7527055302971760164908))) (node (node (node (lf 46732801187861) (lf 725162012908371982) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 97863783038988) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369885) (lf 135247849947172) (lf 8389369885) (lf 8389369885)) (lf 3506553)) (node (node (lf 52228882915343) (lf 97865192325156) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 9002956941965119864846) (lf 2105521) (lf 2105521)) (node (lf 16644636840) (lf 1098976173398786098) (lf 16644636840) (lf 16644636840)) (lf 9371864802941729341456)) (node (node (lf 103365905588394) (lf 1107996569813041226) (lf 103365905588394) (lf 103365905588394)) (node (lf 13893198023) (lf 7305604289999667413014) (lf 13893198023) (lf 13893198023)) (lf 140204444672243) (lf 9150422815860589019164)) (node (node (lf 1499191) (lf 1098987168514752520) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 7305712378589747757082) (lf 135804250415255) (lf 135804250415255)) (lf 1056893) (lf 9372026947921477763116))) (node (node (node (lf 117658348617879) (lf 91270269943828) (lf 117658348617879) (lf 117658348617879)) (node (lf 8389107741) (lf 1126015363751493644) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 9002920926362240368678) (lf 8523604055) (lf 8523604055)) (lf 6346364587667236257808)) (node (node (lf 1318945) (lf 141304022384676) (lf 1318945) (lf 1318945)) (node (lf 14362935495) (lf 1098962979258581012) (lf 14362935495) (lf 14362935495)) (node (lf 17114734799) (lf 1126008766681940038) (lf 17114734799) (lf 17114734799)) (lf 7527046284777389129752)) (node (node (lf 96218744414351) (lf 7247855624) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448521) (lf 7453232285785140805654) (lf 14027448521) (lf 14027448521)) (lf 16712130805) (lf 6862963501421172195358)) (node (node (lf 105015642841239) (lf 78067741605900) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901719) (lf 9076743924857162055706) (lf 8120901719) (lf 8120901719)) (lf 3424537) (lf 9298140900131284402234))))) (node (node (node (node (node (lf 40133852274697) (lf 10805583884) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015642742935) (lf 97859890479116) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901657) (lf 9076897047244492931098) (lf 8120901657) (lf 8120901657)) (lf 3490077)) (node (node (lf 13745439023113) (lf 115459526115348) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 1126034055449444364) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 1107976775717978150) (lf 14967070935) (lf 14967070935)) (lf 7895891089861657165840)) (node (node (lf 1319071) (lf 1157533967026012198) (lf 1319071) (lf 1319071)) (node (lf 1477229061658452038) (lf 97859890610196) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 17114456239) (lf 9002956974950468698186) (lf 17114456239) (lf 17114456239)) (lf 7896026202248525037592)) (node (node (lf 11745419407) (lf 93461307097096) (lf 11745419407) (lf 11745419407)) (node (lf 16174948553) (lf 765694407273168918) (lf 16174948553) (lf 16174948553)) (lf 69827377979483) (lf 6862972508620426952734))) (node (node (node (lf 25840603766799) (lf 115457378631688) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 891797393312530444) (lf 12416639145) (lf 12416639145)) (node (lf 67626072629275) (lf 93465736462372) (lf 67626072629275) (lf 67626072629275)) (lf 3391829)) (node (node (lf 31887850700827) (lf 1157540563022135318) (lf 31887850700827) (lf 31887850700827)) (node (lf 12819325111) (lf 801718802353258510) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 909820590465564714) (lf 1827033) (lf 1827033)) (lf 6198817656675055681552)) (node (node (lf 100067236446375) (lf 93469293772842) (lf 100067236446375) (lf 100067236446375)) (node (lf 129207314784459) (lf 1098971775351734292) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577880243) (lf 9224480056511715786868) (lf 16577880243) (lf 16577880243)) (lf 8043492070646436053020)) (node (node (lf 16174686353) (lf 1125984577425457160) (lf 16174686353) (lf 16174686353)) (node (lf 133055538446547) (lf 9002956946363166375958) (lf 133055538446547) (lf 133055538446547)) (lf 9372081034554964132026) (lf 8043681222930297585694))) (node (node (node (lf 9346855575561) (lf 108862456250380) (lf 9346855575561) (lf 9346855575561)) (node (lf 67623924949035) (lf 945847186716147724) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029609626) (lf 1126008766681628708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3506533)) (node (node (lf 85837127663781805736280076) (lf 1098966830100152346) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 9076563774274997141518) (lf 1564849) (lf 1564849)) (node (lf 958573) (lf 891810590002561074) (lf 958573) (lf 958573)) (lf 7600833256674315042832)) (node (node (lf 3892690987) (lf 1157540566243360838) (lf 3892690987) (lf 3892690987)) (node (lf 44535523139655) (lf 115455969345556) (lf 44535523139655) (lf 44535523139655)) (lf 139104664330421) (lf 6862999529118679597084)) (node (node (lf 64324987412517) (lf 945849385739436040) (lf 64324987412517) (lf 64324987412517)) (node (lf 65427317907539) (lf 1107970178647621658) (lf 65427317907539) (lf 65427317907539)) (lf 1153060609606779068) (lf 9371783753541599313964))) (node (node (node (lf 1237015) (lf 765700456868823054) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 945864778902454284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832804045) (lf 6567806593440074252326) (lf 14832804045) (lf 14832804045)) (lf 3506557)) (node (node (lf 86441664369572614550798350) (lf 111061479538724) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1745097) (lf 9076897040647423164430) (lf 1745097) (lf 1745097)) (node (lf 16846250155) (lf 9224480020227832070194) (lf 16846250155) (lf 16846250155)) (lf 6715317487938654404632)) (node (node (lf 12617908397) (lf 1157560358258262098) (lf 12617908397) (lf 12617908397)) (node (lf 14966972615) (lf 9224065673668950442006) (lf 14966972615) (lf 14966972615)) (lf 140204310192311) (lf 9371864809538799108124)) (node (node (lf 65424633258007) (lf 1107996566926999560) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164759) (lf 9224173762259030786074) (lf 135804116164759) (lf 135804116164759)) (lf 2105593) (lf 9297978767246163886132)))) (node (node (node (node (lf 39584029343753) (lf 10804625416) (lf 39584029343753) (lf 39584029343753)) (node (lf 9076653869361651925158) (lf 135247849226252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384921) (lf 801731996492808228) (lf 14564384921) (lf 14564384921)) (lf 3359035)) (node (node (lf 48929945329673) (lf 135250735710228) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091053) (lf 945833992576466958) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 7748434245155675324458) (lf 14967038159) (lf 14967038159)) (lf 6346382602065745772560)) (node (node (lf 29140078370853) (lf 141298385125414) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646791) (lf 7248052244) (lf 1646791) (lf 1646791)) (node (lf 139654084542638) (lf 1126010965705195594) (lf 139654084542638) (lf 139654084542638)) (lf 7896134288639582126104)) (node (node (lf 3288719377) (lf 134148203380744) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 801723204292198422) (lf 50033618231379) (lf 50033618231379)) (lf 69277555056730) (lf 6863008537417445982238))) (node (node (node (lf 25290780835855) (lf 137449758998536) (lf 25290780835855) (lf 25290780835855)) (node (lf 12416622745) (lf 93461307228172) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439131) (lf 891810587452260388) (lf 121510733439131) (lf 121510733439131)) (lf 3539287)) (node (node (lf 102815008792731) (lf 1107974029086474262) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 78072573624334) (lf 12819292335) (lf 12819292335)) (node (lf 1810649) (lf 945849387484594218) (lf 1810649) (lf 1810649)) (lf 7600770206279531741200)) (node (node (lf 1384489) (lf 1107978977626996778) (lf 1384489) (lf 1384489)) (node (lf 128656686547147) (lf 909824986230177812) (lf 128656686547147) (lf 128656686547147)) (lf 2007157) (lf 9371657643955939688476)) (node (node (lf 3624304691) (lf 108856349065224) (lf 3624304691) (lf 3624304691)) (node (lf 64327135158293) (lf 1125982378402873366) (lf 64327135158293) (lf 64327135158293)) (lf 68727732084845) (lf 8043744273325080887326))) (node (node (node (lf 82209907429036952849072136) (lf 10805411852) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 94905178124558541550600218) (lf 945849385739436044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869901) (lf 1107996566926999588) (lf 6241869901) (lf 6241869901)) (lf 3482023)) (node (node (lf 990895282853224602) (lf 91270269943844) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548465) (lf 801718806245687310) (lf 1548465) (lf 1548465)) (node (lf 16712081609) (lf 909824988512075826) (lf 16712081609) (lf 16712081609)) (lf 7527055287578597376016)) (node (node (lf 128655344107691) (lf 1107994370789785670) (lf 128655344107691) (lf 128655344107691)) (node (lf 52232104501263) (lf 135247849947156) (lf 52232104501263) (lf 52232104501263)) (lf 1135041812513849524) (lf 7379535384781250838556)) (node (node (lf 134702859460787) (lf 1125993373518610440) (lf 134702859460787) (lf 134702859460787)) (node (lf 52232641372183) (lf 6567806586843004485658) (lf 52232641372183) (lf 52232641372183)) (lf 115457138711704186634616894) (lf 8855364991469339918380))) (node (node (node (lf 47832447049751) (lf 945844441963970574) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227823600260169882) (lf 111057922768908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832738461) (lf 7453286337776762372134) (lf 14832738461) (lf 14832738461)) (lf 3441023)) (node (node (lf 122606218076303) (lf 134148203511841) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834058006599) (lf 82470620020756) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930605) (lf 9076707920249398837318) (lf 68727060930605) (lf 68727060930605)) (lf 8043483061248158040088)) (node (node (lf 25841409253391) (lf 135250735710316) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465229) (lf 891795194289356822) (lf 5436465229) (lf 5436465229)) (lf 1144050661371592886) (lf 9371909845535072895004)) (node (node (lf 93696104730989123407757334) (lf 1126015363751493640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 9002902905366661087258) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3514795) (lf 8043744286519220420662)))) (node (node (node (node (lf 42333143965709) (lf 91270269943816) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653868811560468630) (lf 909809593067159564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 91266713174052) (lf 1794139) (lf 1794139)) (lf 3473729)) (node (node (lf 101165808427158) (lf 747686058896179222) (lf 101165808427158) (lf 101165808427158)) (node (lf 4228341791) (lf 9224047654872394416142) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 9224173771055123808298) (lf 14966972575) (lf 14966972575)) (lf 6862891436130552741904)) (node (node (lf 28590255439909) (lf 1125991177113255974) (lf 28590255439909) (lf 28590255439909)) (node (lf 1777865) (lf 891803990382395412) (lf 1777865) (lf 1777865)) (node (lf 1974481) (lf 1108000964973789266) (lf 1974481) (lf 1974481)) (lf 6641539521041959993372)) (node (node (lf 7583703057) (lf 1107967979624251400) (lf 7583703057) (lf 7583703057)) (node (lf 6040502355) (lf 891795196839772182) (lf 6040502355) (lf 6040502355)) (lf 140204713140459) (lf 7600896314765679738910))) (node (node (node (lf 113811198713999) (lf 88521021014028) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622809) (lf 115454224138252) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356811) (lf 1098976173398310948) (lf 138003676356811) (lf 138003676356811)) (lf 3408225)) (node (node (lf 981886983952629915) (lf 747686059164614682) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325167) (lf 7453232281387094294542) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 1098971775352274986) (lf 1777873) (lf 1777873)) (lf 6420223621556246741008)) (node (node (lf 11879653543) (lf 945853789087875122) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 1107983372787269652) (lf 44535388921869) (lf 44535388921869)) (lf 8389566549) (lf 6862963500321660567580)) (node (node (lf 133603213631667) (lf 134148203511816) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832804051) (lf 747682203089272858) (lf 14832804051) (lf 14832804051)) (lf 68727329366109) (lf 9371927861033094037534))) (node (node (node (lf 29139004497941) (lf 137449758998540) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 891810587452260364) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820701) (lf 1108000964973576228) (lf 6241820701) (lf 6241820701)) (lf 3424633)) (node (node (lf 34636696870935) (lf 141298653020196) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 909805197302775822) (lf 1515681) (lf 1515681)) (node (lf 16644964552) (lf 945853785531105330) (lf 16644964552) (lf 16644964552)) (lf 7600977371862391160848)) (node (node (lf 59926403964965) (lf 141300801044554) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858267791) (lf 693636808403271702) (lf 114912858267791) (lf 114912858267791)) (lf 69277286588502) (lf 7896044218846057807900)) (node (node (lf 134152768102578) (lf 1098976173398310920) (lf 134152768102578) (lf 134152768102578)) (node (lf 119311441748167) (lf 9002776804577094483994) (lf 119311441748167) (lf 119311441748167)) (lf 17114783967) (lf 9298122878036193493036))) (node (node (node (lf 47282624118807) (lf 1107974028549603342) (lf 47282624118807) (lf 47282624118807)) (node (lf 4094074925) (lf 115455969345548) (lf 4094074925) (lf 4094074925)) (node (lf 8523604059) (lf 9224263840848648126502) (lf 8523604059) (lf 8523604059)) (lf 5756068777307456864272)) (node (node (lf 8191210140627843104918) (lf 135247849357345) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5772001351) (lf 765696601867108372) (lf 5772001351) (lf 5772001351)) (node (lf 17114734827) (lf 9224317901636362715206) (lf 17114734827) (lf 17114734827)) (lf 7600770210677578252312)) (node (node (lf 97318524477583) (lf 1126035157578367094) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416017) (lf 1098960780235407382) (lf 5436416017) (lf 5436416017)) (lf 66528440393785) (lf 9371927859933582409756)) (node (node (lf 101717107859607) (lf 1108019656671526920) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 9002920919765170602010) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490065) (lf 8043744288718243676218)))) (node (node (node (node (lf 41783321034765) (lf 108862456250376) (lf 41783321034765) (lf 41783321034765)) (node (lf 3825639449) (lf 1125982378402168844) (lf 3825639449) (lf 3825639449)) (node (lf 67626341195803) (lf 801734195516096548) (lf 67626341195803) (lf 67626341195803)) (lf 3424585)) (node (node (lf 32437673631771) (lf 891801246972297238) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341879) (lf 693632415188598798) (lf 8523341879) (lf 8523341879)) (node (lf 761945) (lf 9002902914162754109482) (lf 761945) (lf 761945)) (lf 7895909104260166680592)) (node (node (lf 3087335463) (lf 1157533967294447658) (lf 3087335463) (lf 3087335463)) (node (lf 5235114059) (lf 891806189405683732) (lf 5235114059) (lf 5235114059)) (node (lf 16443662547) (lf 9224480037820018114642) (lf 16443662547) (lf 16443662547)) (lf 7526983236581629083676)) (node (node (lf 11879686313) (lf 945840589646282760) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970954121427) (lf 9002920917566147346454) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 140204578791611) (lf 8855274911780210950174))) (node (node (node (lf 113261375783055) (lf 93461307203596) (lf 113261375783055) (lf 113261375783055)) (node (lf 34638576115755) (lf 137447141048332) (lf 34638576115755) (lf 34638576115755)) (node (lf 138003407790235) (lf 945864778902454308) (lf 138003407790235) (lf 138003407790235)) (lf 3514795)) (node (node (lf 15944730714125) (lf 1157536165243994138) (lf 15944730714125) (lf 15944730714125)) (node (lf 466993) (lf 6567806580245934718990) (lf 466993) (lf 466993)) (node (lf 1712289) (lf 9224471008630530801706) (lf 1712289) (lf 1712289)) (lf 6420241635954756255760)) (node (node (lf 32438747504683) (lf 1107983375673507890) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432139) (lf 945866977925742612) (lf 14027432139) (lf 14027432139)) (lf 139104664576181) (lf 6862972507520915324956)) (node (node (lf 133053390700723) (lf 91266713174024) (lf 133053390700723) (lf 133053390700723)) (node (lf 16443482325) (lf 909811792090529818) (lf 16443482325) (lf 16443482325)) (lf 114852675792889672121417788) (lf 7896017206044386557996))) (node (node (node (lf 28589181566997) (lf 725164211931660302) (lf 28589181566997) (lf 28589181566997)) (node (lf 138001260109995) (lf 1098976173398310924) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853205) (lf 137447141638180) (lf 14832853205) (lf 14832853205)) (lf 3539321)) (node (node (lf 52231030431771) (lf 108856349065249) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 9224317870850037137422) (lf 2105505) (lf 2105505)) (node (lf 2056427) (lf 1107983372787744818) (lf 2056427) (lf 2056427)) (lf 8043708236831480463376)) (node (node (lf 103365905588394) (lf 1126010968322555978) (lf 103365905588394) (lf 103365905588394)) (node (lf 113813078204559) (lf 7748326147769501958166) (lf 113813078204559) (lf 113813078204559)) (lf 140204444672215) (lf 9297996768450533867548)) (node (node (lf 65424767508531) (lf 1126008766681628680) (lf 65424767508531) (lf 65424767508531)) (node (lf 122609976631495) (lf 7748434236359582302234) (lf 122609976631495) (lf 122609976631495)) (lf 1056889) (lf 9372080991117006307372))) (node (node (node (lf 963870386419859607) (lf 93461307203604) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107381) (lf 134148204101644) (lf 12685107381) (lf 12685107381)) (node (lf 6376054815) (lf 9076707902657212792870) (lf 6376054815) (lf 6376054815)) (lf 6420151563962208682000)) (node (node (lf 270367) (lf 765703206922960934) (lf 270367) (lf 270367)) (node (lf 14362984647) (lf 1107970178647539732) (lf 14362984647) (lf 14362984647)) (node (lf 17114734767) (lf 9076897071433748742214) (lf 17114734767) (lf 17114734767)) (lf 7895981166252251250712)) (node (node (lf 11745452199) (lf 78072573444104) (lf 11745452199) (lf 11745452199)) (node (lf 16174948559) (lf 747680008763654166) (lf 16174948559) (lf 16174948559)) (lf 16712130745) (lf 7527046288075924013086)) (node (node (lf 135802505322675) (lf 801718802353078284) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973401625) (lf 9224317877447106904090) (lf 5973401625) (lf 5973401625)) (lf 3490073) (lf 9371927876426256826426))))) (node (node (node (node (node (lf 40134926016521) (lf 88520216551438) (lf 40134926016521) (lf 40134926016521)) (node (lf 135802505322663) (lf 108856348934156) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 9224470999834437779482) (lf 14564384981) (lf 14564384981)) (lf 3359007)) (node (node (lf 31337759301653) (lf 10805411860) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 1126035154961088524) (lf 12685058205) (lf 12685058205)) (node (lf 14967070927) (lf 1125991174495895590) (lf 14967070927) (lf 14967070927)) (lf 8043465042451602014224)) (node (node (lf 1319069) (lf 909818394999078950) (lf 1319069) (lf 1319069)) (node (lf 1477229061658451976) (lf 108856349065236) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 139654084772046) (lf 9224317903835385970762) (lf 139654084772046) (lf 139654084772046)) (lf 8043618169236979400728)) (node (node (lf 12819226767) (lf 97859890479112) (lf 12819226767) (lf 12819226767)) (node (lf 14027399313) (lf 9002776802378071228438) (lf 14027399313) (lf 14027399313)) (lf 69827377979451) (lf 8043564129339985739806))) (node (node (node (lf 43432789811215) (lf 10805411848) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639129) (lf 84669643309068) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357961242) (lf 1098971775351734308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359063)) (node (node (lf 49480036745243) (lf 82470620110870) (lf 49480036745243) (lf 49480036745243)) (node (lf 12819325103) (lf 891790796242845710) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 9002920928561263624234) (lf 1827025) (lf 1827025)) (lf 6346391609265000529936)) (node (node (lf 11678318759) (lf 141298653560874) (lf 11678318759) (lf 11678318759)) (node (lf 129207314800843) (lf 1107978974740693012) (lf 129207314800843) (lf 129207314800843)) (lf 16846315731) (lf 8855148809891132719132)) (node (node (lf 1466419) (lf 91262015537160) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9224317875248083648534) (lf 1744981) (lf 1744981)) (lf 9298289549712696230074) (lf 7600977379558972555294))) (node (node (node (lf 44533509398537) (lf 111061479538700) (lf 44533509398537) (lf 44533509398537)) (node (lf 67623924949019) (lf 91266713174028) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224362949183415074970) (lf 945866977925742628) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375473)) (node (node (lf 121508719730843) (lf 1107974029354909722) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564833) (lf 7305712371992677990414) (lf 1564833) (lf 1564833)) (node (lf 892965) (lf 9002902918560800620594) (lf 892965) (lf 892965)) (lf 7895981161854204739600)) (node (node (lf 129205167055019) (lf 108862456561734) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523106831) (lf 1098993765584617492) (lf 44535523106831) (lf 44535523106831)) (lf 1135043461982863572) (lf 8043591149838238384156)) (node (node (lf 64324987412501) (lf 93465736462344) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 1125984577425539098) (lf 65426781003847) (lf 65426781003847)) (lf 1153060609204125884) (lf 7600977387255553949740))) (node (node (node (lf 30238650343447) (lf 801729253887852558) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224227824150620029082) (lf 108858899480588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353237) (lf 7305676356389798494246) (lf 16980353237) (lf 16980353237)) (lf 3539325)) (node (node (lf 86441664369572614550765582) (lf 141300800765988) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1745101) (lf 82465788182548) (lf 1745101) (lf 1745101)) (node (lf 15772246187) (lf 7748542346939895201862) (lf 15772246187) (lf 15772246187)) (lf 6862891440528599253016)) (node (node (lf 1433647) (lf 1126015366369067090) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 747680004066017302) (lf 13893165199) (lf 13893165199)) (lf 1144050661371822294) (lf 8043708243428550230044)) (node (node (lf 65425170161687) (lf 1126010965704917000) (lf 65425170161687) (lf 65425170161687)) (node (lf 135804653068487) (lf 7453376403172240179226) (lf 135804653068487) (lf 135804653068487)) (lf 2105585) (lf 8043618184630142189620)))) (node (node (node (node (lf 39585103085577) (lf 88520215609352) (lf 39585103085577) (lf 39585103085577)) (node (lf 9076653869361651925142) (lf 82465788182540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 891803990382395428) (lf 14564368585) (lf 14564368585)) (lf 3375425)) (node (node (lf 84628054252200188107210772) (lf 137449758998548) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 78072573493262) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 801734199408476202) (lf 17114587351) (lf 17114587351)) (lf 6420169578360718196752)) (node (node (lf 3020234789) (lf 1157559255793827878) (lf 3020234789) (lf 3020234789)) (node (lf 14027399367) (lf 134148203511828) (lf 14027399367) (lf 14027399367)) (node (lf 139653681889454) (lf 9076897073632771997770) (lf 139653681889454) (lf 139653681889454)) (lf 8043744270026546003992)) (node (node (lf 3288703017) (lf 135247849226248) (lf 3288703017) (lf 3288703017)) (node (lf 49483795300435) (lf 9002812831175090257942) (lf 49483795300435) (lf 49483795300435)) (lf 69277555056698) (lf 8043600158137004769310))) (node (node (node (lf 42882966880271) (lf 88520215609356) (lf 42882966880271) (lf 42882966880271)) (node (lf 16711622837) (lf 97859890610188) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139083) (lf 909824986230177828) (lf 138003542139083) (lf 138003542139083)) (lf 3359067)) (node (node (lf 120409073901723) (lf 1157560354231730198) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 1098956382188896270) (lf 12819292319) (lf 12819292319)) (node (lf 1810641) (lf 9002956957358282653738) (lf 1810641) (lf 1810641)) (lf 7895918111459421437968)) (node (node (lf 26940786663461) (lf 1157560355573907498) (lf 26940786663461) (lf 26940786663461)) (node (lf 128657491853515) (lf 945853783786012692) (lf 128657491853515) (lf 128657491853515)) (lf 8389599349) (lf 6862945485923151052828)) (node (node (lf 3892740147) (lf 111055640756232) (lf 3892740147) (lf 3892740147)) (node (lf 102762974726248130400632852) (lf 9076897045045469675542) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727732084829) (lf 8855419026968287068190))) (node (node (node (lf 82209907429036952849055752) (lf 17247862796) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103916399648939) (lf 93465736462348) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369947) (lf 1126010965704917028) (lf 8389369947) (lf 8389369947)) (lf 3506545)) (node (node (lf 120958896832669) (lf 91268122460196) (lf 120958896832669) (lf 120958896832669)) (node (lf 1548449) (lf 9076599803072016171022) (lf 1548449) (lf 1548449)) (node (lf 16712081577) (lf 9002920932959310135346) (lf 16712081577) (lf 16712081577)) (lf 7527091316375616405520)) (node (node (lf 128655344124075) (lf 1157560357452955718) (lf 128655344124075) (lf 128655344124075)) (node (lf 12322848423588720590862) (lf 137447141638164) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1135043461982617780) (lf 7527109337371195686940)) (node (node (lf 103366442524850) (lf 909824986230177800) (lf 103366442524850) (lf 103366442524850)) (node (lf 65426780905495) (lf 7305676349792728727578) (lf 65426780905495) (lf 65426780905495)) (lf 14093889002893577273406) (lf 9298086849239174463532))) (node (node (node (lf 29688827412503) (lf 88520216379406) (lf 29688827412503) (lf 29688827412503)) (node (lf 4094124085) (lf 1098989367538040844) (lf 4094124085) (lf 4094124085)) (node (lf 16980353181) (lf 801732000385220646) (lf 16980353181) (lf 16980353181)) (lf 3473791)) (node (node (lf 105014031999119) (lf 134151224066084) (lf 105014031999119) (lf 105014031999119)) (node (lf 47284235075655) (lf 1107967979624251412) (lf 47284235075655) (lf 47284235075655)) (node (lf 62129722466349) (lf 9224281872839343685702) (lf 62129722466349) (lf 62129722466349)) (lf 6198817661073102192664)) (node (node (lf 34637770743823) (lf 137449758998636) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436465225) (lf 909809593067274262) (lf 5436465225) (lf 5436465225)) (lf 1144050111280234678) (lf 8855419025868775440412)) (node (node (lf 101717107957927) (lf 134148204101640) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 9076689881661633511450) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3547567) (lf 8043681238323460374586)))) (node (node (node (node (lf 42334217707533) (lf 93461307203592) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655833) (lf 82470620020748) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278171) (lf 1098969576328445988) (lf 51133398278171) (lf 51133398278171)) (lf 3506497)) (node (node (lf 118757994471574) (lf 765700457405693974) (lf 118757994471574) (lf 118757994471574)) (node (lf 8523341883) (lf 693632410356760590) (lf 8523341883) (lf 8523341883)) (node (lf 17114587295) (lf 7453376411968333201450) (lf 17114587295) (lf 17114587295)) (lf 7379400270195359711248)) (node (node (lf 1368103) (lf 801734202965245994) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 909818389160312852) (lf 1663051) (lf 1663051)) (node (lf 1974449) (lf 1126015363751706706) (lf 1974449) (lf 1974449)) (lf 6715326497336932417564)) (node (node (lf 11879702701) (lf 84664811470856) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 9002902903167637831702) (lf 120410953392339) (lf 120410953392339)) (lf 139105067032763) (lf 7822257243650597011486))) (node (node (node (lf 113811198828687) (lf 141297579147276) (lf 113811198828687) (lf 113811198828687)) (node (lf 1531963) (lf 7248052236) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 1107983372787269668) (lf 138003407855819) (lf 138003407855819)) (lf 3440993)) (node (node (lf 119859250954395) (lf 801729254693158938) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325151) (lf 7748380186566983991310) (lf 17114325151) (lf 17114325151)) (node (lf 2105561) (lf 1107978974741233706) (lf 2105561) (lf 2105561)) (lf 6862945479326081286160)) (node (node (lf 12416524455) (lf 97867340283954) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688525) (lf 108858899480596) (lf 51132458688525) (lf 51132458688525)) (lf 8389566517) (lf 7600833263271384809500)) (node (node (lf 1089973376620331187) (lf 135247849357320) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 134705007206611) (lf 765696601867190298) (lf 134705007206611) (lf 134705007206611)) (lf 68727329366077) (lf 8043618178033072422952))) (node (node (node (lf 46731190542357) (lf 141304022384652) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 909824986230177804) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369933) (lf 1126015363751493668) (lf 8389369933) (lf 8389369933)) (lf 3449251)) (node (node (lf 52228882915351) (lf 97859890610209) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 9002920913168100835342) (lf 2105529) (lf 2105529)) (node (lf 16644964520) (lf 9002956961756329164850) (lf 16644964520) (lf 16644964520)) (lf 7896125277042280857616)) (node (node (lf 59926403964941) (lf 1098989367538040865) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448463) (lf 6272586621870053474326) (lf 14027448463) (lf 14027448463)) (lf 65978684325942) (lf 8043618171436002656284)) (node (node (lf 134153036538034) (lf 1125997771565187080) (lf 134153036538034) (lf 134153036538034)) (node (lf 119311441748119) (lf 9076563780872066908186) (lf 119311441748119) (lf 119311441748119)) (lf 9445881521099733975230) (lf 8855419034664868462636))) (node (node (node (lf 118209782210711) (lf 1125988427059118094) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 1098993765584617484) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 7748542329347709157414) (lf 6376087583) (lf 6376087583)) (lf 5829855753602429288464)) (node (node (lf 8191210140627843104910) (lf 135248588226596) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118211393167559) (lf 945840589646282772) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175161551) (lf 1098987168515063878) (lf 16175161551) (lf 16175161551)) (lf 7895918115857467949080)) (node (node (lf 11879702695) (lf 93461307031560) (lf 11879702695) (lf 11879702695)) (node (lf 7583965201) (lf 1107967979624366102) (lf 7583965201) (lf 7583965201)) (lf 13872528070710259286072) (lf 6862945487022662680606)) (node (node (lf 135802102669479) (lf 1126035154961088520) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 945840591391571994) (lf 5973401685) (lf 5973401685)) (lf 3522833) (lf 8855419042361449857082)))) (node (node (node (node (lf 41784394776589) (lf 111061479538696) (lf 41784394776589) (lf 41784394776589)) (node (lf 3825541145) (lf 84664811470860) (lf 3825541145) (lf 3825541145)) (node (lf 67626072694859) (lf 891806189405683748) (lf 67626072694859) (lf 67626072694859)) (lf 3457353)) (node (node (lf 50029859676187) (lf 1157533965952270358) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228243487) (lf 9002704740385986658318) (lf 4228243487) (lf 4228243487)) (node (lf 1056857) (lf 9076689890457726533674) (lf 1056857) (lf 1056857)) (lf 8043483056850111528976)) (node (node (lf 3624206375) (lf 909820594022334506) (lf 3624206375) (lf 3624206375)) (node (lf 6040420427) (lf 909820588183601172) (lf 6040420427) (lf 6040420427)) (node (lf 16443662515) (lf 1108019656671527020) (lf 16443662515) (lf 16443662515)) (lf 7600770212876601507868)) (node (node (lf 11879686289) (lf 84669643309064) (lf 11879686289) (lf 11879686289)) (node (lf 119861130461395) (lf 9076707893861119770646) (lf 119861130461395) (lf 119861130461395)) (lf 9372081034555501134042) (lf 9150422816960100646942))) (node (node (node (lf 927837191354318991) (lf 93469293232140) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 34638576050203) (lf 765703198936973324) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 108858899480612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3539297)) (node (node (lf 51129237069845) (lf 945844442769276954) (lf 51129237069845) (lf 51129237069845)) (node (lf 96718788214909369626001440) (lf 7305676343195658960910) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9445732885817342951584) (lf 9224480015829785559082) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 6715389541134645952528)) (node (node (lf 31888924573739) (lf 1125997774183022642) (lf 31888924573739) (lf 31888924573739)) (node (lf 14832738507) (lf 111057922768916) (lf 14832738507) (lf 14832738507)) (lf 139104933028053) (lf 7527055294175667142684)) (node (node (lf 1482805) (lf 801734195516096520) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716114) (lf 945840589646364698) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 139104664395965) (lf 7527109346167288709164))) (node (node (node (lf 46181367611413) (lf 88520215789582) (lf 46181367611413) (lf 46181367611413)) (node (lf 138001260109979) (lf 1107983372787269644) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853197) (lf 1108019656671526948) (lf 14832853197) (lf 14832853197)) (lf 3391869)) (node (node (lf 34636696838159) (lf 108862456250404) (lf 34636696838159) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 1098956382189486094) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1925323) (lf 1125997771565662258) (lf 1925323) (lf 1925323)) (lf 5829873772398985314328)) (node (node (lf 11812577450) (lf 115459526328402) (lf 11812577450) (lf 11812577450)) (node (lf 14966972619) (lf 693636813235109910) (lf 14966972619) (lf 14966972619)) (lf 140204444672183) (lf 9371783744745506291740)) (node (node (lf 65424767508503) (lf 945866977925742600) (lf 65424767508503) (lf 65424767508503)) (node (lf 122609976631447) (lf 801725403315453978) (lf 122609976631447) (lf 122609976631447)) (lf 1056881) (lf 8043618181331607306286))) (node (node (node (lf 117659959230615) (lf 97867339808788) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685107373) (lf 135247849947148) (lf 12685107373) (lf 12685107373)) (node (lf 8523604047) (lf 9224281855247157641254) (lf 8523604047) (lf 8523604047)) (lf 6862873421732043227152)) (node (node (lf 270365) (lf 1157518573862993958) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 1125984577425457172) (lf 1646665) (lf 1646665)) (node (lf 16174932143) (lf 9224471024023693590598) (lf 16174932143) (lf 16174932143)) (lf 8043555118842196099096)) (node (node (lf 11745452175) (lf 82464848642056) (lf 11745452175) (lf 11745452175)) (node (lf 14027448465) (lf 9224119716864478986262) (lf 14027448465) (lf 14027448465)) (lf 16712114393) (lf 7600833264370896437278)) (node (node (lf 100617327796375) (lf 891790796242665484) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 1098962979259252762) (lf 5973385289) (lf 5973385289)) (lf 3522841) (lf 9372026965513663807564))))) (node (node (node (node (node (lf 40134926082057) (lf 93469293944874) (lf 40134926082057) (lf 40134926082057)) (node (lf 135801968320663) (lf 7247921164) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384969) (lf 9224480007033692536858) (lf 14564384969) (lf 14564384969)) (lf 3490079)) (node (node (lf 48929945346069) (lf 17247862804) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091061) (lf 78067741655054) (lf 16980091061) (lf 16980091061)) (node (lf 17114587355) (lf 7305712387385840779306) (lf 17114587355) (lf 17114587355)) (lf 5829873768000938803216)) (node (node (lf 1319065) (lf 945847192018108454) (lf 1319065) (lf 1319065)) (node (lf 14027399367) (lf 111055640756244) (lf 14027399367) (lf 14027399367)) (node (lf 139654084772014) (lf 1098989367538319434) (lf 139654084772014) (lf 139654084772014)) (lf 9298077831044803428376)) (node (node (lf 7010555477762724118670) (lf 115454224007176) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948497) (lf 9076563778673043652630) (lf 16174948497) (lf 16174948497)) (lf 68727731871803) (lf 6862999530218191224862))) (node (node (node (lf 43433863553039) (lf 17247862792) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622839) (lf 1107970178647539724) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 1107978974740693028) (lf 121510733439179) (lf 121510733439179)) (lf 3424599)) (node (node (lf 49481915793435) (lf 88520753250326) (lf 49481915793435) (lf 49481915793435)) (node (lf 12819325087) (lf 909805195020763150) (lf 12819325087) (lf 12819325087)) (node (lf 2105567) (lf 9076707904856236048426) (lf 2105567) (lf 2105567)) (lf 6862900443329807499280)) (node (node (lf 12215189671) (lf 1098971776224755754) (lf 12215189671) (lf 12215189671)) (node (lf 1053962173398221003) (lf 1125993373518610452) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16846315699) (lf 9150296715071022415900)) (node (node (lf 32439284441139) (lf 93461307228168) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369429) (lf 1098960780235997206) (lf 48933972369429) (lf 48933972369429)) (lf 9372076526007534436538) (lf 8043708244528061857822))) (node (node (node (lf 82209907356971112272592904) (lf 115459526115340) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 67623924883483) (lf 891806189405683724) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224371956382669815962) (lf 111057922768932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408241)) (node (node (lf 120957017759898) (lf 1125988427864424474) (lf 120957017759898) (lf 120957017759898)) (node (lf 2105535) (lf 7453286324582622838798) (lf 2105535) (lf 2105535)) (node (lf 958501) (lf 9224263847445717893170) (lf 958501) (lf 958501)) (lf 9150359758868735950864)) (node (node (lf 102266259734699) (lf 141300532609094) (lf 102266259734699) (lf 102266259734699)) (node (lf 52232104534087) (lf 1126015363751493652) (lf 52232104534087) (lf 52232104534087)) (lf 1135043461982863540) (lf 6863008536317934354460)) (node (node (lf 64324987297813) (lf 1098971775351734280) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 747682207786909722) (lf 47834326425623) (lf 47834326425623)) (lf 2089087) (lf 8043699245025388494892))) (node (node (node (lf 47830836387863) (lf 891801246435426318) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150619963546) (lf 1107994367903711244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832803997) (lf 7748398214159633039398) (lf 14832803997) (lf 14832803997)) (lf 3359103)) (node (node (lf 87421577519247) (lf 115459526115364) (lf 87421577519247) (lf 87421577519247)) (node (lf 14228750536) (lf 747680004065902612) (lf 14228750536) (lf 14228750536)) (node (lf 8389533805) (lf 909835983628353606) (lf 8389533805) (lf 8389533805)) (lf 7526974227183351070744)) (node (node (lf 26941189349415) (lf 134151224066156) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966972559) (lf 765694402843934742) (lf 14966972559) (lf 14966972559)) (lf 1144050661371822262) (lf 8043744272225569259548)) (node (node (lf 65424633159703) (lf 115455969345544) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 7748524308352129875994) (lf 135804116066455) (lf 135804116066455)) (lf 3449251) (lf 8043744285419708792884)))) (node (node (node (node (lf 39585103151113) (lf 88520752545800) (lf 39585103151113) (lf 39585103151113)) (node (lf 9076626847213796245654) (lf 801723200399654924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368537) (lf 909818389160312868) (lf 14564368537) (lf 14564368537)) (lf 3408193)) (node (node (lf 84628054252200188107210760) (lf 725164212468531222) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 675618011847245838) (lf 4228341815) (lf 4228341815)) (node (lf 14967038111) (lf 9002812842170206535722) (lf 14967038111) (lf 14967038111)) (lf 6641530507245635469328)) (node (node (lf 3557105701) (lf 1107976778603741222) (lf 3557105701) (lf 3557105701)) (node (lf 14564270279) (lf 135247849357332) (lf 14564270279) (lf 14564270279)) (node (lf 1657395039200477232) (lf 9224471026222716846154) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 6346391615862070296604)) (node (node (lf 3288702993) (lf 137447140917256) (lf 3288702993) (lf 3288702993)) (node (lf 5772050515) (lf 9224173760060007530518) (lf 5772050515) (lf 5772050515)) (lf 68177976049722) (lf 7379535385880762466334))) (node (node (node (lf 42884040622095) (lf 10804690956) (lf 42884040622095) (lf 42884040622095)) (node (lf 12416524441) (lf 108856349065228) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066955) (lf 945853783786012708) (lf 122610245066955) (lf 122610245066955)) (lf 3473755)) (node (node (lf 102265185861787) (lf 1125988427595989014) (lf 102265185861787) (lf 102265185861787)) (node (lf 17114325175) (lf 1107963581577854990) (lf 17114325175) (lf 17114325175)) (node (lf 2105565) (lf 9076743933653255077930) (lf 2105565) (lf 2105565)) (lf 8043492064049366286352)) (node (node (lf 22542605918217) (lf 891810593559330866) (lf 22542605918217) (lf 22542605918217)) (node (lf 128657491869899) (lf 97863783038996) (lf 128657491869899) (lf 128657491869899)) (lf 68727597867093) (lf 8043537106642709839900)) (node (node (lf 3892756531) (lf 115454224138248) (lf 3892756531) (lf 3892756531)) (node (lf 12544308438262711230484) (lf 9224470997635414523926) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 68727732019293) (lf 9150566932148176764958))) (node (node (node (lf 114359947894926) (lf 134151224066060) (lf 114359947894926) (lf 114359947894926)) (node (lf 103916399648923) (lf 1098971775351734284) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869853) (lf 115455969345572) (lf 6241869853) (lf 6241869853)) (lf 3539313)) (node (node (lf 1302559) (lf 93461307228193) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 9224173755661961019406) (lf 2105533) (lf 2105533)) (node (lf 16174882985) (lf 9076707909254282559538) (lf 16174882985) (lf 16174882985)) (lf 7896026197850478526480)) (node (node (lf 1417261) (lf 1126008769299300422) (lf 1417261) (lf 1417261)) (node (lf 114912858300615) (lf 1108019656671526932) (lf 114912858300615) (lf 114912858300615)) (lf 2023543) (lf 7600896313666168111132)) (node (node (lf 1098981675520925874) (lf 945853783786012680) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 103367511432038939215151126) (lf 7748398207562563272730) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14093889002893308837950) (lf 9371873825534146887724))) (node (node (node (lf 47281013456919) (lf 141296774512654) (lf 47281013456919) (lf 47281013456919)) (node (lf 4094124061) (lf 1107996566926999564) (lf 4094124061) (lf 4094124061)) (node (lf 6376087639) (lf 7453376409769309945894) (lf 6376087639) (lf 6376087639)) (lf 3506559)) (node (node (lf 122606218043535) (lf 134149076582436) (lf 122606218043535) (lf 122606218043535)) (node (lf 5235081287) (lf 1125982378402168852) (lf 5235081287) (lf 5235081287)) (node (lf 7315497005) (lf 945864780647383110) (lf 7315497005) (lf 7315497005)) (lf 6641539518842936737816)) (node (node (lf 34637770711055) (lf 141304022384748) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465169) (lf 945838390623109142) (lf 5436465169) (lf 5436465169)) (lf 2039929) (lf 9150566931048665137180)) (node (node (lf 101717107957911) (lf 135247849947144) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 9224263834251578359834) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440913) (lf 8043708259921224646714)))) (node (node (node (node (lf 42334217805837) (lf 93469293232136) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639543) (lf 1098960780235292684) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978075) (lf 1107976775717404708) (lf 67626206978075) (lf 67626206978075)) (lf 3522881)) (node (node (lf 118759605141657) (lf 1157518572789252118) (lf 118759605141657) (lf 118759605141657)) (node (lf 4228309039) (lf 6567734522651896659982) (lf 4228309039) (lf 4228309039)) (node (lf 778329) (lf 7748524317148222898218) (lf 778329) (lf 778329)) (lf 7526974222785304559632)) (node (node (lf 30239724216359) (lf 891806195512819754) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 945847186716147732) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577896691) (lf 9076897078030818508882) (lf 16577896691) (lf 16577896691)) (lf 6862900449926877265948)) (node (node (lf 11879702697) (lf 765696601867108360) (lf 11879702697) (lf 11879702697)) (node (lf 133605092925651) (lf 9224263832052555104278) (lf 133605092925651) (lf 133605092925651)) (lf 140204578857147) (lf 7896044219945569435678))) (node (node (node (lf 95668115996815) (lf 17247272972) (lf 95668115996815) (lf 95668115996815)) (node (lf 67624059232299) (lf 134148203511820) (lf 67624059232299) (lf 67624059232299)) (node (lf 120410684874907) (lf 1125997771565187108) (lf 120410684874907) (lf 120410684874907)) (lf 3473761)) (node (node (lf 119859250970779) (lf 891801247240732698) (lf 119859250970779) (lf 119859250970779)) (node (lf 516153) (lf 747675610717143054) (lf 516153) (lf 516153)) (node (lf 1777825) (lf 1125993373519151146) (lf 1777825) (lf 1777825)) (lf 7527028265980833103888)) (node (node (lf 101166882300070) (lf 141299190431794) (lf 101166882300070) (lf 101166882300070)) (node (lf 59928551710733) (lf 1098987168514752532) (lf 59928551710733) (lf 59928551710733)) (lf 7852433461) (lf 9371720694350722990108)) (node (node (lf 133053122248883) (lf 137447141048328) (lf 133053122248883) (lf 133053122248883)) (node (lf 16443416787) (lf 801725399423025178) (lf 16443416787) (lf 16443416787)) (lf 114852675792889672658419804) (lf 9371864816135868874792))) (node (node (node (lf 46732801155093) (lf 88520215658510) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001528610987) (lf 945853783786012684) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241755165) (lf 134148204101668) (lf 6241755165) (lf 6241755165)) (lf 3473785)) (node (node (lf 34636696870927) (lf 97867339808804) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 945833994321805326) (lf 1450145) (lf 1450145)) (node (lf 16107765928) (lf 9224317890641246437426) (lf 16107765928) (lf 16107765928)) (lf 9150503874056812068880)) (node (node (lf 59926403915789) (lf 1098989370558283850) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439695047) (lf 6567734527049943171094) (lf 122609439695047) (lf 122609439695047)) (lf 69277219209270) (lf 8855274910680699322396)) (node (node (lf 134153036562613) (lf 108858899480584) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441649815) (lf 9224137733462011756570) (lf 119311441649815) (lf 119311441649815)) (lf 1056895) (lf 9298140892434703007788))) (node (node (node (lf 100066162573463) (lf 88521021014036) (lf 100066162573463) (lf 100066162573463)) (node (lf 4094009373) (lf 1108000964973576204) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 909818391442309158) (lf 6376054863) (lf 6376054863)) (lf 6198790635077291409424)) (node (node (lf 8191210140627843072142) (lf 137449758998564) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13826064583) (lf 84669643309076) (lf 13826064583) (lf 13826064583)) (node (lf 16175161519) (lf 1107994367904022598) (lf 16175161519) (lf 16175161519)) (lf 8043492068447412797464)) (node (node (lf 11879702671) (lf 115454223941640) (lf 11879702671) (lf 11879702671)) (node (lf 14027448525) (lf 1125982378402283542) (lf 14027448525) (lf 14027448525)) (lf 13872528070710125068344) (lf 8043537107742221467678)) (node (node (lf 105015642841255) (lf 693632409685573644) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401673) (lf 9002956948562189631514) (lf 5973401673) (lf 5973401673)) (lf 3375385) (lf 9150566947541339553850)))) (node (node (node (node (lf 41784394874893) (lf 115454224113672) (lf 41784394874893) (lf 41784394874893)) (node (lf 8120639513) (lf 765696601867108364) (lf 8120639513) (lf 8120639513)) (node (lf 50033349713947) (lf 909820588183601188) (lf 50033349713947) (lf 50033349713947)) (lf 3457357)) (node (node (lf 50031738724379) (lf 909815645481811990) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 747675606019506190) (lf 8523341871) (lf 8523341871)) (node (lf 106390194915959185433296928) (lf 9224263843047671382058) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 9150287701274697891856)) (node (node (lf 3624255527) (lf 945849391041364010) (lf 3624255527) (lf 3624255527)) (node (lf 6040436811) (lf 945849385739436052) (lf 6040436811) (lf 6040436811)) (node (lf 16846348531) (lf 1126034055449444460) (lf 16846348531) (lf 16846348531)) (lf 7822131141761518780444)) (node (node (lf 11879653521) (lf 1098962979258581000) (lf 11879653521) (lf 11879653521)) (node (lf 133055269994707) (lf 9224281846451064619030) (lf 133055269994707) (lf 133055269994707)) (lf 9372081034555501134010) (lf 9297996769550045495326))) (node (node (node (lf 113261375897743) (lf 141298653020172) (lf 113261375897743) (lf 113261375897743)) (node (lf 67624193450011) (lf 801731996492808204) (lf 67624193450011) (lf 67624193450011)) (node (lf 8191345281055680184474) (lf 1098987168514752548) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391845)) (node (node (lf 51129237069837) (lf 88521021685786) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 7748398200965493506062) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 7453376416366379712562) (lf 1990891) (lf 1990891)) (lf 6862963493724590800912)) (node (node (lf 3087368235) (lf 909835987185123398) (lf 3087368235) (lf 3087368235)) (node (lf 120960239378634) (lf 1107996566926999572) (lf 120960239378634) (lf 120960239378634)) (lf 139104933028021) (lf 7600842270470639566876)) (node (node (lf 33538661834789) (lf 891806189405683720) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 84669643391002) (lf 1761367) (lf 1761367)) (lf 1153060609606975708) (lf 8043618180232095678508))) (node (node (node (lf 46182978224149) (lf 141296773922830) (lf 46182978224149) (lf 46182978224149)) (node (lf 138001260044443) (lf 1125997771565187084) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353243) (lf 1126034055449444388) (lf 16980353243) (lf 16980353243)) (lf 3416479)) (node (node (lf 52228882882575) (lf 108860308766756) (lf 52228882882575) (lf 52228882882575)) (node (lf 14295867593) (lf 1107963581578444814) (lf 14295867593) (lf 14295867593)) (node (lf 1925291) (lf 9076897060438632464434) (lf 1925291) (lf 1925291)) (lf 6198808653873847435288)) (node (node (lf 103365905588394) (lf 1098993768604794962) (lf 103365905588394) (lf 103365905588394)) (node (lf 122609439694991) (lf 9002704744784033169430) (lf 122609439694991) (lf 122609439694991)) (lf 136905775308983) (lf 8043681221830785957916)) (node (node (lf 30239992635415) (lf 111057922768904) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 9002812833374113513498) (lf 135804116164807) (lf 135804116164807)) (lf 2105599) (lf 9297996778346138517550))) (node (node (node (lf 117659959279767) (lf 108862456250388) (lf 117659959279767) (lf 117659959279767)) (node (lf 12685107357) (lf 137447141638156) (lf 12685107357) (lf 12685107357)) (node (lf 6375989279) (lf 945847188461338662) (lf 6375989279) (lf 6375989279)) (lf 7526956208386795044880)) (node (node (lf 270361) (lf 801732003941990438) (lf 270361) (lf 270361)) (node (lf 44535120453641) (lf 91262015537172) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114685615) (lf 9224480031222948347974) (lf 17114685615) (lf 17114685615)) (lf 9150359763266782461976)) (node (node (lf 105015105872015) (lf 84664140333064) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 7305676347593705472022) (lf 14027432137) (lf 14027432137)) (lf 9445854497302812229816) (lf 7895981169550786134046)) (node (node (lf 135801968418983) (lf 78072573444108) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385241) (lf 1107970178648211482) (lf 5973385241) (lf 5973385241)) (lf 3375389) (lf 9372081008709192351820))))))
set_option maxRecDepth 524288 in
private def p23519 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172e2eb85ca8b9b175c2e645c98bae1722023c101008d0136080804c80930404024409181fe0242046c0ff0119023e07f808e8b7317642dc45b78bb216da303c63b0c0d188632586208c3f192c30f46378caa18da313c6550c4d186e32a861a8c7b197c31e462d8cd218b2264c643099118f631f84c88c6f1904264449f8c7a127a31ac637093d18ce31a849e8c6318cc24f46158c62127a15ec6150579184e30982bc81c303ec07040e381f6038a025c1010095039607d80e490df121443748878bc2221a3aec1010eb914462ee8510839f08a40e7405182120142027c109009d031e08280c681ef040c07b40f3820603ca04bc107012d025608380948b8b17842e2457f8bc615fa078c10301e103d608180f48bab177c2ea45c38bc2170a2e0c5e10b8116fe2f085be8ca7240c48d4617857a127c32986169b8f1314680460d8c1a0af230cc2bd0c32185a6e2c0e70071370e1b282fa9b832dac6d88bb89b7f104c18f4d4d82ca0532695c51b0981349e11a81ae9a4b104c1c9494985b217942f18d2a921b07640d7490b89c635222b0c0770ac201e2484c043005d240e26f85df0bca14141a089031a9a1cac4a4490389be3494693890b1a4a349c48185df0bca137c282834112120bca485c4c10a36242c261890c9a4f177c2f284df0a0e05946934dbd88420e426d2cda50acd36ee29484c09b7310841c946298c42192c3144db7886e0cba488cdb7125924264888903078a24226dbc921078a246a4a6c41d063d22b6211831e91470d04179489d914622744a648a3914622b26dac165023d250e0a88140913b250c1e4889c91470f141e688a292c70f1c17948ad92c60f1c4564db381ce01fa6d8c0e7016d36be1e682f29b5b091c0a14dab8b060c7a6d4c0cd015d369e073803e8f7b0efc17947338f7a1ccc00986be90ab05540a04801862a200421188549b4b076408f48c18f7a1f1e2c487c69003200446047d78f7e16143eb485590aa0cdc4b746cb8d961b4c01486a89b47009401387849b4303f402a821d0121367e001818f00221f6a29cc5390981362e14480cc9177078408f41f983f206ec1538076910f0a342e1486f86ee362a426c37f08ba12f2287c5dd0a1d08b62f0822d0a7e15fa066c105019916ee13c85ba906b1284252833e8ff703ec1b580290c8b127c32280e48f67070c0e38b288be3087c201849f0be202323d0c17902991dce4b488e9038e221a2f9c63b0be51d760c9837500911536171854c8e6f0f8403c46038c76180a395c517098113b627687730eba028439544ed8f661e8404e87fa815702ac27687368f67027c04d87b2904f091c0a047378bbe0b64167884d02be1b2639b86a1002e1b2239bc013002a1cda400c8bb066e20d23ffc5e30bbe07fc29185668bf319542fc46118c220af23fec5e50bc634e23edc0ff012201343dbc5f90caa17ba304c6690c11180607e809d08ea180406145fb8c7617ea3b1c5e50bbe060c28346458bda18c22f8c5f90caa18d22f4c5e90be1181632285ed8cd21812276c5e50bc2177c2f684ed10011c2620e83928beb127c2bb85e70c6913b627687da8bdb17942ef84e909e21f6216dc2070ad502ae2ef85e10ffe17943fe82d9059e02ac0b187c909d6209a065c5ed0be902ae16a82d90bbe1c243db81370bc21ffc2f287fd097212bc16d82cf02c601443e486d909d63664426801100861d8c43780cb02f2051c05580368e13177c25c84b505b60b6416a80510e121b62692c4df1a491c2600080970e1119262f486489b3b14ac0eb461d8c9618722a6c5e30bc20b54167854d0a8a14740e6451183260dd4288465d8cbe19726cdc4b905b60b6402845fd8bda17f26ccc925109a05444744d978a4e09740dd4d9584ba02ba6c9c0e70161364618582f69b1b077c08f494787c20bea2a8c41d07210fe64a3834910dd085e1fc85db042e0a5c2a88d8c819304140644639893e18e431a4d8f893e363c2e54d5d893e35746c7c6670c61363615e86390c21361e6be85ce909f361c21f484b9096130c4274889910a130c4444d8b86420da2307c60f057936260b5811a9b0b0de46c284bc9b0f0e741cf8525088535f66be82bc9b0b0c241b44d83848606ba329c5ed0c7918e62ba85e78bce194a300c49f0c02197c31946238cbe188a2f5c5eb0c72127a6c0cc41078e314a6bfc4a306d135f630686678cd2199a6bdcc55083e31326bcc527037535de47b88f905b935d626885449ae7147c2604d7189c613020e7c283039d024e083809291fb23ec47e82dc9adf317c2618c5a9adb130c6234d6b878e0bc26b4c4e50981359e26f84c09acb13941974d6389c6358a305c6690c15358e12d814c9ac3136c2604d5f8ba215b22e7c5d708fa173a6aec5d70b9d356e2ee850f057a192432586129ab314841d14d578a461302312c6690c4935560b5813e9aa705ac0a14d5187c201fa6a7c41f063d35362f285e309a60bf41774d4b8a3213026a4c5250981351e2f285df0a0935161e282f29a870c2c17c4d418a4e130269fc0bb014d34f61e283929a7707840d74d398616134a69bc337063934d605d806091e3130c26288f09a67070c0d64d3186620c72494c4c31251349e2f18d290235252669389489a5f055c19b8d2d8176007a695c2d5026e1352694c12b09a9349e26189469a4b17942ef817b0a0d) (q (ReplayFast.packedGroup 6 0x15aa2a6c5c309b614ee6a585c48a0b0f9c17d44bd8a760a1c26084db0b850b7622e846307410b3e09a81f5024d02ae0558e54858f02ac426426b81563612134c0ab0979075605582dc83a709a415f826a8193075416481d28157032474780ab0a3223c42a640ab8a0a02ac06484e10bc2177c16782c70b3a167c21d82608a0b02ac06482db89c23502064c0ab0ee612fc7418d4706821eec32982f31d1e1eec3b980c9125a148449084bf01563a0c32985e50bbe141c28283bf078e0b6c44b40c981561dcc25f8d470f763a0c32983410a9e032431f82f281931dcc3dd8e8f0192146c49447bb8f763a3c41b47bb8ee6179425f85df1c36141a064c0c90f761dcc7478925048624dc28e87d08f771eec26287df1d1e234a3efc773097e17942ef8e310a0d1eee3b984bf0bca177c28381651d1e1eea3ebc41306820cba3e8c969098e23a23e7c9530f611f2e04e875a8f77050c49245e38bc61f7a3c0c2430285178e3f085830fb9153647485e50bc6131c4b4854d09a51dce055876389ba1302336c66d0a1d1c5612181ac8dc712041508d8e89e31204150861689d31c5403386e289730efc6e444b58a3e35c2257c6670b99129e21c80b087f31c3c3c0809f0ef10b8e271825f029502ae3fe80aa85b30504278858e85ab09c430b40ab8972129c1fc83690156136c3b18948815702ac064c96f098a23e2055c4e90bca178c26984b9094e0fe41b483411206239425782d9059e25243b181831b36056c25f80ab006e0b8c2a680e7019a0b3c16a81d712060b640ad85810bca178425a84a7058e032413180ad06361ffc1d083f1113a1eec3e987730fa103266df80b4815712e4257833f0b0223942f084a7059e0b1c1338443019202ac46088010fad13a6481883687f325242f285df0a16351c26d8183120620dc48182cf05b2056c47283f90bca17842ef831b0f961f3c3e684e91b550fe6472885f098a0fe242fc8e10692217a16dc5e30bbe0b6a748c1df035539fe2718e7e9d1f1ff44814e8d8a3a1302745c3e70415254e3fc809b0ee123964a984c511c91dce27487729d1307f403b4dab9b5625ba743c0cf02ca00fa742c43706591e2e3cb878b00d21bc26ccc5b50c2d20fe1a482ee906f366441f88d302aa20da41fc15302ae20fa282c5e50bbe0b64163818706c21412741c5e50bbe0d642824e818cba18c273fc25f029939f6190843c9cf709640a64e79883a0c72336c6490cd90aee08086350c6617a42fc804b0576024273bc45b088539d601a8e709ce70c3c17c840909a539c615880f49cdf149421c83a09cdb00fc735c0391cd306640284e6782ca3742732c3c91bc9398e03b840b012d398609d81ac9cbf07640934e5d8872388a72dc1e3035d39661a0850c9caf03cc01f4e558506065416e4e538b4e167c22f8e2c9093212442382dc8a8714642a185a49ca307840d54e4f82aa04fa726c1c5035539061e68e409c9703a41084e4983b20472723c3c903ce01ca722c3c505e10dee1bd82f69afb35f42e64e43879239060f38de49c7f0f2471b4e3d82aa007271dc3cd1bc938e61db83a09c6f078c6f24e3586360cdc5194e338ade1552718c165028538be2d3859d05021712716c2870b89089e113857e89df0d4470642139c4e13bc26284c31c323142107c2130582083a715c2411a7538a62618b729c4f14946b0461d8c3a18d2712c3b7073d388e29283a29c4304d40924e1f826a07cc0934e1b82ca04fa70bc41f0639380617e82e69bf70c2c6f1cd4305ee0efc6f14dd589862ab2277ce171c0213bc2628dfb0986386c6f384db1a962ab40c1812903b2375270ec5c70aad37ee70b8e01098a130c70d8dfb05e5386e61f8e1989b6352a70bce0106160bdc6f1c34106360c2c1988de305cd38562618c3e9c2705d4708c1330249383e1858da09c1b0c1c17b45a386160b9a2d0c5a3097e1682703ce070635382e1dc8e09867e0b9a703c337145137f61df8d429bef079c08f46078c0e0af26e0c341019e00fa277cdf709de055426d8d41098a370445d8a2c9b83136c6a0813b1a7628b2277c4db1bee13bc70084c5098637046fe813f03ce05946ea4dc189b635040a0813f02ca05ac6e0864b09b6381c7024dd59baa0bca6e9c3411ba5381e1798d4b06822f046d38b729c0b352c5564dc1846a2a9461582410726104c6e044ef898a0c2c17b834106ca38140b5813f09de0c6a702c65513f1380e0b5811e9c030efc6a183c5098a37fe26d84c31bfb352c61f4dfb862e0e4a310c34d0c4218d26fcc2fd05e137de26284db098214646fac4c3182937ce204857e9be308d40574def898a30326f6c1c30355154e11a81d903750a6e2aa85530bae0a6c6f5c9110b9937a609581269bcf0d2418d4de5810601c26f1c3a5071d378607380369bbf04a409280e91bbb088c106428d88da0a340664ddb89b635026ecc2ad01ed375e1e283c916d537561a085571ba7171c2864dd183b204a26e7c31f077e0d0417d4dcd86820c7a6e5c183024937261d5838e9b430d0417b4d9f8086007248dc241035d1fee14e87fa922317ac3374669846a050a32fc52704ba06e232ac3370635192e20f83928c870d24179464186e6367a2f8c0ff0be1180622786008c7f240c488463b87fe36822ddc5d90b7515de2ed85768aeb176c2ba40c381fa030a060c0fd0181) (ReplayFast.packedGroup 6 0x20ac00180010ebe134439741e9800220aa023c5a9096e12a416982c5008e17542bf84db0a321692023c103020a1c8c2c18045020e15742ad874900f601942e888ae808b12a40818105058a041c2c080470baa07a42ac855d0ab601ec022823f048e160c20b809b0ece1d2403583ce882f040c083807b0f1a1eac03483cf9ace225211fc103020e01ec25882cd0b02170c3cc87f90fe61fa403588a70b5615e445440458b0212a416285d50a9e12c416685c3020603e408384170842106c11f82bb0a5a1764022809d08f61e2c3cb83fb0c66189c1e740458bb2040c083807b021203e408287170d261d1c3a98065042a0a641fd83cf114e18ac31285b10bfa183430a8045011d08fe08181050b0d07a602384b1059a16042e18103020a07a411f85878142027c2c38728847f160425482c50baa153c08481050b5a08fc23d809d0d260dd41b7875709f21d3a11fc23f057516be08481030d4e064c3cd45ad820604143ce809d0eb114b608181050f9511ee08481030d4e0dd41b7879b09f21e4a15dc103020a041c372809d0de108fe20d841701f214b211cc75d017602320f4c58109520b1402385d50a9e12c416685c30206041415d8245047208fc2d681e90ede026c3d741e98b06153c08480f9020a176c10f84030aea194432b865b0c12192430c85af0a5a184c04d847f08f6035434e87650ece07a40c585030ac61ce2309c10902061abc3db818b0f5a13ec3c245af8212040c2d7809b0d5e1edc1b787ad09f21e9a2d7c109020a1a743db836f0eda13e43b245ad848e12c416685810b86040c08285e30ee216b42d78967124617a626f872a8bc7026c22c87b08b07040c08281070dee026c375452d8bb6087c20186388577042408180f9020a041c3cc86d10ff21d5438287f70bb2116410f84030aea195c32c86490f6e1fd427c87ef08fe0dbc2f5404789620b342c085c30212040c07c8105020e13b42eb87cf0b061e6436887f90eaa1c1424084590a5a064c0c8818b0fea1ed42f184cd099e13f43fb87ed0fde100c0018373004a18d415d85e90176011a296c1050eaa12c416685810b861fe422c827902061e6424082a1020e1c1408486d10bae03e430986190cb6193c3fa852d0fee132c3f683730802185a296c4b1059a16042e187f9020e1c14201852d0aed193e07c86190c9e04243db86d08c27040c3cc8481020e1c1408486d10bae03e410e821f0f6a1fdc26687f506ea134428787ed0c9a10042f5404b809617a430947cf820604142c485850f9d160e08181050b061f2e3e5879e9e130b3416b81629e0f0f146e44195832a058a782c0fd02020062781c22b081e025a780c17902493bfe26f85089dfb38642ea4efb80ea123c0794ef989ca0caa77bc19d00a10eee1dc83bb04d13bd626f817d02993bce1038dbe9de30be41bc82fa9ddf0a0c0e64eed865a0ddc1974eeb88ba0cfa774c061013e06b224ac4950ba93b9e6db8437097e0e8a717c1b9044206ea711c4e11c5d1f861bb852505ba149471187e107413b961ea839c9dc7137419744d78616135a770c1d91bd2044a745c2d302060b1408380771d1601e276fc23503593b76084810300713b6e1e483929db30efc03c4ed7878a0f1c4554ed5878e3722769c3c707253b4617e812b09b13b3e26188a692bf257c261895c9d9b13943954ec59d8a2502765c109020605f41b0803c9d930424081835b00713b1e435843710b53b1621b88b690670b4c16682d7058a212421b88329d8707040d647378206041c39b45ff8af2151a060c0c101c217b42ff4ec18bf2184275fc4810542038a75ec2790b713aee28e81b69d73008c42e4eb7868200e275ac055071d3ace0d881cc8b3f149c128859e9d6308940934eaf84520884093424f83aa093c1064ead81ce36c4755c0af1d5311840664161836e09ec0dd415d82ba0b2c0b047b783260dd428743f3843e100c04787b700950fbe1f984a307dd3a9e25f8129024e06dc0dd82a5032e08a40e581d49d4b103420282f89d470d6c1954ea185f6142428584db0bbd3a7e26e83610655080e10181289d3b0f1c1c74e9b88be170a74cc37d00a1239627282ab11c93a5e2d085a70a32171274ac28102950abe15785d4858f120c1634e93891e39c2740ce810b713a3e26f81489d1313944818149054a065c0ea4e8388d6033272ac4670199386e20283f09b7f060c0944dab845e01da6cdc083001d24b60bc84df125a1e826c7c4351c4536160a6827d0291351e26f850c858f101c163496f867a0c241344969840e2da24a4c4e5126f0534496c12502920a8c11188e8925305344748148924b0ab403a848f01ed248626f817b12421ffc15380f7029204a409281f311d11ffe26f87fe9243124c24a850c920713940a548f9868223c6020803a91d3066c13e81d491cb0a8c0a648e185ea0da2469c8b3017621e2460c103020e3a2244ec103020a096405748978212040c42fc179006d213616682d702b520de13180ae8e17042408181070e161a0c01286f4900314a41cf47ff82f605323fec48f01e11f8620287df891609a23e8c5d10ac91eee178800f023a0efc04081d900f91dce29381b88ca7077c08e463f80a206640a445e5880a0e541f645e187c614841cf45df891a0abc2b185d4882306740b14233882208cc04b459d834601422b5c4110816))) (q (ReplayFast.packedGroup 6 0x185c2f585b50cb215da06ac109020a1a4c415800300021d2c268872c81a719b42e640bf8206041405e84ed0bae012c0848047013a1a4c23a82bb008a08fc2e6852d0b4219ac3378671089a25b42f380bf0b5a13340f4872c817f0424082869301f2087c20185770bd616d41b786190e9e062c27e873a817b012c0848105008e02743498475008a12dc169810301f202f43ab84fb09f213cc11f873b0e9e00f405f852d0316008c1b7886d10ea17642e88e1910e615fc43885ad0ae215cc6cc40bd820a011c04e82bb008a12dc25482d302060b1408380bd0b5a139c147874700f6019445785d1044d02f60848105013a1a4c1ba81930bba11d415d80f9080602f4082844d047e1d6a05fc105059a12c422684490eb61d4429c85c4817b17ac046c64d0a1d012e0848105008e027434982bb008a040c15c82a101ae034c14e829909da1cec3a384fb09ce1d5c2d6837507e6000439684f70242046448984ff0ba2161a023c103020a011c3cc808d0fea012c150829d09da13ec3ee404b820a011c3aa81030f3202343fa823f12a609e422c81070e0a012c3fb8403043e073c08486d1008a03e405e84ed0902173433786710bd618641b7818b0fde13f43ee40bd82121b44081879901f213ec27c87dd0fde062c23f836f0c2d023608380470e0a012c3fb8403043e073c082875502121b44081879901f20b3425882d701b2254c2e185c50a3202f404682770f7e35c40ad40bd82061e6408282a103a213b2046c0d506ea064c30b82bd017a02fc2f985fb0eba034404640d58326035206cc1930806087c13c821b01ab036c06c80d5057a17cc2fd8238843709e422c83750326100c10f8617093e035c06980cb0eba02ec2f8404b839e011c0838705020a1d5408486d102061e6402284b705a603e416684b1045a012c10e821504361ed43f487e5099a139c3fa84ed06ea120413a85c50afe13444a9854f0fda116420086e284eb041c38281050eaa040c3cc80f90a56150429f87f112a6114c1ff8e80839f011c0818799008a041416684b10bae176440484ed12a6164c29d404b808e09d4116804b020e1c14082875502121b440818799008a03e416684b105ae0af430785fb056e19743f683cf0f6a000431d87f1039e17144a984cb08b216ec3fa84eb02c61efa1e7c04704ea08b402583ce84eb040c3cc810505420a6427684e70fd108b608280470eaa040c3cc82cd096209d413c87e5045a254a1e7c1070e0a04143aa81090da203e415e82b709a21fb215bc5fb0be610042ac41cf8a5614f44a984590b71012e08486d10322064c3da84cd0fe9011e0228109020603e40828583008e026c13786af0096125c24e849b07fe0fec20084030f521eac3d187af039e0a3c27682b7079e18640c881930eee133c3d643cf820608742688776856f12dc16981030ce219942e5854f0afe14ac29e8574851f12dc25482d3058a156c113cefd0afd073e0818105051e0a543c684e709d9012e081804701360424357826f0b06011416980f9020a0b340e787770002064410e822709da012c3d685dd06ea0adc147878d09ce1ebc1e787db009a014c2f787890bce36742bb43cf8206041416682d70022058c1fc42b7843a064400082bd079e17cc20d404b8212040c35780f909f213ec3d3803d0f0a0dbc6d18291100a012a113c583043a0424081809b0d5e0644000826f01f2175c14a83cf0c320af405d86710be6013424c85cc839f040c023809b02121abc2c1804501f2041416684b1082e073c15b8215043e086c3c687af0f1213343d6837509ce13b4113854f0abe1eac23c85cb0cde17ac2f1822d8a7e1712113c10301360424357826f096e08b411385e30f6214ac2dc86610c921eda273c4b709520b142ae8efd044d073e023809b0206011408281cf05220a3c14a87850f1a13b409084fb0f5a13dc3d884ff09ce161e25482d3058a175410585270b49139e2e884e712d913de16684b10b8611f60e885c4839f011c04d84170212040c357804501f2041416684b1039e062c0c987850f5a13dc26784fd09f61e8c3d384ed1d2e0dcc23e85c30b9a178c48841cf808e026c20b810902061abc137858301f2184415e85f90be615643d181cf09a21eba2bac5b90f61073e023809b0206160c08486af01f2105c13786110bf20af42f985590f46133c3d6860d0c161864332865b059a12c40e785c50a5615da0e7c04704de026c0228103020a0b3416b85e30f6216ec2dc853109d614ac3c483f9039e06940ad8249827209222acc00306e611ee048841b8176013220bc1030bba176c3d684cd0f5d0f3e00081911d820242023c105008e1dc411fc4b1059a15320e8c4a9058a164c3958efc808f040c08287230526042434e85830b5209c4023876f043e100c11f85a103a2062c0c9874109f61db20e8c5a90806087c2ec810505a603e416686190cb615dc29585310e8a136c2d2852703a108fe0828103008a12a4162896d047e17542768103020a1c8c24085d902121a7407c83cf0eda064c1ba86190c2e196c2d98576879f040c082872309021764084869d01f21734335866f0ce2179c30c8577031616cc3a085eb09fa0dbc3b2423f8bb20414084869d008a040c07c854f0aea194432d86670c32062c0c987410eda13ec2e484ec808f16a42c180470b42011408281090d3a) (q (ReplayFast.packedGroup 6 0x6f42a545b1829e051a2d7c1c5187d16b61f38dc28b4309040a1459d82a604fa2c9c36b0c41161e05c80608b0710ec196457f848a327a2bbc1571b3d15d61d583908ae70d2418f4571878e192a2aec15309f1156e07e80ff00b515660aa801e8a9b0d043de453f867a388a29ec1c719b114ee0e38d348a730a240a5453183822822297c1c303822c8a296cc6902ae28f2288c17b01b5125e0e284968a1f10ec19744fb844215a227cc241028102460378073042a024227bc1c500bd13c6774839089db096c0a544eb883e0e42273c1ff0ad10ac615880f2871b107c1c644d5890a39da266c3e105f112f609a8122893f0a0c13d8902857703ec15d449d8402365a24dc2ab01550ace159856689330a8c0ea40d382523774092409f8932034c389809f0f11034e05080d289331d0c3f2809d0f0d125e12081ac892b0cbc77687de83e707cc6d5812680d301ac03486ee861f0f4c18782f889030764091447d88be16fa23dc17b1b0911ce1b4848509160a42236c17b024911660ff81b687af0c3c1eb82f888a7116c231832c889b070c748444783863942222c2f30fae0e4a20dc1650235105e097897a87f709640dc43f987ce0be21f9c3ad035d0f3e72c82f2875f090469943ad823e0dd611a8d4c86e70f1c6dc436f88820112182c24503590b2e163832e8577175c278424f8546093a15cc30712dd0ade49b8128856b100432042a18a36389214fc4db1ae50a7677b863e8533252409442918a520e8a147c92d1b7d09e624185e484eb040c49042718a3e357a11fc51f0fa108e60bd8d46845b13941964227855a3bea10fc2b50929086e1c3859c83d713940a641e98a5206ea0e8c5290371073e2338d8a832711b4443419188260efc1d14175888e1284222415b82ea04a206dc207025103662918201036d035e16882cb1d65023e04781eb0c1217da06ac3c50c95034e04d87448197040c0838078817f140c2d040bd8a3638e2046c3611dc501362bc84d2809715e426a4049897612c419f4047898622fa022c103020a02cc02288bf098a22c2022c1090206041402280470092028404f868700961c940c98375009a0234276829501a502360268105008e012405081090206027c343804b0e4a0dd42ee80f9059a12c404687b70c9a17ac22684490e521c7c2e185c50b2614e2046c1050206041c36e83fb08061c841478726809b04140238049013e028408182cd09620134138826d0e521c4c25e85c4809b012402380a1013e040c082847309da11c438e85030e220a4408386dd08de1c841478727043e0424343804b0e4a0dd40c980f91ab5012e0238049013e02840818105009611cc23884ed09f21c72025c0470092028404f804d0096040c082823f0e5209c422685d902121a1c08386dd008a03e42f586330cc6186c2dc808d0e32000c182408d8a56040c082823f0e520b4c16684cb0e4e14c40eb8712809b040c08381050dba1004201871909961c9a025c0490206011c050809f020a08fc39482710bb2042434381070dba011407c849906de0dcc38e871909f213f426584ed0e221c9c14a818b043e35f2024c047008a042408180f9020a0b3425882bb00961c5c353808d009a16b410f804909320dd41b7879b0f2613e427e854d09da1e0c296829f031609e46be4049808e0aec02685ad0806087c0468103020a012c38b844f02121a9c02280f9009213b423985eb093e19bc06585fd017a173415c8559017e1e3c00084cf0ee902f602382bb009a16b420180f9020604140258717089e023402484ed08e617ac3268659043e0424353879b0aee130c2884049811a011c15d804d0b5a100c081810500961c5c22780f9017a127c2fe80cb0bd6196410f81090d4e03643c980d509f608fc3c185770a5a062c013852f0ab201243ca80d70f1d0356081804b011a011c15d804d0b5a100c0828717089e03e405e85eb0c9a035206cc08d008e0aec02685ad0806040c082804b0e2e113c07c80bd0bd6193427c80d58f3616bc28740bf8bfa032c23d40bd8096040c02384710f2613e402581030f36011c0828717089e04243538045047e1edc29686470cba02fa026c08d0206012c023810501aa013405e846f08e61e5c14784ec811b040c0258045020a0b3425885d70bb22024276847d0f3d0136081804b008e0aec1ff84010f2a1e3c06b84cb0b5e040c3cd80d502121a9c2688775000201342f9808c81af040c08486a7020a1c5c00982df0f21035608181090d4e0dd41b9879b09961e3a05ec047020604140258717089e042435382bb01f217ac318849f0cc6188c06585fd017a1e6c26684cb0eea1e3c0c8821d0ab102f60238103020a012c38b844f0576011416684b1017a14ac2e2852d017f16ec2758f0907f102f608181050e2e0b342588ebd0f3e171429e879500aa0eba025c0470576042408180f9020a0b34258809d08ea1a4c05e84ed0bae02fc3ab83750096170c2e28e970a56138406a85ad0a7a14fc3a8874308920ffc02b86311102188c20f83ac81ab0414023809d017e11d408180bd09da175c25882cd0096171429582bb043e100c2b78109020a1a4c3ab837501f2134c2bb86590bd6112c224874d05be1d42025c109020a011c04e8693017e1d5c1ba8193020602f427685d7009611d415d804501f214b42d0844d12da03542d6821f0806) (ReplayFast.packedGroup 6 0x5643b685df122a1dd439888408edb10dc21d87868e8b1cdc3a24731846a186e42a893482b3177c420876d095212c422089150f2e177c46b85df1082186c27082cd05ae05642ef88b505a60414166887d039a02ec39881c71a9624e23b6c2c50bbe245420982d30206041c39b892f10821db4498857310ca01e403b83e30e82082a3cbc15512691db62ef88b5086a24f412388b5082634fc43e45df8bbe1db439b8103020e1e5c03b820700f207643d181d9077e1e9c45b81a50e9a22dc0108389095212ec162879d1d8a10e41b485d504711e9e4a581af1236245c01084a9097608d41228045129e10d41b48e1d04711e8e0d281090206219c42f89170e9a246c45b47998206041416682c50a4a0e643cc80448f4307040d5479f828a13023cec1030f3704140584799816209923cac103020e3b6417845df8bbe1e543cbc76d034a0b4c08182c5020e032c03b83e304151e563b68103020e01dc03c81d9077e1e5c3ca42e585ca0e823cbc1ab035e08d402284350f2e0704446824510ed1e5e16982cd05ae0b146bb824511611e563a081ab0f2a1e5c0e0864311c51e5e32188808f2b215c0e0885c8bbf06943b6874d020604140588437094e1cdc25482d3021212ec1628107019601dc1f185df0416217c1b482388edb1e543b6895e86df0dbc25a85e70c351e56081810700f201dc1df81d90726104c3c7cd2700891e3627084c08edb1db4174878f0f191e4e097811a8f1f1e3c28b81a5053e1e1c6b487468f2304bc08e478f834a1e0a3c6c4b709521e2e081810707d201e23c4c41301611db63c4876d0206041c03c83bf034a040c08287831a4a02c23c1c78306dd1e2644487890206041c03b81d90355011e02388c28f1307140e088ec8edb040c08389410eda076403b47858212041402180bb0d1d1db63b68961034a040c082895f0f0a0dbc69380ae8f0f0dbc0818105059a0b1441b47859a96188c270895d123e084c4a847839a96188c270861a86df12a41b7477786160fe23bac4a9020604142588045015e10fa3b9c86310aa21b23b8c4a90212040c25d83690a0200da3b7c5670eab13cc269473f8206041c3aa46bb87be350a346c10902061cfc3b7868d002e1a9401486ba8d1b042408181050d1a00a4343476f8206041400a802500261c3a39fc6c300261cfa361c109020a1b0c00b86988edb040c08383e700f11d964988881038a255a3afc4a902060414258874b087a02c23aec3c7079a25823adc81d010622023acc859101a379442b475783be079c49d4755840201da3a9c25d087201123a8c06705e51cfe08181050e7e008c38e474b89520b3425882c50e951d3e084810306ca00e230dc4a9059a12c4162861a8e9b040c08282cd058a129c41b474b84ce110c0224749895212c421f825d08791d1e2548103020a12c405880af04be10f230dc2610c351d162b9892e8c8f218444988b311fe241c323890e8e87096c41547418212040c0c180368b8b104c11a804485530aa4133446589160fb2202c291092a101424583f0885317042e2842908ca125239dc40b081e0e7a39cc19f00a11cbe1238243176d1cb6202846504d103c6156807d01e1094612887728c7f1cb45f2863f19c91cb63968cf308462f9a396c41f083a2fba1a6c2eb069906660cc850a8cf719ec33c813b0cf90ef623383bc8e530ed437144998442126224dc22109da126c6b14727848213e4101c111035906060c082028e4b081c09347238a3a06e2390c5291bca07640db81bd0b151c7e38c8bc5177a10745dd47199af6108c2108c448e2f375c1e38c40892b14a41d0445388a61252190c45d0642110a389c45d08851c462f083e304020364781807a8def1bdc0ba45398a7202ba382c1ef045601da37bc44108ba3be2136c1d10ee605d210cc26d04311bc629481b68c1b148c0dd421984321832377c5231acd1b9612a825b0ba91b8e28d83a08b17020c02f4495880a12521bdc41d0b150c36186837b09a51b7621085f88bc7178c08f447f88fe1fea23dc4df08f51166290845889db138c276428f912e0a3a368c235016d1a4e11a80cf016d19be20980b68cdb0f1c222466b82d636322eec1df0c2e177408f46678482354a332c2350ffd195e0ef83c70726195c30b466389c2352a09ac4e302690d6e1ba8e5a847f15e411f42cb86b60b2a330c1e11c05196e10d803a8cb3131c6474257810201ea09ac89702f21e84780814904ae04d4474458389c2160a287c4e10a1d195e05080728beb176c2fa46518a9606f40d5464f89ca32320bfc20502fe04a22c6c5d70bb21632326c4dd0e5517fe28b85fe8c93145c2bc85448b6706b42d9858e8c8f078c1e485fa8c83107c5a0463f884233b231dc3c51b7118e62108eda8c6b053c0a0462b882634fa313c2351a75189612086168c4714646b8461b887e011230bc1df035d184e1228cb68c23373c1c9460f8486354a1b7c2c509620b34132836e8c13071418245fd848e354a2fdc0d100e50b2e17b82cb05f517e606880a88be7175c6f545f184ca011215bc17b09be0ada2f2c5170bc917be12281ae8bcf13846b945e58af21522165cec906b60b2c75145e3835e17760b2823503d515962bc85648b9b138c0a645cb8a4e35c22e4c1e7023916ee1b281831d4236fa2d9c5a90b6516e61208245185116d62708d488b67)))) (q (q (ReplayFast.packedGroup 6 0x26e0028ed70eba2282045c005111e0f344624089800a226c084810310be2404044892f09c612d44a5835b1bed0226002889b0212040c42f89011ac605946fb84b51295001e084810310be204c044825b1ac6001c04d4089800a203c08180890212217c409881903be022c2098435103a026c04ecdcd0079026e084810310be36d4409408b800a203c084810310be204c40c81df0f1d0226002880f0212040c42f88130112011411a825b0c2e2062044c08908761d1a044c821095212c421f8005101e3b2440d83c70212040c017ceb705e5001e002880f03b2079c0ef88290c1a2062002c02f0e7e001c00280c1005e096c6bc81d91b6a358a002c0cb077e040c083807703b212a416285d50182137c0038005005e2274408882b023e36e40b288210e6e0f3c40d4007805e23044098005811200bc46080c1113a042408281070116026c0028007013a19ca04dc08905ae00bc46082d3026e026c060889d01160276469883881170304017889d01160cd409788b08137042408281070d12000c36f408b81120304017889d0952042408181050962041c0458005000e19cc33a809d01361a1433e825b01ca1102045c02f11820b4c16b813701160304017889d0952042408181050962062434486a30136027435a86b904b6110422185291ad106260448103020e000c376811b0f0e3ae2045c12f0669022601780c1113a040c08383330e6e01e41df8089011621ac42d83931b72104c43a825b0089022e0c483328113040c083802f066601dc0ec8079077e1cfc39b80c1113a022445e88c510ee0e4c209838f0aaa01141d283ab0ade06cc0d8854911850226060802f020e040c1998079077e1cdc04488830726104c210804504b62232044c0c1005e040c083833300ee076403c83bf0e6e230416982cd05ae0b14044884910720e4c08f842102ca358c429408985c2040c083802f00ee01e439f8737018222742548109020a12c402180bb0d0e19cc34a808901160bd434c800d0032006c1b5818d06623be421f80450d3a1b940d8844b0d421e1413982ba86671e5425b84a9066603943c543358206041c724807686670304017889d116e040c08382010e22148c03d81bb12820efc12d8db9129d0b863ca881b0206041c39b8079077e00bc060889d102220841c9841308421d0c02241898206041c01780770e6e030408480371d921dd40d9879e81cb00bc2948d67018100be06584b7005e12a40c483e9018203942728103020e15842604189818203942728799098100be2ef80c101ca06241a088191d9221942728841008600bc0b28f090291062606080e502333be417082f681cb177c42085df0232039443241198232104c2ef89310182062445a87450e8d062608c84130bbe24c425484b101321d1421f41198bbe24c408181070f3a22d403c83bf02321cdc32589328233040c2ef818911fe0424060885f10ca1e7445a8931095212ec08c892e8313177c3ce88b5126212a425d81151d1624bc072886502330da41a481190086206208cc1090206041434c86ab013a1b6a072c0c101c30424081817d006d03062ef80c11082040c07288c10182011411a810700ee076441c883d1aa60ffc41640c181ca011416682c50f3a098446080e10182059407286690089038616b82c501820594081810700ee076416982cd11fa205c468812f02310306081833301ca011411a8773109a039403182d30212040c07c8105059a0b5c1628107066a061c09b861b100e23f440b88d1025e010c35c86890cee1a8c35986b1089e09dc04e8475031205bc06080e10112181a30dc33501ca011411a89431aa6232a19ac0e5008a08d42ef88c10c3624520acc8b710fe02ec42140e58212040c072815906c200e20acc0e50d8a0e2421a841302b23b1c4318875048e215c69f882c82b31b140ac86a7066a230407283890e6e10d43658529086e0b14166843504ce06ec0ec81090206041c17882f3023e04747018029004e205c00386748d4f0cd40ac86c5118203941c48737086a10dc16282cd04ce1b2c43088fb1166244c1238dad0212040c36a86a700520bca36ac02705e51b2e48b8ec510ce253c12387308d8b040c0838ed902b2230436286cb08260e4c48f46cb8206041c03b81d91a4a380c43546c588260e4c483469b89ba355a346c69b0d8a005c36a44738212040c082868d0d9611cc3dc80110e7911ce01180270f4903960ac84a90206041425880e5087e365421e431988260c7418f83410d1903960ac88c10206041c07289050eda040c0ac88c101ca241448e810710d201dc0ec8e0281cb1cdc42681591182104c25d82d7058a039448b879708e6061c431834906321a3441e4797858a0b4c166815911820b5c47e87878206041c3b6c07703b20ffe08481031b6a00da072c1590e6e03942948edd0ee21302199c109006d039639b8159109a230425d82d7058a11cc0c3833301c90cd61df80ca86671cdc209823d063a1a34421426d83b208d40f4423d882615ca072c76d02b21cdc433885b100a018c07c8857105a104c05d831d063e34fc052833506660d1c11a823d01ca09b42f681bd0c2a34d41ff805a8edb05643b6879703b21e1c0ac47978206041c03b47879182218408e880d025e21723b6c1031182104c08280af046a1cdc2b987319aa624020acc1590e9a) (q (ReplayFast.packedGroup 6 0x1d7411a8669008e000c00384a909620004221836f096e00141f882c5059a01141328291046a19a433a80e10e95011e16282cd000212a4258800308860114132874b06de12dc002800707e2026c169810902060414083870d0f561d9c03287eb042206c442f87e700a6215a001c00106de0b34162800312e62314428888b008e099c4958045048e18aa023c36f0212000c42888c5008e222c05d80071296098425b800509520fc41698103058a217c108806b052207a42098235014d011e1b78003000e252c00084a9096211044b0869d0d0e3592001c0070006251426288dc8007026c001800106de12dc00284a9000e0fc416684b1058a0f340248267008a104c22082a11096011c25b836f000a12a400383f10962000416282cd04ce011422082a1082622344b88d3f098e11d2024c09b00060f34179834100020dbc25b80050952001c1f88d6508261bdc150884b0002011c4b884c312d9011e00084b1059a170c44484a9058a0dbc00085d5096e001400383f1020a02ec69f876b0b0a1da2001c36f000e22dc045800100061a7445e802f89ca1112001c36f000e12dc00284a907e20a84023400180020dbc00388b70116012427084b7000a12a41f88d8f088a22f2000c04906de12dc00284a9000e0fc404d80030002363c0178961129624ac1e388a302122144081803d02ca393c4b5402f86de12dc00284a9000e0fc402480031b1e026c084810301221d74017409186de12dc00284a9000e0fc402480030002363c04d891712820f244a088430726104c0228055846a21544a2400386de12dc00284a9000e0fc40248325071a056404d80d109c216040818107079a028c17982f10bf61bd41a081dd03ca078c6c7832f082617e400180bb00aa0e3c2f8400384de040c08486ad020e1bd4001840101360b3416b82b501221dfc2fb815f0c1609221c6c36f04c10c9604d804909c20dbc25b80050952001c1f8886710e60f346c7844510d509864288873111602ec05140499c4e01241d2800706de026c130894b128222dc49f83c9071909861b7809b0eba12a4258843f008a08d4130838f0212040c17983410c8621ac000803d1c62247a130c38f12a10126003836f096e001425483f101360b3425d82c500920114192839b097e149c2cb826100020da4286817b02ca191c3ab811e8737012402282cd058a35c46ed8260864b14941cd4159800e22dc0ac80a310cd01261b784b7000a12a400383f10962213a003c36f000a12dc25482cd058a0c940038261008a1a8c1858d4307da09e421a80488d47001c3a5835986b23642003c2c5064a12a416684b1000e0994022844303d6065448143258952001425b836f064a0fb46a1469d859a0b1413383fe864b0b34162869d1b761a84133874b008a0c946c846a189be36ea34ec5291ac1012602482e686df0a7c1b745f185a60b3416b82c510910dbe16682c50be2011413386ef06dd17c6254836f09621a6c22144e98a421d8a035c09b059a0b14272800104ca01140a581eb0826053c0b284e900d622cc6c688b489d3026c4208d8d107101ae00282d3058a082404d806b0176234c6c6887c80d7026c0818105020e029400f83311df20d04179806b09d10dbe25482cd09620b141b785210d3a35a425a85f08d3b0dbc29084c109ba0a7c3a545f1888617c234ac33106351a1e04d83c7114519fe0a88d9e8cfb113c33980130cef005c33c467382120414083844f0dc2005433940a38146026a303c103020a129c3a345c58cee181a227c105020e1b9c08481070df2004433f40a381a2028c2e2844e8cef042408181050cee1c6c00886a88cef04240818105002e0054343467590d2108c43a4669813619a44a8862712c919a604d85f90dba107c4ad4627884617e204ec1090206050c0b2809c8c37107476d46078212040c082877b0e1e004c35245df8052050a2b7c109020a1b4c3e280110ec1158608281070dc2004c37c45559282030445b447591a223dc12388b0889f034405243ff808a12a40818105096202bc220435b9106070447340e58eba0bca04dc09b000a227c0728831066e229a04dc09b0ec506261d28e00813700140c488a90206041428e85170a361e0c0588413000a228425484b707da0e4c04d8d4311350396002883106b603940ab88a681cb001407288591062367c40743cf82f63a3a15dc151027d039600282bb113e20c408481031d960d8444a803d02ca039215dc2bb000a062470c88a886b7001444842bb862a0aec08181050e960cd6058833388260c72170c3bf05410aee002831d057622bc00281890c4622a215dc0050826108c3ce888e8313001476740e59c9e229a065c103020a02ba060c4370f3902260e281ac80030004003c4e3000a12dc2548d431ae6242c1f64001896a001c04481090206217c00284b709520fc4065800101821d5c47f81e3121d0306084810310be0b4c162800504220392000c0cb0212040c42f82d3058a001410880011ac603040b2875d023e379443c40018212040c42f8001046a3bd2000c2d3058a00141088001035e24ea000c109020e0f3472d86cf0e0623fc000811c81970424081885f09c6001445588930196047c0b28d63029a189c44c40cb800a0424081885f05a60b1410880cb01cb149c12d81ba81970014455889303c22262060c25b03d1) (ReplayFast.packedGroup 6 0x40554049800209aa023c00104d100be00081d4804b0cec19540159c8e3a1c6fb401384021832008c0eb1cd9001e0738db3000b01e4001c225012d0006258800309760cfc0008103020a37c400080c1013601a4002889d09ca001c39580111266396c4b040118002030404d875d005d001e00080c1020604144af87890021001600080c1013601a40028103020a02c42098ed312ba215448f400580d200140098846800b000c19880010206041406083351089000e0008099000e01540018047000a004441940058002001444e80071082026c0848103020a21140578025046a20b442f86171071001e003800480233b4c04d4007800e005400840458256002200ac001000e0c543a340118002026c008825f0b0601144a884131da6000a008c001113a026c08181050022000c20980b3045a08d449881ad0c2e06bc72d8765120a07644ac872b028a04a2008c001020604143c48001113a014c77c83410022026c49983c701150046179809b078e0d6c04d81ad1d2208d43ff8906800f000444e8103020a03043ce80af082608d40088007002a009444081ad0382238a012c0010f3a104c2b98002804714846b34015800615cc49840118212040c42f809b0002041405782350182227400889310c2e2412008c0010f3a104c18f810302120d040be803c800f00043ce8413018221a418e833710d90016008804900d600440028065002a210c41e88030002026c25481090206041425d810701820da4422882f0692001c20980b3063608d40a1814100461a0434c8025010e09dc1b8860080cb01ac0028843107a200c00880010132026c2548109020603e408284bb020e0194060884d06d2211441783490f4a1df400386ab0e3a063c13b844b018600c4379860302da021415e4065800a0056423806b1086004e04d83c71a4a011a002c06b0022000400284b709520b3416b80130182011c1f5841302be0052012c09b00ce0bb200ac0030136171405180250ea20052009c09b000a12dc254810901f2041425d82d7058a21341b485c5002611cc06f80dd004a061c04e806501460fc42a780cb0d821a2c35e836b08ae157c2b186c70d92176c20189110b9d032e2a780a30b8a026c04e8065021203e408280cb0d2e1b3413b81210abe158c35b86d70db208740c685db1b0d032e2a782d3021203e408282cd002e1a44090855f0ac607fc344869f0d92073410e818d0bb6173c347867104e61862051c09b0b8a02740338109020a1a3204ec109020e113c33b867280d70ba4034c00300ab104c0234049905a203404d8109020e213442b80830cf900460008103020a00440584015889e00542b04013820a15bc361801500261cd2008c0011d3e104c00182e90212040c01c8771002236ec3a6401189523a7c209800305d204240818039068200443a0809b000a12dc16982c50ebe1d241f5820904e20392008c0cb0001000e0018dfd0002040c0828011125e227448b884300aa02ba008c0031bfa026c0d282d302060b34083887f002206ac0e680688023000c6fe81c111b9001e18f88448007000404c801100060e4c2aa400380d6000400880c10136027400380030091027600080c105a60b3416b82c507262122024c00101823b2402480430212041c000868508760e4c00080c107fe08d40838109123e18d433c815512b901ae00080110182026c44e8007011601ac04e80038106000a04ec0710135022e1c9893280d707640008011018201ac7648049000e026c1c981df108e241c02181270256022c048c0830011022e00880010182000a035c01100020304045401180020044303806a802301ac00081090206041400884a700720d041c9831f12a1022e1c98940802301ac00880030002026c72e84390ea621fc1ef804510fa222c11a8e5a802301ac0008103020a022c0088393094e2502008c00101360014008875910ca0e4c0f1886b10e60f7c72e40118136004440b89151bca078c14f892a8023213400882350121004600081090206028c21c8011013a0c7c0a180270d5d004604d875b0021028e04d8007010601bc04e839312a102762ef831e8123026c426800105ae0b140228439000e020c6f281d90726254442383190086061c6f48008811701ac0008103020a3652035c06b011624fc18e8843066e2512045c09b00a6022c00080cb046a227404889311cb606b44ac876507be0a82048ce0f063d022e045882f110234dc442408b909a022c434891d108a041c084881d01361d6c021867902a2238a008c109020a041c37586850dfa0044422408b8136014c16682c5012201141318495074a1c8404540918136022c0418053109a0c7418f8331068202440848105020e1ba434186fb0e1600444164091800a0f7c13c85a281170c744058337104901ae04d8109020601ac3ad8dcd007101ae00080cb046a026c3a7893f0e82240404e807103be245c44e892e80a7000425484b1087a1e72024c39310d5011e081879b0001001e1c9882080070e4c44140018136001425b84a9059a12c4162836f000e0fc40008003088601141328291008e252c31f8edb1281011e04d84a909620004001844306de12dc002800707e20b14166804504ca0a443ae8047118e22e438488bc808f12a425880010006110c1b784b7000a001c1f882c5059a011413282910136))) (q (ReplayFast.packedGroup 6 0x19ce5608243159519c65708cf90692342a334c22304521bc21f5c40707d500a603982f30052047a2acc3370176156216bc21f015e02dc23082d68cbb1394746464781a2020c037463f812608be1178eb08c6b18ac66b8423199118ae20f842119a1187619b8e168c33107c2ba41b18756162a0a5c1b1029518362138046893312640dd460788ba20d4221460589162382301c20700fd0cb628f832c811f085404742d389be0b4a008c4a500211806031871689ab13541bb45658a2e1592190c485064117e61b282f6896f0a0425b437788ba0dda13ac28f04e917de2bc85170a8a0a1c2f2448d8ad212342b341a9848206a22f8c4c5140d013e1c2804e8bdb130c62445df866e39e2181c4510c3a0c0a2edc381067d14e629c815102a627fa2ebc48b091a14322e7c4c5158117162628ab68b83131c64d45b7898e33a22d7c4c718f116262c48cc50f6630aa257c3610a1d071e29884af038e28b20f2c1e502a2054c50345a3898a2dea2cbc5ed043116262c481c103862cda2c4c5af1609161660d856f898a32322b1ccd3098a30ba2b0c4c51715157e2638d0c8ab713146844555898a320a137cae704de2b9222ac5d906e21154318865d0b6d10b6242842d069e011a2a6c48f093710c4023445988b207fc24d454389060fc4255844284c7096473d8263029508160cf803683eb08140fa802e8a7f07240e5802e8a7b10e4737865f04ba136c2a1453993f205545554531834a12bc0e281c314010b4e0be814905a600ea158c1e1023900e601c82b10075140e5b98b69038a2b9226ac4a3095639f223cc4790bae357225dcb09168a070c59644af946e14c452d42958bae0a542578218896f165474d44b1850a3a0a254c52903fa126c0db41a18676011a026c579009a136409bc1a1026d129e378849b893207a2012c34f004912660ad81291d5e0b12247c3a30742035e1ed83b3008d02ae06b80aa891313144e244759cde0f7c2c1447386f20e1401c446585f2119417b4469876e146c17282e684ff364c6d8827f01990d8e03e82330ad109261df82f881ff0d8c12440fd919e21ec41d80ff01fa040400c855b0216002440a4457878a0e3a229c9b1098626ca227c243028110fe6d983d980ee0f6404b440f9b4e15346d9432b896635fa01ac489081e11040ba803508ba0caa207c4891ce1100e021802c87db149c1f6440185f63bc4242845b1d4a011a055c27b01550dde2428377008d065e0cb82d10586138c03543ff878e01c21f6c25b00a706e402981ba87bf10dc19d833d0762011c110848f09263b9a110c0b7016209fc7414053844207ac48188e500a50b36166811a8777010c19b8e3c87370bf4007438d9ce201fa15ac037056a00fa153c0b1054e02d21b7ce6f08720b8c12f81cf01690d6e12f8ef4865b10ec2c185d10a7d0bbe1778b9d07c233aa177c3df07c62e42166c0270019030e14880c309290a960fe812884c706e471780528183149c6cb80c107f5089e2e884db0a0d086e1b682cc836309940e982a5029106162e0828b1d2903160e081c5178100ce1d982e705fa0e7424a84ad095612841a082f5074212fc292851b0a420cb41f883690042089c192821b02ca05f427e8503006600d40c281b11b2636c406282628363074c07081b117c62f2445d8c06836305740c382ef06b606c45ff8bc711762f721adc7c30d7e1de475f86050f6d06c60d883370f8e1f220d8c1b1143d0bbe3ea87c10b121f6210dc4ad05ea128425583f106d20bbc10d80510a0e0b0c2ea42ef85ea0d0417e803701ce0bbc5dc8351898a2fa2197c4c517f90c967098dbf0306014403a8036844f0efc04c83251c2636fc0c18051044e00da192c2f1064a0d441978b37098e2c121a8cc2b069b131c662432f865e30e4675833583c21e82197c8ad19fa310c2238cfe864b31bc4568c72846334e426b82311be6350a18cc407008d0b5e243843c8347065473f815c8333068c0cc40e38526038a0c3c187143a2ed40aa8bbe854f0a9c07b42d387023bda166c47706990b1e16682c71932055c52342cd987a28bc0aa8c1c858f054c0a88a64858b09ec152802e857b07f428e808709810ae61b182fa856f0ec402340bf8a1e39fc21d825f017d0ad61be87388533137c0a5427981da039c01a814d1b0a099213bcb9b16da070c5c44273848a09044e5426f825e25f2135cc3504d3131466d4261898e2b8a127c4c7197109261a88046843b05943c940f181e203d2108cbc1038a2bc2104cc25038a2c020f2cb0b02aa28020e3c1c7140507760ee81c10a79077659781c3169107560a88a448363091c1218a20831f2fcc5fb841d180906365fe815317a5061e0c3815702a22f420c3ca2502a6287a0b6c4c714f5057e2348544800701e403f840f000505660738078828b1c441f18013015a0a42090c489091e0a42084c2590375041e1298538820b03e44d489b3038a2602081c99913be27044d6855d139903e607c89d3038e261207cc1c30382262a075c1d91b0503961cf84d5074503865f884c51775037e5fd824317b5037627082ca81970d244a6400180021cb2061c00108a50306000849a8157000424c40a380020ada04ec0010775026e000824e81170004163408780023a9a042c0010fc101ae000892880d300047444067800223a2032c00105710156000829880a7) (q (ReplayFast.packedGroup 6 0x38428e84c10d0a135c5f68c070d4e2d8226bc51d026e130434280e10d8e1b221dcc28107ca04dc26b8bc317f20ee435944d785020f9409b86c10d961aac26b83a50952131c5f5899f16be2be41e687208d9f2fac4cf8b5f1c762be2365c28107ca04dc5de8bb90952135c5a983a5079a2bc439089948d830a041f281370d9e0ee61db84d6850303841f2813705020ee4603857f17f10ee625483a3094e2d8457d83bf03b237944d042818d820a041f286af0d950a063608389026e1474260868506160a041dc84648d971b2c09b851d09821a1436446c187ca1b4c35786c08da70c84367c6ad17791b364a68c048d970e2438f8bc10aea2bc2364c3890e3e3b6c5a946c1826e2ef44ca84a907462d4c2538af1077e07646f243e587ca0382354c1c10d510f9670c85bb0d5e0f922ddc6af178505ce0b98e10899f17e42dd84cf1b951ade121869f9b06399c0a1456d87c615b226bc4a909ad0c9e5ac83271cb515ee1d08543073d0b6638281d6826f04dc16c857b0bd21aba2bec4c517b915ee16c857b026e0a7c34f84c517ba16fc76142d98afa15ec0708137053e0e2438f82d9176a17a435b42d9853e2f14397831d05b22efa2bdc57b0d5e1ada2bdc0e1026e15f414f86b50af61b04363c3510d861b1626286a718011b0e2628b5c8d8303845e28bb916a61a9e1e387088afb04dc2be86a70d591ad6185804c8d4f15f414f85ff0d5d1a7e2628af68bff14841db84690c920c4415083a108be0c622ccc4c717a515f614f8bbd0d6e150629083b70bee192474d83a089a71bc426981e8881b0f8c206448d837a17fa09bc137091a2eca09bc1370d622f0a09bc6b50d821ad435786b5098a267435a812f023a1a7c35a80e10b321a9c57b8e430712076409b82fd1c8a2fa209bcebb039204dc2be854104660b9c5ae883507d201f2353c4c50d86076435346c386163aec0e481370a820b9c1988e7918011a7e35a85990d3e1b062628af7066a2f72234c3b708d20a8417384830e251a7e34f86ae8d7f131c5f5469f8d3e1ab428e83b7054202f4241844305ba0b9c17e83bf098a0bc45f4469f8d5e1ab4190c30b076e1a7c6c8832105cd1af62628c008d6b166435a8bc501c2107435e8249861609241c946bd9a7a2ee235cc41d1a791ad65de8599178a1ad45db8bbf0d72130c5e046b983c22ef428d84c11b06137c5da46b58d6a1ade5e084c3177d1ad629483b7054202f41df848308860b7417382fd06160bc45dc46b3898e300a358c4c517fd16662cc8e190d5f131c19746ad898a2fd2355c4c717ed1a9e3c8899c8b332f0c0708bbf0986084c5e086231769139e08781aa89af12542a18800891b13145e343eb9c661a9a1f2cbb504262efa114c0771d2601f2099c72501b60364009813304510c362bc851703fe0af4273848d07d61dba0fac5790a2e350c159830d059e0f9409981f5013a17da159cd91024a13f426b41f583ea00bc159812889b3148c0ff82c485030a0474642238a7e1c8a026c5170af21cac02684d904461dba2bdc5230026036410084d382c213042cd85790af504de26c813709a515ee2bd81d68adb14842f082071ab215b42438e770b321302206c29110020804388827108191aa60f181aa839b17dc0e685e48d4f0bc4768811c8b37159c2cd84df05511a961a48ef315291a8e0e087148d3b07840ef8b9c84370fdc10d4629825e263a18cc4830631064e0c980b489ab21bc1e984d487a33aac05b421b88ee0bac10d862907a11a2e26289d68cd3054c0a88a588c2710742118bda81e3131c5ef407981e201e22dfc5bf0cd2184c5e846698486090460045bf991a33741238bdc8b0f0d24176457f9b220d044a6449b82a2355204ac73b012910360908e76876716fc23e83b3092910061f08004869f025c04a82251aa10c1e183834f05ed0f9e1f3807e849b0c441734025849a0092077c3dd01de000a1d1c52908010dfe2068407100109361d8830905cd00961bf8025049a18341ab869c86ff0bd425f839f05f20c1c2bf83a2800b001403f419f833e0dfc16f830909360e72231c5870169067e22e8463073901460cf838100a115fe1d8860c864f0c9c643857f17990c9e3348327048e331a334cbd904862fba194c17b02450c9e1228241193d01ae03581491b0a0b0c0b142f5864e0f6c1e981a1069e0bd406b82e6864f38341ed83d303421834194424d804a1834193406780ce29cc0a88c4e80cf05543458a3280a714a4033805280d311ac15340678cd2093412a806700d11a7e1858468807300e40288e690586395a0d0c33d034110b677c842d04591a7601980468d3339ac6d34401873e10041d14697976a1a462628bd08d1f091c36e468d898a29ca345c15702a6292a306c42f0c191a260f385fa854705540a88c56828f0aac15182c3057e058c0a34687861617e2342c1fd010d0a0628e80871c2607b40fb802f0a7e06e4140854a8d07293c51b815314f5169674f808d06c211746d3803f01de110225dc1e10bc5109e29581c509750ade2178427056e2002214c52709b61692143c429050e0942258c25d0cbe160c21d84b101691a0611082e68cfb354c2a98e028cf30d246a2467783c2360a33ac4e509330f14222423d847a02f2063c0c708c21ca2162c499036d08a611482c485170a2c0ca422b8456025a1c2c38500a1) (ReplayFast.packedGroup 6 0x2fc198850f08760cbc1ab81a1054e02e40ab8151003d055e2e7801f0036055c02189c48343160c0d0850e865f0b1c269849b065d134e55e8d9f137d12461ac84e114462a64248849b1799124625d84c717da1cac5f542d389c21244287843b0bfe0b4c05f835909a516662cc8aba89a70b1c26940bf9cfe02fc17145ff8b06143c25881a1077112461ac84908b4f0b6c5104491817613846a08bd887af350454b41a186ae0f5c0d042d38a4e097416984910b4d04f60b5828b019e1b4409e42d39b2e09746ec80b6851705ac01840bf851602fa165c36105a63a7a05dc2cb071202ec12d44ed9ae628e224fcd73184d0b2e1c4825b05960294715849e859713b412d84e11ae6029427082cb183a12ec62045cd9baa2aaa276c25b017613b2292cd73155d02ee2708d7309c2029424c8a391c32317458780bb038a0eac03044ed84b6029429284ed0cce10d2276c0a509d914961ac8aa489db12ec24fc359053e310221ac359183910ce7278c58885b35cc620425b84b6029427082db185e35cc1f6c4991869096e05284e106b2350461541719c3210b207ac2c101e9029605284350d66029432883ed086902962e685b5014a10d42708171030e12ec6b981b5898a344a052c4350b9a10cc0b880a480f7033c03d41718a4e096c2768d6302ca05c408f816303b2127c0da44358a4a17fc16d843509c235cc2da8a571c5629da21aca4b086a02f42638a4e8bff10cc29282db0d7e13846b985ff093229741208ec28d7f13846b9849914a117fe24c8a0a8abb131452645258a4a17fc16d84e11ae616d40c38e2b0aba344a292c5ff05b614922ffc5cd08660b6c35f815109c212646b985ff1a5a0cc474f45ff8bfe2cca35fc43309c212642becd730af91aae2628b208bff0ebc70c8d73169d173621985ff05b617342708d730d561afc25d85b514ed1afe2da8a568d5717342708d730d561ace2708d7309761a5a355c49914b91a962628ade8b9b13846b980a50b6a14ec25d84c71c32345a29dce19031d02962708d73093214ec32b85e3088a07641df84c70d4a070405d81ad1a6a016c11a838b010217340528165019e1e4c03d89928d53131468e46a59c322d3a29dc4e1093235cc5998e1919be0eac29d4613898a32aa2ffc4e105b617fc3098d731c321a7c71583af15c51a7e2628aca8c272aec6b98ac303c206ac0e08a888bff13846b985ff05b6184c3288e2b0d2f131453e4651898a2962309c49b0bfd14962708d730f1a149464589c3026632ba2ffc2db09c235cc26085190ade17fc09784c5056232d22ffc9c9088e271a2cccc8d0aee26f22bec4c5196915b62628b428a0b13144ff442d991632bc2238cac864f0c9c0d0842c88670d6421944d782d61672269cc871aaa2b12219c4e11a960f9e26384c519e90f962628a64821b35540868d8887731314661432f898a2b42193c35708663592140c4c515ad06c62628cee831f131c66a4187898a334a0bac4c719e104de0be8e8e826704bc15840c58a3a359a045c08b014604da045c13701c2022c09980c5030e063c0d8817505020c9c35e841d1da60d42193c6b716c50a0635e8243050206b40e08af48503090c2ff8d33065d05d60d88187018a04cc0ba86c306a21b140704175830e0314045817517b617fc0784175818a022c09b81750d5906c6070818f030e0314099808b026e136414086bb1b2207d41a086510d9a070c2bf8b63134606c457e428189b22f8c35d86130c222f6a0c7c691018b04cc045813701c22ed45a984d9176e061c5e280c5177a1c7c3538611177103165e282430bfe2bc406281ac830f0a7c045417583fe148c2694133811604dc070856d0d2e0a7c0ba81330d6e1af2099c29f02ea04cc2be417582ea2f145de8bb90d4a25320bac0db040e14141f384931ce9022e09b83e5031e0a0404583e5031e03841dc838902ea135c2cc83ef030e074c19383c50d3e090c20e87f28b330f940c7808b077203842cc8d430afe0efc34fcb6315fa38dc4d145998afe2f8a26bcbd70c362d521dcc59907ca063c04583b909ae1a7c354857b098e2d7c0f186ce8d532fec5ad81e31b0515ee28d83b70af51a7e5ed8bd916ae0f340788df908d116661f2818f01160ee426b81370b32194419086ae8ca32fec06f869e8b332f6c19080f089af2edc5e2872f1cb62d4a1dcc18f01162ed45e58b550d522bca045c18f07ca04dc045828197aa2f8435b8c06811704dc1f2818f01160a0426b84c717be1adc60242818b322ed2045c3e5031e0ee409b80e10d56022c34884c5030e1adc600418787122f8c3098d3d17b1022e35583e5031e04dc328813707ca063c1dc86b3098a0a0409b8e1f07ca063c0e9851b05420edc23486e306220c64045845f08c2152c6ba8eef024a39a40c38a250b7e1cca359cbfb0b762fba328cbcf1796146c15083b708d202f4188831908be19446ba8e5e8d570ee41f280e117722f1435c8bbd0b770a8423483bf1bf10ee607083e5077216ec262857f180116ee1f2818f026e2ed426bcbb7178a1cbc34f43b987ca063c09b83b90b76135c35545bb977a135e1f08d4287730c845e78bfb0503037c34f8bda831f0f9414083b909ae16ec07081370d661afc1c484c7031e3b6c5af46bf83fa04a435f84c70cf2060c54e46b387122ee438f8d3c89af0f941dc8281026e))))) (q (q (q (ReplayFast.packedGroup 6 0xca07fc4ef0616350c6c883db01ae03fc173842b00d10b262628c6c84d30a7c61a425b86ca17e40a4c17d1dfe00ec0a483831ded08ce293825a81830d4c70640a5898a2e0a042c08509c635cc0528e7f018205942628793117627ba060c0a5010a39fc0b280c1098a1e4c4e840859c4e0212115c4c7170904466c9846704fd021616d8085022213144c481c1043225e2088c12f023604741348111034e0502042c2db010a029426384c5138a04bc659822b04661e840ef8b828467194c574422b8a32039c59087a103b236cc03b82330816025c11582c90a8e15247568e550b2a364a1a6c12f0ca50b6e16d84c71bb6386466a42db810a029426384c51bb60b6c4e8812f0f2604740b281d9081e386414f8b31171a390c66f42db8d0e3864662424f825e054410c824f02810a16073869884d339840894261821e0472127c1a7023908660a881ab0576045c089414384ba197c0738ead050a3652052ce270432172c05284e31ae6050a10cce270431092e2628ce68433029400f808b1bb6184c393853a837f14540b140a5837e007c04582191c321c9c20f80a51a7a131414f84c71a3902960d2864b077e350c16984e3098e35cc0524219837e007c0458e19053e086471582da8433386411f84c7194a12d468641bf9bb6007c04581bf0432107c69e829f04d1086670c829f093d06fe00f80850116376c0df8e1902660d320dfc687197d05be2e4812f139904b626289ee823f13145754085810a047c14f8e1904c1047e11f84d2810b134c042866109ae141414f89ee810b134c00f80850116047c09684c7083612d431189f2825b0a7c70c824e823f16040f08e510562111c69d811f037e04b40b2816f1cfe092c07e860b1c32249c10c4505825e3622276c2fd107d139e067866e8053077c014441b825e106c73f44b1898a12c2269cddb098a3864258c4c719b110e626284c7196510a621c853d04ba0a1c2144029878e00a21b4c4c516690a2e17e804c84a3000c1cf40859c4e021211fc1e109ce0ac20fdc1c11d2105c658e8335194d042e26289e6817715e46d240a1853e2722042c085050205c408580bb003e02146e3851f069202846b88643077e322c2e882710aca07646f68cac82e3042c05d801f010a371c32183bf05d2136c2e882710aca07640f881fb023e0594113850d0a2614541b4802f09420944716859e8217376c05d801f010a371c08581439ae214642628d1119a6111c689410b869205c4050c16b063e0a2c0508142810b02ec042801f0342042c26384c50c962b741df823e8217068420f8d3d0d49021600f80bb0876376c2c0810b09c638646b98084895f13146654085893e157c22389550109127e6678ccd08333c1c595410b8922135c6c48ccb09f2090408581ac810b0f1469e8419010912462628ca288770d246a743d7898a0f5a21ac4c71a050fe62628ba087af131c68843af898a131c56e43ad898a0c9e2638d06861307841d68d3a85b70ebc68640bb81760a0405d8ddb098a334c53989e7093604bc65584b50562344a0d0c4c515a502ee00f81a11bb63864099829f017604bc2628ccb0562342214ac4c513bd068600f81a084b7394c0dc41a19bb638642db83e50c3a0a7c6618cf7088e33d20abc4c715a904ce6fe864a817727344f0844713c502966628cfb02662762042c1e1056234ec7288557025a0a5200fc5b5003e02140ab80a5095e2ef2052c085003e138405d80a51ae638ac6294157803e021455480bb02ae179c62941578cc2029209ece1901bb314405fc4c3189d02ee042801f185e096c2588bbc814b021400f8c21010a007c27080bf177a096c25d8d7318a5021605284af010902962da80a5003e1ab2042c01f0176143c2c1843b010a0a0400f80bb0876143c2c180850d1a007c05d80bf093610ec2878583010a184a05dc0a5017603740ab89f681bb029405d8157027902ee052801f017616d42708bcf098e12ec5fb872b17f102ee052801f0b6a0b6c5ed401f834212bc05d801f01ba138422283c5064d068600f80bb09c20f5c0d089f9143a05ac2588a2d117613b20d0c0dd003e13840d0850f06820c2417983c50a490c260d0850f068210ec18483d683430f5c05d801f152a05ac0d043d7803e03741eb80bf0a1e0d0427082f3078a127a1ebc0bb003e0b6c5da8bb70176007c27084bb064f35cc5e141a19c9e2efa06ec01f0176068406e84af1771068600f81a109c22aac2618e0483430684193850f068210ec1844327803e02ec1ac8bb8861305ac0a186930515068600f81a1017e10d20d0c0bb003e0b6c5dc8bb5176e0c9c18484bb0bba2f0c1fc8b52803f007c25781a086a3126465a432f898a2e4a169c4c5193106860d080bb09c235cc2628445078a2ffa0d0c01f017603741a8401f803e068405f84b10aba19442708d730a0a05ac45d86968343007c05d84e113ee04f42d38a1f097635cc513413d82d61674512401f803e04f405f850f06820bcc1e281a10936131456f8e1906590686270857c827b04f405d81570342138425d8d730d61055e24d8e19098e2a7209ec1570a1e10ec1a080bf09620b4c0a8813d0d3d0b4e2c18331096216620abc01f0176138416981a105b635cc0ab42d389360f5a0d0c0bb0d21055e33a8be0803f02ec1698491017e007c1ac82c7148e35544fe401f8b06) (q (ReplayFast.packedGroup 6 0x10ce1d28432887f131c2628ba6887b377c01f405180760144092435f888212941af8e6c87d310fc21e84a3000d001625084ab07d20012271caaf04262aaa26bc3c900e6139c76d4147828e28c226ac575187d134e6fd83a2899b37ec61644a7838a31721ecc855187907ce07382070c0607cc1ec449f9c2a30f220dc58903590166122842100b236f21fdc57f1859029e0308c4480b30164053416f983e106c518405980b20c12032c16f00c90b061218c3d10aa28ba0f7c2c103dd098e12c83fb1c5e098a246c0bd0bee3a6c324448b9b5e0bd2132c0ed04c90f6e1ea83da88e7148426042d18a3635a20f7c2d103de0ffa235cc4d18b6195451d44678e3e0e4a230cd57064106560ca82c382c607ac1618264888f177c5b8443f890610f425583e888670b3c0e6441b82aa311a206c4951c360a42088c11107410ffe29f8eba80df020c03743db808e11cc17383d387020ddc6e243b5866206221d9c3e31ab10646290831f03220bca1b1c521040e0f8c1b143a39ada31221cccc4d0cee312a1cbc2a1189101be1a0803f0076033c020806f05d6002a1c1ce4f14610dbe519835718a90d960b2812886af0554227434f81060ffa190cc33098630c2187c41307410c1e21b80bc85eb0bd462c42fb85de308a17cce2916e10bd62618c5c85df130c61242b780ce209a141cb1101060f1414142b39c3e07f40738e631b650ac61e28db918510a0e11280cf00dd09de2618a36844b0f14178838f07260bf41d284130d01083e2198a38841b119c0f441f1961e31845e18a3903e2108469f41f198c2091c5e1409f83e2027a105c0d90402039c382843e83cf37d460941c78a5e3864593419f9bf60182058ce67035501966d8806480c302c40128061033e314c3bb8b6f03be07d462883650355067e058804902b3137c18440b1804a018402480a318210186030802501621ddc0fa84c71746077c3d08b44816300940da823f00c30124012830b04b6028c55a8da102b20c2c18a8025063e104c18d833105ce2c5c1d28a430382100c0308d35019e02e4058808a82df10f423080ae80930094024816e82af0ad4092404982ae012401281c7033e04bc263824f14ea07d41588a76833f00940cf897703c7090c4a141c7804a03062628c7e80930124262802505662d0c09581c100ce044a024c025138601246a18d91163e0d0424581c11496131c65680c1157e06de76f818481830c2c060809d0819061620184e7063d012618a8025011601240c28c111842009433386251c562aa45b785ad18a5067e4dc808513d506160128315011601243938c67098e02146568cb1084609142c78d3b060a16a42468cae80930124012816f989e36441a08e3480930c54045804902ad0566012810a82af00943094049848201220a3ce4f188d040e2628c7681ff05646d98225028e082a07ac38105cd03a64f18b9d1bca2cfa06bc24710a9032621182471a7d027e0e481b6812b2d046f28b9e80f314a41da81cb0a9501c62578c2c80d305942d840258d0e0092032c20d01d202da024c5a102ca243409440338a520252012c359004a106c553806502ad00961ac80330836027c0198025083601244d68b6d160e079c0418d43077e01c2032ce2701e900ce1ac8025010a106c35d803300ca111c66740658d76106c024869d0f422cfa019c025010a1aec2238025010a045420d8049050603d46a18513077e0f4c1ed80471b2200cc045816f0d1209dc7284025804a01a4294841b05d2019435d8c7b07460c3c1778383033e022a034c30705ea0adc14840658a9e00942948e2700f100960348065004a106c04fc6bb1895019604f802585ea0194012409f80d2106c616830f00922db46a180ff077e0ecc045406986b201a420d82e90d760c3c1858d4313c613341df82ef167e03fc323808a80d30d64034406585f20bec1ab806480d3153c20d8069013e0dbc18584cd09be028c07a8c6b18fa2c541078b7918f2032463b81850382078c2d587e2813f01a420d8e270642028c2d740698a9e01a4713830b01ea13341a78d4305060f4c1ed8399072e144c153804708d60b9a034c54f0836022c034858103a60c2c1908231099a03241a78d430a260f4c1ed87fd01ae0e64081804705ce0cc4235809f03ba15dc0e340698116106c7138cd118fa01a465440c3886e030a0b7c35908362e246168c6b010a3344563808b02de333c2908d670bfa3222249c1c10609123e5598085154d119e0db816103af075c160826687c32c3415cc4c3161501261f082b90091111e294807980f20d3e11884c1061613d417b40f58a3601e6190830f033d01264a384cd07c20c3c0248079069e03d404b44278c2e0dd46c6441b89de0c2c6a18d9101ae0d04206c69505cd100626f81088767078c2fd43838746129c1df81d90bf50de625f859a85330dc414c4365834a109a033c13900cd0006250800083eb07d435a430389aa0dda143c2870765035e1d880d6844310dc1104145828a1032155c3790c090a661fe830281f703ec322425b89be096a141c6bb1ce608c4190851b033f13bc0cf426383ae0a0c14c41098212098c1558e7a8003117c0008494833f1534215848e80930f84187819f0802124c02443538d6e2ac2034c3210d76364411884fd0252076448d4033885601a401942db88561ca2024c0490856) (ReplayFast.packedGroup 6 0x1942628325096216fc05e8469018e19a452c815d0c0e0e14399422381a630c461b8c1b01d628b40bcc72f10a9034e11181790792089418a812903b2034c04585ef069d088e11183c9064b089418a8065004a10e40758469054202f418883250a85088e1128dbf03b20c5407582228867131c2628d1e87930a3c11280eb062a022c2dc890d1b7d08961128051098e35b2112c22500a23124191c4c51a0d08961128e2700c908961128051095e0894028828f00ca13146858ca3017a03ac1218b3d14d6104c69f808a844b0a3c0288dbf03b230b46268d83183d034e0bc80d2826b0c8c126860c80cb019409a82251bb601921b9c3c717510d9e26386a8859f196460d42c59c3210d2159c81f10461852112c22500a2019415985851c3212c415bc29f1862084c61a42b3850630b2158c2d318390ab60e08ee10f410896112805100ca136c6b980eb01161c9c70c84388507131c2628e191a0d0896112806504ff308c2618e19184908960328051030636fc0ec829f01a6088e48d808a840b026c62141f39da615820f6c3c5078e28620d4c4c5196d05fe2628a7e82eb322c0308ca082af34140308cd6814f029c61740eb8306034e06980e702ad03a61e28bac8023121400840d38252034c1568156814b05fc0b982cf0bee00ba032c28f00c902562628d0a80cb133c032406d810601b2039c4c71a1d01be2628b4c80cb01bc03284d9012a30ec6798c9700e6330204ac06509b201bc02880a501d2327c58d8c87012a01bc074806509b2029458d8c87038207cc5bf89bf0b160e941d582cf039a326a074c05100de019426c80a509b203a459c86b7165103a626c80e90252059407582bb035103ae0948165057629a2074c4d903b203a40ba80ea83531adc529417589b2360c2638cc508661542075c7a1198d03a66768d83197d02966218c1d185603ac6df406580a201bc0328c3b19e6325c052808b0942298a052c06f00ca30ec6798c9700e633041598cf3192e01cc66080a503ee07b4263828319e10296162851d02e901ce121814102a2298a032c05100de019464f8c95193a10740398dbf03fa3b6c5bf407380de019464f8051163630746438073012b124c045407380ca01bc6438c9d163626fc13f8e3f16fd0196037805100e6019404a8dbf03fa022c04d84a114c2284438483c914cd026e2628cf8812b01bc0328051011601cc04d809480cb36fc028806f00e6019407480a5098e36fc0fb81fd030638844a68341098a00fc01d821f0332088c67a40a59b7e07f405240e983fa076459c8cff172e39944ed40a5898e0d9c674409b89421c9c529409580de2ce40398cc719fe29a44ed81511c7e13e45cb827f17dd01ce6208c43160a36fc0ec8d83185607f45b58e65135501be028806f00e61364045809b012a308458f8cb10926322a04ac051013601bc039808b09b202546df81d9014a1adc2508a56814b2d1c66b81c10351026e037805100e6022c04d80e91de602941e38db90ae232a2074cc291de60dcc5b3409b80e6136403780510116026c6df8ef303b203a41028727094215c45074205884212847698a1281d303a43938571171d03a666887a11681026e26c808b0e3e3bcc074809b0ae21adc5b440e9989a15c45bb407380e603a43098c2081d301440378073011602546df82b703b208145d281fd0e4e335a04acc55044a36fa039c05100de01cc045809501d2107c6df81d901aa2c947698b8703fa1e8464840e9994e32a431d80e0812b01cc0378bb50562309a039c05100de01cc273808b1b7e07f46e581d90306025420f812b0c960f1c21e4095812a03a41e38b9c812b02542108ed307d102561e289e516823c1c04a82bd1a1d139e0458dbf03b2139c39380d519c6128452e44e7923618ac69e8cce80e701bc028871f00e5026e7698b6c80e734f40f8406f813601bc0288dbf03b201cc26c8ef309ce2c7c3d08c8a89cf02941e384e709ea1c2459344f5878e1c241e38de51395139e58e8de513810a0e0b98222813701bc028807309b23bcc04d84d91b7e07642628d151b06334a04dcdbf03b2372c0c184e701360a0c35b8a0f0bbe2e2a141caef0f422e3a04dcb891b060a0a039c06f00ca026c15983f91b7e07640c184c51a260f346d78dc100e5081668d8b471c7627aa04dc06500de01441598dbf03b2060c7108dcb01360814273c3c700e6033c15a42058566372c0958183040a107421ec31f07260d0417583c50076264c020800c840b0acc5d88aef1e0e0d9c5d7409b87d20f1c0ec80e909ae01cc04d80cf04090fa62628b9880cb060c7108dbf00a209fc0b980d300ca10f21b3c173010d09fe0738051000b00141f4827e869f13140d581c116990a0e4f28b9f069e2d02037cdbf00de31546108225961207644d7822503fa2dbc6f284d9079a3602112c6b7185d01be028806f1852307c20e81831da62d9c77982b3184e35141a08da7087901be0378dbf03fa13640fb81d9030638840b9809b04460bd41f08f0709ae2dca037c05100dd019604d8367055a0192037c183044a3bcc0378c2d186e1a9c5b4406f8d6e11ac58889b700de2dda112c225186a30b435c8c36844b36fc0ec8d83136e3184141822501ce2dda252c4c51a2912860a88826810f1364746808703ee07b4111c09b0445110604186fa80a30d840c180511d3d))) (q (ReplayFast.packedGroup 6 0x90c68a86631a0102de26280b104863864685864d09ba12646904031898a011405080a300620d244e28b21149a07040db40318146131465580a3098a01140168ca30c9a13741a8402d875e02840168045006213142638b490692070418f864308260efc0d6839d046a0e94231403182320eb2016c3af098e055c022811901420ba4191834906360c7c1988413098a20fc058864305fa0fdc11a824308de0b9c05a80b7039e0a341de80cf065600b40188101027611543e64157898e0284022811902ae13140c78d070196347a0abc1c7098a10e46838a7b1cfe097c1a4831f02ca055a0e3c9e113d2271c32184b5078a27ca0c7cd0314ea34440c6c3490ca904660508119098e05d423a818d087105d621b822d04ea088208cc3af07ae046402280a101e205d4263818d898a347c1218ec3169105d6270858309320cc433f84c7065a2a0208cc4c7098a32cc08c8b4881e3131c11440a1814205d4022808b01e203e45ed84dd038d05d60c680a102ea063c70c8acf048e250c4fd418f82ea01140c781db1c3216ea0edc18f01f205d20c7c04502ea063405081db1c3218d42b98cd1104e054c0c741db82ea063405080450cc6131432684dd19b6076c123894314b1076e24c8cd6831f332c21d8cd2831b02840c68bcb011613940c781db1a562f6a0edc18f014206345e58045011613940e3c72b09322f820c7c0a101e20636050818d01462aea0c6c0a1008a06340c780a31912061470c8c92831f06340508659031e028402284c7199a06147138ce0831f02840c780450142071c0ed8511053e18ac7698b89030a2e3a0edc1db199e186459941db8cf210620e3c43b1999063602280a1031a071c0ed80f91915076e0ed84c50c9d076e39584991921071e0508659031b05d4050804505a2139439584c519a619d466d41758962028605081750142028c39385ce8143028c02280a1011606340ed87271c32071c276846883b7011405180a101160634393808b1c32071c0c2843b1961071e65484931639063602280a10116028c0c68727098e32940c28e271975063602280a10116028c39384c7194a10ec65640a1838e076c05080b10486198c35e40a183b6071c05080a31c4e131c6028243031a05020edc1c701461a420e3c7270142028c07c84c7164616d42498cba81f3137469540a1808a028c05080f9038e1a440ed81c11c32037c57e41db835a090c70c86bc838f028435780f9845e071c39380f8838f1c9c0ed81c109ba1cac0e3863b1649076e07e852b03560c140ed86630c9a32f20edcd45078a34f472281db06960d1420a83010bea0a6a117c727087103e658f84930cc632c2050c0a1132e25fc0e084c7035a267c1218e19134502860508e1904e606b40e0822f130e18ec4c740a181f202840d682411386260c78389c6845f070407c864d131902860d68241014209ca114c4c513d9080e2628b48830b0d244564175898a2a6a0a7c4231a7d04660e081ab035a076411a8127120604ac0a78112809304a4114822f012e128c205838c808b011408c8c2b0092310c05186b7183904660228025023230bc0248c3706b20fea08cc19f0231055e2098043121200ac18b80cf003602ce05c80b282330114024835901373134051806b8d6e307a022c04507720114024806b098a026c06f8c9880d70114262806b1669037e12180b184060502035c6651d85017e26e805582f611b4710806a808b012402f811900be0d6402a8049004a01146648cd7139e295c6c88341128608d4123818501bd011605881570afe29540a880430576350c00c816516560efc75a80450249055e6688a5f1b220d0418f8d4f1286100c2098693011502c605889d480ab017c02a804902330d645638025159215fc567405580be009402a8359014632242bf8c8a816315fc4e6405580be0124649805519a200946fd8cd680ab015408c89d502ca0d044848a5e80bf017c02483590d6e00940ab830b1a8636441df8341071e0e94173833106362d0453881510559017e058835900bd02c61ac8d910682028c0cf89c1163a29240e080b1121101260ba8049185600946178359099905d602483b902ea00940248663095e36441a08dfb19a6195452b41758962012670c81750092127a0bace1900920f9a075c29f09c5017e0cf81a08093017c012813901d601241ac82c5014d03ae1ac8dfb01d501f60e283ab1c9a372427b858b03b20efc040807d16e903ae0758e191892350c25c8b0681d737ec141405f80be028c70c82ce80bf03ac0518c1d004a30844d38b011c3230946e48e4d038a0eac1df81d900be162c040807d16cd03ae05180eb05a600940ba8223898a37ec65140eb81460d640754155875613c2075c6630b8101c603880eb02aa0a3c2b7415581d60a3c60d407180e2019406380eb0306055426284c7044633620aaca2d18620cdc0aa8655068223c400e407181d6014403840eb818e0a7c075422582a2054c50a40eb81d6089435b8dbf03b20a3c0d581c10d5508960758dbf03b20d3a111c3b70149074e62d86b7184503ae0638ef31b9604ac6df81d900a20a3c03280eb03a62c4435b8b0083a739340e986b7134e30941708de483a726dc2358d9b05d63792075cb6716ee2dc41ab8a0c818f0194713828f018d034e61580250771031e11180eb03a605cc0698225062a) (q (ReplayFast.packedGroup 6 0x1ac0228c1d187a2dac51781fd0252036e0b28e4e809f01ac26e8ddb016e018c30083ef0932057460e8c3d187e310c51782c70b5621543e9823508fa064a024c04f0032376c03e80450092375c5a98db916ed013e00c8ddb00fa011430084670032376c03e804509ba126402740b996d619e45b6404f977218e4621404983fa0122022c019008a116400c8045095214a405c8763024a013c1d740b981b6006402284a9009e03dc05c40db9c4e0112029c06b00a6376c08040b9820a0eba027c019008a116400c80450a52036c3b184a9024a10fc00c804501b6013c25485290ec602e4092c02505b602f4150843102470fc408cc4b306fe382a05cc4c7098a0d9c05c8d0681b7036c00c804509520334713843f020b00942bd40db809e006402280f71c4e036c1df83cd0522104c2b9855a820312a4294802502f6137c08085431002039473b84870471040601282910bae103207bc019019a011206dc4c50c860bc417e8469064d013e00c80450952009419780db008a006407b84c5004a12a459a89d70066020c5328139004a0aec4a1867f008605741f38165046a0cc433d83b7009e0b9a07bc3151c4e009407b808b00d60b4a07bc315004a02642628cf9115a189c1a0823503d207642fd83bf10020a4422d8443090e08e464c40db80320114012824b019b14a43b1405380a60ca40bd81eb03661d8a035c17b09be39ea022c01909b201ac140806b003201141eb851d09821a141fc4045808a01ac06681b5098a02e468040cd803201ac05b83d681730d246d7406b8032136402280b900d6006401681a1098a0ebc57082bd083a3b4c548406b808a006c06680b90032036c03586790032147426086851c3213145cc8d0b0d1e022c709808681b70d9c33c83ac819b02e400c84390a3a130434280cd170e19e45c040cd878e190c24840b980321a6c00c80b709ba12641b340b78a3a1d8a050c4c5098e2d22035c4c51a120d244b184c506ce0af45d4401b80360062022c0a103620284022806b00310116050802d0032011415e83e6808b00642628cf9008a2e4c673861b19ed011626e8044803705ec26f8d6708f6053412a81b302b6006a050c01900fa148c6ab81ff0252049c27f85010ace134417b407d80320c2c6c8807d08ca0a9415e84fd046101f618584ef06b212ac7528e0880d70f9c1868d56808b3a341f3402d9bb6006600c802d00fa0114551806b185a0d2418f8413017a0c8203ec019005a01ac07c832080d700640168aa3008a01ac6168c2f00fa032c61b407d985e19e4134406b805a00640518045154626a460d8c2f145a010c61884dd1c9e0594092812909322c0c0958c35012225a2016c019005a01ac55480a31542389c1a9406b803200b402280a315421adc5588e19155a0a7c55780319e0e2a1a016c02d00d6011400c80a30062074c03e818d0d6e28aa03eca3b189a063462d402d89ba00b4050807d086e36dc7428eed06ba0f7c19e8ee5008d01f6050802d003201ac03e80f9009207640d581af0b720842050c02d0142137421b8db71d0a0d74110833d054e03dc15f80cc814300b4035807d003203e417d80a1177e2f140bc8a1c814316e427c85a1035e06b40b281d9024604ac0f285310a060414021809080fb05d40bd847b05860f3a035ce27005900c60358c4c805b00640168031014228cc022801900f90286022834900320c544a6846a8063011401680190062026e519807d831a313a018c045005a00641a48679053e00c432a8a388063006414f8c58805b0064018809b003200b403e8c551842090c033814080fb011400c802d09ba01f404780a081670d5c62c40a18d6e28ec6308c5b16221cac7278c5f02ca3744726408f89ba126203ec0450032137424c8c270e560bea016c17b08f60f3c0f58163046a066c0164031808a006470c8031188a2c1c6248f07053e312a018c0191c3200c403e89af184231445198b09092e2ef42c1833100ce367a03ec045003200c426d8e1900fa2804580808f15e212641968b0e811f090442a8b0a80fb386408a80a1016602dc78383ab1c9a3b540e28dc909ee07640d683bf078208ec138807d011d02de26d8bc109320cb462e40b3976a3094783832d184d02860508241092e28dc42a8c56814330940e28154806305ec23d83cf03d6058c11a8197005b12040d7401980321a7c0228031005a08f40228031005a006470c8187069213144a68cdc806300b400c80a100620c1c2574031805a0064018864d095d00c600c84af030e011400c84dd098a126466d402d803212c200dc4bd005d006600c801b005a04e42628ae10ce602c2016c4c501462b0200dce19005900660168045003208f401680190142011400d830705420edc1df8e6f098a0ba405882f3048619c200dc02d0032028402284c50a360c1c53580bd08260edc73782a1077e00c417885b305fa277c11a82e700860cc400d80b9015e033c4928365005500c60518ca8803300b40508045006202dc06d84c50692026418d831f016220fc3218413089608d412183f706e211bc212862f0c5a187c159833902a2010c2018019019e02ca06dce19016208d41a4831f0c860e2c20e867908260c6c19880db0382118a06dc10116a22bbc28b872b01b6081c2bc84ff0acd04061e38e9d0312161a05bc045006200b405b84c50162) (ReplayFast.packedGroup 6 0x17429b805a807b05dc0cc803c820b0d8474f808d01020a12080c41d0ae903de2f584c881d7393c19b865502ca23e471e40db8aa225341d383a9068e0d0c31940d183be3792063c28507023712061c025172502fe01f803706fa0a7205dcd3d1da62dd205ccccb19ba1a9c5c540a781962b0204fcdd30b21026e0788452810312cc1e9407d875e173203dc4331add01e6012840c80e30d9c17a40658b7a01e2031c0250809014e28b809e800312b4000404b80163042021c071003100ae06380188017019400c4009805600240218aa900962a8426f8d2b0015012e0048aab1562010c554800b0a360edc0258aa304860c3c2d9404b8012010c554800b076e2ac440089f910aa08d412381d103d22a540e5892505b636a2024c1c51ca1010e01580490032002454f84df0016010c553864d1d1a2abc25d8aa2809300640048aa1153e012400f80eb091d012600c8009153e2a84558800b00862a9c26e864d1d1a2abc33b8aa2808700245588aab0bbe27e2015ce1900171734004c00b009200240158c2118760d6405380c501b900ae024800b00120064608802b18760d6402180a6805702fc005c0090032002c60683591bf6303a005c009001600ac70c804b018a30ac26f804f8e560c24620404b988630740b5804b0f0230aa025c51d00f9010e28e867c80570d646fd802b09be002c3958d67189614741848c2c8057002c70c802b06b2307c0b58359028d00ae2bf8c29147626dc1dd8c5a8017002424f800b003e134a014c25d0465002e6b780290afe002a014c3a306b2002e24f80098092006400580091c323044014802b005230bc28e83150cfa308426f8109009d00ae61780b7188900a662a860f1842137c2f4830918a5002600c80090016010c01584db0e5600a2021c009003200ac0658c1880570064004800b0056305c0478c0e8057193460740098016002470c802b0cf20d24031402b8bd2145c39580cb185205ac6c480bb025613cc02540098012386400540098016010c00480530056002c26e8e8d07d9014e004800b0086026c26e8499184e05ac10740098016010c0048d670a3a30b433a8c348013137c005804300120c2462540098976137c3368b751472014c1a08d6508260fcc004839280a712ec51c84df0cda2dd41f982f3001300244da40438bd21934015cc47183e05ac1c1400b8092037400c800b03cd00a633c8c168017002c00f829f005219e417a40298202312a005c01903ce014c0058029184a183c62f402980a6002c2618d6f0c1e308a004c3bf03b2010c004400b8032079c02980bf0052014c05c80bf08a6137c01584c3146a002c5b8402b89be28dc5b9800b808611142f183bf03b2002600482eb059a002c08b808100f600aa004c1d9008624242018117019e095c00440b9817e0e8c0658d6e80a702e402980190642148c06184c3182619f461140c3982a19f461240bf8092037205cc4df08c2014e024805301ba023c17a405380920e8c17a80530cf202fa029c67918a1012600c804900a638640128c0d017217a461e8c1d02d6393c51740b9804a303405c851b004a310c62086771ace307205cc025181a146c615806b00fb19f460e40538092009424f40498092137469584730032079c05c82f500fa014a05cc01903ce0bd402984bb009101f633082091ca1014e02484dd098214a428d8320809301240298c4709863124035c51b1acd014e02980490032008c11e82f502b2079a029c04909be01ac11e8d670a520c82024c01900a602e414f80b90092303c60f8c470cd62db426183e3072d0126024807d02d608f43c08d6e8173389c05c809b00fa08f417a86771add02e66078c130692381a04dc399183d014e00c8053183e01f6611823d05dd014e029807d006230b203ec349006230c432a8a2c80d736ec6164053981e012611e81e6806314a433e401b89ba030a00cc0190036006422c8e270092006429487630062011400c8aab095204146ea4049808a00c400c84a90a521d8c09285cc80630064018801b89b2006a018c025008a0064018845900a63074254805316ce033460f8349047a122a018c019095201140188b7100922db405b8e2880930e24016823d1c5100c600c804908b214a40128045006230f43b18025188230e4109802518722ee40688c43048e108c05440318092006402280311bb614a43b184a9188e04142f64031809200640228e27062a12a40828030809300642548529008a1d8c024845916e2049471440498032011402484590a521d8c0128c3d0952049470a40498032011422c85290ec612a409283a300630d24245402d96de00945b5401b808a006c5548aaf00922a9c0168ab100fa2a943538a8f008a00640fe815b03020ffc0188aac8093006c0228019016e173200dc04500fa006c61d804901363112027c71f0ae5012600d8045003202dc06e401b80fa011400c80491882006c0278c4b0692376c031c94d18c1013e022801900d6309c62080b718ba31640278b7503fa04a406d8a38809f3b54587401b8092011400c8ddb003607c4613404980fa011400c804900d6013c07b83c500c602e415e864302032c1c7838c4880c7018c1f783c50c8626b4031863f160e05bc0ae844081ef011400c8ddb188630e420e8edb01720af426a8b04809f0064022807d0092137402784990032)))) (q (q (ReplayFast.packedGroup 6 0x1314019812f0d0e014c24d802900cd014e2628d8913fd00ce343810d12f5005e0ec80168063004400ac6870011004600a8011005d005600880090d3e00540088009021a00243b180298a3a0eba00ac011002a00a4017c10d001100a64fe8033001100560088015001200a40868009010a131457040298012043400484c70052148c28e8ae315b21ae456a40298012131400489ff082e019a00ac009002a13140188009010a2b8200ac0310012021429c83af098a0a8405e83b715a62a344ff848d090603240a0813f046a05940f482af09060edc04582db0232011c289831105ce0c0c28540118022005401483b9005e02140468035082607cc0c3402f830e13140178053010a001452c8cdd09422f72029c4c5098e045466c89d1009a04bc17e87ba805f021405c4029802a00446178c2b0052007c046803508263b4c5b44029802200546178c2d056e30b45818c2b11aa236461b8a2d0aa225342ef83a9074e0eac1a3834301ed005e0b081bb00fe36cc0768266802b004400b8029002a00bc0298085098a137401a849906e61112017c1b1010a00d40174015802a014e1f28033898a131c019851d19e900ce033812f13ad00560198085002a17c40a8805300ae12fc28e805d0116209c3208d3c80bb0aec4a18165046a017202bc3c5012202141c9806700ae18a2048c085000a045415d894300ce08d4137811709ad014e59f8b510d4e209c045800515d900560198085002a12fc28e84c700a6054415d894302ca08d402e808b104e343c041c0d51a4501762638085000a0b5c286834112c603a4179405394da2a0435c8a82802b00cc0428115098a014c00a81510576250c0338f0502d2045c11a812f037606e40e481cb00ba020c1e28e4508ae0e4c179855706da11241d3847100ae17ca041c9f513c603244d0405d800a392c1e84015802a29f41e2839314fe015e20e805c802b00140f682f30682015c00a8a130e12286a02bca6f150a1a9c50c4053898a05b4033812f013500ce1eb851d036202140178005006604bc262806714e500ce4bb89dd130e27ac064899a805f042c2628d13174239045a1400581ce0012014c017002200cc28e87630a3a00a4295802f09b63a32017c021005e310458288df11b630e4621841d129a0e441c98e7907520e9c1e18592805f00bc02983c5071e0bcc1788393074a0d0417e871f1b8a03d41424053947223cc47a8b0f1896318406d85df0c6d00be01783c51c8a115c17982fd074a0d041738331002a2db473c8b76805f312c5ba86a718c100a6017808b0052039c0a180048067005c0088033003e023420980dd006a01c46eb83928067005c00880570a4e0374019805301b9015e06e8057187e2c1461c8575083a376c621405781ba3584029c071078a0e4c1f0807b1e0e1074624402f9612311451980c91ac23152014cc53161230ec5b78e41135d005e29187630022005c014808500a6148c09c802f01b20804009820b03960aa413381f90ad6025a017c02f036213140428a65166a339c5c989d719f20aec0978091129a059447c402f805e014c0498083023e0fa4112813902ba02142628141142a26445d588a5046e0aec09785510e1215e40b3811d0226015c10b86fe8107045403240679286154c08e402f8ada0fe408a84c513ce04bc041839b009900a639580530a4600a406c82010026072c105810480530a7c0148c3b145e30e461e85df188500a614f8115012600a40178065851635aa017ca0d16da111c5bb40298272057408a8c4f135e2c246228a3300ce2dbc19b80830df201342bc8311067e0b7c0af4017802204e400b802f010a00a406c801304f6075a017c08b0a463584050871901ba15d41f04017805e005c014c3e7010a0f5c21f807b0d4e0eb200bc01709b617440144017802e30ec019cc43187e2c140808c38802f03741f0807b002e00be06c801301ce09ec16c4017802e0eac5b986a71891005e74e855116d9004600b8033005e03e415083bf0022022c032808508d20bf41788a530942331a032c1291459004605e82a10906146c16d801107e212cc2038e0a805f00cc00b80ef01f2021415080bd09060efc1db851b0272033422184690a8612ac032845f03de13142a28097099607e413385d5005e07a40bb81d90a161e441a082f313ad0206241804707e2020412640ef85420efc28d876301de0334045846905fa0bc46218a2f01ae30f2077c51b1ac1033615080bd0906146c16d8011024500ce09380cd0065016e1d882e68067005c2948d61006614a409c820d03b2026c3c8808b00b602865868c5f1892032451b405b87c2130c045807b146a03246234033806614a400880f1087e0f9c0508e4100e100ce2948033002304440738011085609441ca83da8067114c24f82f900e239041f0401789d20a7c2a08017024d000e2f083e3076603bc00180e71ced005e2908145002e026c09784c7024a0504136811c802f00cc143845307c20e8c09c815d025628d462b8b710106016c09d8701002e0c74383814788260b9209dc5330a6a162a095c13902ba130c0928a3716e60cdc041831b0df2393c1a082dd02ca176c01d4129960630b42ac8c30824f12c4190412582720a8c34141099c862e22082c57906f1038620f80a8806b1374082808d1d3e169422e803506bd017621080e080b7) (q (ReplayFast.packedGroup 6 0x137c21382f900a6039c04984df001205f46c281371dea1a8407a8279082200da07acda704ca00fa073c6a100020c8205fc17d0cb63bfa03bc0bf012e01dc35080c1800212c203bc0bf05a202fc1c48076817f02fc00083ac817f00041d140b5804a00041f340a38976014a04ec4e500a6007c0ca814a80ef139402983d708e612ec038407584f202fa029c0a300a5017607384df02fa04dc08384111bc1014e02e80531c3203e2029c0c100a6036405a80cb019a107418f839106820e9473c833105ce137c0a4405d80ee017407a80e880bb01d402e800917663bd411a805301b2107c5148d3f15fd01d6074807500ba03a405a8009026e05f404e8ed516c902d60608053016a022c06c813301dd043612d8008816b043407c82e304be044420980b50512068a088c05301b203bc30880c0821b014c06c80ef0afe030603b804b018201de035805f81d2130c086405380ee017c029800101d204362638c1280ef017c03b805380a6012c029805f0181014e02983890015014e04b8359098e014c0744055898e1314074800118fd014e27280550002030427280550e56014c24c855480a7139402a80528067007c019410b9c5600a2082c6250051040e010800881ff00ac07f4101849e00a207ccc85098a306207bc4c51489038e046800881af000404340d1800227ca067c07718e1031e042813c817b002411a82431dea3082036c1df1bca01b430b86530796038c14981310b2d02e627284c507ae1cac25d8d12815f33240e08b3a815b01ec7668d20809313140248086800f307c0038c1a815700241658c1c805b2d94021802c814b002c5b2409785960022043c087098e0f82043c20316190106260851d0871009e000805c8023004460d401d8682007409f8041004e059401d80cc81030f1405c4077800203c203ac4c31631000604080f900d6000403b8075007a31aa03ac07506620ccc05e408180ea0cc407c82a1077e01ac28d83b700ee021c040830f063a03645c08b1d01a22702040c08700ee01d419880f9054201ac04085810a360edc2f083dd07aa02f416e83770826110c0638009063a05c406c40878102090c03a851b076e051c2d9407780020edc03b407580020edc03a8077814a00aa03ac2a1076e0b9c17e80bd01f20efc03580010102146c01283110632117c16d854b011606f4182807518da318c06b8a3e80eb00a41788c86807b00a46444001876e04140e588010102160428d8001095610242e185448003021c081810503920edc24a84131002120c01283f1012e040400081e900ee08d406780ad0152022a000c105076e20040438103092a120c01283f10a36072404b81f90a7e3bf404085810202072c75483bf034a02ac03a80af08d2022c17e80010996359c085803d06820bb407b8029056103de07b80d882170bf41df80250556002428581651b5a0bc41694105876e125428d854b096e0742043c3b7092a20040408581004a136400c8173057a021c07c8542820701342bc8000814b029400c4101876e04d469540f798e229045898d2f181902067138025040a03dc28d83b7074203e41cf83bf05e20bf41738eeb0966146c1db83a101f21504012839f077e0bc417982fd05ce11a416e8081098a19c207bc51b076e0e84209839f077e0bc417e876305ce34c462640f5898631fa078c4c301d103be6f78c7081db00946fd8c7e81d332042628c1481b714b40a981d481b3040c6074017834a005a000c529076e0a8405e83110a8a000418c40cd8b8a0022064c0190192033470c8ab8819b03242618ab681930214004405180a20062053cc75010a311203fc07f18c9027604e819d1bc102766d38e991bc101263958b4a806731fc23a8bc68063002c604400781420124613800700663082003c049184e02846148709062a0efc1e38b67000e0bec39585790eaa1592003cb01185200240d28031184a18241898007011500c618885650062174c04e40499602029c61080b9077e0a840248c24817307841f540a781421ae461440a1810a02840498e2718420a7c61383c51c322c046e48c248127021400480a71dea08d426d8d4b0125029e042800909b605f46c28137037e089a050c0a7010a0284042800904b637fa053c08504fd0286004825b1879024e18481ad094e2c3a048c1a5005101be1858091098a0c2c03780251bc63452037c30b012201bc0498335005206a4185809100de024c19a807b098a342c32e8cdc81270c2c048807b03ea1314690406f861601bc048c5f9001101fe60e8085193d019e67c80851879017626384c51901014e2628c708063145c2f281cd0af213ea00bc017006200a434d8490802f1bbc0188029002e014a02bc0a7196d005e0428523022a015c0978439098a013464c8cb705fa107406583931ad62b0408e83bf002e2e0a02bc9cb138a177c4ba4053805200c40428439098a150465540318a4600a4004803100ae014c20084df026e05f477a827d1ac608d41c4800900ba0d84518808b0e3e34fc5834057806200a42918d6700ad01760df850880af28ac6b08c290bbe308a018c0290061014e3b18c1e8063148c01885231c4e359c019cc230a820bba018cd67184100a60148053006200cc0428011021a2b3c2bf8359158d014e3438010806700440128a5700620044012849b0d0e2b22014c0310022) (ReplayFast.packedGroup 6 0x2c4438f857518a9003e00085cb098e34646ab8082801b01cc626400b800e0694377801a800f00040058c21001a005c000800f0002009c0058011000e002405080e3082600d47698b66802f002c00a400f801600c2006c001001600c400486871bb6009c6148017184e0f140068709183d003600584dd1d1a0bea005c0010016004c04281a9098a2714000803f004e00e401b80210016004c01580fd025e1e4c08e8165052e076400e841d129a15443848e790d4e0d1c1a1821b0782114423c800f001a16441bd82150316176416a401d800200dc016801d0016004c58e803d092607ec045840f170100fe000800b002600ac00e84c7005a15fc01e8ca5047e07d46534037800200b400580130056007401b8027007e15fc58e803d066a131c65381f5194900fe000800b002600dc013803b810a01ba01cc0010016004c015802d007100de000802b0016004c0168085098a015c651402d800200740058013098a323411f8cb50c9a10e200ec02b005a007421c402d8002002c0098017005a000401580270016004c01b8039878a02142628cb70e12328a01bc0010056002c0098085197a294465a85df194d00b626e804080570004309401d8a3a1d8c1114013898a014c634802b0076036401b802700aa1314029801318d2291406d8c83078a0bcc1c983170039004e26380e90a3a00dc0138055098215e4032802d0b46004c100816106f100b602a803b01b200dc01384c5005a03e4065803904162dea01dc4c7016e03a201bc359098a03b406c402d893a2dea015c0f70592250c12184c701f2386407440278002002c077802b005a310c70c802b005a310c0138c1d005202442c484db1ca210b2016c02b005a009c60e802904860f62015c02d0056040404289db03c600a2015c0010016009c64b80fd00fe2464015841d137e0e4c18f8391025e11dc1a0811b1cf2059414c82cd001a23c455e402b804e00ac64a402d8002009c523800b148200a4517808514d2090c7618a048057007c0158029005a0b04621402d80521314016824300cd00b64a183e480570ac4013c02700560ee426f802d0e56009c2628cf700a6009c19a8369004d00b61f38027805600246158ef509be08d4013872b0835009e0298139015600b40458c39004e00ac61580a1188610740048c411db60e4c5b583bf01fd00b60298139005630ac0508c4309be2c14304804f187d00ae01381390b9600ac004810311b6237c0558c3918862c1477a841d04b2022c70b84eb0726353c228836b074e11dc310402b818a0f9a013c001036230ea00dc01b004b000401480251386000401289cf000226bc26f84c71d1a27a2012c025004e0a544d64027804a009c015802d006e1ae44d4808513a900de01980d5011500ce12c8ef4805b1a2c4d5402b805200ac04289a6805700a44df89cb0d722702013c12d1369009600d8029059612244d3401b80d60066000800a8007376c07c4001804a006400d800300020bba012c4c50035006600d84c5003200a400d8001004a090c42a8276804b0004012401b8032000c00d8c230052000462b8b0b0112090c012ce2700f5006e001802d0032000400d84c70249006e0148085098e113c68f401980be006402180250032006c1b1802701a5006e0158019806610a422c80191b96060c15a821f003600ec28583870e71006e22c84a9006600646e58183056a048403c842b06aa011c1bf801b067e016a019c04503ee12a422c803700a200640c18ddb007e14a401940459b7e006201cc045019900ce03180e4805b000421c4027834a009c0218e27016a000c0128c1d004e1adc05a80251885009e01c8027003e00b400180010c2e00cc036c24300f500ce21c82fa804f00e40138315006628a46098357018500ce01380030712036c03680f909f21314019406d804e090c4a180f6804f000c0138c0880d7269426289ba807301ac01c8025019d01ae01681df00d600e40128d8300da39342268b0480db00940368085000230fa036c025000233f2035c039004a000c60e84c70002326a01cc0390002026a02fc00100bd00e6000802d00be077c0d28003069a001c01c8e4d034a000c1a68007057200e61a6810311de23ac586802f83be06ac082806c805b00b40178b6d098e00045cd402f80ee00e40468001005e090c0a081ad001205440e18a16805f00e4046806b005e16d45be407780ee0694021408d807203040044039811a10bc26e83611b6e3a7c19d80388183000c06040c381b216d407c406b81922a4a016c077062a06940018043005a01ac060c001045500b6060802d0186000417c40c3810a131c00086a3175d00b60d2807700860e2401640c1834a01dc0218389018200b6013802c81832b9404280df15dd01de01280c30002130c5ca40758052302a035c003004a30240038c1c80c700942a18062806f048407940038d4201ac02980c100ee041c001834909be039c184819101a22d3a001c003000201f2001c4df0005008e0be8075017d000e01180c100a600dc0428077062a000c06b80d181ce014c01b811106120342088c0531d860dd43c94023804600dc000843e81cf131c01b40238046039a083c0b5006d039e350805301ce3a44060c0c1006d03d60df850681cf06f40298037098e043c329811d0b920764378800119bd00de03580e700a6))) (q (q (ReplayFast.packedGroup 5 0x2c00b89cd000e008400584e50932131466d872b0961005e00380530f260594003800d0132002c00b84e51b0a0272012c00700a60214006802100160d64315824880470034010800700a6021400582cb0c56008c6a783411b22009c2628ed300222e2a011c0070596005a010c0010016158c000800700a6008405c809680430004006800700a600840498023161228cc62a80bd029d008e000800d00c2009c0118025030a124c54540258002008c006800700a601840138093168e29e456d81c11bce20fc1da8d3480470004003805301261294003800d115a0d0405f40218002001c029800d0016045462280a71a0a02bc182400d8046002c01084b1001a17a40034021800e00842f4800c8043001c011800b098e13140ee81ad004227b2011c00d000e0024007825b004d003e00080070012137c14f80110e560374011800f16222ddc76a8c5e8047001c00482cb160e2db476a8c48801f002c20e800f16062da476a8c32801f001c0048ef5046a002c769850303590036005800f001a09aa007c007001e003426f84c5009227bc0e08ec3004308d4029812f0f2601a40894011800e137c0058022801f0044013800f001a002c003800917860b2c26f835b1896318420e8ed300462dd2008c007021a0d64006819f0ab5003e0068001036a314a006c00d001e00040058562801f00340078011000215b2008c00700a60cd4007c00700a607840048d271de900360068359004e19d4003400d801a0044005800f095e001c0298085003b15fc003806f00a5003e0068011004e003c00b801b878a002c321869e802f002c257400f804e001c029808b09be0044042800b1dea05f40128235025e017400b800f02122caa00bc00b000e014c2e48b8e8023002c0038009176e0b2c61684df06b6096c77a817d186e009c11a800f883a027c6a2400d800e028c006808b00a600240f084df04b604dc77a817d004e094c1e285570b8e03d2006c007047e014a005c0070016003402985cb00de0d6412d8009018a15fc1d6400d800e0314003800b04b6002400083d68017001c06280070016009c006800f000e002c00480270b960c54263807d002e00440454017800201f400484c704c6148c4f4867913e5003e003800b004e003c18a80530012172c263807d0022022c13184bf043a39ea008c0010692353c2b984231a31003e013800d80121bbc006800109be0f5c24c8070801b0eb4004400b804e001c00580c509be00cc165800d07460b2c1d6800d85960034008808b00a6108c3c98165001e0532008c001059600342e5871f1dea05f4007c235013e0c7a006c0010b96022c006800f18be) (ReplayFast.packedGroup 4 0x5c081800905d2020458788f311ea00bc0058b750116001470c8070802f00040038c4518962c1c1e281e11b92312470c8d83189900460008007001e003400f80e30826004469e836f189d00460038c61016628e2007c0010032012c60b89a5001e023c06c400f8002001c02583c500322324466800907260e3c17882f3089211c41fe82ff14522bfc31880eb1e0e18f2006c007003201d2005c007005209040828e171a9e13ac32585a106d611441fa847702d203ec07040078036001c02980170012002c00e8027001e3bd411a800d1a76312a006c00700a6005c004801d004e003c0058021001a024c20f80110175007600380170219006e0038097002f13140038053002e002c05184e5010a003405684930091005e0058017004e067c262800b001a006c1228ec31679006e00b8027000e00ec0294017800e014c04280210016003432b80170036192c6a782eb098a27c409787bb1755006e00b800700a6021404a4017802e0084006800b098a016459e40178016003412280210842001c029865709d6192c70b8d4f035a0fd4228810f0b1a02a423f811a80170084006800b000e005c00482cb185a096c01380d5001e30d200bc00d0042002c0038053010a008c00b841f003a009c00d8573159a17a403e401d803a008200bc025004e)) (q (ReplayFast.packedGroup 3 0x1a001c0190026000600080090032001434380270096000c14f8a290016036401a84dd0cda0292005c001003200140258003053e30642ef8c12800b005401380190006001439585170af2013417e82f1077e15a42b281d909e634a408e4005810e001c0148005011204940a04005800e000c14f806d0051000e0018015004d000e0038001000a024400c804b182e0f1400580d907261074001400b800e024400c84dd18263a340784005800200144d789b513020f146e489b31c3226dc3848393135a104c0714005800e0004007800905d200440058b0918a639040858b6f0116031c002400b800e0004006800f0022) (ReplayFast.packedGroup 1 0x14003800101be0004004817f0016001c0028001000602c40d382608017001c002800304320002004c003010a0002002c0030052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23519 : (runProg 6 (evenMask 217) (s23519,get4 s23519 0) p23519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h74 h98 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s23519 := ⟨⟨⟨⟨⟨⟨Z158,Z5871,Z158,Z158⟩,⟨Z1402,(R (R (R Z6903 u70 70) u74 74) u82 82),Z1402,Z1402⟩,⟨(R u48 Z2260 48),(R Z7482 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3452⟩,⟨⟨Z565,(R Z6202 u74 74),Z565,Z565⟩,⟨(R u96 Z1549 96),(R Z7034 u70 70),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2411 48),(R Z7624 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4743⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6414,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1827,(R (R Z7203 u74 74) u82 82),Z1827,Z1827⟩,⟨(R u119 Z2829 119),(R Z7798 u118 118),(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z4964⟩,⟨⟨(R u119 Z1192 119),(R (R (R Z6750 u68 68) u74 74) u82 82),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2071 112),Z7335,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3105,Z5217⟩⟩,⟨⟨⟨Z300,(R Z6002 u68 68),Z300,Z300⟩,⟨(R u96 Z1440 96),(R Z6935 u70 70),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2314,(R Z7505 u82 82),Z2314,Z2314⟩,Z3684⟩,⟨⟨Z634,Z6266,Z634,Z634⟩,⟨(R u32 Z1582 32),(R Z7083 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2472 112),Z7660,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4767⟩,⟨⟨Z967,Z6468,Z967,Z967⟩,⟨Z1899,(R (R Z7233 u74 74) u118 118),Z1899,Z1899⟩,⟨(R u113 Z2933 113),(R Z7848 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z5067⟩,⟨⟨(R u96 Z1245 96),(R Z6791 u68 68),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7378 u118 118),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3154,Z5267⟩⟩,⟨⟨⟨Z353,(R Z6058 u70 70),Z353,Z353⟩,⟨Z1483,(R Z6962 u70 70),Z1483,Z1483⟩,⟨Z2344,(R Z7537 u82 82),Z2344,Z2344⟩,Z3778⟩,⟨⟨Z694,(R Z6332 u118 118),Z694,Z694⟩,⟨(R u96 Z1644 96),(R Z7113 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z7698,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z4804⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6574,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1977,(R Z7271 u74 74),Z1977,Z1977⟩,Z2988,Z5110⟩,⟨⟨Z1315,(R Z6821 u68 68),Z1315,Z1315⟩,⟨Z2191,(R Z7408 u82 82),Z2191,Z2191⟩,(R Z3206 u118 118),Z5460⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z6118,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1513,(R Z7001 u70 70),Z1513,Z1513⟩,⟨(R u112 Z2378 112),(R Z7566 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3877⟩,⟨⟨Z747,(R Z6368 u82 82),Z747,Z747⟩,⟨(R u98 (R u66 Z1751 66) 98),(R Z7166 u118 118),(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R u113 Z2724 113),Z7731,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4906⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u118 118),Z6646,(R (R (R Z1146 u70 70) u82 82) u118 118),(R (R (R Z1146 u70 70) u82 82) u118 118)⟩,⟨(R u119 Z2019 119),Z7305,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3041,Z5157⟩,⟨⟨Z1375,(R Z6860 u68 68),Z1375,Z1375⟩,⟨Z2230,Z7442,Z2230,Z2230⟩,(R u112 (R u96 Z3306 96) 112),Z5541⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5951,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1407,(R (R Z6914 u70 70) u74 74),Z1407,Z1407⟩,⟨(R u112 Z2274 112),(R Z7489 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3572⟩,⟨⟨Z579,(R Z6222 u74 74),Z579,Z579⟩,⟨(R u96 Z1559 96),(R Z7041 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2431 112),Z7635,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4752⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6424,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1846 98),(R (R Z7208 u74 74) u82 82),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7810 u118 118),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z5028⟩,⟨⟨(R u32 Z1203 32),(R (R (R Z6759 u68 68) u74 74) u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2083,Z7345,Z2083,Z2083⟩,Z3121,Z5242⟩⟩,⟨⟨⟨Z320,(R Z6022 u68 68),Z320,Z320⟩,⟨(R u96 Z1450 96),(R (R Z6946 u70 70) u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2327,(R Z7511 u82 82),Z2327,Z2327⟩,Z3721⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z6282,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1602 96),(R Z7088 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2476 112),Z7666,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4775⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6484,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7239 u74 74),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u113 Z2939 113),Z5071⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R Z6795 u68 68) u82 82),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2143,(R Z7390 u118 118),Z2143,Z2143⟩,Z3158,Z5293⟩⟩,⟨⟨⟨Z377,(R Z6076 u70 70),Z377,Z377⟩,⟨Z1488,(R Z6974 u70 70),Z1488,Z1488⟩,⟨(R u48 Z2349 48),(R Z7543 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3829⟩,⟨⟨(R Z720 u74 74),(R Z6349 u82 82),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1648 96),Z7121,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),Z7705,(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩,Z4812⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6592,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1990,(R (R Z7284 u74 74) u118 118),Z1990,Z1990⟩,(R Z2996 u114 114),Z5133⟩,⟨⟨Z1337,(R Z6827 u68 68),Z1337,Z1337⟩,⟨Z2205,Z7422,Z2205,Z2205⟩,(R Z3233 u55 55),Z5480⟩⟩,⟨⟨⟨Z522,Z6138,Z522,Z522⟩,⟨Z1517,(R Z7008 u70 70),Z1517,Z1517⟩,⟨(R u112 Z2388 112),(R Z7573 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3881⟩,⟨⟨Z764,(R (R Z6384 u82 82) u118 118),Z764,Z764⟩,⟨Z1765,(R Z7176 u74 74),Z1765,Z1765⟩,⟨Z2748,Z7773,Z2748,Z2748⟩,Z4915⟩,⟨⟨Z1159,(R Z6680 u118 118),Z1159,Z1159⟩,⟨Z2025,(R Z7309 u82 82),Z2025,Z2025⟩,(R Z3049 u115 115),Z5181⟩,⟨⟨Z1383,(R Z6866 u68 68),Z1383,Z1383⟩,⟨Z2236,(R Z7456 u118 118),Z2236,Z2236⟩,Z3335,Z5658⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z5970 u68 68),Z261,Z261⟩,⟨Z1411,(R Z6923 u70 70),Z1411,Z1411⟩,⟨(R u112 Z2287 112),(R Z7494 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3616⟩,⟨⟨Z591,(R Z6238 u82 82),Z591,Z591⟩,⟨(R u32 Z1574 32),(R Z7063 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),Z7641,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4756⟩,⟨⟨(R u50 Z901 50),Z6444,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u116 (R u98 Z1856 98) 116),(R (R Z7214 u74 74) u82 82),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R Z2866 u52 52),(R Z7824 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z5059⟩,⟨⟨(R u32 Z1218 32),(R (R Z6774 u68 68) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7362,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5259⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z6038 u70 70),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1457 96),(R (R Z6951 u70 70) u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2334,(R (R Z7517 u82 82) u118 118),Z2334,Z2334⟩,Z3758⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6294 u82 82),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),(R Z7094 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2480 112),Z7672,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4784⟩,⟨⟨Z995,Z6502,Z995,Z995⟩,⟨Z1924,(R Z7245 u74 74),Z1924,Z1924⟩,Z2959,Z5089⟩,⟨⟨Z1281,(R (R (R Z6801 u68 68) u82 82) u118 118),Z1281,Z1281⟩,⟨(R u98 Z2164 98),Z7397,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3167,Z5305⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),(R Z6094 u70 70),(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1499,(R Z6980 u70 70),Z1499,Z1499⟩,⟨(R u48 Z2359 48),(R Z7549 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3858⟩,⟨⟨Z735,(R Z6354 u82 82),Z735,Z735⟩,⟨(R u96 Z1652 96),(R Z7140 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 Z2674 116),Z7711,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4854⟩,⟨⟨Z1101,Z6602,Z1101,Z1101⟩,⟨(R u119 Z2009 119),(R Z7292 u74 74),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3009,Z5141⟩,⟨⟨(R Z1356 u74 74),(R (R Z6834 u68 68) u118 118),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2214,(R Z7429 u118 118),Z2214,Z2214⟩,(R u119 Z3248 119),Z5495⟩⟩,⟨⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z6158,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1523 32),(R Z7015 u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2403 48),(R Z7600 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3886⟩,⟨⟨Z772,(R Z6392 u82 82),Z772,Z772⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R Z7188 u74 74) u82 82),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2754,Z7779,Z2754,Z2754⟩,Z4926⟩,⟨⟨Z1177,Z6706,Z1177,Z1177⟩,⟨(R u48 Z2041 48),(R (R Z7315 u82 82) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3055,Z5185⟩,⟨⟨Z1390,(R (R Z6877 u68 68) u118 118),Z1390,Z1390⟩,⟨Z2240,(R Z7463 u118 118),Z2240,Z2240⟩,Z3395,Z5733⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),(R Z5986 u68 68),(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1424 32),(R Z6930 u70 70),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2308,(R Z7500 u82 82),Z2308,Z2308⟩,Z3620⟩,⟨⟨Z618,Z6250,Z618,Z618⟩,⟨(R u32 Z1578 32),Z7073,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2458 48),(R Z7655 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z4760⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z6459,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R Z7222 u74 74) u118 118),(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R u113 Z2924 113),Z7831,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5063⟩,⟨⟨(R u96 Z1235 96),(R Z6785 u68 68),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2121,(R Z7372 u118 118),Z2121,Z2121⟩,Z3145,Z5263⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6050 u70 70),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1476,(R (R Z6957 u70 70) u82 82),Z1476,Z1476⟩,⟨Z2340,(R Z7531 u82 82),Z2340,Z2340⟩,Z3762⟩,⟨⟨Z671,Z6318,Z671,Z671⟩,⟨(R u32 Z1629 32),Z7104,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2484 112),Z7685,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4794⟩,⟨⟨Z1042,Z6522,Z1042,Z1042⟩,⟨(R Z1950 u34 34),(R Z7264 u74 74),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2978,Z5103⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z6811 u68 68),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u98 Z2176 98),(R Z7402 u82 82),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3181,Z5422⟩⟩,⟨⟨⟨Z478,Z6106,Z478,Z478⟩,⟨Z1509,(R (R Z6987 u70 70) u118 118),Z1509,Z1509⟩,⟨(R u48 Z2364 48),(R (R Z7559 u82 82) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3863⟩,⟨⟨Z739,(R Z6359 u82 82),Z739,Z739⟩,⟨(R u96 Z1656 96),Z7155,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7724 u118 118),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z4875⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z6622,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R u119 Z2015 119),Z7298,(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3026,Z5145⟩,⟨⟨Z1360,(R Z6853 u68 68),Z1360,Z1360⟩,⟨Z2225,Z7435,Z2225,Z2225⟩,(R u48 (R u32 Z3280 32) 48),Z5505⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R Z6182 u74 74),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1535 32),(R Z7021 u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),Z7609,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z4736⟩,⟨⟨Z777,(R Z6400 u82 82),Z777,Z777⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7199 u74 74),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u119 Z2821 119),(R Z7790 u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z4957⟩,⟨⟨Z1186,(R (R (R Z6726 u68 68) u70 70) u118 118),Z1186,Z1186⟩,⟨(R u112 Z2061 112),Z7324,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u116 Z3080 116),Z5211⟩,⟨⟨Z1398,(R (R Z6887 u70 70) u82 82),Z1398,Z1398⟩,⟨(R u48 Z2248 48),Z7472,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3434,Z5745⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,(R Z5879 u70 70),Z159,Z159⟩,⟨Z1403,(R (R Z6906 u70 70) u74 74),Z1403,Z1403⟩,⟨(R u48 Z2261 48),Z7486,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3456⟩,⟨⟨Z567,(R Z6206 u74 74),Z567,Z567⟩,⟨(R u96 Z1556 96),(R Z7035 u70 70),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2428 112),(R Z7625 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4745⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6416,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R Z7204 u74 74) u82 82),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u119 Z2833 119),Z7800,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z4996⟩,⟨⟨(R u119 Z1193 119),(R (R Z6752 u68 68) u74 74),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2073 112),(R Z7338 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3108,Z5224⟩⟩,⟨⟨⟨Z308,(R Z6003 u68 68),Z308,Z308⟩,⟨(R u96 Z1444 96),(R Z6937 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2315,(R (R Z7507 u82 82) u118 118),Z2315,Z2315⟩,Z3708⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z6268,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1599 96),(R Z7084 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),(R Z7662 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4768⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6474 u118 118),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1905,(R Z7235 u74 74),Z1905,Z1905⟩,⟨(R u113 Z2934 113),Z7852,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z5068⟩,⟨⟨(R u96 Z1247 96),(R Z6792 u68 68),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7380,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3155,Z5272⟩⟩,⟨⟨⟨Z354,(R Z6066 u70 70),Z354,Z354⟩,⟨Z1484,(R Z6964 u70 70),Z1484,Z1484⟩,⟨Z2345,(R Z7538 u82 82),Z2345,Z2345⟩,Z3782⟩,⟨⟨Z695,Z6338,Z695,Z695⟩,⟨(R u96 Z1645 96),Z7116,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7700 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z4805⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6576,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1978,(R (R Z7273 u74 74) u118 118),Z1978,Z1978⟩,Z2991,Z5116⟩,⟨⟨Z1316,(R Z6822 u68 68),Z1316,Z1316⟩,⟨Z2201,(R Z7409 u82 82),Z2201,Z2201⟩,(R Z3208 u118 118),Z5463⟩⟩,⟨⟨⟨Z512,Z6122,Z512,Z512⟩,⟨Z1514,(R Z7002 u70 70),Z1514,Z1514⟩,⟨(R u112 Z2385 112),Z7567,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3878⟩,⟨⟨Z748,(R Z6370 u82 82),Z748,Z748⟩,⟨(R u98 (R u66 Z1753 66) 98),Z7170,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u113 Z2725 113),Z7732,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4909⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u118 118),Z6648,(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,⟨(R u119 Z2020 119),Z7306,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3044,Z5164⟩,⟨⟨Z1376,(R Z6861 u68 68),Z1376,Z1376⟩,⟨Z2231,Z7443,Z2231,Z2231⟩,(R u112 (R u96 Z3309 96) 112),Z5596⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),(R (R Z5954 u68 68) u70 70),(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1408,(R (R Z6915 u70 70) u74 74),Z1408,Z1408⟩,⟨(R u112 Z2275 112),(R Z7490 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3589⟩,⟨⟨Z580,(R Z6226 u74 74),Z580,Z580⟩,⟨(R u96 Z1560 96),(R Z7046 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2432 112),Z7636,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4753⟩,⟨⟨Z894,(R Z6432 u118 118),Z894,Z894⟩,⟨(R u116 (R u98 Z1847 98) 116),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7811 u118 118),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z5030⟩,⟨⟨(R u32 Z1209 32),(R (R Z6761 u68 68) u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,(R Z7348 u118 118),Z2084,Z2084⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5247⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),(R Z6026 u68 68),(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1451 96),(R (R Z6947 u70 70) u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2328,(R Z7513 u82 82),Z2328,Z2328⟩,Z3724⟩,⟨⟨Z647,Z6286,Z647,Z647⟩,⟨(R u96 Z1603 96),(R (R Z7090 u82 82) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2477 112),(R Z7668 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4776⟩,⟨⟨Z989,Z6486,Z989,Z989⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7240 u74 74),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2946,Z5072⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z6797 u68 68) u82 82),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2146,(R Z7391 u118 118),Z2146,Z2146⟩,Z3163,Z5298⟩⟩,⟨⟨⟨Z378,(R (R Z6082 u70 70) u118 118),Z378,Z378⟩,⟨Z1490,(R Z6975 u70 70),Z1490,Z1490⟩,⟨(R u48 Z2350 48),(R Z7544 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3830⟩,⟨⟨(R Z721 u70 70),(R Z6350 u82 82),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1649 96),(R Z7123 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 Z2671 116),(R Z7707 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4817⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6594,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1995,(R (R Z7285 u74 74) u118 118),Z1995,Z1995⟩,(R Z2997 u114 114),Z5138⟩,⟨⟨Z1340,(R Z6828 u68 68),Z1340,Z1340⟩,⟨Z2207,Z7423,Z2207,Z2207⟩,Z3234,Z5484⟩⟩,⟨⟨⟨Z531,Z6142,Z531,Z531⟩,⟨Z1518,(R (R Z7011 u70 70) u118 118),Z1518,Z1518⟩,⟨(R u112 Z2389 112),Z7580,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3883⟩,⟨⟨Z765,(R Z6389 u82 82),Z765,Z765⟩,⟨Z1770,(R (R Z7183 u74 74) u118 118),Z1770,Z1770⟩,⟨Z2749,Z7774,Z2749,Z2749⟩,Z4916⟩,⟨⟨Z1160,(R Z6682 u118 118),Z1160,Z1160⟩,⟨(R u48 Z2032 48),(R Z7311 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3050 u115 115),Z5182⟩,⟨⟨Z1385,(R Z6868 u68 68),Z1385,Z1385⟩,⟨Z2237,Z7458,Z2237,Z2237⟩,Z3337,Z5693⟩⟩⟩,⟨⟨⟨⟨Z262,(R Z5978 u68 68),Z262,Z262⟩,⟨Z1412,(R Z6924 u70 70),Z1412,Z1412⟩,⟨Z2295,(R (R Z7496 u82 82) u118 118),Z2295,Z2295⟩,Z3617⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z6242,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u32 Z1575 32),Z7067,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),Z7642,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4757⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z6446,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u116 (R u98 Z1858 98) 116),(R Z7218 u74 74),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7825 u118 118),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,Z5060⟩,⟨⟨(R u32 Z1221 32),(R Z6777 u68 68),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7365 u118 118),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3133,Z5260⟩⟩,⟨⟨⟨Z336,(R Z6042 u70 70),Z336,Z336⟩,⟨(R u96 Z1458 96),(R (R Z6952 u70 70) u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2335,(R Z7519 u82 82),Z2335,Z2335⟩,Z3759⟩,⟨⟨(R Z668 u69 69),Z6298,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1607 96),Z7099,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),(R Z7679 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4785⟩,⟨⟨(R u116 Z1022 116),Z6506,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1928,(R Z7246 u74 74),Z1928,Z1928⟩,(R u50 Z2963 50),Z5091⟩,⟨⟨Z1293,(R (R Z6803 u68 68) u82 82),Z1293,Z1293⟩,⟨(R u98 Z2167 98),(R Z7398 u82 82),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3175,Z5306⟩⟩,⟨⟨⟨Z471,(R Z6098 u70 70),Z471,Z471⟩,⟨Z1500,(R Z6983 u70 70),Z1500,Z1500⟩,⟨(R u48 Z2361 48),(R Z7550 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3860⟩,⟨⟨Z736,(R Z6356 u82 82),Z736,Z736⟩,⟨(R u96 Z1653 96),(R Z7147 u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7713 u118 118),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z4868⟩,⟨⟨Z1102,(R Z6612 u118 118),Z1102,Z1102⟩,⟨Z2010,(R Z7293 u82 82),Z2010,Z2010⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5142⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R Z6836 u68 68),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2217,Z7431,Z2217,Z2217⟩,(R u119 Z3254 119),Z5497⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z6162,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1530 32),(R (R Z7017 u70 70) u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2404 48),Z7604,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z4733⟩,⟨⟨Z773,(R Z6393 u82 82),Z773,Z773⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z7190 u74 74),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u119 Z2815 119),Z7781,(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z4929⟩,⟨⟨Z1180,Z6710,Z1180,Z1180⟩,⟨(R u48 Z2048 48),(R Z7317 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3056,Z5186⟩,⟨⟨Z1394,(R Z6881 u68 68),Z1394,Z1394⟩,⟨Z2241,Z7465,Z2241,Z2241⟩,Z3397,Z5738⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),(R Z5994 u68 68),(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1425 32),(R Z6931 u70 70),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2311,(R Z7501 u82 82),Z2311,Z2311⟩,Z3654⟩,⟨⟨Z621,Z6258,Z621,Z621⟩,⟨(R u32 Z1579 32),(R Z7077 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2461 48),Z7657,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4762⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6460,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7229 u74 74),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2927 113),Z7832,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z5064⟩,⟨⟨(R u96 Z1238 96),(R Z6786 u68 68),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2130 u97 97),Z7374,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3146,Z5264⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6053 u70 70),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1477,(R (R Z6958 u70 70) u82 82),Z1477,Z1477⟩,⟨Z2341,(R Z7532 u82 82),Z2341,Z2341⟩,Z3763⟩,⟨⟨Z676,Z6320,Z676,Z676⟩,⟨(R u32 Z1636 32),Z7107,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2485 112),Z7686,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4799⟩,⟨⟨Z1044,Z6526,Z1044,Z1044⟩,⟨(R u98 Z1951 98),(R Z7265 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2979,Z5104⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z6813 u68 68) u118 118),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u98 Z2179 98),(R Z7403 u82 82),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3182,Z5437⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z6110,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1510,(R Z6989 u70 70),Z1510,Z1510⟩,⟨(R u112 Z2375 112),(R (R Z7560 u82 82) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3864⟩,⟨⟨Z740,(R Z6365 u82 82),Z740,Z740⟩,⟨(R u96 Z1657 96),Z7157,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7725 u118 118),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z4878⟩,⟨⟨(R (R Z1143 u82 82) u118 118),Z6626,(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,⟨Z2016,Z7300,Z2016,Z2016⟩,Z3031,Z5146⟩,⟨⟨Z1364,(R Z6855 u68 68),Z1364,Z1364⟩,⟨Z2226,Z7437,Z2226,Z2226⟩,(R u48 (R u32 Z3283 32) 48),Z5508⟩⟩,⟨⟨⟨(R Z561 u73 73),(R Z6185 u74 74),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1546 96),(R (R Z7028 u70 70) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2408 48),Z7610,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z4737⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6402,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7200 u74 74),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u119 Z2822 119),Z7794,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z4960⟩,⟨⟨(R u119 Z1187 119),(R (R Z6743 u68 68) u118 118),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u112 Z2064 112),(R Z7327 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u116 Z3087 116),Z5213⟩,⟨⟨Z1399,(R Z6890 u70 70),Z1399,Z1399⟩,⟨(R u48 Z2249 48),Z7473,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3437,Z5746⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5883,Z160,Z160⟩,⟨Z1404,(R (R Z6908 u70 70) u74 74),Z1404,Z1404⟩,⟨(R u112 Z2269 112),Z7487,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3460⟩,⟨⟨Z568,(R (R Z6214 u74 74) u118 118),Z568,Z568⟩,⟨(R u96 Z1557 96),(R Z7036 u70 70),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2429 112),(R Z7626 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4746⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6418,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z7206 u74 74) u82 82),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7802,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z5007⟩,⟨⟨(R u119 Z1194 119),(R (R Z6753 u68 68) u74 74),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2074 112),Z7340,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3109,Z5230⟩⟩,⟨⟨⟨Z309,(R (R Z6010 u68 68) u118 118),Z309,Z309⟩,⟨(R u96 Z1445 96),(R (R Z6941 u70 70) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2318,(R Z7509 u82 82),Z2318,Z2318⟩,Z3716⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R Z6273 u118 118),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1600 96),(R Z7086 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),Z7664,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4769⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6476 u118 118),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1911,(R Z7236 u74 74),Z1911,Z1911⟩,(R u113 Z2936 113),Z5069⟩,⟨⟨Z1254,(R (R Z6793 u68 68) u82 82),Z1254,Z1254⟩,⟨Z2136,Z7382,Z2136,Z2136⟩,Z3156,Z5277⟩⟩,⟨⟨⟨Z372,(R Z6070 u70 70),Z372,Z372⟩,⟨Z1485,(R (R Z6966 u70 70) u118 118),Z1485,Z1485⟩,⟨Z2346,(R Z7539 u82 82),Z2346,Z2346⟩,Z3826⟩,⟨⟨Z707,Z6342,Z707,Z707⟩,⟨(R u96 Z1646 96),Z7119,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7702,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z4807⟩,⟨⟨Z1083,(R Z6582 u118 118),Z1083,Z1083⟩,⟨Z1984,(R Z7275 u74 74),Z1984,Z1984⟩,(R Z2993 u114 114),Z5122⟩,⟨⟨Z1317,(R (R Z6824 u68 68) u118 118),Z1317,Z1317⟩,⟨Z2203,(R Z7410 u82 82),Z2203,Z2203⟩,(R Z3210 u118 118),Z5473⟩⟩,⟨⟨⟨Z518,Z6126,Z518,Z518⟩,⟨Z1515,(R (R Z7004 u70 70) u118 118),Z1515,Z1515⟩,⟨(R u112 Z2386 112),Z7569,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3879⟩,⟨⟨Z749,(R Z6372 u82 82),Z749,Z749⟩,⟨(R u98 (R u66 Z1756 66) 98),(R (R Z7174 u74 74) u82 82),(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u113 Z2726 113),Z7769,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4910⟩,⟨⟨Z1148,Z6650,Z1148,Z1148⟩,⟨(R u119 Z2022 119),(R Z7307 u82 82),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R Z3046 u115 115),Z5167⟩,⟨⟨Z1379,(R Z6862 u68 68),Z1379,Z1379⟩,⟨Z2232,Z7453,Z2232,Z2232⟩,(R u112 (R u96 Z3310 96) 112),Z5603⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),(R Z5958 u68 68),(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1409,(R (R Z6918 u70 70) u82 82),Z1409,Z1409⟩,⟨(R u112 Z2279 112),(R Z7492 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3614⟩,⟨⟨Z588,(R Z6230 u74 74),Z588,Z588⟩,⟨(R u96 Z1561 96),(R (R Z7048 u74 74) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),(R Z7638 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4754⟩,⟨⟨(R u50 Z896 50),Z6440,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u116 Z1850 116),(R (R Z7212 u74 74) u82 82),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7815,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z5042⟩,⟨⟨(R u32 Z1212 32),(R (R Z6762 u68 68) u74 74),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7350,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5253⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),(R Z6030 u70 70),(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1452 96),(R (R Z6948 u70 70) u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2329,(R Z7514 u82 82),Z2329,Z2329⟩,Z3733⟩,⟨⟨Z660,Z6288,Z660,Z660⟩,⟨(R u96 Z1604 96),(R Z7092 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2478 112),Z7670,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4778⟩,⟨⟨Z990,Z6488,Z990,Z990⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7241 u74 74),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u50 Z2957 50),Z5077⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z6798 u68 68) u82 82),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2159,Z7395,Z2159,Z2159⟩,Z3164,Z5303⟩⟩,⟨⟨⟨Z379,(R (R Z6084 u70 70) u118 118),Z379,Z379⟩,⟨Z1497,(R (R Z6977 u70 70) u118 118),Z1497,Z1497⟩,⟨(R u48 Z2351 48),(R Z7545 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3831⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z6351 u82 82),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1650 96),Z7126,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 Z2672 116),Z7709,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4840⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6596,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z2002 u55 55),(R (R Z7286 u74 74) u118 118),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R Z2998 u114 114),Z5139⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R Z6831 u68 68),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2209,Z7425,Z2209,Z2209⟩,(R Z3235 u55 55),Z5486⟩⟩,⟨⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R Z6150 u118 118),(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1520 32),(R Z7013 u70 70),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2390 112),(R Z7583 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3884⟩,⟨⟨Z767,(R Z6390 u82 82),Z767,Z767⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z7186 u74 74),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨Z2750,Z7775,Z2750,Z2750⟩,Z4921⟩,⟨⟨Z1162,(R Z6686 u118 118),Z1162,Z1162⟩,⟨(R u48 Z2035 48),(R Z7312 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3051 u115 115),Z5183⟩,⟨⟨Z1388,(R (R Z6875 u68 68) u118 118),Z1388,Z1388⟩,⟨Z2238,Z7459,Z2238,Z2238⟩,Z3339,Z5712⟩⟩⟩,⟨⟨⟨⟨Z263,(R Z5981 u68 68),Z263,Z263⟩,⟨(R u32 Z1419 32),(R (R Z6927 u70 70) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2302,(R Z7498 u82 82),Z2302,Z2302⟩,Z3618⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z6246,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u32 Z1576 32),(R Z7068 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2437 112),Z7652,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4758⟩,⟨⟨Z936,Z6450,Z936,Z936⟩,⟨Z1871,(R Z7219 u74 74),Z1871,Z1871⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7826 u118 118),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩,Z5061⟩,⟨⟨(R u96 Z1229 96),(R (R Z6779 u68 68) u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,Z7367,Z2110,Z2110⟩,Z3141,Z5261⟩⟩,⟨⟨⟨Z346,(R Z6044 u70 70),Z346,Z346⟩,⟨Z1466,(R (R (R Z6954 u70 70) u82 82) u118 118),Z1466,Z1466⟩,⟨Z2338,(R Z7520 u82 82),Z2338,Z2338⟩,Z3760⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6306,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1608 96),Z7100,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2482 112),(R Z7680 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4788⟩,⟨⟨(R u116 Z1024 116),(R Z6514 u118 118),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1933,(R (R Z7260 u74 74) u118 118),Z1933,Z1933⟩,(R u50 Z2964 50),Z5094⟩,⟨⟨(R Z1302 u81 81),(R (R Z6804 u68 68) u82 82),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2168,(R Z7399 u82 82),Z2168,Z2168⟩,Z3176,Z5368⟩⟩,⟨⟨⟨Z472,(R Z6100 u70 70),Z472,Z472⟩,⟨Z1503,(R Z6984 u70 70),Z1503,Z1503⟩,⟨(R u48 Z2362 48),(R Z7551 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3861⟩,⟨⟨Z737,(R Z6357 u82 82),Z737,Z737⟩,⟨(R u96 Z1654 96),Z7149,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7715,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z4870⟩,⟨⟨Z1105,Z6617,Z1105,Z1105⟩,⟨(R u119 Z2013 119),Z7295,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5143⟩,⟨⟨(R (R Z1358 u74 74) u82 82),(R Z6838 u68 68),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2219,Z7432,Z2219,Z2219⟩,Z3260,Z5499⟩⟩,⟨⟨⟨Z557,Z6166,Z557,Z557⟩,⟨(R u32 Z1531 32),(R Z7019 u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2405 48),Z7605,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z4734⟩,⟨⟨Z774,(R Z6395 u82 82),Z774,Z774⟩,⟨Z1796,(R Z7195 u74 74),Z1796,Z1796⟩,⟨(R u119 Z2816 119),(R Z7788 u118 118),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z4931⟩,⟨⟨(R u119 Z1181 119),(R (R Z6719 u68 68) u70 70),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2050 48),(R Z7318 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3077 u52 52),Z5197⟩,⟨⟨Z1395,(R Z6883 u68 68),Z1395,Z1395⟩,⟨(R u48 Z2243 48),(R Z7469 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3399,Z5743⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z5998 u68 68),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1430 32),(R (R Z6932 u70 70) u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2312,(R Z7503 u82 82),Z2312,Z2312⟩,Z3656⟩,⟨⟨Z622,Z6260,Z622,Z622⟩,⟨(R u32 Z1580 32),Z7079,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2466 48),Z7658,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4763⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6462,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7230 u74 74),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2928 113),(R Z7846 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z5065⟩,⟨⟨(R u96 Z1241 96),(R (R Z6788 u68 68) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7375,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3152,Z5265⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z6054 u70 70),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1480,(R Z6959 u70 70),Z1480,Z1480⟩,⟨Z2342,(R (R Z7534 u82 82) u118 118),Z2342,Z2342⟩,Z3764⟩,⟨⟨Z678,Z6322,Z678,Z678⟩,⟨(R u32 Z1642 32),Z7109,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2487 112),Z7687,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4801⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z6530,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R u98 Z1955 98),(R (R Z7267 u74 74) u118 118),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z2984,Z5106⟩,⟨⟨Z1307,(R Z6818 u68 68),Z1307,Z1307⟩,⟨(R Z2185 u74 74),(R Z7404 u82 82),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3203,Z5455⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),(R Z6114 u82 82),(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1511,(R Z6990 u70 70),Z1511,Z1511⟩,⟨(R u112 Z2376 112),(R Z7564 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3874⟩,⟨⟨Z741,(R Z6366 u82 82),Z741,Z741⟩,⟨(R u96 Z1658 96),(R Z7164 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7726 u118 118),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z4904⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u118 118),(R Z6634 u118 118),(R (R (R Z1144 u70 70) u82 82) u118 118),(R (R (R Z1144 u70 70) u82 82) u118 118)⟩,⟨(R u119 Z2017 119),(R Z7302 u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3032,Z5147⟩,⟨⟨Z1370,(R Z6856 u68 68),Z1370,Z1370⟩,⟨Z2228,(R Z7439 u118 118),Z2228,Z2228⟩,(R u48 (R u32 Z3284 32) 48),Z5537⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),(R Z6190 u74 74),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1547 96),(R (R Z7029 u70 70) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2409 48),Z7611,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z4740⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6404,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,(R Z7201 u74 74),Z1818,Z1818⟩,⟨(R u119 Z2823 119),Z7795,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4961⟩,⟨⟨(R u119 Z1190 119),(R (R Z6748 u68 68) u74 74),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u112 Z2065 112),Z7331,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u116 Z3092 116),Z5214⟩,⟨⟨Z1400,(R Z6892 u70 70),Z1400,Z1400⟩,⟨(R u48 Z2253 48),(R Z7480 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3439,Z5813⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5907,Z161,Z161⟩,⟨Z1406,(R (R (R Z6912 u70 70) u74 74) u118 118),Z1406,Z1406⟩,⟨(R u112 Z2273 112),Z7488,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3465⟩,⟨⟨Z569,(R (R Z6216 u74 74) u118 118),Z569,Z569⟩,⟨(R u96 Z1558 96),(R (R Z7039 u74 74) u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2430 112),Z7634,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4751⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6422,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1845 98),(R (R Z7207 u74 74) u82 82),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7809 u118 118),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z5027⟩,⟨⟨Z1195,(R (R Z6757 u68 68) u74 74),Z1195,Z1195⟩,⟨(R u112 Z2076 112),Z7341,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3115,Z5236⟩⟩,⟨⟨⟨Z310,(R (R Z6012 u68 68) u118 118),Z310,Z310⟩,⟨(R u96 Z1446 96),(R Z6944 u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2326,(R Z7510 u82 82),Z2326,Z2326⟩,Z3719⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z6274 u118 118),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1601 96),(R Z7087 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2475 112),Z7665,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4773⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6483,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1918 u97 97),(R Z7237 u74 74),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u113 Z2937 113),Z5070⟩,⟨⟨Z1255,(R (R Z6794 u68 68) u82 82),Z1255,Z1255⟩,⟨Z2140,(R Z7389 u118 118),Z2140,Z2140⟩,Z3157,Z5287⟩⟩,⟨⟨⟨Z375,(R Z6074 u70 70),Z375,Z375⟩,⟨Z1486,(R Z6973 u70 70),Z1486,Z1486⟩,⟨Z2347,(R (R Z7541 u82 82) u118 118),Z2347,Z2347⟩,Z3827⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z6346,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u96 Z1647 96),Z7120,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7704,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z4810⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z6584 u118 118),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1988,(R Z7277 u74 74),Z1988,Z1988⟩,(R Z2994 u114 114),Z5127⟩,⟨⟨Z1327,(R Z6826 u68 68),Z1327,Z1327⟩,⟨Z2204,(R Z7418 u118 118),Z2204,Z2204⟩,Z3211,Z5476⟩⟩,⟨⟨⟨Z519,Z6134,Z519,Z519⟩,⟨Z1516,(R Z7007 u70 70),Z1516,Z1516⟩,⟨(R u112 Z2387 112),Z7571,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3880⟩,⟨⟨Z761,(R Z6374 u82 82),Z761,Z761⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7175 u74 74),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u50 Z2745 50),(R Z7771 u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z4912⟩,⟨⟨Z1149,(R Z6678 u118 118),Z1149,Z1149⟩,⟨(R u119 Z2023 119),(R Z7308 u82 82),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z3047 u115 115),Z5178⟩,⟨⟨Z1380,(R (R Z6864 u68 68) u118 118),Z1380,Z1380⟩,⟨Z2235,Z7454,Z2235,Z2235⟩,Z3333,Z5638⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R Z5966 u68 68),(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1410,(R Z6921 u70 70),Z1410,Z1410⟩,⟨(R u112 Z2281 112),(R Z7493 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3615⟩,⟨⟨Z590,Z6234,Z590,Z590⟩,⟨(R u32 Z1573 32),(R Z7054 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2434 112),Z7640,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4755⟩,⟨⟨(R u50 Z898 50),Z6442,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u116 Z1852 116),(R (R Z7213 u74 74) u82 82),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7816,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z5058⟩,⟨⟨(R u32 Z1215 32),(R (R Z6763 u68 68) u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7352,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5258⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R (R Z6034 u70 70) u74 74),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1456 96),(R (R Z6950 u70 70) u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2332,(R Z7515 u82 82),Z2332,Z2332⟩,Z3738⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6290,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),(R Z7093 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2479 112),Z7671,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4779⟩,⟨⟨Z992,Z6498,Z992,Z992⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7243 u74 74) u118 118),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2958,Z5083⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z6799 u68 68) u82 82),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2162 u34 34),Z7396,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3166,Z5304⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),(R Z6090 u70 70),(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨Z1498,(R Z6979 u70 70),Z1498,Z1498⟩,⟨(R u48 Z2352 48),(R (R Z7547 u82 82) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3832⟩,⟨⟨Z724,(R Z6353 u82 82),Z724,Z724⟩,⟨(R u96 Z1651 96),Z7127,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 Z2673 116),Z7710,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4843⟩,⟨⟨Z1095,Z6598,Z1095,Z1095⟩,⟨Z2004,(R Z7290 u74 74),Z2004,Z2004⟩,Z2999,Z5140⟩,⟨⟨(R Z1355 u82 82),(R Z6832 u68 68),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2212,Z7427,Z2212,Z2212⟩,(R Z3236 u55 55),Z5487⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R Z6152 u118 118),(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1522 32),(R Z7014 u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2402 48),Z7597,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3885⟩,⟨⟨Z768,(R Z6391 u82 82),Z768,Z768⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z7187 u74 74),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u50 Z2753 50),(R Z7777 u118 118),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z4924⟩,⟨⟨Z1165,(R Z6688 u118 118),Z1165,Z1165⟩,⟨(R u48 Z2039 48),(R Z7313 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3052,Z5184⟩,⟨⟨Z1389,(R (R Z6876 u68 68) u118 118),Z1389,Z1389⟩,⟨Z2239,Z7460,Z2239,Z2239⟩,Z3394,Z5727⟩⟩⟩,⟨⟨⟨⟨Z267,(R Z5982 u68 68),Z267,Z267⟩,⟨(R u32 Z1420 32),(R Z6929 u70 70),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2305,(R Z7499 u82 82),Z2305,Z2305⟩,Z3619⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z6248,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1577 32),Z7071,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2457 48),Z7653,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4759⟩,⟨⟨Z941,Z6458,Z941,Z941⟩,⟨Z1873,(R Z7220 u74 74),Z1873,Z1873⟩,⟨(R u113 Z2921 113),Z7830,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5062⟩,⟨⟨(R u96 Z1232 96),(R Z6781 u68 68),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2112,Z7369,Z2112,Z2112⟩,Z3144,Z5262⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6048 u70 70) u82 82),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1475,(R (R Z6956 u70 70) u82 82),Z1475,Z1475⟩,⟨Z2339,(R Z7521 u82 82),Z2339,Z2339⟩,Z3761⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6314,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1628 32),(R Z7102 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2483 112),(R Z7681 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4790⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z6516 u118 118),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z1934,(R Z7262 u74 74),Z1934,Z1934⟩,(R u50 Z2966 50),Z5101⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z6805 u68 68) u82 82),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u98 Z2170 98),(R Z7400 u82 82),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3179,Z5389⟩⟩,⟨⟨⟨Z475,(R Z6102 u74 74),Z475,Z475⟩,⟨Z1507,(R Z6985 u70 70),Z1507,Z1507⟩,⟨(R u48 Z2363 48),(R (R Z7558 u82 82) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3862⟩,⟨⟨Z738,(R Z6358 u82 82),Z738,Z738⟩,⟨(R u96 Z1655 96),(R Z7153 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7717,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z4873⟩,⟨⟨Z1114,Z6618,Z1114,Z1114⟩,⟨Z2014,Z7296,Z2014,Z2014⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5144⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R (R Z6851 u68 68) u118 118),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2224,Z7433,Z2224,Z2224⟩,(R u48 (R u32 Z3274 32) 48),Z5501⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),(R Z6174 u74 74),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),(R Z7020 u70 70),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2406 48),(R Z7607 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z4735⟩,⟨⟨Z775,(R Z6398 u82 82),Z775,Z775⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7197 u74 74) u118 118),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u119 Z2817 119),(R Z7789 u118 118),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z4932⟩,⟨⟨(R u119 Z1184 119),(R (R Z6724 u68 68) u70 70),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2058 112),(R Z7319 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3078 u52 52),Z5203⟩,⟨⟨Z1397,(R Z6886 u70 70),Z1397,Z1397⟩,⟨(R u48 Z2247 48),Z7471,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3432,Z5744⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R Z6001 u68 68),(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1432 32),(R Z6934 u70 70),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2313,(R Z7504 u82 82),Z2313,Z2313⟩,Z3675⟩,⟨⟨Z628,Z6262,Z628,Z628⟩,⟨(R u32 Z1581 32),(R Z7082 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2471 48),Z7659,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4765⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6466,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7231 u74 74),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2930 113),(R Z7847 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z5066⟩,⟨⟨(R u96 Z1244 96),(R Z6790 u68 68),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7376,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3153,Z5266⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6056 u70 70),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1482,(R Z6960 u70 70),Z1482,Z1482⟩,⟨Z2343,(R Z7536 u82 82),Z2343,Z2343⟩,Z3776⟩,⟨⟨Z680,(R Z6330 u118 118),Z680,Z680⟩,⟨(R u96 Z1643 96),Z7111,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2515 113),Z7697,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4802⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6570,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1974 u70 70) u118 118),(R Z7270 u74 74),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,Z2985,Z5107⟩,⟨⟨Z1312,(R Z6820 u68 68),Z1312,Z1312⟩,⟨Z2189,(R (R Z7406 u82 82) u118 118),Z2189,Z2189⟩,(R Z3205 u118 118),Z5459⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z6116 u82 82),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1512,(R Z6991 u70 70),Z1512,Z1512⟩,⟨(R u112 Z2377 112),(R Z7565 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3875⟩,⟨⟨Z742,(R Z6367 u82 82),Z742,Z742⟩,⟨(R u98 Z1749 98),(R Z7165 u118 118),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7730,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z4905⟩,⟨⟨(R (R Z1145 u70 70) u118 118),Z6642,(R (R Z1145 u70 70) u118 118),(R (R Z1145 u70 70) u118 118)⟩,⟨Z2018,Z7304,Z2018,Z2018⟩,Z3035,Z5152⟩,⟨⟨Z1374,(R (R Z6858 u68 68) u118 118),Z1374,Z1374⟩,⟨Z2229,Z7441,Z2229,Z2229⟩,(R u112 (R u96 Z3300 96) 112),Z5540⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),(R Z6198 u74 74),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1548 96),(R (R Z7030 u70 70) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2410 48),(R Z7613 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z4742⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6406,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1825,(R (R Z7202 u74 74) u82 82),Z1825,Z1825⟩,⟨(R u119 Z2828 119),Z7796,(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z4963⟩,⟨⟨Z1191,(R (R Z6749 u68 68) u74 74),Z1191,Z1191⟩,⟨(R u112 Z2067 112),Z7334,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3101,Z5216⟩,⟨⟨Z1401,(R (R Z6896 u70 70) u118 118),Z1401,Z1401⟩,⟨(R u48 Z2255 48),(R Z7481 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3451,Z5816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23519 ok23519)
