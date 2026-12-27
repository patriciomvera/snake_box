import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s34783 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 33538124898341) (lf 918844280247222316) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874249) (lf 1157522971104264218) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 91269397528596) (lf 1908841) (lf 1908841))) (node (node (lf 6420178585566483398790) (lf 819734300642869264) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12282405043) (lf 9298122883533751631926) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806795) (lf 1157536166854606898) (lf 61028331806795) (lf 61028331806795)) (node (lf 9445818464107210014896) (lf 93469494558756) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269787) (lf 9371702679952213475356) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 9372026969911710318676) (lf 16711622837) (lf 16711622837)) (node (lf 1098997070629994644) (lf 1157559260625666158) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 9445854497302812229816) (lf 137450899849266) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319071) (lf 9298140884738121613342) (lf 1319071) (lf 1319071)) (node (lf 12819292335) (lf 9395511308) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 7453223273088327909388) (lf 8389369947) (lf 8389369947)) (lf 9445881521099197104318))) (node (node (node (lf 11476770955) (lf 3506545) (lf 11476770955) (lf 11476770955)) (node (lf 34637770743823) (lf 1135026961187029036) (lf 34637770743823) (lf 34637770743823)) (node (lf 1663051) (lf 1157516374705487908) (lf 1663051) (lf 1663051)) (node (lf 136355079848104) (lf 135249863294996) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 792721505079378060) (lf 8043618164838932889616) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 103915996995733) (lf 8043735281518988918842) (lf 103915996995733) (lf 103915996995733)) (node (lf 131405532717255) (lf 1157554859760517188) (lf 131405532717255) (lf 131405532717255)) (node (lf 68177774944340) (lf 8781451911086266007590) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 981871590655615114) (lf 7527172387765978988572) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 94905178124558541550665754) (lf 9298276037806919712880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135254830145734) (lf 1071934784021839880) (lf 135254830145734) (lf 135254830145734)) (node (lf 16980598971) (lf 135253218738246) (lf 16980598971) (lf 16980598971))) (node (node (lf 3087335463) (lf 7600878305864728363048) (lf 3087335463) (lf 3087335463)) (node (lf 1564849) (lf 747686058359308302) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 130851279847436) (lf 14832738461) (lf 14832738461)) (lf 3383707))) (node (node (node (lf 41784394776589) (lf 3383707) (lf 41784394776589) (lf 41784394776589)) (node (lf 131403384971407) (lf 9150485876150976970798) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710789) (lf 765703206922960934) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554573168844) (lf 1044932977064558614) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 46731190542357) (lf 8043483061248158040088) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 8855365006862502707272) (lf 65424767508503) (lf 65424767508503)) (node (lf 7583965263) (lf 13556596769) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511223) (lf 97867943788586) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 103914386137229) (lf 8043537107742221467678) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150619963546) (lf 91270269943816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368585) (lf 11408850952) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245757) (lf 137454792163436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57727112241161) (lf 9150548923247225389096) (lf 57727112241161) (lf 57727112241161)) (node (lf 46184589230149) (lf 1125988427059118094) (lf 46184589230149) (lf 46184589230149)) (node (lf 14967070879) (lf 91268994875406) (lf 14967070879) (lf 14967070879)) (lf 3473693))) (node (node (node (lf 25290780835855) (lf 6862891436130552741904) (lf 25290780835855) (lf 25290780835855)) (node (lf 7583703085) (lf 9372026949020989390894) (lf 7583703085) (lf 7583703085)) (node (lf 130305886871693) (lf 1157562554328760358) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436039342) (lf 97866870046746) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 47830836387863) (lf 9371846792941266337816) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107986675685277862) (lf 9298276018015710412876) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14027399313) (lf 15972966510) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 7453376416366379712562) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664234464075638292494) (lf 8043618172535514284062) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16980091037) (lf 141303753916424) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139083) (lf 15838576648) (lf 138003542139083) (lf 138003542139083)) (lf 69826975227999)) (node (node (lf 1044936279962468516) (lf 918833285130780716) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 118211393167559) (lf 141300532297750) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 111060204470286) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522875)))) (node (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 1117002666804314156) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485861384) (lf 909811795781828634) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 97866467393556) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574581174406) (lf 963849490866208784) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1482805) (lf 9298276005921082507318) (lf 1482805) (lf 1482805)) (node (lf 43435743043599) (lf 1157554858552557618) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023669) (lf 111061680865316) (lf 2023669) (lf 2023669))) (node (node (lf 3959660571) (lf 6715398554930970476572) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 9371927891819419615318) (lf 1531963) (lf 1531963)) (node (lf 65427317907527) (lf 1157562559697469558) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827377979483) (lf 111063828348996) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1351717) (lf 9372080983420424912926) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 1157554856002420748) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 7305712370893166362636) (lf 6241820701) (lf 6241820701)) (lf 1056893))) (node (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 1135043453861691436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6040436811) (lf 1157536165915082788) (lf 6040436811) (lf 6040436811)) (node (lf 68727060930605) (lf 10334978070) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 936845490254913676) (lf 9150485859658302554128) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 101716973625493) (lf 9371909862027747311674) (lf 101716973625493) (lf 101716973625493)) (node (lf 131405532717199) (lf 1157562556342026308) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980582645) (lf 9224254833649393369126) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286173) (lf 8855419025868775440412) (lf 1286173) (lf 1286173)) (node (lf 138001394393243) (lf 88520082333708) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 891794094777597960) (lf 8120901719) (lf 8120901719)) (node (lf 1144052860663316666) (lf 130855440597066) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 96218610196615) (lf 8043618178033072422952) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548465) (lf 1157533965415399438) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 666610811652964366) (lf 6376087631) (lf 6376087631)) (lf 3490065))) (node (node (node (lf 112710479093899) (lf 3506559) (lf 112710479093899) (lf 112710479093899)) (node (lf 131404458745999) (lf 9298077843139431333934) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162573) (lf 1157533967026012198) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856700463) (lf 13288128534) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108525703317) (lf 8043492068447412797464) (lf 117108525703317) (lf 117108525703317)) (node (lf 65425170161703) (lf 8855401035659521736776) (lf 65425170161703) (lf 65425170161703)) (node (lf 5436448785) (lf 1062960573539254346) (lf 5436448785) (lf 5436448785)) (node (lf 69277286588470) (lf 108863060230186) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 8117414157133615939732) (lf 837756396002181150) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124061) (lf 141300398063624) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 909824986230177800) (lf 14564270233) (lf 14564270233)) (node (lf 139104664395965) (lf 135256305746036) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57728185999369) (lf 9372026945722454507560) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 1157518572655034388) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 97866064740366) (lf 17114587343) (lf 17114587343)) (lf 3408159))) (node (node (node (lf 87420906365063) (lf 9371648630159615164432) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702697) (lf 9372026952319524274228) (lf 11879702697) (lf 11879702697)) (node (lf 130306960629957) (lf 1157533967294447658) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 107762474844186) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838921751) (lf 9372026936926361485336) (lf 5838921751) (lf 5838921751)) (node (lf 3825655833) (lf 9150548944137946316878) (lf 3825655833) (lf 3825655833)) (node (lf 12544200349672429617172) (lf 17248993398) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 66528440295513) (lf 9002902918560800620594) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 105014032031887) (lf 9371783745845017919518) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 1157506477490077708) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 16778215432) (lf 122610245001371) (lf 122610245001371)) (lf 115457138711704186097745982)) (node (node (lf 32438747504683) (lf 981883680853491756) (lf 32438747504683) (lf 32438747504683)) (node (lf 117661570236615) (lf 1056790) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105567) (lf 130851414065166) (lf 2105567) (lf 2105567)) (lf 3473729)))) (node (node (node (node (lf 40134926016521) (lf 3440993) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238059478307651596) (lf 1135019264605519916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035271) (lf 10335821850) (lf 128107132035271) (lf 128107132035271)) (node (lf 65977744687144) (lf 9076680871163843870740) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 26939175837705) (lf 1134986279256424464) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412501) (lf 8043699252721969889338) (lf 64324987412501) (lf 64324987412501)) (node (lf 61028197523471) (lf 1157562555134066738) (lf 61028197523471) (lf 61028197523471)) (node (lf 2023603) (lf 130852890460196) (lf 2023603) (lf 2023603))) (node (node (lf 6107160603) (lf 9371729701549977747484) (lf 6107160603) (lf 6107160603)) (node (lf 34638576115755) (lf 9298276023513268551766) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038939215052822) (lf 1071933684510195720) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69277555056730) (lf 134153572876356) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 3489988645) (lf 1080956277062205480) (lf 3489988645) (lf 3489988645)) (node (lf 516145) (lf 1157562552583929868) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 8781451896792614846476) (lf 14832853205) (lf 14832853205)) (lf 2105597))) (node (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 9150404811357684154414) (lf 97318524477583) (lf 97318524477583)) (node (lf 119860593524939) (lf 17248321572) (lf 119860593524939) (lf 119860593524939)) (node (lf 68177238007852) (lf 891803990382395414) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 221207) (lf 9371909838938003128336) (lf 221207) (lf 221207)) (node (lf 134702859460773) (lf 9371927876426256826426) (lf 134702859460773) (lf 134702859460773)) (node (lf 131406606491791) (lf 17248600134) (lf 131406606491791) (lf 131406606491791)) (node (lf 16443416757) (lf 111061815083046) (lf 16443416757) (lf 16443416757))) (node (node (lf 85837127663781805736280084) (lf 9298239962830412316700) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001528610987) (lf 141303753916449) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385241) (lf 738675003700232200) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084797) (lf 129757942218856) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100067236446375) (lf 7896107275837910876200) (lf 100067236446375) (lf 100067236446375)) (node (lf 1515681) (lf 17248141326) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 801718802353143822) (lf 8523604055) (lf 8523604055)) (lf 3408153))) (node (node (node (lf 112159850864778) (lf 684626311150501904) (lf 112159850864778) (lf 112159850864778)) (node (lf 8781505959783715651726) (lf 9298086850338686091310) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 11141128230) (lf 114912724082885) (lf 114912724082885)) (node (lf 61580100878382) (lf 15972810774) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 116558702772373) (lf 8855193843688383250456) (lf 116558702772373) (lf 116558702772373)) (node (lf 101717107957927) (lf 9372026963314640552008) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027448525) (lf 1157560357721391178) (lf 14027448525) (lf 14027448525)) (node (lf 16712130775) (lf 129753781469226) (lf 16712130775) (lf 16712130775))) (node (node (lf 17044242358287) (lf 1144001175226777630) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094009373) (lf 1318920) (lf 4094009373) (lf 4094009373)) (node (lf 51133398212635) (lf 1071954575231434760) (lf 51133398212635) (lf 51133398212635)) (lf 9445872513900345000124)) (node (node (lf 128104447402149) (lf 810743593928343596) (lf 128104447402149) (lf 128104447402149)) (node (lf 14228717765) (lf 1157552657516003348) (lf 14228717765) (lf 14228717765)) (node (lf 778333) (lf 9076599803072016171022) (lf 778333) (lf 778333)) (lf 3522847))) (node (node (node (lf 113810124972175) (lf 7895918111459421437968) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686377) (lf 8855337975369133785142) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898132676) (lf 1157552658992398378) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111225898279995991730552880) (lf 129752707727386) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 84628054252200188107210772) (lf 6862900449926877265948) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825541145) (lf 9150566958536455831630) (lf 3825541145) (lf 3825541145)) (node (lf 119311307415701) (lf 1157559260223012968) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955258445950943320) (lf 8707773027779420438578) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 999903581619609754) (lf 7896125284738862252062) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4228243487) (lf 1157515273583230988) (lf 4228243487) (lf 4228243487)) (node (lf 999920078253801626) (lf 78074720927756) (lf 999920078253801626) (lf 999920078253801626)) (lf 140204578824383)) (node (node (lf 3892690987) (lf 1144013269854748716) (lf 3892690987) (lf 3892690987)) (node (lf 1646665) (lf 141303082745878) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 8781695092272004923406) (lf 2105565) (lf 2105565)) (lf 3424585)))) (node (node (node (node (lf 39585103085577) (lf 3539297) (lf 39585103085577) (lf 39585103085577)) (node (lf 61026184060971) (lf 1135020364117164076) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443769540) (lf 1157555956453589018) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 127553281785876) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907429036952849072136) (lf 7896026197850478526480) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64324987297813) (lf 8043708259921224646714) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858300559) (lf 13154656324) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867093) (lf 93469628776486) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102814874558603) (lf 8855274910680699322396) (lf 102814874558603) (lf 102814874558603)) (node (lf 32439015923739) (lf 9372026973210245202010) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060287959238) (lf 891790796242665480) (lf 122060287959238) (lf 122060287959238)) (node (lf 17114833147) (lf 127556637229126) (lf 17114833147) (lf 17114833147))) (node (node (lf 1376421) (lf 7895990182247599030312) (lf 1376421) (lf 1376421)) (node (lf 1056817) (lf 141296773808142) (lf 1056817) (lf 1056817)) (node (lf 14832804045) (lf 108861046964236) (lf 14832804045) (lf 14832804045)) (lf 3449251))) (node (node (node (lf 42334217707533) (lf 3473789) (lf 42334217707533) (lf 42334217707533)) (node (lf 96218744414351) (lf 9297996778346138517550) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 1157559255659610148) (lf 1679437) (lf 1679437)) (node (lf 138554573168844) (lf 1125993373518610454) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 1220629) (lf 5829873772398985314328) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 9372062984415078187066) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8781650092566125265038) (lf 1157555959406379078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664330421) (lf 130853024677926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 103914386186389) (lf 756691601769955358) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001260044443) (lf 141296773742600) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564384981) (lf 1098968476816801800) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 137454523727976) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1384489) (lf 7896134297435675148328) (lf 1384489) (lf 1384489)) (node (lf 2105505) (lf 1157555955648282638) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 6567734522651896659982) (lf 8523603999) (lf 8523603999)) (lf 3522841))) (node (node (node (lf 25840603766799) (lf 9297843639466133225488) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719401) (lf 9371909855430677545006) (lf 3288719401) (lf 3288719401)) (node (lf 130305886871749) (lf 1071947981584711718) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507191861423) (lf 90170288537626) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 2080579607) (lf 954846689523761176) (lf 2080579607) (lf 2080579607)) (node (lf 135802505322663) (lf 8855365009061525962828) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027432137) (lf 15839010924) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 137450362978346) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52228882915343) (lf 7896026205547059920926) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107357) (lf 130852689133576) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 13153894408) (lf 67626341195803) (lf 67626341195803)) (lf 69827243729007)) (node (node (lf 128105521160357) (lf 1144009971319816236) (lf 128105521160357) (lf 128105521160357)) (node (lf 47284235075655) (lf 141298384551958) (lf 47284235075655) (lf 47284235075655)) (node (lf 761945) (lf 8560172033800502018062) (lf 761945) (lf 761945)) (lf 3506477))) (node (node (node (lf 96217938911367) (lf 8043537100045640073232) (lf 96217938911367) (lf 96217938911367)) (node (lf 3959857203) (lf 8855364996966898057270) (lf 3959857203) (lf 3959857203)) (node (lf 8707854107422429315212) (lf 1157559256062263338) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107185) (lf 137449289236506) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118757994471572) (lf 8043492070646436053020) (lf 118757994471572) (lf 118757994471572)) (node (lf 12416639129) (lf 9298239990318203011150) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 1099008062255956076) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554793) (lf 129754318340146) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270367) (lf 8043744273325080887326) (lf 270367) (lf 270367)) (node (lf 12819325111) (lf 882794047046451212) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967331803290) (lf 9395421196) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 140204310257855)) (node (node (lf 12483649674) (lf 918836583665713196) (lf 12483649674) (lf 12483649674)) (node (lf 44535120453641) (lf 141304022384662) (lf 44535120453641) (lf 44535120453641)) (node (lf 1777825) (lf 7231817312605183361044) (lf 1777825) (lf 1777825)) (lf 3457357))))) (node (node (node (node (node (lf 1130630) (lf 3424597) (lf 1130630) (lf 1130630)) (node (lf 24741897609229) (lf 963880277192015916) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877828) (lf 882794047985975322) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 93468420816916) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600770206283894702214) (lf 837748699420786704) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550840499) (lf 9298140897932261146678) (lf 12550840499) (lf 12550840499)) (node (lf 44535523106831) (lf 11946696754) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464107209818288) (lf 97867541135396) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2080612379) (lf 810733698323677212) (lf 2080612379) (lf 2080612379)) (node (lf 12416524441) (lf 9372081013107238862932) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269653250196) (lf 1157560360137310318) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445854497302006923448) (lf 8781713126461723738162) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319069) (lf 9371927861033094037534) (lf 1319069) (lf 1319069)) (node (lf 12819292319) (lf 10805673996) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 90169349013516) (lf 6241869853) (lf 6241869853)) (lf 9445881518900173848766))) (node (node (node (lf 13624254603) (lf 3539313) (lf 13624254603) (lf 13624254603)) (node (lf 61027123585067) (lf 1144034160575987756) (lf 61027123585067) (lf 61027123585067)) (node (lf 50033081294923) (lf 1157518573728776228) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621220008) (lf 137448886583316) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 936836693155233932) (lf 9297996761853464100880) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 99517816152213) (lf 8043744288718243676218) (lf 99517816152213) (lf 99517816152213)) (node (lf 113813078204559) (lf 1157555959272161348) (lf 113813078204559) (lf 113813078204559)) (node (lf 68177774944308) (lf 9224173768856100552742) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 981886983952629915) (lf 8043699236229295472668) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399648939) (lf 9372063014101892137072) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 1098956382188716040) (lf 1777753) (lf 1777753)) (node (lf 17114816731) (lf 137452242026566) (lf 17114816731) (lf 17114816731))) (node (node (lf 3624206375) (lf 7896026211044618059816) (lf 3624206375) (lf 3624206375)) (node (lf 1564833) (lf 1157516373229092878) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 134149814779916) (lf 16980353181) (lf 16980353181)) (lf 3408145))) (node (node (node (lf 41784394874893) (lf 3408255) (lf 41784394874893) (lf 41784394874893)) (node (lf 105015105872015) (lf 9371846805035894243374) (lf 105015105872015) (lf 105015105872015)) (node (lf 42336231399437) (lf 1157518573862993958) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1062947375842476054) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 6198817661073102192664) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 9150512912042392404040) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436465169) (lf 17248632906) (lf 5436465169) (lf 5436465169)) (node (lf 66528440148023) (lf 9224173771055123808298) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 121506572181645) (lf 8855193846986918133790) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224218816401005428890) (lf 141298384551944) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711885013) (lf 1044928579017981960) (lf 16711885013) (lf 16711885013)) (node (lf 139105067180221) (lf 134156391448686) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 26940786647049) (lf 9298140890235679752232) (lf 26940786647049) (lf 26940786647049)) (node (lf 5100863557) (lf 1157562552718147598) (lf 5100863557) (lf 5100863557)) (node (lf 14967038159) (lf 93468018163726) (lf 14967038159) (lf 14967038159)) (lf 3490077))) (node (node (node (lf 42884040622095) (lf 7379400270195359711248) (lf 42884040622095) (lf 42884040622095)) (node (lf 3288670225) (lf 9372062977818008420398) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323589) (lf 1157522972178006058) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788145326) (lf 8707664928194223816730) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 47832447000599) (lf 7896125281440327368728) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974287311014) (lf 9372081008709192351820) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16174948497) (lf 17248927854) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371592886) (lf 108863597101106) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 86441664369572614550798358) (lf 8855274911780210950174) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1135011022429913244) (lf 137449758998536) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 121510733373595) (lf 15972810760) (lf 121510733373595) (lf 121510733373595)) (lf 69826975227967)) (node (node (lf 1044936280432255142) (lf 927840484519739436) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 113812943986823) (lf 141300800765974) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827037) (lf 9076707889463073259534) (lf 1827037) (lf 1827037)) (lf 3375425)))) (node (node (node (node (lf 108862792384647) (lf 3391835) (lf 108862792384647) (lf 108862792384647)) (node (lf 59926403915789) (lf 927853678659469356) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 1157536165243994138) (lf 114912455614661) (lf 114912455614661)) (node (lf 65978214719560) (lf 8560090972305744085012) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 7600842271574514024582) (lf 981863889644126224) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339638579237) (lf 9372062982216054931510) (lf 31339638579237) (lf 31339638579237)) (node (lf 61029271330891) (lf 1157555958064201778) (lf 61029271330891) (lf 61029271330891)) (node (lf 2056437) (lf 8707773020082839044132) (lf 2056437) (lf 2056437))) (node (node (lf 6107144219) (lf 6862972507520915324956) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487979) (lf 9150666042126304673878) (lf 33539064487979) (lf 33539064487979)) (node (lf 65427317907479) (lf 738667307118723080) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979451) (lf 127556503011396) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 29140078370853) (lf 783718697226567720) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 1157555955514064908) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 97865930522636) (lf 8389369933) (lf 8389369933)) (lf 1056889))) (node (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 1144050653250650156) (lf 97318524510375) (lf 97318524510375)) (node (lf 120410416455883) (lf 11006148641) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722466349) (lf 11006148630) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 188437) (lf 7600977371862391160848) (lf 188437) (lf 188437)) (node (lf 134702591025317) (lf 8855419042361449857082) (lf 134702591025317) (lf 134702591025317)) (node (lf 131406606491847) (lf 909835987185123398) (lf 131406606491847) (lf 131406606491847)) (node (lf 16712114357) (lf 7453376409769309945894) (lf 16712114357) (lf 16712114357))) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 141298653020193) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401625) (lf 9932275720) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 134153975529546) (lf 2072701) (lf 2072701))) (node (node (lf 100616656707719) (lf 9297996775047603634216) (lf 100616656707719) (lf 100616656707719)) (node (lf 1548449) (lf 909815644944941070) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 81373390077966) (lf 8523604059) (lf 8523604059)) (lf 3522833))) (node (node (node (lf 112710479126669) (lf 3539327) (lf 112710479126669) (lf 112710479126669)) (node (lf 7010555477762724118670) (lf 7896134300734210031662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 909818394999078950) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 13556596758) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136316053) (lf 9150296712871999160344) (lf 117110136316053) (lf 117110136316053)) (node (lf 65425170161687) (lf 9150548940839411433544) (lf 65425170161687) (lf 65425170161687)) (node (lf 7583965257) (lf 1157554860163170378) (lf 7583965257) (lf 7583965257)) (node (lf 65978684325942) (lf 8781541985277836836906) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 8117414157133615939724) (lf 918821190502809630) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107771) (lf 141300532297736) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 11945787400) (lf 16711884953) (lf 16711884953)) (node (lf 139104127525053) (lf 137455329034356) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 89464347826477860678582280) (lf 9298275998224501112872) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 116561924391109) (lf 1157522970701611028) (lf 116561924391109) (lf 116561924391109)) (node (lf 14966972575) (lf 8560090969007209201678) (lf 14966972575) (lf 14966972575)) (lf 3440927))) (node (node (node (lf 96216999387271) (lf 711647908914774032) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702673) (lf 9372080995515052818484) (lf 11879702673) (lf 11879702673)) (node (lf 121509793800333) (lf 909820594022334506) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695729) (lf 108861986488346) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832447049751) (lf 9372062965723380514840) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639543) (lf 9298122896727891165262) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230484) (lf 17249026170) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 66528440295481) (lf 9076689894855773044786) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 122606218076303) (lf 8043681222930297585694) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 141296639590412) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 1062977062656868360) (lf 138003676356763) (lf 138003676356763)) (lf 115457138711701987074490430)) (node (node (lf 31888924573739) (lf 1080962874132037676) (lf 31888924573739) (lf 31888924573739)) (node (lf 113263121064070) (lf 2105366) (lf 113263121064070) (lf 113263121064070)) (node (lf 1826977) (lf 134149948997646) (lf 1826977) (lf 1826977)) (lf 3506497)))) (node (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (node (lf 90673421238059478307602444) (lf 1144026463994478636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906183) (lf 17248239642) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 9224254823753788719124) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44531361882121) (lf 1143993478645383184) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 8855355991966666555450) (lf 31339638464533) (lf 31339638464533)) (node (lf 61029271330831) (lf 1157533969039278148) (lf 61029271330831) (lf 61029271330831)) (node (lf 2056371) (lf 134151425392676) (lf 2056371) (lf 2056371))) (node (node (lf 50031738740763) (lf 7527109337371195686940) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 9372062999808240975958) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804250415303) (lf 666610811518697480) (lf 135804250415303) (lf 135804250415303)) (node (lf 69277555056698) (lf 135253084520516) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 3490021413) (lf 1116985074618040360) (lf 3490021413) (lf 3490021413)) (node (lf 1056831) (lf 725160913396727822) (lf 1056831) (lf 1056831)) (node (lf 14832853197) (lf 9002812825677532119052) (lf 14832853197) (lf 14832853197)) (lf 2105593))) (node (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 7600896323561772761134) (lf 131403519221927) (lf 131403519221927)) (node (lf 113263389532298) (lf 1157552658589745188) (lf 113263389532298) (lf 113263389532298)) (node (lf 61579966644268) (lf 11140382742) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 417815) (lf 9372026932528314974224) (lf 417815) (lf 417815)) (node (lf 134702322458773) (lf 9298239979323086733370) (lf 134702322458773) (lf 134702322458773)) (node (lf 8781650092566125297862) (lf 1157552660871446598) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028053) (lf 8781559997477323096102) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736280076) (lf 9372026939125384740892) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001528610971) (lf 137449759055994) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901705) (lf 10334978056) (lf 8120901705) (lf 8120901705)) (node (lf 68727732019293) (lf 130857453863016) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 95668787273862) (lf 9298059825442386935848) (lf 95668787273862) (lf 95668787273862)) (node (lf 2105529) (lf 1157552657113350158) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 9529638926) (lf 6376054815) (lf 6376054815)) (lf 3424537))) (node (node (node (lf 112160656171146) (lf 7526956208386795044880) (lf 112160656171146) (lf 112160656171146)) (node (lf 8781505959783715618958) (lf 9371873826633658515502) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323595) (lf 17248337958) (lf 130306155323595) (lf 130306155323595)) (node (lf 69276682272814) (lf 16375513110) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 954862087519273109) (lf 9371702677753190219800) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 135802102669479) (lf 9298276015816687157320) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027448521) (lf 1157562556744679498) (lf 14027448521) (lf 14027448521)) (node (lf 16712130743) (lf 130853293113386) (lf 16712130743) (lf 16712130743))) (node (node (lf 34636696870935) (lf 8043564129339985739806) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107757) (lf 2105352) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978075) (lf 1098976173398310920) (lf 67626206978075) (lf 67626206978075)) (lf 9445872513899808129212)) (node (node (lf 128104984289447) (lf 918829986595848236) (lf 128104984289447) (lf 128104984289447)) (node (lf 14228750533) (lf 1157559254585868308) (lf 14228750533) (lf 14228750533)) (node (lf 778329) (lf 9224173755661961019406) (lf 778329) (lf 778329)) (lf 3424553))) (node (node (node (lf 113811198713999) (lf 8043492064049366286352) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686353) (lf 9150485880549023481910) (lf 16174686353) (lf 16174686353)) (node (lf 8117504253868195217548) (lf 1062942981353209898) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111225898279994892218925104) (lf 130852219371546) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 84628054252200188107210760) (lf 7526983236581629083676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 9298140911126400680014) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771093) (lf 1157560359734657128) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955258445950812216) (lf 8781560004074392862770) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843104910) (lf 8043699237328807100446) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341871) (lf 1157516373094875148) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967399051418) (lf 8559928838321111941132) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 140204578693311)) (node (node (lf 102266259726474) (lf 1116992771199516716) (lf 102266259726474) (lf 102266259726474)) (node (lf 57729259987013) (lf 141303216979990) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810593) (lf 738671705165316116) (lf 1810593) (lf 1810593)) (lf 3457353)))) (node (node (node (node (lf 39585103151113) (lf 3408241) (lf 39585103151113) (lf 39585103151113)) (node (lf 34637770743847) (lf 1144027563506122796) (lf 34637770743847) (lf 34637770743847)) (node (lf 972891882211819716) (lf 1157559254988521498) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136355549880520) (lf 129752305074196) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 82209907429036952849055752) (lf 9150404794865009737744) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101716973740197) (lf 8855364999165921312826) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405666967751) (lf 13154394180) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867061) (lf 7305712385186817523750) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120409073885339) (lf 9150422815860589019164) (lf 120409073885339) (lf 120409073885339)) (node (lf 67623924949035) (lf 9298276025712291807322) (lf 67623924949035) (lf 67623924949035)) (node (lf 135254830153943) (lf 909805195020582920) (lf 135254830153943) (lf 135254830153943)) (node (lf 140204713140443) (lf 129755660517446) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 12080971941) (lf 8855220874082240544808) (lf 12080971941) (lf 12080971941)) (node (lf 96718788214909369626001440) (lf 1157509776159227918) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 111060070252556) (lf 16980353237) (lf 16980353237)) (lf 3482023))) (node (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971431) (lf 9371783754641110941742) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921925) (lf 1157560355171254308) (lf 44535388921925) (lf 44535388921925)) (node (lf 16913400045) (lf 891810587452260374) (lf 16913400045) (lf 16913400045))) (node (node (lf 1946361877) (lf 6862891440528599253016) (lf 1946361877) (lf 1946361877)) (node (lf 9002857885867424645268) (lf 9372080998813587701818) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 1157559257941311558) (lf 1712209) (lf 1712209)) (node (lf 1135043461982617780) (lf 134151559610406) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 121506572230805) (lf 6715371534432717832222) (lf 121506572230805) (lf 121506572230805)) (node (lf 7010609527555859234970) (lf 141297176444936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564384969) (lf 1125990074983677960) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 130857722298476) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 22542605918217) (lf 8855364989270316662824) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445588753034933305504) (lf 1157559254183215118) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 84671925010446) (lf 14967070935) (lf 14967070935)) (lf 3375389))) (node (node (node (lf 43432789811215) (lf 9371630615761105649680) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719377) (lf 9371927869829187059758) (lf 3288719377) (lf 3288719377)) (node (lf 112713566560397) (lf 1157555957258895398) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773255855) (lf 91269800181786) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3691192343) (lf 7822230218754297856024) (lf 3691192343) (lf 3691192343)) (node (lf 855785096552530086) (lf 9298086866831360507980) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16174948557) (lf 17248911468) (lf 16174948557) (lf 16174948557)) (node (lf 17114783959) (lf 8781695107665167712298) (lf 17114783959) (lf 17114783959))) (node (node (lf 52231030431771) (lf 8043600158137004769310) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091067) (lf 141303216979976) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 13288128520) (lf 67626072629275) (lf 67626072629275)) (lf 69827243728991)) (node (node (lf 828759099802173604) (lf 819754091852234796) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5235081287) (lf 141298653020182) (lf 5235081287) (lf 5235081287)) (node (lf 761937) (lf 9002893891570336563214) (lf 761937) (lf 761937)) (lf 3359023))) (node (node (node (lf 113810124955783) (lf 8855193839290336739344) (lf 113810124955783) (lf 113810124955783)) (node (lf 3959873587) (lf 9150512902146787754038) (lf 3959873587) (lf 3959873587)) (node (lf 8707854109071898083468) (lf 1157560355573907498) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074449) (lf 7305658340891777351716) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972878685320454292) (lf 9297870667660967264284) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16711622839) (lf 9372026966613175435342) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269854716100) (lf 1157559260491448428) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775456473) (lf 130853829984306) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270365) (lf 9371909846634584522782) (lf 270365) (lf 270365)) (node (lf 12819325103) (lf 882782501436162060) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 84671790792716) (lf 1810525) (lf 1810525)) (lf 140203773386943)) (node (node (lf 102266259726474) (lf 981886979388424236) (lf 102266259726474) (lf 102266259726474)) (node (lf 57729259986953) (lf 1157515274522755098) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105553) (lf 84672327663636) (lf 2105553) (lf 2105553)) (lf 3490125))))) (node (node (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 981894675969933356) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135164195684672269221896) (lf 1157532866709061658) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 7305712375291212873748) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842263877932630150) (lf 900799095143497744) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 9150666024534118629430) (lf 12550856883) (lf 12550856883)) (node (lf 52232104534087) (lf 17248436274) (lf 52232104534087) (lf 52232104534087)) (node (lf 9445818464106941382832) (lf 107763145932836) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 32437673631771) (lf 900805692213264412) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 9150566962934502342742) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834291348) (lf 1157562559160598638) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445854496202495295672) (lf 108864805060676) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319065) (lf 9298239963929923944478) (lf 1319065) (lf 1319065)) (node (lf 17114325175) (lf 17248124940) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 91268860657676) (lf 6241820749) (lf 6241820749)) (lf 2105473))) (node (node (node (lf 10403045515) (lf 3375481) (lf 10403045515) (lf 10403045515)) (node (lf 61026049810447) (lf 1117024657037197356) (lf 61026049810447) (lf 61026049810447)) (node (lf 5235114059) (lf 1157533966891794468) (lf 5235114059) (lf 5235114059)) (node (lf 1941613) (lf 9224416953340374351892) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850316) (lf 7527172381168909221904) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702322573477) (lf 9150548933142830039098) (lf 134702322573477) (lf 134702322573477)) (node (lf 131406606491851) (lf 1157559257807093828) (lf 131406606491851) (lf 131406606491851)) (node (lf 65978550091828) (lf 107763280150566) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 981886983818403978) (lf 8043708243428550230044) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 103916399648923) (lf 9372081028500401651824) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401685) (lf 1107963581577674760) (lf 5973401685) (lf 5973401685)) (node (lf 17114816699) (lf 127556905664586) (lf 17114816699) (lf 17114816699))) (node (node (lf 3624255527) (lf 8855256902879259574312) (lf 3624255527) (lf 3624255527)) (node (lf 2105535) (lf 1157518572252381198) (lf 2105535) (lf 2105535)) (node (lf 1826911) (lf 135249326424076) (lf 1826911) (lf 1826911)) (lf 3440913))) (node (node (node (lf 86321394720907) (lf 3441023) (lf 86321394720907) (lf 86321394720907)) (node (lf 131404458746023) (lf 7600977388355065577518) (lf 131404458746023) (lf 131404458746023)) (node (lf 59929625469003) (lf 1157522971909570598) (lf 59929625469003) (lf 59929625469003)) (node (lf 69826572574799) (lf 1071954575231434774) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801187861) (lf 6862900447727854010392) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258023) (lf 9371873840927309676616) (lf 65424633258023) (lf 65424633258023)) (node (lf 5436448841) (lf 1044946175029739594) (lf 5436448841) (lf 5436448841)) (node (lf 69826975031351) (lf 7305793452179133595690) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 121508719730837) (lf 783713199668428830) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227823600260169882) (lf 141298653020168) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368537) (lf 882803388063301640) (lf 14564368537) (lf 14564368537)) (node (lf 139105067049149) (lf 135255903092846) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 31338833158153) (lf 9371927866530652176424) (lf 31338833158153) (lf 31338833158153)) (node (lf 5637734469) (lf 693635715132768276) (lf 5637734469) (lf 5637734469)) (node (lf 17114587351) (lf 7305712371992677990414) (lf 17114587351) (lf 17114587351)) (lf 3522845))) (node (node (node (lf 42884040736783) (lf 7600761199080276983824) (lf 42884040736783) (lf 42884040736783)) (node (lf 7583703081) (lf 9372080992216517935150) (lf 7583703081) (lf 7583703081)) (node (lf 114912724033677) (lf 882798996258062378) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017433774) (lf 8781451904489196240922) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 3691241495) (lf 9298113859841822457880) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220161190) (lf 8043744299713359953998) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1744981) (lf 16375881844) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8560181060790966075442) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550798350) (lf 9150422816960100646942) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341815) (lf 141304022384648) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139035) (lf 16375513096) (lf 138003542139035) (lf 138003542139035)) (lf 115457138711704186634747998)) (node (node (lf 1044936280432255140) (lf 954862082686615596) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 118210990497927) (lf 270358) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827033) (lf 127552879132686) (lf 1827033) (lf 1827033)) (lf 3408193)))) (node (node (node (node (lf 22541666230281) (lf 3375457) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723149) (lf 981896874993221676) (lf 59927477723149) (lf 59927477723149)) (node (lf 119310502125765) (lf 10335035418) (lf 119310502125765) (lf 119310502125765)) (node (lf 65978214719528) (lf 107762072190996) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 1187857) (lf 1080943082922672144) (lf 1187857) (lf 1187857)) (node (lf 33538661834789) (lf 9372080996614564446262) (lf 33538661834789) (lf 33538661834789)) (node (lf 61028197556239) (lf 1157559256599134258) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007219) (lf 127554355527716) (lf 2007219) (lf 2007219))) (node (node (lf 50031738724379) (lf 7527055294175667142684) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232299) (lf 9298239994716249522262) (lf 67624059232299) (lf 67624059232299)) (node (lf 65426780905495) (lf 801717702841434120) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727731871803) (lf 129755526299716) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 28590255439909) (lf 810740295393443880) (lf 28590255439909) (lf 28590255439909)) (node (lf 9371806279240076607646) (lf 1157559254048997388) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241755165) (lf 8560090967907697573900) (lf 6241755165) (lf 6241755165)) (lf 1056881))) (node (node (node (lf 13624369291) (lf 3473785) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510351) (lf 1144052852273938476) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813212455051) (lf 11007172644) (lf 113813212455051) (lf 113813212455051)) (node (lf 68726792233005) (lf 1125990074983677974) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 221205) (lf 7896134284241535614992) (lf 221205) (lf 221205)) (node (lf 134702591025301) (lf 9150566947541339553850) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609439662223) (lf 1157536168196784198) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980549845) (lf 108862791794726) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069837) (lf 9298140883638609985564) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015911276699) (lf 141302814277665) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 97859890495496) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084845) (lf 135253487173706) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 100617059360903) (lf 9371783751342576058408) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105533) (lf 1157536164438687758) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 8559955861018387841038) (lf 6376087583) (lf 6376087583)) (lf 3424531))) (node (node (node (lf 85771571798154) (lf 5756068777307456864272) (lf 85771571798154) (lf 85771571798154)) (node (lf 8781505959783715651750) (lf 8855364992568851546158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 1157536166049300518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69276749652046) (lf 15570108438) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 117110136348821) (lf 756688303235072024) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 9150666034429723279432) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436416017) (lf 1157555959674814538) (lf 5436416017) (lf 5436416017)) (node (lf 69277219209270) (lf 111062083518506) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 8117414157133615890572) (lf 927828389891768350) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094074909) (lf 111061479538696) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 1044932977064558600) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 137455463252086) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 97318121824421) (lf 9372062974519473537064) (lf 97318121824421) (lf 97318121824421)) (node (lf 116561924391109) (lf 10805739540) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587295) (lf 8707664921597154050062) (lf 17114587295) (lf 17114587295)) (lf 3473695))) (node (node (node (lf 113809185431687) (lf 6862900443329807499280) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686383) (lf 8043618185729653817398) (lf 16174686383) (lf 16174686383)) (node (lf 130305886822541) (lf 11409825834) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279995991999184976) (lf 111061009776666) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1253401) (lf 9372080980121890029592) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 9371909873022863589454) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400518164) (lf 1157554862176436328) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528306077785) (lf 111062620389426) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 122608365592731) (lf 9150485867354883948574) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228309039) (lf 725164211797442572) (lf 4228309039) (lf 4228309039)) (node (lf 138003407790235) (lf 6051171644292049518604) (lf 138003407790235) (lf 138003407790235)) (lf 140204578889967)) (node (node (lf 3087368235) (lf 1116991671687872556) (lf 3087368235) (lf 3087368235)) (node (lf 117661167575174) (lf 127554154201110) (lf 117661167575174) (lf 117661167575174)) (node (lf 1810649) (lf 135249460641806) (lf 1810649) (lf 1810649)) (lf 3522881)))) (node (node (node (node (lf 21991843299337) (lf 3490145) (lf 21991843299337) (lf 21991843299337)) (node (lf 1433647) (lf 981897974504865836) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 1157552657918656538) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803241) (lf 108861583835156) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82208726765350394861289480) (lf 7527055287578597376016) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 64325255864357) (lf 9298077849736501100602) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929432590) (lf 1157536168062566468) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 137455464251570) (lf 135250937036836) (lf 137455464251570) (lf 137455464251570))) (node (node (lf 6107389979) (lf 7600896313666168111132) (lf 6107389979) (lf 6107389979)) (node (lf 67624193450027) (lf 9372081014206750490710) (lf 67624193450027) (lf 67624193450027)) (node (lf 135804653068487) (lf 801718802353078280) (lf 135804653068487) (lf 135804653068487)) (node (lf 68177976049722) (lf 137452107808836) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 12080971941) (lf 1134999473395957800) (lf 12080971941) (lf 12080971941)) (node (lf 466993) (lf 1157506477624295438) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 9076599801972504543244) (lf 16980353243) (lf 16980353243)) (lf 2105585))) (node (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403519221903) (lf 8043618181331607306286) (lf 131403519221903) (lf 131403519221903)) (node (lf 119860459298954) (lf 1157554857613033508) (lf 119860459298954) (lf 119860459298954)) (node (lf 68177036410924) (lf 1071947978161569814) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 417819) (lf 9298275985030361579536) (lf 417819) (lf 417819)) (node (lf 6936804533563976614036) (lf 9372026955618059157562) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191291231262545068174) (lf 1157554859894734918) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028021) (lf 127554489745446) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663781805736230924) (lf 9372062967922403770396) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 102816351084699) (lf 141296639508488) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 11006148616) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366109) (lf 134155988795496) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 100066833784966) (lf 9371846801737359360040) (lf 100066833784966) (lf 100066833784966)) (node (lf 1450145) (lf 1157554856136638478) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 1044913185855029262) (lf 8523604047) (lf 8523604047)) (lf 3473689))) (node (node (node (lf 112160656195725) (lf 7822104113566684741648) (lf 112160656195725) (lf 112160656195725)) (node (lf 8781505959233624260750) (lf 8855401021365870575662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 1157552658723962918) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735759) (lf 16509747222) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 116560313385109) (lf 810731499300421656) (lf 116560313385109) (lf 116560313385109)) (node (lf 105015642841255) (lf 9372062992111659581512) (lf 105015642841255) (lf 105015642841255)) (node (lf 16174948559) (lf 17248878696) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 134151828045866) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52228882915351) (lf 8043591150937750011934) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389107741) (lf 141302814277640) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195851) (lf 1107983372787269640) (lf 67626341195851) (lf 67626341195851)) (lf 9445872510601273245884)) (node (node (lf 128105521160359) (lf 927837185984806956) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 1157560354097512468) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 7453367389375915655182) (lf 778321) (lf 778321)) (lf 3391789))) (node (node (node (lf 113810124955787) (lf 756683905188560912) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 9298077847537477845046) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 1157554858015686698) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192107241) (lf 134150754304026) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252200188107194376) (lf 7600770212876601507868) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639157) (lf 9371927887421373104206) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206597) (lf 1157562558757945448) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445145505848) (lf 9076707909254282559538) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 999903581619609742) (lf 8043708244528061857822) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341855) (lf 765700456734605324) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029609626) (lf 8707502790911056789516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 140204310388959)) (node (node (lf 12483674283) (lf 1144014369366392876) (lf 12483674283) (lf 12483674283)) (node (lf 40136939708425) (lf 141303619682326) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 747678904554274836) (lf 1777873) (lf 1777873)) (lf 3490121)))) (node (node (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 1144030862041055276) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874766045382) (lf 1157560354500165658) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136355549880488) (lf 130851816718356) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 97316511015053) (lf 9297978747454954586128) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716973740181) (lf 9298086856935755857978) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912858267791) (lf 17248583748) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528305913909) (lf 97867675353126) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407194820747) (lf 9297996768450533867548) (lf 120407194820747) (lf 120407194820747)) (node (lf 67623924949019) (lf 9372063002007264231514) (lf 67623924949019) (lf 67623924949019)) (node (lf 135254427492550) (lf 9529573384) (lf 135254427492550) (lf 135254427492550)) (node (lf 140204713140411) (lf 130855172161606) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1474725) (lf 9150368779262130241576) (lf 1474725) (lf 1474725)) (node (lf 1564861) (lf 738678859104550926) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 127552744914956) (lf 14832803997) (lf 14832803997)) (lf 3514795))) (node (node (node (lf 24191134990349) (lf 3539325) (lf 24191134990349) (lf 24191134990349)) (node (lf 105015105904783) (lf 7600959373956556062766) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928820162635) (lf 1125990077601628196) (lf 59928820162635) (lf 59928820162635)) (node (lf 16108069068) (lf 909824986230177814) (lf 16108069068) (lf 16108069068))) (node (node (lf 5704458261) (lf 7526974227183351070744) (lf 5704458261) (lf 5704458261)) (node (lf 1499191) (lf 8855355999663247949896) (lf 1499191) (lf 1499191)) (node (lf 5436465229) (lf 1157560357452955718) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 135251071254566) (lf 2023543) (lf 2023543))) (node (node (lf 121506572230797) (lf 7379454321087469649950) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227824150620029098) (lf 17247158280) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885015) (lf 801731996492808200) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 134156257230956) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57727112241189) (lf 9150512894450206359592) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 1107974028549603342) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 90169483231246) (lf 14967070927) (lf 14967070927)) (lf 3391773))) (node (node (node (lf 43433863553039) (lf 5829873768000938803216) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703087) (lf 9150666020136072118318) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629963) (lf 1157559255793827878) (lf 130306960629963) (lf 130306960629963)) (node (lf 139654084813006) (lf 93468823470106) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 5838675991) (lf 7527091320773662916632) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 9298239989218691383372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027432081) (lf 15972810785) (lf 14027432081) (lf 14027432081)) (node (lf 17114783927) (lf 7305793456577180106802) (lf 17114783927) (lf 17114783927))) (node (node (lf 34636696838159) (lf 9150404802561591132190) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058205) (lf 141303619682312) (lf 12685058205) (lf 12685058205)) (node (lf 12765696389844770185242) (lf 13556596744) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 69827243728959)) (node (node (lf 8560118009301034123428) (lf 837768490630152236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5771952199) (lf 141299189956630) (lf 5771952199) (lf 5771952199)) (node (lf 1056861) (lf 9076680867865308987406) (lf 1056861) (lf 1056861)) (lf 3359031))) (node (node (node (lf 113811198697607) (lf 783705503087034384) (lf 113811198697607) (lf 113811198697607)) (node (lf 31889461510195) (lf 8855401025763917086774) (lf 31889461510195) (lf 31889461510195)) (node (lf 1695823) (lf 1157562554597195818) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 91270471270436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118759605141657) (lf 9371657643955939688476) (lf 118759605141657) (lf 118759605141657)) (node (lf 12416622761) (lf 9372062995410194464846) (lf 12416622761) (lf 12416622761)) (node (lf 990910679573102740) (lf 1157560360003092588) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 136905641238745) (lf 134152364916786) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270361) (lf 8855419026968287068190) (lf 270361) (lf 270361)) (node (lf 12819325087) (lf 1157532865769537548) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 8559982881516640485388) (lf 6241869909) (lf 6241869909)) (lf 9445881521099734106334)) (node (node (lf 26941055131685) (lf 1080966172666970156) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745221) (lf 765700457674129434) (lf 57730333745221) (lf 57730333745221)) (node (lf 1712289) (lf 90169885884436) (lf 1712289) (lf 1712289)) (lf 3359055))))) (node (node (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 1080973869248479276) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485877768) (lf 891797397272313882) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 7453286327881157722132) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600842271574581174410) (lf 927820693310373904) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 102266796671155) (lf 9372026953419035902006) (lf 102266796671155) (lf 102266796671155)) (node (lf 61028197556295) (lf 1157552659529269298) (lf 61028197556295) (lf 61028197556295)) (node (lf 9445818463007429755056) (lf 108862657576996) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50029859676187) (lf 1144000075715149852) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 9298140915524447191126) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 1126035157578367094) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 9224263857341322543172) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 9372026940224896368670) (lf 1319057) (lf 1319057)) (node (lf 12819226783) (lf 1157552656979132428) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 93467883945996) (lf 8389369941) (lf 8389369941)) (lf 1056895))) (node (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 1144046255204073516) (lf 61026049777679) (lf 61026049777679)) (node (lf 6040420427) (lf 909817295487451172) (lf 6040420427) (lf 6040420427)) (node (lf 68727060930637) (lf 882790193923571734) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 936845490254913678) (lf 8043681215233716191248) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 134702322573461) (lf 9298122885732774887482) (lf 134702322573461) (lf 134702322573461)) (node (lf 122609439694991) (lf 1157560357318737988) (lf 122609439694991) (lf 122609439694991)) (node (lf 68177573347380) (lf 8707745999584586399782) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 981886983952621706) (lf 8043744272225569259548) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103916399583387) (lf 9372081032898448162936) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401673) (lf 1125977980355592200) (lf 5973401673) (lf 5973401673)) (node (lf 140204578660539) (lf 129755928952906) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100617059377319) (lf 9150404808059149271080) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548473) (lf 1157522970298957838) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 137448349712396) (lf 6376087639) (lf 6376087639)) (lf 3457297))) (node (node (node (lf 112709673787531) (lf 3473791) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384938639) (lf 7896125293534955274286) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710733) (lf 891803996489564198) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574767) (lf 13153894422) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339658901) (lf 7526983234382605828120) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258007) (lf 9298113886230101524552) (lf 65424633258007) (lf 65424633258007)) (node (lf 7583965261) (lf 1157552661139882058) (lf 7583965261) (lf 7583965261)) (node (lf 69277286588502) (lf 107763548586026) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 8117288054694580748428) (lf 810734797835304990) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548349) (lf 141299189956616) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 891810587452260360) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527037) (lf 137454926381166) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727112224777) (lf 9298239969427482083368) (lf 57727112224777) (lf 57727112224777)) (node (lf 5637767237) (lf 765700457271476244) (lf 5637767237) (lf 5637767237)) (node (lf 14967038111) (lf 7453286324582622838798) (lf 14967038111) (lf 14967038111)) (lf 3359007))) (node (node (node (lf 87420906365067) (lf 8043483056850111528976) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703057) (lf 8043618184630142189620) (lf 7583703057) (lf 7583703057)) (node (lf 130306155323533) (lf 1157532867782803498) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 9224173762259030786074) (lf 1974385) (lf 1974385))) (node (node (lf 5838725143) (lf 9371909843336049639448) (lf 5838725143) (lf 5838725143)) (node (lf 3825655849) (lf 8855401038958056620110) (lf 3825655849) (lf 3825655849)) (node (lf 64327135043605) (lf 17248977012) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393833) (lf 8781541989675883348018) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86441664369572614550765582) (lf 9297996769550045495326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341807) (lf 1157503178955145228) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 16509747208) (lf 138003676356811) (lf 138003676356811)) (lf 115457138711704186634616894)) (node (node (lf 1400875) (lf 963869282075574316) (lf 1400875) (lf 1400875)) (node (lf 118211393151111) (lf 1318934) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827025) (lf 129751902421006) (lf 1827025) (lf 1827025)) (lf 3440961)))) (node (node (node (node (lf 40133852274697) (lf 3408225) (lf 40133852274697) (lf 40133852274697)) (node (lf 90671650296583557193433100) (lf 1117004865827602476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 10805788698) (lf 128106595147973) (lf 128106595147973)) (node (lf 61579698176040) (lf 8781532965983954173972) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 9346855575561) (lf 1116971880478507024) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 8043681238323460374586) (lf 64324987412517) (lf 64324987412517)) (node (lf 61029271330887) (lf 1157560356110778418) (lf 61029271330887) (lf 61029271330887)) (node (lf 2056439) (lf 129753378816036) (lf 2056439) (lf 2056439))) (node (node (lf 3959676955) (lf 7600842270470639566876) (lf 3959676955) (lf 3959676955)) (node (lf 67624059232283) (lf 9372026971011221946454) (lf 67624059232283) (lf 67624059232283)) (node (lf 12617996333166656798742) (lf 9395339272) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 69827243499579) (lf 130855037943876) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 2953117733) (lf 900812289283031080) (lf 2953117733) (lf 2953117733)) (node (lf 516153) (lf 1157560353560641548) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 8707664920497642422284) (lf 8389369885) (lf 8389369885)) (lf 2105599))) (node (node (node (lf 13624500363) (lf 3506553) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221931) (lf 7896026214343152943150) (lf 131403519221931) (lf 131403519221931)) (node (lf 120410282221707) (lf 11006910500) (lf 120410282221707) (lf 120410282221707)) (node (lf 68177238007884) (lf 801731996492808214) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 417813) (lf 9298113855443775946768) (lf 417813) (lf 417813)) (node (lf 103915996881045) (lf 9298140900131284402234) (lf 103915996881045) (lf 103915996881045)) (node (lf 131405532684431) (lf 13288874054) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549813) (lf 8781541983078813581350) (lf 16980549813) (lf 16980549813))) (node (node (lf 85835946946058649289785356) (lf 9371927859933582409756) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 105015911211163) (lf 141303216980001) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 180232) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084829) (lf 137452510462026) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 819750800968704134) (lf 7600959370658021179432) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1515697) (lf 10805690382) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 9076464695083194810382) (lf 6376054863) (lf 6376054863)) (lf 3375385))) (node (node (node (lf 918820095555379338) (lf 5829855753602429288464) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8781442908838841073806) (lf 9150512897748741242926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114897932) (lf 11140382753) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69276749652014) (lf 15838576662) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 98966516727957) (lf 6715371531134182948888) (lf 98966516727957) (lf 98966516727957)) (node (lf 93696104730989123407855638) (lf 9298239987019668127816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7583965201) (lf 1157559258209747018) (lf 7583965201) (lf 7583965201)) (node (lf 17114800375) (lf 127554758180906) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302559) (lf 981871586225520670) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 141300800765960) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978123) (lf 1062947375842476040) (lf 67626206978123) (lf 67626206978123)) (lf 9445872513900345131196)) (node (node (lf 101716168335525) (lf 9372080988917983051816) (lf 101716168335525) (lf 101716168335525)) (node (lf 13691846853) (lf 17248190484) (lf 13691846853) (lf 13691846853)) (node (lf 9371950412022486253726) (lf 8781451897892126474254) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3490079))) (node (node (node (lf 96217938927759) (lf 7526983229984559317008) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653521) (lf 9297996782744185028662) (lf 11879653521) (lf 11879653521)) (node (lf 130306960629901) (lf 17248370730) (lf 130306960629901) (lf 130306960629901)) (node (lf 111225898279995991998988336) (lf 127553684439066) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13745439023113) (lf 711654505984540700) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639541) (lf 8855419053356566134862) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771141) (lf 1157555961688080488) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528306077753) (lf 8560199075189475590194) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 999887088878043278) (lf 7600977379558972555294) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 4228309023) (lf 1157509776025010188) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967399051466) (lf 6567680478356856487948) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 140204578824415)) (node (node (lf 3892674603) (lf 1135006070465789996) (lf 3892674603) (lf 3892674603)) (node (lf 117661570228358) (lf 141302814277654) (lf 117661570228358) (lf 117661570228358)) (node (lf 1810641) (lf 137448483930126) (lf 1810641) (lf 1810641)) (lf 3547567)))) (node (node (node (node (lf 39584029343753) (lf 3514795) (lf 39584029343753) (lf 39584029343753)) (node (lf 26941189349391) (lf 1080977167783411756) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906181) (lf 1157554856941944858) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 111060607123476) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82209907429036952849072140) (lf 9371729694952907980816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64325524299813) (lf 7896134307331279798330) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858300615) (lf 13153894433) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007157) (lf 137449960325156) (lf 2007157) (lf 2007157))) (node (node (lf 102815008792731) (lf 8043618171436002656284) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624193450011) (lf 9298239996915272777818) (lf 67624193450011) (lf 67624193450011)) (node (lf 1108007568621101254) (lf 882783596853706760) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69277487677498) (lf 111063962566726) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 12080971941) (lf 7379481348182792060968) (lf 12080971941) (lf 12080971941)) (node (lf 1056825) (lf 88520215674894) (lf 1056825) (lf 1056825)) (node (lf 14832853149) (lf 107761535320076) (lf 14832853149) (lf 14832853149)) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105904807) (lf 8855274920576303972398) (lf 105015105904807) (lf 105015105904807)) (node (lf 119860593516682) (lf 1157555957124677668) (lf 119860593516682) (lf 119860593516682)) (node (lf 139104396091597) (lf 11408850966) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1234013787435221012) (lf 9372080975723843518480) (lf 1234013787435221012) (lf 1234013787435221012)) (node (lf 9002857885867424759972) (lf 9298276008120105762874) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8781650092566125297806) (lf 1071965573770756166) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641074869) (lf 129753513033766) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 86322065875085) (lf 9372080982320913285148) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001260109979) (lf 78067540279304) (lf 138001260109979) (lf 138001260109979)) (node (lf 8120901657) (lf 1062939679260966920) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419772) (lf 135255500439656) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100067236438150) (lf 9298077839840896450600) (lf 100067236438150) (lf 100067236438150)) (node (lf 2105521) (lf 1071945231530573838) (lf 2105521) (lf 2105521)) (node (lf 6375989279) (lf 1107963581577740302) (lf 6375989279) (lf 6375989279)) (lf 3490073))) (node (node (node (lf 1171471) (lf 7895891089861657165840) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 9150548926545760272430) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849541) (lf 1157554857747251238) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735727) (lf 16778215446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 116560313417877) (lf 918817891967926296) (lf 116560313417877) (lf 116560313417877)) (node (lf 135801968418983) (lf 9372081006510169096264) (lf 135801968418983) (lf 135801968418983)) (node (lf 14027448465) (lf 15838576673) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 135251339690026) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 34636696870927) (lf 7527091324072197799966) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107381) (lf 141303082745864) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 1125997771565187080) (lf 52232909840411) (lf 52232909840411)) (lf 2089087)) (node (node (lf 128104984289445) (lf 1080959575597105196) (lf 128104984289445) (lf 128104984289445)) (node (lf 47834058006599) (lf 141297579147286) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056863) (lf 107761669537806) (lf 1056863) (lf 1056863)) (lf 3457325))) (node (node (node (lf 113811198697611) (lf 7895963147455695224848) (lf 113811198697611) (lf 113811198697611)) (node (lf 3691421747) (lf 7896134305132256542774) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 1157555957527330858) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107217) (lf 135250265948186) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101165808427156) (lf 7895918118056491204636) (lf 101165808427156) (lf 101165808427156)) (node (lf 12416639145) (lf 9150666037728258162766) (lf 12416639145) (lf 12416639145)) (node (lf 121510330671253) (lf 1157555961956515948) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955257345633878072) (lf 127555295051826) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1318945) (lf 8043735266125826129950) (lf 1318945) (lf 1318945)) (node (lf 4648863265240792809502) (lf 1157518572118163468) (lf 4648863265240792809502) (lf 4648863265240792809502)) (node (lf 1126020867820175514) (lf 81373255860236) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 140204310388927)) (node (node (lf 11678343306) (lf 900822184887795756) (lf 11678343306) (lf 11678343306)) (node (lf 57729796874311) (lf 141303753916438) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105561) (lf 9932292116) (lf 2105561) (lf 2105561)) (lf 3539273)))) (node (node (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810471) (lf 1080983764853276716) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874766045380) (lf 1157562553523453978) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 131957033337000) (lf 134150351650836) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 114908697059469) (lf 7527109330774125920272) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915996995749) (lf 9371873833230728282170) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609439695047) (lf 1157552660737228868) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727329169461) (lf 8707664934791293583398) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 837756402579759242) (lf 9371783744745506291740) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 67623924883483) (lf 9372081016405773746266) (lf 67623924883483) (lf 67623924883483)) (node (lf 1108007568621101254) (lf 1044913185854963720) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16980599003) (lf 134153707094086) (lf 16980599003) (lf 16980599003))) (node (node (lf 1368103) (lf 7379517376979811090472) (lf 1368103) (lf 1368103)) (node (lf 1564857) (lf 1157515273717448718) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 129751768203276) (lf 16980353229) (lf 16980353229)) (lf 3547567))) (node (node (node (lf 41783321034765) (lf 3359103) (lf 41783321034765) (lf 41783321034765)) (node (lf 131404458746027) (lf 8855337970971087274030) (lf 131404458746027) (lf 131404458746027)) (node (lf 51132458688581) (lf 1157562554194542628) (lf 51132458688581) (lf 51132458688581)) (node (lf 16913375436) (lf 11945787414) (lf 16913375436) (lf 16913375436))) (node (node (lf 29139004497941) (lf 7895909108658213191704) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 9298077857433082495048) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436465225) (lf 1157562556476244038) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511255) (lf 137450094542886) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 121508719730843) (lf 7895963155152276619294) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 141298250317832) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384921) (lf 11140382728) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245805) (lf 135255768875116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31338833174537) (lf 8855401018067335692328) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 1157560353694859278) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 8707601871202370748430) (lf 17114587355) (lf 17114587355)) (lf 3440925))) (node (node (node (lf 43433863667727) (lf 6420169578360718196752) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288702993) (lf 9298239972726016966702) (lf 3288702993) (lf 3288702993)) (node (lf 121509793849485) (lf 1157560355305472038) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654084812974) (lf 7305712378589747757082) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 30238650343447) (lf 8043618169236979400728) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974287311026) (lf 9372026965513663807564) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16174948553) (lf 15973228654) (lf 16174948553) (lf 16174948553)) (node (lf 16577650871) (lf 107764085456946) (lf 16577650871) (lf 16577650871))) (node (node (lf 52228882882575) (lf 7600896314765679738910) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091061) (lf 135250735710216) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 15570108424) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 69827243663455)) (node (node (lf 1044931881915957412) (lf 900818886352863276) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5772001351) (lf 107762944606230) (lf 5772001351) (lf 5772001351)) (node (lf 1056857) (lf 108861181181966) (lf 1056857) (lf 1056857)) (lf 3359035))) (node (node (node (lf 113811198828687) (lf 810727101253910544) (lf 113811198828687) (lf 113811198828687)) (node (lf 102816619602099) (lf 9150548930943806783542) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523139655) (lf 1157533967831318578) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057856689) (lf 7453250307880231714852) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 972878685320454292) (lf 8043537106642709839900) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12416622745) (lf 9372081009808703979598) (lf 12416622745) (lf 12416622745)) (node (lf 1098999269854716052) (lf 1157562559026380908) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9445854497302812360888) (lf 135251876560946) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270353) (lf 9150566932148176764958) (lf 270353) (lf 270353)) (node (lf 17114325179) (lf 1157533965281181708) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 6272631652368769122316) (lf 6241869901) (lf 6241869901)) (lf 9445881521099733975230)) (node (node (lf 59926672416811) (lf 1144016568389681196) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259970569) (lf 1157518573057687578) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445732885817342951584) (lf 6567788569145960087572) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p34783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c3d3507f8bee17a428c507d90821f1a83ac02f000541ce07a904f026941c615e86cca0df239c56f506d803e4022833cb4907fe41ba80bc0230005329e80b8adf136b336c473c7950f221e3c4739067164925ee05488b291cf1e443c7862720e9238630489c890b72b7c3c785fb0bee0edc1d9906920e641f4473841f0192405c42d800903c63dc43138ced19422d5c62b81c107fe26d242dd06911ce41cc064885b20fa000456f87950bf617dc2f483b9076e0ecc1d2901711c2078c0d481ab000a3f7c4fa851902ea1a24219897b19fa23ae653844119a123862fd85f7083e1e3c7b8906d0c4e41c467688d38c0a26d242dc5fb0bee107c42d88d281931e4c3c880c9018e1aea469c5fb0bee107c3ca87930f1e23a4475907111c1216e3c9878f0bf617dc1dc83b70766001c00480a703c63eac42d8f7111a623ac470860517e300445aa48e7a0d241f456f87950f261e443c785fb0bee17a41dc83b3074a410420d83e50d121a3400380090c720b8c0ba8fab13ea323c4bd88eb0d86239a4bdc7950f1e41fc4bd8b0f01be2fc283fc7950f261e3c36180e316462fc63138bf0a0fb1e443c785fb0bee17a41dc83b707660e9483e80070012029c0ba8fab116e2624476907f20823f241f28aff162a016c0708b98a0ff1e443c78793164e1e5459285fb0bee107c56b8603001e2d5283ec7910f1e1e4c5938795164a17ec2fb841b208241c456b507b8a3e41da83cc6c3161d41de3c987910f1e2c9c3618b14a0eb18ac5165073876e0ecc1d683a520e63ef406850738d6240ec06750678f2a1e3c83350718c062d2464f906f87ea32ca836c7950f2617dc2fd841b0c461e3c56a88eb139a004c5a44f718f2a1e4c311878f164623a44e48ad10c12004c5aa4c8f991e3dc462f50678c4e18b45134adf8f2a1e443c78adf15c6419c3148a12a0d71e543c985fb0bee106c30d506989f20f4a833d01719b5419616189f4a0c71e7c3d55061801a2d5282fc151176541762fd83b9076e0154029801d014d416e0018fc58bf617dc1db83b31f89416600481e2a0af17ec1dc83b7015141563ca879303a21872829c2c513e941460028002a09f1ef441b87b0a09b1e6c40e504b80da000a824c1290c5200d402a8b88a08f0b3459e4b4996962d241f98b54a08b207c3f95043876e0ecc0f150418f2a1e4c30d49f593ea2a1e7c08cda93eb1e3c3ca8a870f2227d4546503f829640f6016800293eb18a44fa503b8bee0ecc7d550398d12146a81bc55b198540d613384cf0ce53f3641b883489d71a6429785870dee13ac7e68826a0671e7c3dc503197aa1b9c5e84c3598ea2e241018c34a05f009c001502d866a0a1a815c02b000540a663a8cf7043e315a813ccbf090e3412812c025024d408e19b811ea0431e543c7865ca03f007c001501d876e0e9400480070495406e0128002a0330a640c950178f2a1e4431c50158f1e17242ff50138c2a1c12808c5830b4e402a807c5290f160bac1b686c3201b0e6c37a8fd50fcd3fee26c8ffaa0173f4c09a4fdf8bd21e3c7ef5009874a17a40b950078d220b6a802c01f00a1400e3c3857d0e1e3ffe2f08fff0ecd40062f08fa71fff20fc4064ff98306165c7fc4ffd8702069c7ee8fd69ff70f2420d4ff98b7a17fa7fbc54109fd3f8e26985bd1fda3f8c2ff842b16fb15041e946878f2a137c3434b7996f22df41dd4ff58bd217ac1dd4ff38d1e0b7a7f8c3c90b3211ca7f7c7950d0d3fb62c8859307a53fae3f2839a9fd319a43284fe389a63f8c2ff4fe7885611da3f1c7e307353f96371800307ca14627f1c40d09693f861f180029fbf197c25c4fdd8d220b8a7edc01f00993f663cf88189faf069c16d4fd58f3220a27e9c5e10f7a20dc4074fd19f7204ba7e7c8370fa93f3641b8800902b1e7440a85e08ff70d4c3fd4fcb8bca12d27e4c3e300151fee2c5862d0426113c3ec88170ff53f1e1cd8fa70fc71f8c41fc841107d3f160f1800908393f0e2a387029f8314bc2764fbf8c321c1261ecc3d187e0eea7dec1851f5617dc1dd40f7830a03da7ddc54109b20f2420f4fb98f860e6c3ce87ea9f6f1dc432f4c419882310c1dd4fb58012000a7d9c2a91f63073c0cd4faf819e035c2a28faa97930a8c0674bc7978e2f241dd4fad830a152407e4fab830a03f27d4c4891e091f7e42087de8ed71e1c2da876a9f4f1e1c3b54fa5906e1ef27d1c78d0ce23e861cd881d103e1fa27cfc40f07d11ff642087fc9f3b0acc0ce4f9b8f2a1e443c78aff0c8e2be27ccc21503e13e5e10e81f09f1b1e543c98f8c983b323c05a8c1c9f2b12242144f938f2a1e4c30d83f107b53e461f883f3079e329a7c7c7950f26181c3048a849f1b181c3048b0a9f17304c7c4c0b519093e1e7a88f858d2632127c1c45b07a53e063ca87910c753dfe325864714f13df601c8b8895171e543c9878f15162a143228a7a9ef7103c30d4f79837a06427bbc22703493dd6681848719793dce22384269ee30b0c5fb4f6f983202d46454f6d803a02127b5c6c514c53da63618afc987330e40de8cf09ecf00747b2c00700053d8e0dc81a094bf1e543c8862b0c5a297a7b0c4870ca13d7e16681a29ebb00740014f5b88820f1a7acc209088e28327abcbf3043e2f6a7aac7950f1e08ec32f4f53843e07c27a8c0b518253d3e0598bea84cb132c13286070ce1) (ReplayFast.packedGroup 6 0x15d45e18ab50e1a2c622eac7950f1e197a247c7950f1e0edc1d28057043a092c53040958f1e1e54000809506da0014035806d14c2198c2478bd903ee3d5a247c78f0f2a025481d88e906da01a44c3806d15f616dc0358a6106e2001c002908f0c02015c42d879316460bcc29b817d00661e4459287850be20ee41d983ad074a2f8c06f86bd13ea1bd416d8825104e1e843cb87c70f7a059408081491266163c0828c8d156a02fc13f8a6886db17ec1dc83b7014d059e3ca878f0bf63f7c3314095a15a1e3c3ca88b3207623a42fd83b70766427c04a8ad1099a059c82081e3169206a47ef848e82cf1e543c980050c36410a04ad0ad0f1e1e544598fc50c0242cc02b8005012a2bec261836d14c201e44c390a50f1e1e4c3ca8b23207623a4179853702fa00cc3c283b3074a025c3d287a70f320dbc0b3436d8f1e1e4c3ca8b23207623a4179853702fa00cc3c283b3074a096c04b87a50f4e1e641b68167905227d437a86bd05c502568598057215a3f14300878f0f2a40ec47488b3213e2f2c3c98b2305e614dc0be80330f222c943c285f700f601f44c38a6106e2096c3d38097012a175426480ef15be059c7fd87c716021e8434c88250ded1e9e3c787930f2a2c8c179817d0f222c943c287a70f361fa4854839aa1671e3c3ca903b11d222cc856909f0bee17ec20d80010bd2425c24784b52163116c028448fa15a1e3c3ca88b30f262c8c81d88e90a6e05f40198791164a1e1457d90af14c2198c02e825b17722ea404b848f090e1e9c5d6879b08b6204c56f858b0bc142be3ca878f076e0e940d4865d04a5427e00087950f1e1e4c2f483b9076e0ecc1d28007001205d40f18987213e186c5878fe101c22bec02d8b98a15b1e3c3ca88b3000240ec474817d0066272400682631ee242b43cc87a501360254261805715f63f8484b50ad84c600343c787930f2a2c8c179853702fa1e142fd85f70f661f4c41480f32156107430081cb0dea067c35e8be2a15700043ca878f0bd20ee41d28fe1000e2bec59c817500b6261a5e5c78f0f2a22cc8558bcb0992130c2668adf15f62b443ca878f00023f842fd85f70bd2425c20d807d08b6197c25950ab8f1e1e54852c25f144d2f2e3c787951166216c0008793164640ec47482f30a6e00cc3c88b250bee17c41db83b3214e003c0068ad113923f1430090ab03b6289c028804d17961a5c34c8b01079214125e5c3ad0be20ee40a487910f1e1e54592835303121e4c591903b11d20bcc29b817d00661e145e986f70d1a209c41490a517961e5c3cc89870faa1f9c08b820f07360c4455a50ab8f2a1e3c2f483b9074a00140d48b9502ea298402c898690b71e3c3ca8791164a216c854c353144d216e05c878f0f261e54591903b11d20bcc29b80330f222c943c283b910b6176c2c785870b1624cc5808adf026e03340258a69144e22cc34d825f214640244c390a50dee1804853800f001a2b447e289c8a14f05f407a809b0f6620ac3d250a582fa20a441787990f3a1e943f387b7012e0e6c0ae80f0a14717dc00380051ff64104847485b8f1e1e4c3ca8b23207623a417985370f0a216c0038005211e180485186f50dee1af434b8be32139428e05c878f0f261e54591903b11d20bcc29b817d00661e4459285f70bd20ee41d28827105e1e5c3ce87bd0f6e32340788933026e05c44c380e10a322c3a850cb01019a29a2847c5fb0bee0edc1d981e3083a3dc25f1c7950f1e17dc2f483b3074a147c1718bd7961e038c4fa485b8f1e1e5481d88e90bee17a41dc83a502ea261c42d8bd701c242845874bd781721e3c3c98795164640ec47482f30a6e05f40198791164a1e142f885e917c603c484e87b10d2e1e5c3de8835191a1ce44998707026e15d45eb855b1631216e3c787950bd20e941dc8175130e02e43c98b23207623a4179853702fa1e44592878510b6116c8518b0f01c22e64078909d0f621ecc34b87970f32423c3f38933026e012c5eb8a271166055c12f839aa14717a42fb878f0f2a40ec47483a5077205d44c390a18a32427e3ca878f0bf60ee41db83e707ca2bec0538ad11166003c02d8b3890b71e3c3ca85e9074a0ee40ba8987000240ec474885b213a0384587843307ce41fa84ec0b90f1e1e4c3ca8b23207623a4179853702fa00cc3c88b2517ea03c434c869b0f622c045348797213703343de8c8d1265426660d8bbb02a22fd284bc78f0f2a17ec1db83b9014e22cc2fb85e9098613342648afb15a22b7c25a845b083542563c8878f0f2a2c943c98b230d321a6c58080cb14d1424e1128c5a8fbb21043ee50918ae61c1c39c47a38f2a1e3c266817b0f4617dc1d9809b001e3eac4744b9b8f221e542fd85f11736008c31d84709fa73f4c0994b9b8f2a1e3c2fd85f107720edc1d68473085e00a4016842d163202940a5900915f622cc499898700b6041c5cd508f8f0a17ec2f887bd106a323439e80330c4a11ea846c82f2117205c3db508984ba19ca843cc4918d2087c65c5067805241425f8c60717e141963ca878f048e197a64fc07d0005324e6598cc7090e33ba646c35502692d268338b4919260fec64f48e1991a31741d983a517ea0b6c83248d38f2a1e3c469860311c1234e3ca878f11a62b42830c60520c142162f080972102204a81fc5f107720eb481f80d0a1071ecc4158810a103)) (q (ReplayFast.packedGroup 6 0xee404a8933029a033458085870f262c8c06488e905e614dc28587c701721e142fd85f71f0211ec1de84ed07a2200420e87970c02209c37b47e58f1e1e542fd83b70772011405488b30f8e2d740478bbb0f1e1e542fd83b70772011405488b30f8e2d742f883ad012a24cc0a58025207623a400689c90a1605341d98003000a428c47081db054603523e3c3ad008a17c41dc878f0f2a0254499814d0f222c943c98b230d321a6c850479d804a3d92285c78f0f2a17ec1db83b9008a02a44598adf008a1e543c8878f144e19044738f7c812b01143c8878f0f2a17ec1dc83b7015222cc04a8adf006e083e32088e7171102563c787930f2a2c8c1db83a5075a0ecc7de88e90bf60ee402280a911661e743c88b25041e1a645808ff115a2003c04a8b34841f083c2fd80450f1e1e541db83b9015222cc04a8b8c841f17ec022879d0be211dc312878f0f261e5459183b7074a0eb41d9820f1f7a23a41798537077202a44598791164a0d542c7817b0f0a17dc2f486970e7a20d43cb880f104e1bcc35e851b161e142c5c28b53012617823decc0b088e2dba3d0c17b0f411ece297817b05e603043d0c0f5209e04c23cec7b316a61e543c7879d02021e4c59183b7074a0eb41d9820f1f7a23a417985370bf60ee402280a911661e8458c856d005a1e4459283550b1e05ec3c285f70bd203bc006813113921ef43cb882720b6180437b86f50d2e1a6c35e8a690d2a146c1408bd68f671e3c3ca83b7074a0eb41d98fbd11d217ec1dc8045015222cc568800f16a51ec62fb85e907d614623d0c54d0f3a00b409485e907720e9421b812102ea01ec001479d8842083c02287950f221e3c2f483b907660e940b889870f3a2c6408385ad16de1e8447480df13ea1ec405f8a690f66307c394827f1fe51ece3c8878f0f2a2c941d683a50e0e1c3455a827f067d1ec63c787930f2a2c8c17985370f222c941aa858f02f601143c285fb07720edc09887bd0f2e1ec440780f50bc2024c4bd47a18f1e1e541d285e9077205c44c385ad020e1e4459283550b1e05ec2fb83b3075a03ec05c90950262306c3dd87a11012157c383870d156a1a3419f479d8f221e3c3ca8b2506aa163c0bd85f707720ecc3e387e511d203ec05c90950262306c3e1879d10761eca3f2c20f0f1e1e541d285e9077205c406c89868fab1e543c88adf0c82239c61a47c78162083a3d9c3550b1e1e142f885e90d2e42423d2c6250bf617c4016847720dd083e3c787950bf60edc1dc8045015222cc5b58095806a289a022c7910f1e1e545928793164600cc81d88e902fa14dc179804514d2083c04a885a841f1e443c78795164a1e4c591804514d21a6c5e58987207623a4179853700661e141d983a501be27d410782df0d7a1bcc41387970f7a1e9404a89328f4b05f42c780bf1919025604a80030092329a107c7950f1e40ec4748bcb130e038458785f70bd21a4428d4045841e1a3404a804500061e3c3ca8bcb130e007400f9098808b01143c787950f222c943c98b230bee17c434c84ff1601123e8188bd2808b123c10780950f1e1e4c3ca8b23207623a4179853702fa00cc3c88b2501720a8c2c38003003a1f1c07a87b10f661e5c3cc87bd0f4a323449980450092289c4598adf04be132404d47c78f2a1e3c2fd83b9076e0ecc0f280a713920034459448f891e1e3c3c98795164640ec47482f307660eb430090550f8e0aec05c87e50faa2c023f2c7910f1e1e54592879316461e1427547d58f261e5430d87d5081e1f1c2fb85f109f51f563c787950bf60edc1dc8095091e41543e38003003a029c459802307660eb415d858701722f2c4c38793164640ec474853702fa00cc3c88b250f0a17a484b84b515f616dc02d85e11776203c34c879721362c023e3c68d041f083c1d983ad0f8e066415b47c7812a123c10781b507660e9453047a382fa41ca2c3c7910f1e1e54592858f0b0e24cc0668b00841f1e3c3ca83b30faa289c24783ad056e41540c487e51796261c81d88e90f222c945cd87a31602161c84e820f0f8d1e8e3c8878f0f2a2c9451383530172025481d88e902fa00cc066800312664174023858f026a0f2445987bd15a2097c41b87a294c31a2416f47d58f1e1e545e58987207623a41d983a50d120b7c4fa80df0fa91f963c787951796261c81d88e907660eb415a82b90312289c10789f501be1a243eac78f0f261e5459185f70bd22fdc28d9078841f1e443c78795164a0d4c5e58987091e02543c98b23207623a4179817d00661e141d683a5034e29841b8825707361f943cb87d5041e079c0f48ab5203e0cea5cdc7910f1e1e545928a2706a62f2c4c3848f012a1e4c591903b11d20bcc0be80330f0a17ec2fb841f15a22d241f58be3034e29841b8825707361f943cb87d50426239c56f8b9b00052f8e3c8878f0f2a2c941a98bcb130e123c04a8793164640ec47482f30a6e05f43c289f5036e037c1b78be31166097c007839b01e61f9c7abc82b0f652f8e2fd83b9076e01cc0534bcb812a1e9c001485b9266163c05f8c8d209e03c2414c7e707351e9e1dc801d20d9123e04a80030f2a1e443c783b9076e0e94010801d003e1e9c125900914c2261c02c88b3008e2b7c32088e718ea123c62b47c781be27d23d3c7910f1e1e5459285f10bd20eb41d28021003a007c0118f870682) (q (ReplayFast.packedGroup 6 0x1e443c785fb0be218943d2847b126e00dc57144098f221e3c1dc85fb076e22cc3ea8409179d123e04a8bd30f221e3c3c98b270bee17c41d983ad091e1a4415c8a6b0d3a13fc58144098f221e3c019840915ae0ee41d985f701fe23b404688e7012a17c43eb893701822c0c4d6850488131e3c3c883b9076617dc07f88ed012a1e4c5938045001e10245ae893316751f563c7879107720ecc2fb80ff11da02542f883ad029a288c49b80c1160614143cc83bd0f221e3c3c98b27008a102456b83c9041d084e3c787910bf60edc1dc80a7116e1e543c9892f042620743ea861a903b24bc1db83a50f1e1e442fd83b9014e22dc2f484b9123e094457f88e70f2a000c01581730c76262402d89348fab1e543c787910bf60edc1dc80a7116e24bc109879314d2187430089c9008a133c1338b270f0a17dc2f4864302ce3d5433881a7103a2a34516881f05d61f544168ffb160614bc37a86bd20f529a63c787910bf60edc1dc80a7116e084c3ca8793076629860ed861c925f1e3c3c885fb076e0ee405388b711ce1e542fb85e9074a298420e9055125e059c125865d20ea12d2530c9c90f1e1e442fd83b70772029c45b8793164e011456b860320822ecc5aa808f170d28ae20d8ad70c362d22511cb691676023c5ca49c991ce1e443c783b90bd20e9451189c91311288e47390170f221e3c2fd83b70772029c45b87950bd212d457f805b175a2ea4243865d1771287622d87ab8046013a204c537099e099c0bf8603001e026c20487ab0fef1fbc3fb49c9a03e05ca3ebc3b90be20eb405c87d6935b1e443c7893701822c0c1e4805491d300cc02284cf0f221e3c3c98b2711da14dc179817d0f0a03d43db8817104219bc3d288e914591e961dc85f1075a052c3d28002930f03042c487a292f72f4415d829914d524ce04a87910f1e17dc2f883bd09ce24ca497c5fb0bd20edc1d2892e92a302543c8878f0f262c9c2fb85f107660eb415d850514d61a745814935973e239c3c8878f000628b45da820b040a2d9c0108ba492671414581492f8972094c48f48e7808a1e443c78793164e239c56b8603077217ec2fb83b70766029c45b80fd11da003c8208b54923f1e443c78aff008a2994324891e91cf1e443c785fb0bd20db445b88e708fa0f8c25a836d0bf617dc20e841b125e24cc7c98b4b011e2dfa499c001216124be7c98ba8923f1e443c78aff0f2a2994331891180ba2ee2473c7910f1e2bfc473836d116e1e541dc85f70bd20ecc1d280fd02ea23b44c4805b16722ee40068663215e273a483c8211203205c3d448e780021e443c780450f2617dc2f483b7074a190c3248a6504a640ec0d6800911da2a347f288e691fb099c26780968f3300d45164095812a17dc2f49038812b1e3c3c883b9076602542fb80ff11da1a3434487910f1e0ecc1d2879891cf147c44b48b3814e22da434c8b720c2273a3d3c7910f1e1e9c00f801d1312417c60a48358a322c523ccc2df0f311f5e80f81488f2f13e41e840958f2e0252217c56f085e000a3cbc68d0d1217a42fb87970a2e1e443c783b3074a1f5a3cbc7910f1e0ee42f483a50f2d1f5e16f8a8d207622ca3cdc6e3112d1e6644b8a8c8f2f001c473817513111cde3ca87930bf617a425a83e30c35084e02287910f1e17ec2fb83b70766079420e89cf17e22b5a04acca7012a00cc80f80030042008c024804704261cda39ec20518651cde3c8878f075a0e94346833b15761a2c21642138d2e01143c9878f0f0a0edc1d9873d126a241c434826106a618a439b883510721e5c3cd881b0fae40d410986010c0a06240f289008e7b329c05c8697008a1e4c3c787850bf617c40bd858f06aa04d439e87bf0c4a18a43cc84711456200c1de84f91f822872473c7910f1e1e4c59385f70bd20ecc1d2851b05be2c544fa86c301d62fda39ec58f191a239c39e420f8f2a1e441078ade91d301143c8878f0c5200d449b45878be2161a44bc7910f1e41dc44b8b1491cf20ec3e1c8170f8522ce83b8b1511da225e0718bf6812b02540014801900224bc48f811311f920064008969020e2ac2216c42d112e0c7418f8c62912f31f418c8c908fa31e443c787288f8f17c42f485708f3f1e7c3e8442d97fe307c18d8c00812b10b40148094885b17c41d683b90f8e052c3ca87910bf60edc1d280a5012a00bc37b842f085a408412888b30c76225a459c5f1075a0ee40a580450f221e3c45989370c52241a459c3b9201217ec1db80a5008a1e443c788b30c5222dc5328aff006a01745b348b3808a1e3c50d89d912a2288c32481071831225e1db83a504a217ec1dc80a50f1e31d45c48bb519ee089444b8911006a276237bc7950f222b7c32088e70ded1cde3c8878f126e1e142f885e90e7a1cdc2c087070aea24ba449cfa10ce5216e02287930f1e2ae430289ac9003043408289828fcb0c7c0f747c7805a025237bc78f1712142e28588690076224a285c0370072241a064c51b07d902562fd85f11002329a022c7c7008a02543f28b8c812b142c022878f0f2a025449983ad0be20ee40a687910f2617ec06486bb09f2161e7c0847a81931e3c3ca809512660eb402285f107720534064850b0bf603342c386f7207e20067c084768def1e3c3ca88e90bf60edc1dc8045015222cc84f89c91ee2003485545878f2a1e3c1d680450be2) (ReplayFast.packedGroup 6 0x1e443c78a5314a226f6384842893772f840598c7e935f26ec4de8603135d27363c9878f11a627324ebcbf30166322a4e7c7590ca5147e65f85f70bd2147c5fc850d058e29da3e8c7930f1e1f424e4caed0c8e2b9a3e8c7d113921b0435f8a2e93931e3c3c987d113ea1b0c52c49c781562f524e0c47d085126b630189c09313314c4bdc2c519092546583870b161124de59089c70c122b3a49ac79113ea29b43848a6e92671c3c3868094925f23b457a870b15e5247e21c8426922733dc2438cb491571d6445548ed8f221e3c54c8a9f0e122a7245bc79115be2a543848a909167110460248ab8f1e025452d870d1475227e4eb864513a9225e5b9820918ad22563c78a1b0bf610842f884770f2a282c50b89d50c8e238210dc4210be20eb41dc814b043617ec23b87950f2217a41d283410aea225c45988ab0f7a227c4898a9320922a523dec4210f7a156c44a48ab8f2a1e4445548b3912e17ec21085f108ee1e440f488ed14921c2c4594897884217c42f485750f2222dc3de88950ab6225a45bc4210be217a42ba85fb08ee22dc45948ed88421ef418f889491d30fcc1e148e79716082467b48e19716111c67b48b793f21c3c50648b3884217c42f485750bf611dc5c88c1f19fe3d6410489f90226252a455caab122e2abc82488a08f7b1ef460b489793f61c2c51048959722111c67f48698c96192402248359832156c682481d98320c7c6824805912a22ac02f886e8fef016c02e89528feb2b7c3ca879115b21914505862915b51fce51e8ac50c8e2b023ebc17b01820bc407a47b981ea101c3fb87b88fa328c47b58a568f8f193c30286c88f6f138c13980a68f5313642c985fe8ce31e3433847a7830a05d235cc6b90b361d423d2c79106021ad4380414d830605323cdc3550e751e662f185e708ed161e29d85c309a617fa2abc3bf098a113a247c17b0692043409844098a56038407842ef82fe00dc2c68134857705ec1a8803502690a46179853701ff178484180f0818f14fc07d4095812a031c3ca87930f221e3c2fd85f701fe001c51540ff81fe3d74063420f99de087c62a40ff8f221e3c1dc85fb076e02a445b80ff0f1e1e445718a2d0072083a07fc5fb0b0e02563c787910be2031c04a8025075a0ee400e814b126e17ec1db80ff005202a445b804502f6015c3c286010436189481a8821102e1ea43cc88fc843717ec2f884770ded04b610d8fa2812b031c04a87910f1e0ee42fb83b3075a000c00280fd11da0bbc15d82b911c204b4535829117ba03bc5a342bb8766031c00283a505750bbe1d980c7000a0e9405c812d05773f743c7879107720ecc2fb80fd11da03fc0af8793151a41fc3cd412d8f1e1e441dc83b3018e17dc07e88ed000a03fc0af86010f262c9c2f483a505b62a3409680e3106904b629b82f302fa1e140788bdd17b21edc1628817105e1bd207fc0ff0f221e3c3c98b27008a17ec2fb8cd50c06107456b40ff877a031c3c8878f0f262c9c0228785077217c42f483ad07aa001c07f8ad70996180c2998403165a1fc441588111eba000c5c38025005230540a58cc7126e04b42f085570ae22c7a109c23903f503fe06380070f221e3c1d683a501fe000c012802700520cec55d842d0f8e1f4207fc3b3076e1e3c3c880c7000e084c1dc85fb0bee17c41d68f5d000602a4012814b126e0aec07f848f11da03043d28b0285770ecc1518fae8427031c3c8878f0f262c9c02283b7076607944e786051866000c7ae8027170e31c41018a2c82bf1e543c98f7a818f2ec41dc85f7076603f4063415d8042000a063c78f0f2217ec1db83b90426031c0ae80a7116e103c20480950bee17c42f483b3075a0e944768b5309f600340af89cf056e076c34881750a36262444b8059151a069c532415f8812084c063815d081e035404a87910f1e0ee42fb85f107660eb415d80ff12a2141453588ed17a6030c581415d8f221e3c1dc85f707661f5c20487910f1e1e4c5938045077217ec1db83b3014e079443440c78812084c1ea87910f1e1e4c593804515ae132c3018533100a101c3f9881f0f6a4104596881d0172031c47682f301e9031e3c7879102ba29ac20480450f262c9c56b8603100a410440e8b2d099614cc10983d5080e1fc441588110f0a0ee42f483a50196031c0ba8bef160624dc4c4815f0b1217820aec805008a1e443c78793164e2b5c301904108122cb404a8cf11866132c299821307aa101c3fa88170fd6239c3c283b90bf617a41db83a505de0a5c001817517de1e9c4c4815d014a0e6c13388b6903b02546788c330f221e3c1d983ad12f520163c8878f15ae0ee42fd85f7076e0ecc05388b7001e1f5e07e88ec8fab2eec5d986e7177d1e961e486f688131e943c787910bf60edc1dc80a7116e05fc20480b904260f542fb85e907660e9407e817511da2624007800d15ae273c3ea83e115fe247c02d8b9901be3ff454647d58f221e3c3c98b270a6e0bcc04a83b3074a2c5407085b317ea03c43d78841100a144435e86e720ee2fbc546905505c51e963c8878f0f262c9c1dc85f7076603f4476853705e601143c787910bf60edc1dc80a7116e133c133817f081202e447380ed01ea429c3db881710421e9447486691f022d5a3d2c0450f1e1e442fd83b70772029c45b84cf04ce084c473878516aa19cc820840f0066)))) (q (q (ReplayFast.packedGroup 6 0x17a42fd84b90be22b8c0178437154e07ea1dcc02720a233ac1dc8a7f13ae28c61d283b305ba269451889f487730ee401385e90be22aa4515c4370ae60cd40fc43b994fe17ec2f484b31456084c56a8a97077217a41d28ada945717c42f4856f0bf629fc25983b3074a2b8c4eb82dd145631846488d09058a29f2515c3a507660b746298a69090e33445158c8094d317dc2f48517149e29a2571c9a715972b2c67541ad835a32c256dc33502e12b560138239000a022a109c02704252b260158abb866a07ea0d6c1ad125f1a443eacf4f190906b653f81ad15aa00bc497843715761f54675856d1ede2b242488f51174d2b260d68ad5005e24bc21b87d519d615b42f485f70a2e30741d983a505be1b1255dcaa5159124be53f8ad50bd217ec25c8a97159106b656a8abb125e1f5452a85fb14fe17a425987910f1e17dc28b8a97137e33ac56d802b06721ca40fd854d035a1b142148cd0835b06b40014adb95aa3e2a56bc5e90bee145c1d983a505be1b146744ad58faa1a4c6754abb8faa29fc6828a7f0d26275a52ac5fb14fe17a425985f707660e9462d8c5f189a3184243869305ba145c362c6c50f261e3c52a4aa5804e41424dfc99d090e2eb23eaca4f0faa26fc56489358bee17a428b8a7f0bf62a5c25c8a310f1e24d45764a9787660e9416f8ad0937f26fc3eacabb15922b2c01785f70bd2145c3838a7f0bf61a3456a81fb047212e45278707154a1f542488a9695ab00bc53f85fb0be217a419a82850ae610dc25c8ad1847200140db4acb8bee17a428b8a7f0bf612cc52785f10bd21c1c2b7878f14d22544243833519a229c43ac8b08959324bc6294abb8bee17a428b8a7f19de340c5178aa50dce1a346804aa58e0e1e4c3c8878f0be217a45888b130e161c245528b05154f0cd42b94a9b8472001414281b694fb27d468287950bf617a42598f7f034927365618f86934f29fc671493589222ec2497c19f126a269c55348ed91da24cc49749bf94fe275a4d3c691126925ee02287950f2225ea497c7910f1e24ba4bdca9b0e162be24acccb9197a32cc65f895d0eb2011249ac9bf12b224d401581fb042a067c55d49359f0e33ac2f485f11f0e15cc0cf83a507660b7449a897b19d1256634985f70bd2145c0cf83b3074a410c1718a4f12b217a40cf8a7f208617dc28b8a4f14fa2b244d389cd19e52b262fd85f7083929f66778d0317e60b3450549c9804e07e24dfc9bf14fe275c0cf83a507660b742fb85e90a2e1e544d28a4f157627d43238a7c937f17a42f88693066a15cc53f85fb137e00bc21b81f7193e12e24dfc7950f2218ec349833505060a143468309033e33ac4df8a71042a410c0cb81a10e2a30e43968cda937f17a42f885730bee145c53f87930bf612cc6758a7119d21f444e48c9310d226fc68086e7160929fe7aa8a7f158b1a44553c7930f1e17dc2f483b3074a0b6c5534a7f9eaa29fc6294ac38f221e3c19c8a730e5129fe7aa878f0f2a197c10a8a7f157726940d24a7f8f1e1e5432e847d14fe2ac67c98cb094ff1e3c3ca865f042a3d543468ab1197a32cc65d86e714fe2ad615e81a494ff32f42fb85e90a2e1e4c5278a2114fd2ac63c787950cba2aa623e8a4f07bd0636147818c954f14643714a8d8a1a0f7a506ca8d11a525666848cf5141a282a44cc95900b62262362c7930f1e1b147b489f48d8b1afc3628a7a92bb32e43348cb49137257402d889a92db1b9c36548a992da016c45449af8f2a26bc55386090c0a2b02553c7950f262bdc3038ac2951b2a344d64aa38382068a54fc2cd17e52a36362899e94e715b47c34a5594aa2bb2517c9bf1a0527262f485f10ae617dc28b87950f261e3c10a89c919d629c45788aef15ea1afc3238d029393272454b8d04932f1e4c4cb49af8f2a1e4c4d74a0b8f2a1e4c5054a2d875a0e947c38340933b2a345398cb8932f28b4517899d0c06265a54bc7910f1e17c42f48aed15d629a43858573066a2a5a54ec7950f2229343148a50936326c410e822718ed26c68498c42935b1e4c4d689b0952708140f74a8d891a12446564a2194423122541c89900b2256253bc441084d28365068c6094af17a42fd80570972341465c8ccd137e122453449bf94ae32e24d6c793137e3e344d64a73891233324d8c9bf159618144d849a78eb227d446989a718a929c681b8c12938b1e4c3c78045163a18144e24935926a24cc3c889f5126a1c2c5414a6f8f2a1e440228b170e162aaa535c72d0e291fce3ca878f0fe529a63c8878f15d62bb43848ae492a31e443c7895112662aa43848aa694cb1d6438b4a5b8ab610a24a8c7910f1e25445514a2d8f2a1e4c5164a599a06295e2868bf2949f32c4524ca4919d1292e57e8a4f0c8e2bda4e4c7950f1e27245254a5594ee1b045744a538f2a1e4c58586c114f929262868bea937f1e544df4a4188fa28f610a8662934b26945ec8c8f058e311249bc7950f261e4449b49bf937e3e3456449cd9462234e3c9878f008a234c4e6860715a928c63ac8ce893331e543c98998945f18143038a40945b29744cd8609147d28ae3ac90529333295c4cc860514a9288e43487950f1e2a6c3238a9e94430b345f0499f8f2a1e4c4cf8f8f14e218145394a0d859a2fe24d3c2cd17dd26964bd8c8e933f1e543c989a5134e180c4cf4a0b94fa268c3028a7e93f3) (ReplayFast.packedGroup 6 0x109c31a863307860f1c0c9818f0afa0d3c34f8c1a96130f0c58484249f4336d40558dac9f3702cc74e4f8f860a1c024e6c693040a3e3c2c589cd1a953e3e10289bf1d39344e69190191a253dfe20783eb08fa3dfa7c6c40f079d3e2e75a8b6b1a7d3dfe57684249efb3a9410e8dd69ee302740264f6f87e20faa7b5c48708493da626d868296af00243738b569eb306e47a84b35884e07b40f786350a9a0854184872b036e2cd43944f518cd2183a7a7c121030604f42ff4d098012307a653c6690c9e109c0f8862f0eae1534184872b0e51327e17987ec9923102c1f54763881e0faa2c5c1bb031d086611281ec839319a410c834b03fe081c22281c88697088c3b1864e843319a40f781ed0c6218cc1b382190b160d2c0e4c43d0fda203c37590450c1618340e48404991f121c1ef4c8d884a19243194c8180d205d2634c21d189b0b340d24c458cca14ec3b7851a96bb2d741ef4c439faa211261cc21d03491ffe24a87ff101d307e20783ec983b0f441e785390b3217fa60dc2650e723f3440d4c19851e064a60ac1c1034130160dd81a0980308740f64bff95fe1da25fcc3fb07b92fd61f583f1134d2fc620f85e70a352f8e5eb8be1837206625eec6cb16ce2f6615e81b903692f5e21c862b079e0fc43074af588720f4c1e784e507e22bd25eac6e70d492f4e2448424979f0bdc16f4bc386522f0a155c2ab1f612f2e26e80a697870ccc1dd4bbb855e06725dac1cf05bd2eb63b7865c974f08cc5cdc1cd03652e5623583d297230e0c0ba4b8d888e2dbe047804096d708145964b6989122a325b3c6c70c1a1d5c333862b15e619725a5c1b703660af436687570cca197c26a8b4a96bb11f436687570cc92d5e36582bd036a06e4308860d07e218ac57983ea969709c47f74b3b87be11f424486650eae1a2c36386e71a452cd63ab907094571b24306875714552cb60e3818e964f0af40db4b25840a2c8e2238a7c963f06e40d94b15848e06ca589c3eb16230fc41e14a7d83da1094319821514f92c3e0db8b0b842a07b2584c3f108fa0faa583c2150cce1982582c4e507992c0e22084249603063c0f681b9042a06ca335c66b03fe18ca57fc81510912bf6363860b0eae199c32e4afb8412111c31a4af58dce1a84313860a95e711f42124af1884a2bbe1f88aed88720f3a575c01f026e0492574c447084928c63ab86c6938328c4332854d13812b9e144819295cb12241ef4ae3826e035a56dd04d101d086e0f3821a885f164c21747b98a6a1ee256bc17b2015294e0bd8fd0930f05ec808484186d6400a148c17d052120de29889868f6716243d944eb8f1213aa415c1ad18dd1f5e29887d681fb0c0c07e481f94a60112204c17d0811155e2c285568f371e243cd4819835a421a40bc78d2111204e3c9901290230bdc7eb47ef8f263efa37ac78b0de91bc63c586f0826705ec099413182f604c2097c17b025d04d60bd81348ecf1e1c3b347698f0e1da23b2c7870ec91bce3c586f2813705fc04d409782fe025a336c78d0cd919ce3c6867281eb05f407a40f182fa03c2079c17d01e51ce63c487388e771e2439d466f8f1a19ba3f0c7ef0fc11f163f787c48f9f205c3e747ff903e1ffa3fcc81f0ff102de41580b6900f20ac40348039056200a3f8c82b0fe1202e41b880a9013210440445e190321782407c8130bc1203640885e08fd7203c2f047e9901a17821cdc7eb07351eb63f4839a816f1eb405b416182f205820b1c17902c505960bc8164813305fc04c47a78b8e1e9a35cc7910d712b2e3c98fc2818f061406348fd82fe23f2247c583091d2aa63c69034954f15047fd4a9790d23e6a054c1870151028e0c380a28143061c05040a7830e029a0a4c183029102960c380a4828f060c0a3414b8306052a0bac18102e905c60c081708d0b1e5434246838f2a1a0a340c7950d0109963c6826481f3061407c40fb830a03ea3aac7910ea91c163c987048f071e3c3c147038f261c0a380c7930e011bfe3c986fe82df06040b74173830205ca3c0c78f0f011dfe3c7877e8efb1e3c3be47538f221d4a3a8c7910ea11d3e3c8874e8e9b1e443a64a8b804207e23dbc1870f6d29fe01784368fcf06b463447d38cc20fa433383f10c15072e0e5839b0fce20ac3e94a7d8cce29ce23e86608fdb0e6c2f08fd90fd929a6102818e94af08140f64a5587361fbc3f64a4f895e001c1f74a318e521cac3188a2b8cce197a4e6c205137f07bc4ddc279032509560de81a2849f093c1d08254934f11041e149358bd217ec25c8d0317722674362492f8d8a21a43e847db84fe033a1dcc8410fb506b61dc868f07721a4c4dd892f077200bc2f485fb14fe06b425c8a73086d06b6497802f035a08e40fb492f94fe06b41dc8693152e269c4df85fb0bd212cc56b41ad8bee17a428b83b90d2629fc2fd83b3074a0b740d68cb918fe32f462482c51f0e27d456184b30d8a2a2c32286bf14a506b60d689cd0771147e3c8878f0e520ce47c341ad87721a4c38381ad0f2a1e4c52a861d037226940d143b9996224bc53f85fb0bd20ecc1d283b9097228c451582df126a34146488d091786124428f493594fe275c5278934945717a42fd8a7f077212e42f88a57005e28aa52bca7f159617c42f4856f0bee145c6818a57177128c653f8a6913ae28c46754a69877229fc1d283b704a6)) (q (ReplayFast.packedGroup 6 0x8542608eb91ca20b3466e4c458166394259dc2151676311410e8f6c9f7f1a4c6c54f6d8d260b946228b231be237247ae8d8a9be30b1466ecbe10345311617284c1188a37045918fc0988b122458189bb1d492cee3498ee3164602d424e8e6a95eb06e43e9c6e50c411a6618582150d322cec59187d3176a2bd410e8c45166a337423e8625134e365c7b6809f013a3fbc3304c4596063f6257acbb515ea2d2e3128b4b036606e46228ce19606356466fc3fb07b51f4e78c87d31e092cee7998f1d16763c3a66ec3f307f63562622c47d07ae198460ec6670c1d2ed67858bdd1abd2cd66f28b3b1bad2bd67528b3b1d691f4e81b8d5a8d331a643e98e73016a1a4c77d47ff815a38723e9c69906162c8c3e989bb0ffe1a4c7ae8d7b145702d46c547ff9b7602d43f1c6931b911f4e59182151e321f4c756821d1fad1f4e515868b0dce3c7a34cc30b0d323ccc78e8e510a1a0f741fd8d628d332c8c10a84ad0fa61a6410e901b203e35c23e9ca2b0d161b9c80f8da28d33407c6c244ada03e367224ed01f1b311116151819c86170854172830b09821a6466f8ce31d7208746f484450ec6307c207849d095a307234cc2e51efe085434c821d0afa1af46228dd68d3313047528b0308fa19841f5866b8c2e06622a8c4d507d513060e881b286171a6418584458afa3c3a185c69906163ae410e8de9042a1114213842508fa16a46708f3319ba0f546f88e7307d615441f88d630382184430786e909821ffa222c4471eba3682185c69919c23ccc66e821505ca06cc0db81b9039a073c222844106163c3a222c215036e0af40d981b90e0e109c212866b0b5211f41f583ef07e2141c3088b350d9a1bac10383730fc61da2185cce319c2337466f8439088a10f457a8be307a60f3c7a181ef0a8213d41f8840b06ce17fc308860f0b4a1bac374825d0fda0d1c1858ff505aa3bea34cc21505ca1af434583c1033e087434c8c451efa37946f58b030dce11f43e986650a0e28c234cc625202610e41e790110cc212bc6f28af51bd50f063458625176a3efc2208b0308fa0fac1f786610cca0fc428386670eae0f043638b4b0c5e1a6475d4bb585ca1a2c31286bd202610e434983cf2022197c3b8903903662ed40db50399d762bd475a4fbf9d4a3c2c7df8f10a06f0ffc4d3503585fa078a818c2710331311625783eb188a0fba6f8c6bd084a11f41f583ef081a37c4012808b0b8e146a6f8cdf11a4207040d182c50d26373a809c625084a11f41f586612023066413886869ff704a40214fc59eba11da617c209008129f61048b6e85cb30bc7e282e514fa39f410f8ffb0349402e212862b0ca1400e22083d50cd23d4430683f10a660fac0e4847d0ec219327d8c47d0c960fbc28386cc985f3f141728c2f1d0e121c5818af11d0930be7e2900305ca3f141ea8c2b185e0ef47d88f7f1d1a19a4653865108fa122c1f581c907e21ba43054fb1877a0b947e28fb11cfa0f546158c2f042a06cc0db81b9057a402c28386cb0d9a192c3b084251efe3a3437481c8a017307c1f68e8d20130fc47a850038afa3a127d8cfc505ca087c0f682091b063ec47bb8ffb858a3fc63498e829f8b0b9410281ed043e08947e28ff11ff600146ef8ffd9fca36ca7fdcfd11fe300240038dc09fcb121c5464fdf9e0a121c7ecca8d1c8d3f5e6ef8f5d1b313f467568487151a38ca7e2c2e5040a07b46468447044a087c5808fc39b823f067ae8d849f7f1b9c5154fbd89363242672c1a7161d273617d87009383126c20883ea85cb27341728e9113823a14581847d14fa2fd47438c1b9a6a2f761fa89a696770fcc4d34afd816238aa4e0c68b1d262c8c6c18a7d13823a347bf8e8715e212247d849c194fa1b9c4e04a7d800a00246de8e8716d238aa4e0ca2b042a091c0f881ed1b7a2f74283834f1d0e12247ca8065203e044c72c434f87de0fb423e83f1084a18ac30542e58e0e081417289c1069e3c3a4e0c2e5040a2c0400280091bd23c744ddc48915e10b96102870705ca26ec1a78193051e1a4c76f49bb85ca0814383834f0d163c42172c20505ca07b453e8215087226ec80c8c19167627043498c85190638241e983cf09e213dc57884150bfe11f457e4b3b8dce2dac51580051a5e143459d4a2b836606dc0dc82bd145527063498ef6937708140f7868b0d2626ec77e42e58d260b944e08b5d9dc62c160598e48938300244e08f7f16092c960578d769383002410286e703de07b41848215164a2702582cef700122c12172c68b1e3e339c67282e50012342420783eb093612ac60e4b25836e1d5c15e86c8962739bc0588e4c960b2c946ce901f016a39ba172c68b1e6a2dac6b242e185ca0e7c1704afd8ede1992578caf107b527365828c1b15fa27347488e8716062c4c1668e2a96272c4c1eb89a696272c4c0d24b0598362bf44e68e911d0a3a1c5ae8b04964708245914b5d87e21a4c1e78e8308720b1421281a507ae2c4e10a8b5c960b0f742868e2a95fb273460d8afd08822c0c23e8b05162515f6220857c95fb273460d8e8515fa2c160038dbd18d238aa57ece91160a109423e83eb07de0fc420785071d1a2bf4373868b1d252c1621c8f8d088e360c21c8e8d0d163a4c3738fbd0c5618b430586a107e22c127dec1ed043a3ec67ae8dbc9837273473e457d960611f4589434f8882) (q (ReplayFast.packedGroup 6 0x19a43968627035a31748298d0320b6417462d8a9f0345417600481b707da0af428386caa0b706b42fd85e9042a3f441f584b7034208e462d505395e6408262ed0530baa3d5410a868918b9414e3448d008d8f1d64363503fa07e292a52ec47d207e2972514ccc30c060fc43008f810f261e442fd85f1076e0ecc4e58a29150e19a43158ae108e20f442728ce3209e1a846378ce71eaa0774358819c98bb068462e504f8f2a1e3c212842708fa24cc7cc866294531e443c98a289ec33d84520c7950f1e07b45208428a08b1a3419e5043863607c2820c1bd0341272e1f887930f2224dc3038603139540fe7e883ea98c717ec2f484b320ca12d258ec29903212ade1019018938b318c0598bda93870ce454549ab8dce333a42dc9ab10b624cc4e249ab8f2a1e4c3c889c312661c245598ab70c0a26aa4e1c79114de2c6c30289c30e1626a258dc7930f222c6c3858aac95731e4c3c78b1d12662ae281cc7950f1e0edc1d2824d049612a432e50038dce1b1a7efc6df0a353f5e3ca878f094219727e8c3b7074a001c00482529f8710e41e14fbf844e06827d8c02103ed3dfe0f8886908513dbe7e687ea949729743ca87930f1e292a7b0c93303dd39160178f64947700ac19c81fa946f10ac2b74a3394661e543c78a37147535ce1f686df1ae538d6674875919d528de3228a369afb00240ed4d738bee17a428d4ce1804a05c24ebcc5b13ae33840d149d78d22275a670cc5b153e340a66ec99d1f252ea62468487175132fe7c98cbe998f089410f8ba2997f20644fc8cbe993700147ae489f8f2a1e3c44f4c97843e07b264ac31f03e12c061018b00991b41344234bf58a9a0c243944bef88721092531c6e71979297643487950f261e3c52e864514c527666638cad07e6325244fca1b113e276250dc8690f2a1e3c50b86471435290e0118461086528fe4cb8869135d1fce3ca878f0fe621a451f864514852fb6101818e97c700148214bd787e60f6a5dacb5b19de070462d4b81984230cc61b8c23043e265a375c6eb16aa06f45a146eb8376071c62a4147828e052c1ae80d48dd309b4341460d801206da172c5410a720fa2152c6690c65072617281c9166a0a92256c3f10c3d0a96172830b054a2c0c23e848709162fd475642a586160b941528ea50917087c7ec41c9854a0c2c25681c908822c0c243860d194e122a306cb03090e122c81b86eb1ab5122e5eb8f18839312b418582a51e16326c64b86690c1a1944653847d090e122c0e48f050dd22c9e7b7860a8c1b325c64d8fdf042a06dc0d982bd03723ec48018424895b0c2c15284ad0c1a11042138b27194e07c408a8e6e895b0c2c15284ad0c1a11045818487164e329c78c460d9e163a943068669043e3d82256c30b054a0f543068441164e329c0f6820909592c9e10f8eb5206e34fa306cf0b1936325c7528669043e1944653848b03921ba430681c11ab11bae7d88215164d12065f78bed0775022e0b4824301150a96152830b176a0b940018481041206640dc81d10696361400e8dc0890307b410a821f191a130421c83cf081e3f421a5c21f03410a961a5830b176a0b940018481041206740cc81b90dd600746ce8d8b0cd2183415286e71b451bae6f28dc90cd2183415286e71bd51206001834b061607b46468447090200747df4481976a1f8a1a5c0030616338466e82e5016a2ed40ff8209040e06640dc8d730cd22f8c306834b084a109c317878b0dd61ba424584810b022e043f64d739ae600946be4ce18616337405a81ed191a111c6bd830b03da32345da8447004a35c266ec0b5176a007c00e8dba976b12341128b67a01607b25abc0b11c892d2e10e8fd8893b02cc71a43c187a61394353434f8272048a185c2e506160d3c1e08f33166a12721e0c34f06160b941e0849d9fb23ae21e0c2e5069e0c2c0f683c11e1e40dc6b143c1841236841e08f1d13763d746f443c197c6109423e819d07de141c5ab8f431f3a0a9470e80af1df50d3e185834f1fb20b921a7c2e507820d3c24e8b3583a2066224ecea5160611f469f89a707e20fd41f58eac869f0f04185849d037207b45b3834f176a337458190371ab62d2c2448247166933765da8f051696338424482471bad2ed65da8f18869f1a2c5eb834f1e2240dc6b24bd78afa3c2a5b3ceb51d4a1104581847d16ce23a47564b678d160fbc75d85071fad12760cc82e487830b9418583c11efe07c4591849d033226ec0e88fc287830c2c822820903e20f0424e82e5137606640ce82fd0c4a3f040dc82090d161a4c5b38ba71f6e413c15c904117ae109423e8661048e37ac81f8d1c96cf06640dc8eb51d7640e4373842516ce0f5c308449d893a39ac18c86931dc50f060f8830905ca06640ce82fd0c4a3f04104868b07823ef4134869319ba3edc12380a7209e0ae41d683ab06be0d748298d9d1b460d3e5ab86e70a0e0d3a829cfbd00aa10e42358427084a153423e872907de0fac3b7853b0bfd413e1578b85203e412418c8c8519060eea5c2cb8517060eea824cc13181e0eea820d0411ded411618581eca083067415780af1c313ede1228fb6a07f1b9c1fd8610a0271b9c3084ff58dce1a8a7eccf6303313f5e3738b669f83404413883cf1edb136c7f74cdda06a067259dc1850be6060c2fc84fb01a11a662a280fa86170b9418586991676) (ReplayFast.packedGroup 6 0x2b82408c01f0feb04dc0294785876e0ecc6be473d9f021cf4676476599fa081461d473585122b8a376c70912d1160601781f88a3f079c7c08a41063e305c1028bfa8a2f00bc0fd4419944628ca200c02308b610ca16ec62b0c522a52163cf810bf617c423b8895153a0b1c5c5822516ed0b1e22382090fea31da08cc2dd0c0217ec2fb8119087210741e74119858e1e543c7865d15e60462163c2c7150e04647c085fb0be217a4259840108ee106428b844716fd10660d68419090e147c3fa44199f021e4c3c887851716238463b8b2f084a082456f847f090a28442c08a0e880317ec2f484b3058e0b7408c8a87019218043ca87930f2217dc20e83cf0872100420c8b2f084a11fc24286ed0e6a2b4c3148a088e6b18042fd85f7083a2cbc1e78439084a11fc24286ed09122ee43c886e70c0a340c39a89b317c63d7239ac72d0d1e409a376c7950f261e443c28045159e2b342c0c72d0e6a1b9c3768aff0ec910067c087950f221f9c4ae8cb9159e1004560451f8f2a1e44334848715f218b450b45179f021e543c887e712ba32e456e8ad908031cb44348ca7204d0b1e30085fb0bee107416382dd02322bb42008cba883319a42438ac088031e543c7842508fa121c32e8d0085bb046454380c90bf617c47c084710bee180420c81ad05ba11042008c670f221e3c498854d03de0c244998729116510063ca879108010b7616e8a00858f3e0466d82c710551006315862d159d0b763ca8791157a18a455f42c7823206b43ca878f075a0e94344868b0d1a0cf4163865d0cbe11f410a842903e224cc67542c78be217a42b786011f0217ec2598959058e19a4243897b19d50b1e2f485f70a2e28bc4a88d048233032408c847d058e33447c08ccb0f2a1e3c32e8ccd0cd2182c02286e70eb2333c3458cd2858f046423e81ad1f02332c06487950f1e17c42f483ad074a1a3c348865d19a60cf42b78ccd1eb2216a08cc0c907b632b2064c7950f1e032453181190cbe197410a847d058e32b41fd8b4e858f0b1c4154119819206b41db83a5023217ec2f484b305ba292c1268251000a3e0453186010be210047e289d88803292c10a81ad1f021e543c987910802244c24386690fce2c84653862d03d9100652582151f021e543c98af70cd20b1c63a42dd819232e41fd8b5a822f00241f640c9822e33ac1f887950f1e17dc2f484010cbe1a3c16e901d01910b76200868f0d262a1c08c83b3074a3d5416e89a50f2a1e4c3c88a89150a18a44f9440199c604641f885fb0bd240fc25b800720363e1a1fbc6010c0e26ba1b9c9b117710b1e3c8878f03e22fd421441dd858e1b2a08cc1dd023218041db83b306a7078c0cc41dd82320fdc30188110a9a180430481170f2a17ec1db83b303ba0d4c1b980072076234428f8b65001e21ec7ae80a886e7204408c8601076e0ecc0ee89cb0b02180c02285ab022e180c29986090f2a1e142fd83b7014e21ec0bf84cd102a21243ca85fb076e029c43d80450bee17a41d983a502ea3eac4a188d106ea003c3b48b431f7e2ce21a9c1190c020edc1d981dd07ee182430183f10f2a1e3c2fd835307d626144d78007203a029c331899b122221ea1a9c603023218041db83b303ba18243ca8f811322272c1a983f7008a0fc41d28a9f049a266c5c0902906e6095c1028b2b1022272c2c08603008a16ac30485330f2a1e145a284010fda40ec17988d0953f1e543c783b7074a12bc125865e94833e041db83b3075a0e9467f8c3d040a31f208cca9f07ee0fc400483eb08fa20442a681171572085408c87910f1e2c34394868b0d1e0c2452081f118f52c361f88b6507fe10945768ca895730fdc00481b707e235ca54fc3f707e200241f585fb0bd23d5481784b694e330d45388c2304122dc2538c20504162dda1fbc3f70d1e298e08b8cea87ef045c67587950f1e1a2c51e8a4119a20fdc7c8865d14bf10e45794a418dce339a51eca63197527661f883cf13b10fde2fd85e90966180c02288110b5614cc08b87950f221e145988cd1197a340c7ba83f715f21604328881506e621243b349ab904a20fc3b349858c02181c1f5901d147d204608b8f81102233fc7c0868b0d1e24de67d86e719f9181e1db83b30c0d20461f887b108720f3c4084931888207b42148a4110d2328a408c117102222ce66984411951204645984410d161a3c4088ca491671a2c3478ccf10231b9c475411999a61a3c34581188c0f41641f541199356334208bc607008a045c38481190f63109c6614351800e0faa0bcc8b31815046654381170c5a181c02287090e0e17c42f4856f0f2a287a08bca870c0e011438383f10f2a1e4c3c8878f0f0a17c42f483ad074a24dc59085330ade2c5c49985ab14e22acc080862f0c6210e4262857f079e28f435e83511262046408b898502f21b8c348833d102207da1a8c17b06a200ec7e941798f0a17ec2fb85e902f20dd440a87e9109241f47d381650c86015c25b85190f622a5c7e88a5e947b1e543c885e9008a1e4c59085f711d61afc28d8b0c9453058c3cf85e0937b1c243858f810f2a1e3c4de847d1efe07c451e8cf68c0f330c1f886070c0628a454f8a870c0619a4314872d15721c2462e8707075a0e9482287070be217a42b78b1a95731c1c2f885e9075a0e9462e868d067a15bc55c4c5d98f23d846804a9f950e))))) (q (q (q (ReplayFast.packedGroup 6 0x8245c38f5d0dd64084128416784ae31247c08c57074a0edc0d68cc307ce092c5d18167091226c43b243e784ae330c7c08c5707ce111c5b982c71eb90f9e12b8c491986109424385f684af40847c090550f2a1e4c30d83f10c3a0b1c66183e704ae244c1fb88d1040a339444f43f784ae3e0466189130f2a1e4c30d83f120aa0f9c30e81b907ed095e3ca87930c360fc482a83e71f0218740dc825719ee0fde5348c3684af330c3ca87930c360fc41f38f8104ae0f6c65a4257a0d60ef482a81ad0f221e3c2128429088e10f42a68257061224cc3948a41143607b212bc1f103de095c54b82050ff50f9e66181ad0fce31dc1f2c48707b50b1e6618f810f2a1e4c1db83b3075a0e94000869b09020f940d681190fce31d46208c71000a187439b836d174a06a4244816713b20b1a1f2c4810f2a1e4c00483f713960f9c1f2861b18aa0324810881887ef12040048007174617ec1db80a70bd20e940ba87950f260ecc1718c5f0baa0f9c1f2861b0c0e315406483f711a6267c36088a88bab12040048c5f07660e9417180071746330c3ca87930baa18743c283e30d8a12342fbd02118b51756240800918be0ecc1d282e3000e2e8c66187950f1e0edc0f187370d8a42bc246866318b512066618f810f2a1e4c3c785fb0be2067c240861d0c361754003815f07c60f941b690af08e2272c33185f7177e33f468188eb044e123452245f787660e940cf89cb05c61e543c786630bd205d436287d1125e2fcc5dc82cd0fe62a0a2eac7950f26120430e81b9033e1a6c0d68bdb1ebe2b1463d44818d3612040d6811918e112060cf8cc30bf617dc2f483b707660e940038fab02ea029c0f185d507e20f8c1f289cb05c612043028b9916722efc0e082cd1276268c07088ce8c0b0ecc1d2819f13960b8c3028a0b103e07048238b60903f24fc4dc805b10ed18161d983a5033e0b8c2fb8fab0c0a207c59e8bf703821b0c308481f859a03ac0718b610382230a302c7950f261fcc53c89a10c0a29ea3f9c9f50f26123444d86bf2042340a240c3b3074a067c4e582e30bd205d43c983b7075a2ecc2408cf30d8a0b344fa88990d7e226a2eaccd5033e17544e583e7076e0ecc0f187f290330fdc1db83b303c6001c2f483a502ea3f444888997176a2ee402f893c8fe71e543c7865d1222338a2eac5f70bd2146c1db83b3033e078c00385e9074a05d42fd83ad07d212dc3f9848119e61754166821503491fce1d983a5033e0b8c06489ad141a267c5fb8b6101d6070449e478598aa283462f47658f2a1e44528873d884a189c52646eb823232cc6618bb3091217ec2fb841d0bd212d40b38cef0fe62fbc1e78b488d373e042fd85e90d361bac3c28009023212d439e819920aa06a45d98ced02ce2674677822515391cf63c2800902321bac34d87950f2617dc2f4873d0c3a06ac0d4851902ce17ec2f484b50f261e3c3718765125e24d23c2c6eb0d36079c3ca87930f1e0edc1d983a504961e142838819103e187439e811913960b8c3b287d1141a0dcc1f186628ecb3e043b2481f876e0ecc0ed48198f0a141c0f386eb076e0e94125869b00023e043ca878f0bf617c41d98199103e272c05381e305c6057c39b84710cc601441b987d111291e1643a86eb0d361e1408c88188f0b079c1db83a504961e543c78785103223341b9866307ce3f244d648cd932e0f944cc437383ce331c1b9487583ce1bac1db83a504961a6c0008cc31f021e543c9878f0bf617c41d98199103e029c0f1861b02be1cdc1f284710cc601444bd88e7112e087c523481f80161bae34d87950f2617dc2f48005000e046440c8199033a06e45f186eb0c360fc428c89cb10ea0f741d983a513960b8c40f8f810f2232d45108629150121d662f8bf70346269415189c690331e543c983b70766298439e46eb87660e94002850713960b8c0038cc30bf617a40cc8be30dd621d446684b31032296410f892f18bd233637585d4912b3e0467e8209171d21d63ca878f0fa232f47c9847d0cc63dd2375c005074a079c1db88748d37079c1db83a50dd6001434d8875849a01f4810469b8dd6001c3ca869b033200140dc878f0cbe17ec2f484b3113e275a375c69b0332079c0008cc31f021e543c785fb0be20edc1d988950012407405381e302be1cdc2388663113e01445dc89b111c2274a34dc1e70f2a1e4c34d86eb112a2e7c004901d0f0a308459f861d043a30cc0e0898a8dd71e543c983b707660014003811903b61874619469b8f2a1e4c3c885fb0bee0edc1d983ad074a21d4002800702323eac0ed861d083a1bac2408b55131e26544c988cd01de2d245e8869b07a213e4678487583ce1e543c985fb0bee17a41db83b3074a2254004901d0f0a3eac0ba80a70c3a1bac466893910ea262c02c80d9173122560f385fb0bd212d481085fb0bd212d40008cc31f020edc1d2896904a22ee44ce836d112a27665f7805093971e4c3c783b3074a401c37149b79eba415a4d9caaf020a24b24d7c02b024d266e80f8c1692f70edc1d983ad074a25ec2238b79088225ee7c08ca108862e224b4c5fb0bd20edc1d284b704a2227a34dc69b032125763c9879115c218a45074959888610924a8c02703ed250e7ae8b8692633f54406491187d63f4451f48d19852121c61248b3801206d243dc7950f261e4456e89b70c0a) (ReplayFast.packedGroup 6 0x33822fbc3850dc21dfa2f8c459086517a62f48037007622122f4c9050072218a2eac2730151161e0e086108a3f1a2c3aa44818282033a21ec54b0e090f9e23683ce877700840fb837b03f10ede33a83b3071219721d9c6750cc10eb606b80d105fe3eaa1d2c46f06db19d431e41d583aa0b4c0da4045808a3d3a1a2c04517850d0e02287a8863301142c341ad808a3f8a0c6c0451ff1057e02285fe812b01141dd407586860e741a24045808a0db403a8095035a1e543c8878f190a057c32f821503e20c2418c87290ada304a0afc045074a32c4347868b19ce33a40c68cd50dce057c30583fb16a50e9603a804506da1a2c6738f8119b606b43478ce9031a335437383e719c6057c30583f1130a29742518fe9044a2ec20c6c7930f2a18740dc836d035a3e040228cdb0d16339c04a868f19d232140c68c3120aa314c4c481a2831b08140c6436d812a0edc1d983ad074a0db47c4904886db01145618074835b271404ac693008b01d4022843d0baa06b47c080750f2a1e3c022865f2072025482a902109520db47eb906b0902147c538802d216117563ca878f008a2c2c32f4095890233ac18d8075008a408423e8fd7012a321c63f83db07f62d1a04ac68d19ce01d40228fd70d221a345438ceb090224cc18487950f1e197c10a90210f261e44396809519aa175451e8b21163607b4315842b12b917560228691204211f452483de89031e543c780450cbe08540f88075008a10f67eb882a885b10e423e8432808b01146758f81035a01d43ca8791076e0eb41d28c6f19b6338c21686890d22339c19e8c850e5a0c6c5358ab30a9a191c322815f11da28e466a825109462ac2022c095008a33ac7c081ad0f1e0eb41d28c6f19b618a43968ce70d1a0cf4642831b13fd057e7c0815f19b506b603a87950f2617c42f483b707660e940d6802f07ce10f43ea86910902094c55d857314fe3f8430d81e319aa10b4469448180ea00bc7b281ac887b01d40178fb5035910b671a8ce2883326cc4c043f7820e24721f3cfd700e90dce23e83da80eb01d45f5430b8b720dd47ff42dd924625cc0828a90858f23bc4a7810d1291095e02d8424849b0ce40fc421b815604c2107c13302f323f484087c080eb02cc03a8f8519d5057e3348ce2819318445ec86ca80eb032403a815f193a330c06487950f26186c1f889a7150d059e17985370dea19c408cd04d1059032608c80c918de0b1c0ae4119998604647c083b707660eb41d28cdb1ee62e1208ccf810bf617c423b8cc30f2a1e441db83b3075a0e9466a8cdb170a111c56f870915ba19a4212837319c5032666a8cc30232079c2a689330ab6032438382c7076e0ecc0bc81f103de0854107816710b606e430781e503c606740db8289057a09f410d862b1ea2413c1408c8a84373e044cd420f99aa04647c085fb0be211dc10783b70152079c1d68a71033a0f4c10d86f7019a053210dc1e7075a3e04538819d0bf617c423b89330e0e0e94384821b05060cf210dcf810f2a1e444518ab300720b745c4420f83ce0edc1d689330a9a1c1c3c9879107660e9456f88b70e120cf443d8ae1142207940ce869104fe22543608a7482f304646618f810f2a1e442fd85f108e205e44bd8adf0e12284456e84250c8a413c47341798bf617c47c0847103ce04642a689331986156c38382c702ce22dc80f8179182d059e163816682331c1c2f885e90ade04643d84167875a0e9480f834082333e044da811919aa330c7c0816706120c6c58d8c890d1a1a4449b4167937a1c5208cccc3058e0edc1d983ad074a111c5c28077076e0ecc1d683a5063e407c824407783de18b438a40758f2a1e3c0d6811900ea067c03b8c7102ce085410741678232059c03b8cf5035a01d40cf8cc30bf617a41db83a5043612cc1268c9313f1086e6618119035a01dc638816719ea086c12b904e80ef01d40cf81ad0f2a1e3c1db83a500ee093418583e680ef17c40b385e9043601dc2ba8075035a28b42fd819f19860fdc32184b3083210b43488cbf0c8621a481388ab1ee90fde2f881670bd2086c03b8575035a28b43ca8cc31f021e443c783e708fa198c41a8cf71a0a31dc40e8a6f155e189c21343e79986059c10d8077058e3e0421284291eba1ef2107c65f041d0dce3ca878f061711f432e416782ce086e03a81ad198617ec2f484b52042086c18583730fce33745d24373835a067c1db83a504963e043ca879106e63e4c528873d19690c2e6618ba9133a2ee210dc1ad0bf617a425a81191986324c1f341679f0e01de01282c7000501d60d685fb0bd20edc1d983ad074a059c25984b500ea41941858c4080eb01d421e87930f2a0fdc30e81b918c241540c78c3e80eb17ec2f48167096a12cc38390650bf617a40b384b5035a0b1c6618f81076e0ecc1d683a5188226dc7ae800300ea01dc012821a8617330c7c08c570c860b1c347830b18bd10f61fb85fb0bd2059c25a81ad058e3e041db83b3075a0e9421e8c411eba225a21ec1ad1f0241547ae8a7087ef059c08c8c6318a9095e7c08ced058e330c223894282cf04640b3825718a90f9e6778f8119da31c41db83a517660944112876484af0f9c12b8f81023233b466187950f22286450b862708490f9e08c8cb319861e543c78c930912198c1238bb284af3e0408c8ced035a31c416383b7074a)) (q (ReplayFast.packedGroup 6 0x133407a81138256026a084c10902250b3e0068263136e03d2089c1810306043e08788f8820f17ac1d187070e121dfc36787090be60eac38387530302060c16781070226043438688fa820f1c1c2f583a30efe1af43c0818703060fdc187831d071e041c43084cf0986246432a8914863b0c7429b82f30be60eac383875307261e242ac8553030e05dc0c185fd076a24c440a8601105e3fbc37987310fda0e44083886104ce24621c8c187030221b41338962861f17cc1d587070ea60e4c18e85eb07461e04321877f0d7a0e4418743f78302060c4b2810712350e4e0c0818307ed0e460c38183071e041c1b888611216133c32b8918871f061c0c0886d099e130c4b1865512bd0c760c08183030a22ec08388c4861f0e441c783930ab2154c0c08177030617f41da853712622054300882f10423fbc379872d0cde258c0838918859f1c1c2f583a30e121e04321877f0d7a17cc1d58753030e06040bb85fd076a06141678fef0fba0c3c4b088a1155e237c5568aab0f120d54179853704ce133c18e9063206629540ab8153062f23f409580f0861f061c0c08177061e0c5c464810512fe2604439872f12f91f760c381770306061448b892d1256219c4608929061e0c5c397c78905e614dc13384cf14aa0c7641888230de61cb433742cf8e0e17ac1d187090efe1af43c085f307561d4c0c081830c02292418e830f062e1cbc1678733925604144bf42cf91921af40c3817703061e2c17985370dea209441688310fba413452a87331262293408285b70b6605544338925124e0b3c12d865b0dc22422526c643030e0604439852104b625f432b89528e67190c0c381810e6604144398521098625f432a89748e67190c0c3818310ce148426189290caa2492397c5f307561c1c3a981810306292c496872f0e661a2467c4a4b820a163c4c048c98302060c0c288c9020a2302498c78b05e614dc49886f49493190c0c3818102ee060c0c2896111422abc48b88df155a1e242c782f30a6e1bd4416882f209a14845558655153216dc2618814948f17f41da86151fdd1c260c08183100217cc1d587070ea6259c384818112c2060c081891692cf06040c1870f0e161062384c18103061c241fbc3f712cd29164ca815e948302b46fe493b942e24ea51fc3f307b928f617f80cb0d3128ee11c81b2947308943284a338d161dfa517c5c702e128b629385af0bc1288e2a284fa944313bc27a815e9437116421a4a19848207ea50bc3ed09a60fba508c43509a210da507c19d08da1ae631e86b90c7d283619a88ce9417139406b49ff866a160211ec5cd0efd08b611e822d012927e620683d093eb17c42de843493e7103c30f49d983a2187a4ebc20b031d272e3b6865c938f08ec3304083830e060400384a30105271616181a4937b1cb431a49b98262058c83e87ba936f3d5c41449b586ce0e6a061c3c5018606424d8c0c1078926b617c81b4926b135c49a49a785fa0bd40da49a586be18fa4d1c4e713430ffc1e240898546066a043c087000202224cfc11f133b165c0a646ab8c3a187c2a383010d561c0434882b88a43099c26786708a3b14842f2851c933713242c2880c93330bdc13481a703c5265e2e68174932b150429c83ec9327178c2f784b6931f165c2b9498b88b218f24c4c029094610ca476c3e111da0f3c2cc83d0930b21dc2a886848d0f1a1c2a88fee92f7002444a83ef0a76107a4b4c26d0e6e21dc44a495d800a2c524a4c4a90865250e26b85bd097124fe26d86e8927b1184028493b883e0fb249bc937127612342488ee092773bcc2448ee6927308dc04a49379b9e37142438dc691470744180819a877707dc0fc83bb114524762cf891c926b09ac03980a48e4f16fc393877e92670e241bf8516925f151c2a183d09247147c39448ab805e225c0ce819903f20d5c455491d8ea60d6c0fc49138b920e161c2877e92230dfc3bf49058cba19941368fee91db0c642e183d10a72057a475c3d3086a0f3c2a085bd0b22134c0af48e790c629fc470c3eb07de1fee2dd87fa91a7137405448d188860f0a451c199112e228c0ce48cf805607e2466cf6f0e71230e10a81f6916f00040fc81f7115306640ce889706ae22a2451c357114522ae2c081f711530dec451c2690129227e2d0814c913716740a6489987fe0f0a44bc19905fa067244ac00907d521ee047801890ef137c3424875800a091c0db48698b32057a240c2af09011bde00483ee84a70ea41ce81f503f2009c0ce819904a60d7c0e886f690c700bc219447989a212da23ac4790bde11d242dc5c90f0120d61fa83c2905703bc00d481f845609c440ec1b3000207da40cc23b03ed1fee29d83428fe708ec51d47ef8b2611ca3f3c457081a057a3eac02f03ed1f461c185c702e91ef624684288d8b08ec3d886c50f530df40ba46c584761ec436281fb07061ea23d8c5cb0b9a19923d4c02b02e51e562ad87168f27139c1e2479189be10723c7c18103060cd408f4785830606145e446b986be18dc35c83d28ecb18ec31e835f0e7b167c3a8473789aa196413686848def18fc31d86eb89b61a12362c23b03f600040db46c387ba1b0c0d1469b8152028c13589508c4f1b644e6460b8a7a1c0a303c5390a35181618287ee8bff163c7e68fa51f9e1cec099831f042117de2e285f68bf7022404285c70706) (q (ReplayFast.packedGroup 6 0x1e2c14845d589a20aea04bc267012d0c1622c89f4822b0c1408a41078a6e041a0f0c0051475077e0f083af03bd163e011893c85f30be407d45798b76181a2bbc20903d9154e19a89ae81fb061407e44c9870628ba249c0271431020e0148082847b0e2c11e444f8716265a21ec02b0f1d1066183843c87ef14f4313439389c61752126c02b04990d561bf872686931b0c308431d836a06dc0e781cd12710c4e0178434861f19d430e42dd8562065a15dc4d3079d097e191822c812f133c04b890706a908462bc85e30aed05de28683dc82a714cc30186f4825716543a841158a86204a089c35b0e421d42088c25d0ce1042e1348381034e092a083c2f30de9040e0a98103022a040c0a9810b02a6041c081410f8e1e163a083c1810306044447841038306040c48b81530302043a081c15302062324082812b04be044c0c0818306d620041b3895306ca256c189818710e60d24083862502ee18a416384cf006a08443ec8fcf1202206c04d8673001a18044cc894082ef17ac1d1817684bf061c0c0815302060414439810703061e343c48629130218dc4b98055006e2ca20bbc657072104ae0c3818102a6040c08288730306097c16341138302054c0818105069223240bb8183075617cc08985d30bb214ac29885370a6a25e44bb855312d61b5c379880114aa0c7438389670d661d42089c18102a6040c08288c9020e18940c1811305d20bcc176895b0aa625541c9880102561064525872912ce1e6c41d8833107e0aec2d889790db218141fb86288577061c0c08153020604144398177102a133c3b386290d7a1812095c5f9075617cc3d286b50d1e1d42089c1870302054c081810510e60d2446481070c4a17e40bb81830bfa1eb452a8feb07361fe4826883d1f4a0c3c4b584c9022617fc09587ed149616342c482dd12ee18dc1e48629083e1804366412b82a6040c0828181128225ac0c388730692041c31285fd076a1744249866f0c52185c34282bb08321cec09586550cae1fdc4ba42bb830e06040a98103020a21cc46481070c4a060c31b82c712e600d415d89b1089d124e02b818102a6040c08285eb030617f41d18643092625d425c83e112f216c41c888008bff05dc08183491fd613243d69081030e06040a9810510e6060c04b8035058d13260c3818102a6040c08288730692041c31281830992133c16e86290c6e106416380350bfd1bb632c84b68207054c0c0810312c11b3613384cf11251ade2678adb155118a60c08183125204144be46058302060c0a985eb07461dfc40085f907621c0c4648107030e19d430a86130c5218140068013114d18a60c0818311fe04144a0460596c62d7c3ac8b588aa7054c2a98aac8833054c0c081830831163e1b587668aa706040c187328a3f12e4218438f804610d2064c6e701910dd6101819286e319d432f436f895210da1aac2670cdd0d3629b8c9e862f1d64366430b8046118421a42cf81be26e20adc00f13ed054e0c081830246054a0acc2f1059d055e37c861a82ab0bcc29b900c820f06040c18123020e054e1d183ab07620ed4824412b82561c34385898282571bb44b04109817204c2083c109022a041a084c1070302060c084810b11e1042608881078302060c084896102562aac083837506e220041c78a34820f060c0848917030225842fe83b502562aac341815313660d542c78643030a237c1858aad0a6e0bcc2a981871142041c0bb8155100216e43b488491096205452a84c304b62a6432c8a3482ab17f41da8683030e22840c0896102ee0e3c32a8a351532096c2db84c30fd9054e1d585f302a504ae0c2810911be0c2c55685530306245c0c388a1030225840bb83ab0be604ac4d981538a3e1d4a095c2670a6e0bcc1aa812b02b605640aa839b1202422c18b412b86aa163c26782670a6e0bcc3f685e102ae054c83188fd02560a42185c5530212061446f8183122e061c450818112c2041c2fc83b102ee0eac2f9834d06de0bc417482ed135229b45338a4707262aac40084cf0b7218a43aa87010c0a26cc35e8a8f0b1e14d41854629830a237c0c18917030225840bb86970d6e1ad455089b30b1214c44664553821206044b0810703060eac2f987891666147c4d9436f82120dbc1a68709030a237c0c18917030e22840c08961020e17e41d88177075617cc1cd8feb21160c3c7e68a8f0aa626a400687d715421cbc3aa87051366184c2c7879b155618a44fd455382120dbc1a68709030e22840838a470e62133c555436f830225840c1837506de20041c98a6c869b060c0848917030225841d585f3069a0d54533855313651cc60c288df0306245c0c388a1030225842fc817707363fac8458fcd061e2a3c302872f1542162429880c10fda0554078430fa116240429a830e8e5f1a5c35989b30b1e1ce2384c1871142098c13389a9148e2aaa379c5f903020bc4176894112aa1adc302431d8bf20ec40c0884b107a1d9c35e87010d2e1acc18e46d78bf217ac1d883a30daa1566519870082270bc4131800d07360b3c48081128aa71ad43aa43f78302060c08283931002061c43984cf069217e41d881770f4a1c0c4e68a4b13021ca430086971a0e1ce441c883b209a20543b08520872717e42f583a30dae28cc4e643918f061a3c3c0438f8bfa0ed432b8682863b1ce44c0430f801e) (ReplayFast.packedGroup 6 0x17ac0c081830be6048408f83390add2cc60178003033e002a597c0b117cd258659485f9030617cc0c2868d05062582595c21d034129e60048a7896532f9c0558bcc964317e42f58181075617f41d18103008a0cea58fc5f90bd606041d585fd0be60e8c349856f020601141a04b1b962e2e544fc815e962f13c427b815e962b166427f4b0d839e0a6c0cd4aff8b86146a57ccaf3036e0e1c04a4af78a8e2732579c1b504d206da576c009046606cc138866095c309bc0544adf8a72166c0af4add86be1d4256dc5b50f0e099c3228fc68e3b1c743bf44fd879e13f223ac4d108e611d42cf863a90173c5c791855b1cd515fe211857f0fd6202c2af449587ae125256cc6450ce232343b445a189ba16841d480a48c83190466b45a180961682569c5bf0add2b3e1c0837903f50b6e7ee82da829b0d740a648c583823d7a17ac2f5118908c60028230959b19e43b2423184622e6a562c1d103352b0e27280d48297033c06a859d02952b062c885bf02bd2afe11981d3036108fe6dd8de10ab637ba117c23f045d2af67348f150ab63c2240fc81f0cbd2a6e72c8e970ab63a22109ca9b0425291652284b88dd3135432c86e88d6f164435b84fe957738042738eba95733fb42b94ab38a3a146c29d83ea92cb3aa43968ea6903b073440e4085810225940424ab18b3a05222d0c5a102952076115881c818706ec061801a955f0e041368094955b12ac5d64aab8b361d42554c5910a7216ec0af4aa18886109a54fc4df0c712a761be833c95330cf41be8120952f170c25b486987a20f3c29c88688aa310442a8861a952b116c1e74a91843a089475c4a8f8416064a461c1bb11860682544c2b303352a1e251890893ef04dc47d41f3804a07ca47fc01f11fd265e01689f68d6b05fc35a40fd8bea03f24afc02d132d2426016895e864f00ac19348ff921215a447f46d78a921b5a542c41306852a0e09b811e95030bfc15b490991fe158c484422f845e025253dc2710d0d29e625083ea94eb0ffc0e3887a94e312841f74a6f88fa0eca1ddc02107750cbe01484a3000e0cba4bac02912e9194632884ac8e7f1cfc31f41af842a06ba536c6750c35299e39f863a895b0f6c25681a094c710dc391865c92b70fcc4ad4a618d961f4e1f887d294bb1aa431d4a5589b6295252cc62114ab09c43414a5189520eca193c32703f1293621c863e9497135c524c26f014d291e2e2877c947719d430f44ad837212b251ac4610c7d28ce10e8de8945f104c31046518cce19422fdc5fb0cea26e2516cbbb1f66025207cc0b901de03e250cc22503e127de24b849f02be11742b184348e4f0e8c2f983ab067e1c9a4c4c76503390cbe1f5832f07dd1c2e10f8c4c828b23840a2878f01a50cbe04184a30e16262209ec13d00a507ce04a822d065e07ca4fac4d912f50eee47883ba937312bc1238660936f0fc47e1485b8712196c42d41dd8dce07724d9c4e71c050ad647089a7056926c62468f1c935f15b418549a98a2a266e25583ee932f15b421a4993891a19422b0c8ff0ace15844844941843e41022fdca4f095e091c43a895d128217ea4c1c21508fa019247fc43711fe10d24c0c381049525d6041897492ff3ee4177497d886e10cc215c42b112a1fec37b4979882625de28983ec92eb262425188950e161bda4b9c5e502e925ae1208fb092cf08240f7460989ce18224b2c5cb02e1258e0de8bec80ef0c7c03b496189f6034a4afc56d086d256e1ed842d11d12556461904092a70b0c12a494184de24f20cac2a9032924f60d981b705ee079234ec1c70d3924e61fa83da92630fd43c9492d89ce3cf2495c3f51abd24a60de81c71a7d249e16881b6924b08ec0db404d809a01442d081489237141c37b491987e211f444a491787e2141c08b4915812e183a485c13701a12426011872f02be125c2194901886e10cc2dd85930ae523fe24f872e91f701345e5805291f30adc1ae80d091e3060c0c3804c91d708cc0d848c986ba23241d4835d014e0132470c3570b01072e1fa81ca91bf36ac237c0ab1b65050e237814300a5236e23e86f6919b11c402948c980a6137402648c586f20252397c4550e5d23061fa83dc917706dc5e781b2914f0de41bd860c9143085458f8190912717bc4c9897a90db156c2134867803e0492282c5e30bca1412430c5ef0bea141207cc0f911b521061c38174907b126c33b866084d709ac053483b972e20e60558b92906708540d847338e6620c66d880b11b7119ee05980af1b51188e33d84d90c45208e2ca874c90370c242c0481387e2045a3fbc0b31b911a961848a8a8c1306441e286090d491f9e6e487dd816636ca3ecc23b03651f5e250843711c210ca3dcc7590d911eb618f8f528f4b0fd41e2479b843e370a3c7c5910b3210d207ec4110cf603f47d583070c45140e10a8fb08a03140c2f685008d3b064434e86108f13372c0598db48ec30f5c2144755842a410239dc31b15251ce618d81ee8e6702d46dd4731842a1992397c45f02bd1c9e2b981028e171fec21b47099b761be60588db28de736ac2738dea8db33eac7d686d78a7e0fa2366c26d04951ade2f28572869b05f41a646b58f1a1ada0aac17d02a905660bf8158808b007c022467382fa1ee2337c5ab108118a60be89308c4f12fc516460782fe266a302c40b0fcd17fe47584328523)))) (q (q (ReplayFast.packedGroup 6 0x214c07a908b1eae20bc40685a7140a287c30181530a1219ca429c78b0dca141c29185e50bea21440198ad7130e16cc2d7894f10ae285403880a690a305f4054885110a6215c2c185a710b61e2c3f58fa510ba02fc4ef800f10fd217614880e1026204040b882c690b72824007888e90af2814007888a90a7214c50384cf1109214e00784cb11192146501800f1111213e17f80f6909b1bdc50b85bd02bd20ee09083590679193e347885b0dc5168e334864e8293168c1b08148907313443fdc415079d1f6e1d382fd029508be26984df139500d601a822e8faf00d443447ab806a2c5a3c2c03515bd1cbe01a8aae8e4f00d458d4605806a2b022ffc03515510bd601a82f48bfb00d452245f9806a2be22f9c035150917ae01a88fe8bd300d45164561806a265a0f9c03503e510ae01a842a8a3300d44be443d806a158220dc0350e5d0ed601a87d6876300d4510431d806a0c7212fc03504bd08b601a822c875700d43fd43a3806a23b21b7c035116d0d1601a88a8868700d44554341806a181219cc03511cd0cde01a85fe863300d41a242d7806a0d0a0d6c0350631061e01a81ac830b00d480a415f806a057a04ac0350129060601a81830ec63e7c00081808307102c22883ce83032aa421b410388b200042f88fe1079d037e22c83d281b300a41b74083892228e4333863c807700a418240358306061c16b8fdb167e2f9c05582d7006a00ac5c18183030a2ca44908c6d168e033a01acb8300760b5c01a8be70302060c0c280ab0242047c59f833516520cdc49080cf08b2040c573403b970600ec2fc85eb030e06040c185190106036406f897111ee00dc43840d9830e06040c181850681020e0c3818501b2020c42b8183030a22fc01b88e281b303645f3403b87aa00ea06fc0dd17cd020e0738be6807732bc1d182d7067200b45f38083175e0eac5a8803b011e03bc39382d717ce061c0c08183030a408c4328c6d179a2484067820304fe220406f886a875700d40c18187143a2e0a01dc083175e023c0c18185030e213401a8c6d10a2082401d8cd908b2214a1d1c2d717ce10f459e433985ae0ce41d182d7004a000c0038cae8747255c16b8be7030e06040c181851fb631b45d78b8316a2023c59f89210406214406c886a84af121c52d41038406082c6394035806a06040c182d7005a2cfc811896110c90166089863a806b17cc2fe803508e623c40c18021030e3f6c58f4035806a326201cc1b917d900d602c803512be0b5a01ac96f17ce00e408180d90069040e59480590886112c664873f167500e601c8256806b060c0c288bd030e061446b803510a500e60c38181030600e4479803510dd00e60c38181030600ec01c885c80b32cbc08187ab0206016459f83a3087a2db401088f08747061c0c18b2116e9040e08182d7965e303a081cb3f00b2106c21e8c6b05ae110c081854d00b2106c59f843d00662802081c43d17ce0ec40c183ab076a0e8c0c28103015623743ed8bc68837016459f841b087a31b2285c0291291106e02c85eb0be62cbc5fe857306250d06463884f006e22e216bcb3f00b2319421e8b3284af061c0c08183129623bc01b886a80b332640f38b3f12de0b5c1a0805904ae2eac80d85f90bfa001c655841b16922d3212bc1e70682110c12b850b114a1534550450b84062f9c5ce87851071095e5f38181030a235c06c894a80b30b5c4b789d30bd617f402b81f1042a087402c84b504ae17e42fe8c4b001206cc0dc8bed184e13045a68cc5083e0ffc2f442578302060c221825685af274c0f88215168225bc16b8059175d0b5e4b785f90bfa0b5c2508caf08362d245a842d7842a2d044b78b3f0bd617f41d1878109722d3c112821f17822e8430682d7177a1d6441d818703062e74285820314252d3e10a8bb7043a3164306800903660b5c0dc8b590bf217ac047801907e2146c08b4b4192de274c2fc8187030217f4014808303e2085404380810952001420d8b41043e2d645a48cb69683311c5a08b4987ea17a25a3c20315cd25be0c3818300aa2e0a3d5c7ab1705095e5a3896f04ae2d1e5f381870302061443780d910a528066328b75154231aa4e9c30910c9255e0558be690cb040c2f58181030617cc2b988650add23765f38181030a274c4ab80d911b9274e5f38181030a039406d88c68f57061c0c187aa92df23cc01a894a8e4f06040c1802d0e4e0482490cc2d0f0a2f32486c1bb032122960c08183168d201610e880490fb081431a4805811e080c43e405f8406162a02cc1870302060c02f880500b2274c01a890c80b3016402e896e8e4f15b439345e9830e060c2f48921114a00d45004b3988b20f3a19cc02b067123d62a68120910f103c1e847278e4e06040c183ab07462ce419e8865805a047a393c5eb0e4d217e22382091379017e0c3818110ca221c42f803b10d6017c43e485f830e06040c1885f00be2172443c181030600e402d803711dd2196432803711e921960c38183110e00ec4324b47804a04825a2c48d168708944e7490f83a206c22c3c6e70b0d23d60c08183121e016447a43418bd60eac2f983a306812cfe5f38b3d8166320a1a0c3410aea040a41dc78510752ce62f583ab0be60e8c19e856f02050cde2f585f30ae20cdc2b74b21809e007c58fc5eb0be62c7c2b88b209667300c0588bde8673) (ReplayFast.packedGroup 6 0x148c2a3853b0a92058c4f689e711aa0bcc0498057001a1e8c07a8033006e1ed44f09081099e27ac31b8fef082e11ea049c09102621efc7ab840902ea251a048c101117900361af854911aa151c4f682f30f1614ec4f383611206058c29185e502f60d6c4ee83a7068e0ea41ce8057001a024404982cf05af14e409842cf8f7e1f0c7d28f5707361fac20483670b5e08a64a389d100fe278a006c54911aa00344c6854713da0bcc29d89e702c6148c09a87bb0f7e1f041dc8f57210203c447e80e313d6276c30b899903c621dc4e8819f0c860d9c12d8228858f0d841af890302f60d6c4ee834707520b5c46a82cf0a46151c29d816313da279c3c582f30152029c01981350f7e1f0c3e28f570812251c037807113a2278c1b382c70b5e0e6c4f585e104b212f44c689e10c2e18dc7b64539820204140b88946859f0ea416780a885b7041408689470b8227a2167c21b02be16941af82d711aa0d84481835b13ba0e9c1a383a9073a029c00e8f5d000a01a4003805305b6251c55389db020a0da405f82ce89870da40b242d7874e3eb210dc36106be0e9c1d485ed0b3e166c10d80a9014e0074029421b92062784079805510fe00dc7d680d31aed03ce05c80fb017d0316023835f025e03144f1835b13ba0da41b08903020a0d1c3e487cf1f4a21240998131118e03cc4ef816302be167c2cd89e113ca00dc45c887e82c715042a480be81e70d1c023835b06be27741b08903020a1f247d2813300661e7c09780c513c61e2c0bd83a90a66178426684c5099621fc4f089eb014a167c31b8683095211da023c35f025e03144f1835b13ba0da41b08903020a0ea42bd85d90b1216342c189e513c227a42de85ff02be279c2a2854111aa277c07082f302c61f2c7ab80f3001e21fc05480a7008e412a097c35b06be27741b48361120604141ce85e70bea04bc2c6858313c227a416b84dd09b613444ef887f13d6278c301805b02ca1f3482685210c8619144f8871b0f0104be25d835b06be27741b08903020a1e2c0bd83a7068e04bc3e4907d1f4a1fa409885290a6e02e40d6c4c313cd04be25d85ef13ba0da4082878b02f605940978fa50fd614cc29489df13ce06b427089e300b621fa097c9dd06d204140b18347043503ae4ee81050f1605ec1a389e50a5e1fac7d28131017222dc05f40c586b60d7c4ee836906c2240c08283a901d603143dd907d025d0be63878769091a157a075c35f05f2279c1b089030b1203ac29c89e4818b0d7c17c89e706b627741b08903020a0e9c1a381310172031446bc0c7017d03161af82f913ce1e2c1d385ff0f0a27a42e289f1018a14dc261c0c711a903161ad835f13ba1c3c1b48361120604140bd834707520314284876913c2190c32289eb0c6e1a0a17cc35b06be27741b48361120604143c5817b068e0ea4294812f0f9241f47d282f902661fa401984c30a2302a443f42f987520d7c1b0890306b627740828369025e1f2c4038529073a16242c189e513d203ac2f285450a8223544ef80e107ae144435e86bf13e21c6c3bf40eb86be0d84481858313d215ec075815e825f059402b805b014e21fa062c17b108621247d287cf102a04cc0b284c30066015c06240eb86b60d7c4ee836906c2240c0828347075216ec2df89e713e214a435f88d70ed6210c4248fa50f9e05940b1805700b603ac070887f13b6235405282f9006602e409748d786b60d7c4ee8361120604143c5817b068e0ea4321864513d61a0c34286370c0227842c684bd0fd618a47d288d50213042445b48c78b4a17242de85c313e227a44f3870f0d7e1d9a45fc6b30e0122f6082810d128e27a42e0817291730d1c3e48fa5026600cc1af84e5017e02e41d383a901f617d405448b7874e03da455c4c50fd63e940998033006e0316052887e817f02fc46a80c113c902fe06280bf11b10c1e2a583070e0112562d7849482fb05f429b8814823b17fc2c884db0ae615bc08e84328e3b0f5c07185108ab31b5429e85c50ab119ce1bf871c899f133c33948a989a23f9a079c0e101e5229638f812a911f37045488e98911b0d5c1bd8094911700ac40c48858cea1972441c191078a0a2456148818be2286c0c38b3890e3082457d870d8e1a07ba1f1c3e309a61072437c0010866061c21a486b88b60cda434c4d715c11d5e248822700c51cc638b81f10eae1cc2433c51507dd21966a283f31a8d21761fd83ff1db9126e24d815e90b711b41e94097843a087c04b48579d0a3a4c2738dfc90a726cc7634851815e04c23d0c6430ed114262d484bd0afd0e5e05382ed85da01c4039894485db253403789d4858f09744da415b8a4617942fa817d0a0e056c05f80c113d227744f289df13d6169c08685430f1a178440689ed0f8a40cc7ea87f105e6180c099815300662144079850d080d056e29185f50a120b1c0ad8a1f10ae1e3405380a900662b5c2d985af129e01c450a415b8a4617d40be85a705da261c2f080330f8a02a4247815b11050bb62fa80ed0f1a27f45128a07021a150c009800f01a626444468bc510ce2b82163c52302fa0b1c2d382ed0bc21e341cb89fd021a1e82176c7c52066123c07a82ed13b90b1e29185e502fa27ec4f48a05143e0bb43c687a101ea040408287b520660b1c840862702e6285402b8071111619ce13380988a13148c0be878b05e6)) (q (ReplayFast.packedGroup 6 0x3c1c18d8ec4818b0d7c00689df018227c402d80e10caa278c25f801313da14cc0848361120605ec1d4839d0b361e140af89e70a8a23540628fef0b5e1d0c406877f100e1af436e871d13b503861d4839d0f021d0c34140c58b36195c32a83b30d5a1c643a640c186be004c4f6805b06b627741d4836b01c2057c07f89e10c6e3fbc34186010c8603043c2854513ce23542d886bf1f4e310c08340c187520d7c07f89e10c6e1a0c3218fef0c02016c070815f01820d6c4ee836b001a277c00989ed0a660e9c1ce80c513ce16c435f8fa7108a3f5437a86f105d61a5c4ed874d0d260b7a062c35f13ca18dc1ad89dd06d60d8448183a7068e0e7429f88d5017e04d436089db02b2251c08285b9018a1ecc0b2800f00ae058e3db887e82b31f4403882e3000a2aca09ac36b020e2094413883f1f4a1dac247813513c627a401988a881ff016c070815f01820d7c00989ed001a277c1b08903068e10e407f85b90b6a16c44a389e313ce1e1429f89e511aa02fc06983bf00e2276c36083cb1c2101c63e884c900e2040443f800f0f6503fe1af800d13be131402d80e102be0d6c4ee836b002627b4299810906c2240c0bd83470bc21fa43e2883f01fe190c7d386bf0d82279c4ed87850a7e03ac05f89470262040426440ff82b20d841af890302f6016c084800d13be004c4f68533098a1fa441f843901c2057c1ad89dd06d60ea434186850c4a18040b18fa70d7e03fa0b1c35b06be27743838361120605ec02d8109001a277c29984c5101e1fe440687f107520d1c07a84390eb218a40b188d513ce15144f283bf08061d84226415986c20d7c481817b00b6042400689df002627b429984c50fd220fc21c80e102be0d6c4ee836b07521d9c3b486bf0c86279c34187850a7e1d0c4f280bf01a60f2c1df8e1281eb13140bd810d0e1e14242d588ab13c6178402b87c50f3e130c0998947006e01c443f40e186b60d7c4ee836b001a277c00989ed0a66016c0848361120605ec1d4859f0e9616544f0868313d21314321870f0b562ffa060c35f001a277c00989ed0a66016c1b0890302f60d6c4ee86bd0182057c2cf859b0b2a03d2060c013001a03040ac868901c1056606086010bda1af41ad835f13ba0dac00689df002627b4299805b02120d84481817b07521a0c31287430c6e2784262815902c6279c2d887e9101e18a441f87f911aa1d9c2a2870f13ca27a41df856f084211320b1c35f001a277c4f084c500b60d8448187850a7e27941e588d5017e034c1df86290ebe384a0acc35f001a277c4f084c506b627741b5805b02120d84481817b200216c407fc9e70f0a14fc4f283cb017e034c1df8e0e81c317b4536868f0e9903062f686bd06b60d7c4ee836b001a277c00989ed0a66016c0848361120605ec1d4839d0d0a3fbc32187430c6e278426290010b7216d42d5894713c627a42b784a902e9004e02d810906be00344ef8361120605ec1d383a900263fbc07087470c6e27c438284190dfe278429185430a7a235405f86d3098a279c4ed85b105d2038c07f401386be016c06089f10c2a2634084800d13be0d84481817b06b6277435480130d7a1bec368815f13ce167c2cd85950a4e03d64f089e513d21314337401386b60d7c4ee836b06c2240c1d383470e020c1c291854311aa02fc4f2801305e2056441b887f00660e4a060c39d01ea0302084c35f073a1e343c3878b13d627c44f680c101c203d637d87190efd03861d483a71fde1d1c36786fe81830e740af874501331b3c3bf405b86be00344ef836112060d6c4ee83470752178c2f282db00b6278406080990f0e27c42e681850b7e278c4f48123084610c460440c18bca0d7c1d385350125026626282db0b4a05ec45585e100ae1e7c26189470b8217342e589e913e2278c387857e80b70d7c1ad89dd06c2240c16d85e50b4a178c00689df02f60d1c1d4805b10fe02644a383690182212c07080f50bc212fc26589e313d606142de863713e227a4341870f0f4103d61af835b13ba0d8448182db0bca178c4ef878713e206142df85c513c6048c4f383d707d2301a070c5e50b4a0d6c1af89dd074e14b4299852713ca27b44f388bf0b76171435e89e913e21c3c3b340c1868e0ea43e2879f0266130c01980570149026616d817b0b8217342e585c713d227c44f189e70e1e1e1c1b586270fc21f14428832080b710e41af835b13ba0d8448182db0b4a00344ef817b074e0d1c266821b01ea04c408488d50a6a030402d89470b9a172c2e389f113c6279c3c383d7101a1fc41e3840480b717942d285e306d2026402d89e3030a170c4f889e70f0e0384514409982ca1f3483e90810fd20e6404c4109868e0d841af890306b6277416d800d13be042407ac4cd13ba240c16d85e50b4a178c0bd87bb0f8a03d441f880902c6251c02d89e3030a170c4f889e70f0e149c2f0421b8bca003c049cfab11a900361b0835f12060d6c4ee83a7068e086c163887f001a057c16d8093026204cc05c8033006e278407d80bf079214143a3847a81272774481815f05b616943dd883f101203d40b1894700b6278c0c285bd0125058e2d285c10b9a172c4f489f113c60dac17c40f58f76202483e89dd12060b6c2d284c3128e17042e6809393d227c4387855c801b0d7c163887f04360d84481835b13ba0d1c1d4839d0bca) (q (ReplayFast.packedGroup 6 0x1ab4009874c80b71ab402d40718a521e3400684bb0bde0d841af890302f60d6c4ee836b0d7e16c40ab90010c0619144ef84d313c5016e333800d0bde18f43a640478cce00342f786b30e3e1d3431e85e70bde004e229856e801b0d7c1b0890306b627741d3800d0af617442ed85890b1a160c4f289e113d2016c4f8836b002627b42a186b302be22fc38285bd0d7a18044f1807113d619147d38847209a19b4312804680e318dc023c68f1045004e1ad835f13ba016c4f8836b06c2240c006858313d216244f285ff13ce16344f085dd0ba215ec1a383a9073a011c35f89470b82057c2a0854511aa01c44f586371eda004c30087071356041a038c2f313be279c35f89dd06d6180c0a98155104a099c12e883f10fe27447d3806f0c8609444678172802718dc009405b86be0d84481800d0b0627a42c689e10b1227941ce85bf0c0a15042a1854513be27b446a805b13d618dc0ac405b85e60e741af83611206160c4f485bf0e361e043bf86bd0c8616244f285db0c06054c416904d0cda1894009c6ad104500361b0835f12060d6c4ee83a7068e0e7400689df00b6042400989eb00e601c44f8809902be1d142cd87490b2a1e0438289e90c8627b430181110182278a04cc35f00e227c400689df002627ac265805b06c2240c1ad834707520e7405f853d0a96279c46a815b0e36026205fc35f0a4601c44f8800d13be004c4f584cb00b604241b0890302f60e744f68603017e20543f4882f1042202406287810efe190c35e8671072a1bd2062c36106be240c1ad89dd0e0e1c6c4f4810d0ab902fe1af807113e2016c1b0835b073a02fc32187810f061c6c4f485a70b5216b44f389e3128e144c25984b902e200a409240bf86be00344ef801313d627b430180bf00e227c402d810906c20d6c1d4839d018a279c29f80d30e3627a42d4813481a71b6c3bf40c586be277c4f6860306c2240c0bd8347073a169c2d785b313d2278c4a3871b047a1e0432d89d104ba403c36e89da817f0d7c03889f1001a277c00989eb0996016c1ce87850a8603fc2a289e713da1c6c46a86030f021dfc32186bd02ce18a412e85af13a2196c4f1407186be004c4f5805b001a277c07a815f00e2150c4f6860301c101c602d80f502be148c039835f001a277c00989eb099604241b0890306b627741a3839d018a27b430180710c4a1d0c07585b113ce14fc46a80bf01a638943ad875f020e046433640eb8c4a05ec1d4839d102a03ac35a882110fe19b440b86430c8a27444f182ed126a2a2c12840c58a4605ec29e854b13ce02fc2d880a58bc21f1416b407386be00344ef801313d6132c02d810906c2240c1ad89dd068e0ea41ce8601018a01cc31287430e961e040af89f10c36150c291817b0a7a152c4f380bf0b6220542f08ad70d6a20843e2803310fe19b440b8131014a191408282ec80e703141af800d13be004c4f584cb00b604241b0890302f60d6c4ee8347073a01cc4f6816313e20dac07a815f0a461bf429e854b0a861d344f380bf0e0e16c440a85e110921f143b481310c8a191c0828229012103d602d810906be00344ef836112060d6c4ee83470752167c2cd859513c227944f4852d01e9058e1ce87810f061d1437d815e80e70314300835f00b60e7403889f10e321e02038c35f001a277c299805b02120d84481835b13ba0d1c1d4807102be167c2ca89e101ea27a2038c35f01c227941ad89dd06d600344ef8533002627ac265805b02120d84481817b068e0ea41ce85ed02ae279c29f88d5017e058c2da85b913c6251c03889db0d820554083826704ba209c43f89d11f4a01cc048813082c70d3456b8267006614420abc5b10d7e2054424882f0ece1bc438386970e9903861af800d13be004c4f584cb00b6166c3c2815f13ce15142d886bf0c522352062c35f001a004c4f5805b021203842ca815f018a148c321860106be277c2658361120605ec1ce86250e8629b433686fb0a7a20843bf89e7102a16c44f840c586be003402d8109002603842ca815f0a46190c4ef89eb09960d84481817b06b627741ce80c513e20dac30d86fd0a7a1d344f387070b622ffa070c0e10c020d7c4f481570223190c1af800d13be004c4f584cb00b604241b0890306b627741d383470752057c2cf859b13c2279429680f513e2196c4e8811110421f0c079848e82af0d6c1af836101c211f43218601001a004c02d8109075203fc09a854b0c3504d629189dd120627a44ef89eb099605ec05f848f0f823e9482687eb0a4204442d6839710fd03fe1af800d13be004c4f584cb00b60d84481835b068e0ea41ce878502690386321860106be00344ef801313d6132c02d810906c2240c1ad89dd068e0ea41ce89e301fe03844f480c10b361e140af813593ce15140ad88d481ff0e743a18885013229b2070c65d018b165438d877f02ae1d32060c9e50a5a132c0bd810d0b5220542f088210f8a09942908133131a21fc0198ae08027016c084835f001a277c1b0890302f60d6c4ee83a7073a004c4f68533018227c407086430cae19540fa89d113c612fc06280ff026a279c0ac89e90b5217843e2848f0172235a0acc5950e361dfc344874c826b12fc2d787e90ffa125402b805d02c503fe1af89e513c6277c1ad89dd073a1d0c31b877f13c20f2c34883bf0db6279c1f483d71dba) (ReplayFast.packedGroup 6 0x40f480d8d2f1c9636cc047848d044a018a099c0b30012042480f8d7907aa190c099827906360c4472b868f1caa1a2c72986e712da2f5436485250b621da42878807108904ce05981ef040609f4715813185120672097c095055e04e47d7411d811e111c6174119816638a208ac3cf07a213443d54111822e043e1f8801a821b225408b84d10745042605980b51c51041613b81908203112c1e340ff91f2035207dc1210f52049207ac01f026e2bac7b387a9024103ce101873881d70ea41d782b681c3242423e8bd681a70f6c21683c2818b0fcc06240c79d0e0a3c78f40c587fe356a060c3fb01320f6a05fc0b31c95027e04f804e814b1cb453582790d4d026e0a380d08133017400c40939f52375a048c0af016637da046c00108b610d203fc447137901ce13882f7012901c60958add06c2035a037c5f50a7a045c25c4067873a0ea4128405b867e01d41bd81f6808f0e243bf40378a42241c267401384e2185c43b4011882e0f42006c35f06c20e9c481800d0bea0044079835f001a00dc43f801113ca137427189eb0f1a135c1ce8347074e0d6c4ee83611206004c2c485e7097617bc0bd80470bc21f14098848f0202041404889e9128e019c2198570808f0d7c006803710fe135c4f184e113be138c4f58361120600444f285890bce12ec0bd835b13ba0e9c1a3839d0b6a16bc2d485b713e2279c4f489470e3615642fb87810efe27b44ed86430d7a0bac301836502a63e8c413825d1f4a2744098806f012100de008800d06be0d84481835b13ba0e9c1a3839d008e016c2eb807113be136426984df13c2278c4f5803705de16d42d785a904ce1f044f889e713d2420438d855911fa17dc4f6805713b60bac048836514a501c61ce8347074e0d841af835b13ba0034008804700b6240c00989e50b1201c404881310f7e3f54401807313d601fc4f184d113c20efc274407f801a179c1af83a7073a16d42d785a90b6e27c44f389e9128e1c6c2ac87d10efe27b44ed86bd05d6054a039c34706c20d7c481801113ca16241ad800d008e0e744ee8071012204c43e087f90f7e200c1d3805b0026135426d89e313c216d42d48037077e27c44f4855709da1c6c3128697104501c61ce8347074e0d841af835b13ba0034008804700b6175c2f384bb0bde240c0bd805700e2278c2da85af0b5227c44f389e90e3615642fb878113da276c32182eb06ca01cc4f584db0cae278428589d1006e15d412d810114a501ce13386031f4501c626884d513c227ac01b817905dd016e481801313ca16242f384bb02f6016c4f5878d0149016e046890313ca162425d84df09b6277c4f08055077e00dc56b83cd16f5011e1d389030bea03ca009c9e50bea174c296852f0a6214944ef89ed11aa279c26c84d309c2137c2ac89e113c621fc4f589f106d6191400982ef0172031a009c7bb0f8220fc8268fa70a421af43008702802300341b0835f120605ec1ad89dd074e0d1c00989eb09be138c26d89df10fe278400885df0a66149c29a89ed13ce235435983f7022a1a644ed898d01720d9413182e712fd00461b0835f1206003400989eb09b627842c684d513c6138c43f84df13be179c25d817b068e011c05c82ef0f821f1484080110bc2189c2da85a90b6e279c4f889e9128e1c6c08e401186c20d7c481800d002627ac26d89e109c621fc01b84df13be12ec3c5839913da026c359811500222632023c35f001a004c4f584db09be17d42f784fc802700342fa84bb06c20d7c481817b06b627741d3878d002627a42c1804709ba1364268887f13be278c2d4805b13ce189c29383d70f8a203424787f1017201c42028407077a180c43086b313d901c600780fb11a9016e1af801313d2003402384d113c616a426c89df09ba21fc1ad89dd06c2240c2c1878d0bea179c25d85ef02f60e7402d848f017201c44f685330c06205441085210c8619144f887810e8213fa038c00d0bea0e9c36888be80b70d7c00989e9001a011c26889e30b5213644ef83611206160c3c685f5097605ec1ad89dd074e0e743dd8fa5107e1fac29989ed117e156435e810f13e1011e1ad835f13ba0d84481801313d204342c1800d09760d1c1ce89e1008e169c2d485ad13ce278c4a384d709a621fc4ef803704ce04cc10787c100ae42043d3809b001e2352023c35f008e27b41d3835f06b627741b08903001a12ec2fa878d002627a402d85ef0d5a13fa02dc58302f602e42478fa50fd614dc049404786be278402389f1001a17d41d386cf117d011e1ad835f13ba0d84481801313d200342fa85ef074e0dac38785ab008e27b435988bf0d7a1d9c4218fa5091e02e427f40478b560d6c1af89dd0e1e0dac1b089030b061e3400684bb02f60e9c1a3839d025e251c02380b900b6212440a817d0a5206b202dc7670ed21afc36086450c8e279c4ed89e313a201fc3e840478b561c3c1b5810d091e01cc3dd87670fbe1af4360832113b609d416f40138f1a00342fa85ef06c20d7c481835b13ba011c4f680130e0e1d0c3a0871b13e20dac02d89e10b1a01c44f384fb09fe02e404c85b50576278a04cc35b06be27741b5800d06c2240c1a380730ece1af42bc40738b1a12ec0bd884310923e9440a82ef0a6621fc27089de80b712ec26e84d909a221fc4ef89e304ce180c2da8ad8802700342f385ef00b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15040af45dd816235e22edc55b14d5168e3ac85a28a67002429945d98eb61fb22ebc0e700c9174e1ff869d134117460de8b2a8b73037400d42f5819a226a067c0d5019e265417a45b78bee244c1f745b5805a15b409345b3842a05ca2d8c4dd08fd16b626e80a28b570ecc52f836c8aeb0e842ba45a9805e169e12081f68b4b007c541459d87fe21ea2cbc0b11cb1083600483eb041a0fb22cac7430c75163634985899d06161e0598e2a8b071244546423d847a047c093859715a515fe0e0834a81ef157c07b400d801a1d3a2bdc45b0a1515d613780848ae310344bb455f860626b22aec2271fd1156611b80948aaf28f442782a91f5a0f422a5c62114aa186a0fcca590c35016e1d3805b03f114ae147852a8a8f089c4c945438162397229cc3e90dc2197229bc51307d10d261fd81c1069114d66b882031b7914ce2c889950a1d14c60e888b28a5f1754648452d803e04dc07a81210b96014c1f48f9f1f7514ae0e3819080e3165403842f187420bc2037c54700dd149e42e88648a47001c81745218002014a288c6b903390b6e1cf82da8a1f00244264399800a17ea131c39904c509e629582788a1308ac40f4505864607d21a8c4af06a1098e2c9826289fb2a9436244ed903a17a2203c3e708da101a270c4e1149113a64b4840489c70b7c04a44d789c2028a267c20b0b1507960f281df05ee1832266c2051ad5132e0588e428847108c10182051ae913262e185c50cc913162e185c50cb9130e1018c96897f144c0af44bb9c12139c76f44b389522422179c1bb069503c617980f0893738cc75e850d1d590dee72a82c51c7d0cee1bd822f0675126677f8ebd0586395224ac56b02bd123e0588e60890b17b42fa847288ff164c2dd815e889b02c4739443d815a38a2083c0b11ced03c60838537211a03c2216c49116850c9609c8325023d108e6b682091b7d106622c8b7d16710c1622c85f1060a05621dac029000e0ed20acc3d3079e134c3d541039c8a00bc081818314360c142f880df02b216442fe44098a8600421cac5e70729101e0cc80130c79101600481b2880704dc7ed43df858a068a1ebc40f0c36150c44343cd803603b444143bf893e125c3d5811506820f4a119c40f0465020e22c808287731c3c329404380860f1c0948a0a8763082c5c6439b9ca637dc2738e46873317942f68a36801f2b1c472800f115d0e5e2188433005a15ca1cac4a512090e4e0dd81bd1a850dde4948eb486d7392c0598eec86d3214c76a436588a2057a1adc3f30f250d66310827103b500ee01d8029076212642f8434f95e606dc4d3888c869b04dc0674347873e0e9c14e833c867f12441ef423387da0fac41c823286430fb457f83ea8623136c3eb4307804621aa17cc4ab09350bd62ce84fa828305047d742f1911a0e1c08f42ef833a0bb6157809485d711045e9414980aa18fc802814885d300747b842e7948611842c784a90f6e18f216fc1d703310b6e1d082d503c50b5e0568e02859f0b1c6fc80ab1c4d0b1e0588e46857702c471b4291815a02c46fb428d89120a2e5f783d284fb17d47e5427985d2038c0784267804610f2132c35705e9098e2de84d102bd09862a387008467170c3eb422f873a0ea412542298896082431a421b89120f6a107cc1f0ec6103c106c5c3022906b6093812106b2227a0bec44b106905ee1858a430b7a118459c85d507a615047f6815e82f309a40ed839f049505ce10181ec82b3128419c4133891a256204cc0990341038613780a0814b042405780b31bee04cc72481591c5634bc1fd80e11c8e029472581730872116c22c845108ae35e472781791cae0dcc4844179805a2f941ed847d086e15342b487ab02be0f442a48f9d01aa0344729828902521cb44de8a6b007e18bc7fa86a30e2208341b586ef15b505ce08480b3014a392c01680e1066e391a052c601021202bc0598df70266056471580e11c8e392469783fb02e610e41e783d309f213c4729841d09a6137c1f28e51014a08bc72a85871c663ecc7db86610cba091c1198723089e1c941a78094814b02cc30080af1bee04cc0708e471c9234bc1fd817308720f4c27c8e53079e13c420e84df09ca395c1ed8423014a18f47274173821202bc05981331c9234bc1fd81731cae2f4c2128db308fe121480d80051c660704213854f00360a443084173816604cc0ac8e2b1c9234bc1fd868b1ca61a3c72a86e7033206e430840e181c202cc09988e91c91038605780b31bee056471581331c92042421c8f9d033a20446bc84430896392c72780e10c7e2b742ca802d0869059e015816082cb2eec0b0c897006a07da0acc0b302b238dc0a98e33026639245f48be5015e02d469781c707f62cb40c8860f00360f741ed826104f209dc145828d0cce14ac23e85af01e2271c3d7908b1ca241f41cd84910c9219140b0837682b302cc0998e49015e37dc08489bf040a080c7278d79102210e423688e91c8d055e22c8e46826702cc0998e3302b202cc0ab8e370212058e015815b86de000a0abc0b3026638cc0ab815982a638aa0abc0b3026638cc084815596961e746d94153837a041608281a2828f36cc72b813586363e5a099c0b3026a183410a81471c6e04cc13d81f0828f00248158108826b02cc0048109057a04cc8158e36826702cc00481331ca202cc084901f1af2) (ReplayFast.packedGroup 6 0x1e6a076c0ed002914e6011888089af135c59c45378bc6179427f451390c6061c189426b89ba09aa1afc75306be067226ccde91bde1d646f644c58d223c82204c40907c112fe2508d9f04063a3a250c209037e360a23dc465079d104e2f785f509fe102c1e843eb8a2a12fa1f0c40f03f10eae1e983ab07a10d9622b8364870b037c22c81830bfe10c41f08b3882af12441ed40d78dba0e12068c0d70cb60342007c4a1001e10dc00083eb07e210c421c83c302ad003e250800f00020fac53885bb0a76104c28d442b815a388a20dc0b5015a3822209c00f005a1a441f4c37b076b02d41cbc0b11c7d0dee08c8e6086ab185c53d4341816635e2007c157077a128421984390b26003c17284fb0d1215e426241bf841608146c3400f82ae0d54209800f037e0d0425084330b2614641de83b5085615a420d85f308f60fa426d86610cba05e436a8622868306fc00784130942146435a83b5072e19f41bd83e90b76146c29e8341073e076c310447f9db21cb476a437b894210cc4db8156837f1ad40ab8355001e104c250847f072e0dec48081be86f7055c1da86b5094214641aa800f06f610cc1de8593082611fc1cb84db08f61a542b485eb0be61bf431081b909b2144c71b8e991ebe3b5a289c0fd043a36cc7af8dec89d7393c0598ef889b3068407e447f894210cc2c983bd085615a420d85f308f60fa426d86db0cb910ae25084330b26146435a83b5120215cc1f485bf0cca197433e861313021b8a20dc4a10ad217ac2f9853686f7104c35a815706aa003c25084330b2610e428c83bd076a1a34348839709b611ec1bd85730be6057c1f486d70a7a18840dc890b077a0f1c3798abb16560da21bdc4130d220e5c25085bb037f19ac1f4400f801e06fc25084330b261ad44ff8572837f055c2508433087206fa007c4a1086610e40ab800f037f16ec262400f8942146400780fd9f3638ca007c4a1082610cc2f983e90d6a0d5448e86010b26055c1da81bf1cae36cc6978e4f1c7e10ac162837b0d12144c729841b02be16c43968d7909b603f4007808f0cba139c42c86d501e222d2215c6b502ae0d547278d2f094210cc48e84130b260ef4215839709b611ec46183bb1c5510ae69783b51b661ad472b84a1086617cc1f485930d12144c729841b02be16c43968d7909b6023c29c889c837f128420984330be6164c1aa83b50fee12841f485070c0210cc21c815701663be46a583c708563bfc16681be8857055c21c83bd0d12144c77e841b02be12ec6c580fd01a2023c26c41bf9a9612842198439072e3bfc3338f5f0d9602ac31781bf09d5104e1aa84a1086610e40ab847f082610ac2df839488bb02ac70c442b88561ad4250839709b61602215c69101663bda209c4a102ae1464219843908fe0ed42e28d1d1a7e104c10a821d03ee3502209cc4d034a359c161863286ab12842198157077a104c229842b08ba0d5428989b707d118ce3488d4a8b8b055c2508433087222622d6cc15160e19b226cc129007d10ae2f285bb083e0fa21aac4a108660e5c33c83b5148616b42098593087214640ab86b50ae6117436b84d90cca07dc227877f06aa0e741cf811f03c626740cc80d5051210ac2e28d5f1d6a379476788051d19171644c8d3f1ef234d226cc4a10826146410a84d91c6634bc60a8e4c89b312842198413087214640ab84d9113234fc6268d6689b33ad46268f36898b2c441f4447f9a5e2264726442b9a1e22646ce43978d6a1284330865d098a011a1a0c77f04961992114c72d0451055e250815708621ad4219800114e216ec1cb859108560f4c7234157885612840ab847f14e20fa400084d91c8e10dc31983410b7e241223fc1570856128472381830c661bd448285c50fad055e0ab842b894210ac20986f108b23c2c23f86f71d4a35640e081a3059a0b0c3818f1288ff10ac37884590942114c356847f086e00b435946ad88561bc422c84131e1614ec2898a791e263a941668aa31ab1117622e845302bd16062c0890488571284378842b086e000401683eb14e21ab437ac633068217141ca442b8de21ad425085930dea15a421581830c660d040af890507d2144c2c0c0470efe19841d08f6c88571bc421583b51bae3a942c08ec70e0e31a4789470781661c0e3488ede8b031bd42c083350dff02cc76f46f58de2164c35a85730b7e0e5431986ac8de31284219802d0d5a128421886b50866000453885bb005a2ae2377c0ad1cd11b8669980ad1a551b661488dfa8d8b02ac21e46c18156395235fc0b51d811ae670d892d1e191ad625089090d511ace72386ad816239a2354c1090d3b1a4c3374699816638ca338ce3701663b022a1c5431c6d19be2478e3e8cdb0704307465b85fe1b6231ccec1016a3972209c4a10766221433a84c50cb6011c38c8a630c720004229845d07d6104c0af465b8942221432d86db14e1196e25088850cea13140008437086617cc3678a6c898b128426285bf14e2000421b4633881e18cc1e8465590de0f3a319c4a1030100de01b86328c8f07340e780948c8b07340e78629833a0ac404a4627881e0d4230dc5fd1e01185671186058156395a2fec0b31cad17ee73c83f78162395a01dc02908b2106450d83d31fda00ec27f43ed811e1d5a17dc3f705f609841f645f7a026245c4b645e187a22c541e745df8f1e)) (q (ReplayFast.packedGroup 6 0x1a34795481f815e385225dc4bb1df91eee3dd8e3c8f8f1f1c40bc783102b06ec08247c78d261a3c3e3480f8b4a01a4201480d9c3a20260558e50900f34ac0558d2e900b02cc7234803804a15ac0b581208e6b139439a47fd81221fe213dc1f104f606923fcce090fef02ac71f47f19c2e1fae0578eec8fd31f7c6bb47e38f96380a3f0c0ab1c911f7e0558d788faf38547b38d768fa338343e7c0ab1c8d1f367fd81248f9702ac71b47c99c9602ac70b47c79a963bfc1aa8e3e8f8b001c10740a58166029472647c3816639523e0c0b31c991efe4cf81268f7702ac70347b5891219d410e84ac8f67089c6028d4a8f5f0934760410b82161b523d4c48d08491e360588da882970ea4075814a8eaf02b470b46518922089c32846a9859a38fa34ec0b51dd916061138c048947067c0dd8580876b105c54a40c7876a031c7f843b58b0e031e1da869d0d521d5c063895f135e116c484843909461e347868d590f4f08142c5478d960a20d43c1c0b31a5d031e3ab86a90ada24241da847d096600a406387830f4e286c3d48da11b3a1e346cf47a98d5215b43c183b5005212cc3ab80c70f4e286c12684bf1212257c2b684390052000c03d8ffb02411e9e78789411e151e0e06387570d5224244af83b5094e12cc34e87a706ca105c08a80af0f051e9e6cb84c31e1d031e3ab86a91212257c21c83b5094612cc34e868b018e20d43d0cd0f0986358a063cd99018e0dd23abc6a9049a1e7c34e46a982121a761da869d09661a4c77d824d0f423b021dac6a9076a1d5c3ee83b50d521e9c4d787570f5202cc3af8e4e8f53270c3cf47a782121d5e3f187a7043a1d5c4d7869314ae3be23d3c7570d26270c76046a98d52093434986710f4e1f7405985b11af11e9e34986711c7e372410e868f189a3bfa3d1cefb0f430bcc6a5479f816638da3cdce5f001e39923c7c63d07e23072069c3f501a506060c088868f1b087c7f4478788fa290c7864785963a37aa3c1ce1d069606ec6954097812e00622aec4910ab902660dd893907ea02623b5cde512c635c20c0c3bf03011d7e10e8a568e8f116c200838f030e0f3a388c3f1202500ee0148305007517666bb8bed1c050ed634983b48b7302c469745a7816239421fec0b11c910ee601385a686ab06ec7af421b87f60f9208cc1c707f62dac00c83e517da086c48a40c9844e273a01cc119077204242dc85d90e2200e43a38e6d0ebe03247338db903ca17143de8e6481931d1c0648e5906aa39da0f2c00903ca24921aac68d1cea0d541fe475f8012078411c80270ed517663a380c90afa16e62dc8e6d1cd639dc6dd8489151a38a22dcc747154a00e22bec009046510fe1fd81c70b722fe201cc75f00710ee63488e60851713e4145437b890e2d9a01cc37b1cee0ee473687471cb239747358e290a1a3f945728e731b7600147ae895d007235ea21dc2990af90ee673b80c91cb21d1c3468e7506aa0ee41fecd331bf639bc0e38b1c877339b4004840f0ec611f41dc8bef07950ee6004840f132a0c821aac009041e08346998e6f07e20b2e37381c70c210446004835113720d544ae40c98ebe1d1c73681111cee39643888e6f1cf239a40648e6b07e60b2a064c37b001239a40648e5d1612110c0ae8d7a819339a47378e2900122c045848d7b087610fc0648f671b7503260048c11181a1a3473a80c912da17dc28380e703721bdc4c18404859705dc71442c1844a28643de848d0771032615e80e905960b0458780c9200608040fe83fd0bb11dae2ba893c82231d1c7368e590e22044473b8e691cd639e43b58e7108821c345e98e5d154a36ea3b5ce6b0ed639cc714850d0cd72a340bb847d07e2196a2bec4870cd514261fa817682231c4472c87471cda002473481110afa39c2281c0090af9044673c8e77001204445528dbb0a1239cc24689cf12b2140a088ce5d06f639e473b80090d1a38a46998783057a16dc3c281b9034e0dc473983170a0e037408847859cee1b5c36a8e728f0700240da81b90c1a08543c0c1f10612064414482868ed73f9471445098a1224923b4c2bd062d1d9e00382328ec30b0c37a40c387ea030a3a3c7470ebf1a441bd45038a0635ea3adc309050d1c36386842687af27cc7bd83d71f1d1d5e3498e608e1b081438647538766244c1b8474f88862c223a3c7471ced1d36243874b843e07c41dc84288e8f1d1c72d4749947626dc1b647479cb238a416686f51a651d16221874189ce0f1a392c44311d11c7e0f883090eca0a1a38ec441040a29dc386c70d0c691c6e000857c8e231a4c1bd470f88720db2383c28f12191c0e0dd83de8deb06ec0d1450984761bc20f2c23b001216dc202850903c91bc61b880d70765043608683ce8dbb06e418746d7880a22cc10a82bd139e0c5c23e891a8dab28ec57b830e8d6b06e420288b3042a0af43e3415b804e056a1e0c9bd0e5a10e41e04617833a066430b87648d5b1dd41b8425f84be2542340c3a71f5d19f62cf84728cd722844e7465b94da22143728a3085c711f42d641d3812a074c1714633890e2562311c83b024d184e1ab833c8be73a6c0598e308bd717243be45df8b86057a269c4d30bbd17162ad8e6081af172406b45b1840630022c0cd3f1abe06f469a4579879e0f4c59a8541083914ee321853a8ae7009c6f0453d96721a0229dc88f044e) (q (ReplayFast.packedGroup 6 0x50408880051d2e088c7488e890d22084c1f78e9503fa3a020f0c975028324640028141004e0574042cad103c22b3c04241419232419c01c82bb1232419c01c8239000a06cc15083f7048e21d44ae81b9124e0b540a08bed0bb90fde1fb843b1d923b4c12b8ecc88770fdc0028f5d063e10ec41f8d9888770c7c215883f04ae3682215c83f1b350a860028f5d05421afc515841b863e20fa150c0b51e0108e648c9067123505c63ed8730828300742ba809505420502042c02704720014042886915c205c456a41b58ed206d216bc005203d0a4e36d80be8447250474142019e0a35645fc8f0a83d30cf41ab868083672a940d981e91bfa380c1ea85b30fad07a63e581b3022220240d9811105ae07a423541fd8ab60c7c3ac8a5b03e211f43248215112a2c64009840483d30014348841b0c0a1b043ac86d7036a06e415e8a69031e064418b86c9040207f414985070f1614a437b811708fa004c2148425139e19342a785550872131c0f482230e261fb4395864088370cbc3488f2f1e5a1b5c0dc8b1d10410b5e16b89451bed0b5e16b81b30db61fda16bc7eb065e06ce4ab906703660b5c01c869108350b5e0d9906700720b5c83381b3007210ec3ab842b10ea25740dc8247015a34ac08c8a691c321d4c70d442b8856095c3ff443b920206ce3f1843b036611ac83386148a13357478485091e5918564ae81b910ea091c002805719361f244a880ab1a5604645348e190ea623c20d9d06708d61f240d9843b8d221ff20d9cc9b0c2a1ff4002868d087606cc0558e1c8367121c48b81b90366085405589cf1c4110ee7288e551bee10ec72949718156392a3c0c2911cf106d60db81b5042a06e43c0496f9e1e39446b185091e89169e2d38e7292d339440598efa92c3071c5f649579c9202ac70a494d8a1a29840bb491792a2253448b49519c6e2fb46bc426184c2187a045c0050115253e0528ee291af02943fc44ef91ae362a1e5c4ef0795253658e85d8922f02ac70f46fb8df6245a4a5c0af0fed1bee2fa86fb082e07e227fc5ef0bea13fa4a4cef711d23b7a4a3cbd71272357a4a2c0ab0166382237fc6ff1c8d13a64898e8682e3179c0b84271801213a4138898492831b6c74445d59cfe36041048e8a8a6710042ea84b8870b0e1450d853301bd244e4898e90927b085456449138b12244c3498e971c5602c472c86911d2a2b2410a89cf189a124473e82131b7922e628688b8926b17b42f2856e925b0934084481b903629aa48bc9170d2924864318a7f0ad20d9248ec309063e203c698491392263a4248dcafd0071244e48985871d061a447158fe51d292466002901a92273a242c38912920719a448149178bea105c37ec6fd03f1244e4898e82922b1cb4318484f909e3a0a489c6910d2624548338e811d223a5c4898e94922b3a047488e7d1d2a1c2c7154913885a36f2483c32d050d032624880c8920b116c4084903892228e2095c12b0b4124065208e5885c70fec17148ff9d063a3447f8e7c85c70b8c1ed48ff9a6a38ac46286911d2923f63488ac91d2a085447ccc4d1c5523de21985f1887226f2235cdfd015638aa1f1c0010be210641f18b38827b007c235813c81db023c07646db91ce161a28ac00104650c4617c8f9f0a2a1b6c188865c91cf205c05288e70afa1a6233ec6750cfa0db2473c69911ce22fc0598aa51b65239e473869891e7123452d48e7917e108441788e7100922fe2c388bf0f0602cc40a8e3291e3406c6f348bf8f3e002445f88f101662c046bc48f18012407a477c0ab1c9923b66b2868b1ad1239e44588e7016639440998d7891cf00240ae43998166393a088c3990221239676088e39696372246ec74f1b15236680f8d8a91af2c0476048d5a03e00e2467c203043116ce5f681b90b6519b6257866c8b6716cc20248cd843a3252463c0b11c6522fe210882e917b0fc4365413f827e049245cc2cd062d1b2e1668f5f15ea1b2a45bc3b3008e221245ac209192d0fbe52385eb07dd1e563ac8794915f18f439e863a915706e480448a989ce04022afc55f1f5522860568e6c8cfb19f431d46a189ce1a8244ec0b51cd9125e0588e6c8823125c2088894911b3e6440948838faa0ce410a847d139d21fe11290428f372d5c3cd426184c21872435c2cd1eed21961618f7690c300c4001447b881611ea42ecaed01292166166896c90a7156c18f8a6a90a319d41eb482d905a3902427c0b3015e37ca372c6e50d95132e2658e62909b082410c484b8886212621289190785204e00481b703660af40dc85f68d6b1b9c3ac86c70d6a141c40990128fb711f452d44bb888621b2251c3bd09750bde0c484a283a70bdc0e945138a260f3a25fc1e7097d12860f384a0881317d42044609853218222bac2690ae91bb600f89f685e30e7c178459f86061f6a26bc53909ad14f643b853c86bf167c1af44d589aa1bb2037c5e500dd168622c863e8097012c2d042f586ba0bd241dc0b1111600e241bc83b106d0c4620783111f19211e76180b31c7121162ad831f14c9210e0588e2c907f080c0f7483b816602bc6fa48379c5e02ac6ff476d8bce2332336c007149e1994264876d1565025e0e083ff206e305404b866c8b1b1f1c2c64835855a3eb20fdc02703f520be05a8038905b02ac70548279ece362a412c68f1dfd208e05880389043) (ReplayFast.packedGroup 6 0x9c44c590170a663b647698ecf1da23b5c0df87590cd2289a299c271131627fc3ea82150a6602c47288e4d1cae39542d18e4e8a6739cc7378e791ce2168c73b45138d26003227ec67708390036006858889df13f46bc443589122ba2145c02f103106fe0df84bf1da10286236836c80c72fb40b981b9042a1b540d8400d801a3724031800d051602846a58edf091224e2050c28b001a0fa40318d4b1dbe0284776428b85161a24031800d051610d43cb83f11dfe05dc71f4435801a1fe21b0c1571df50b2e33a836d0c761d9439e83610d010a2e03189bb001a0fa41458eed053300b4440428b801a3be41458299001a0fa477e8eed1e0200b439682cb1d8221f421c8e3f086a10cc4a2856902b10b2e16583e8891f123c43e4417840a2a4c53489bd122a0c3418a81c5038611247d1428b801a0a2c031800d05320f547608efd1df23bb477d8f010206055c6c583f1041617c41e74299801a0fa414c87f31a963b0477c8eed12be10e422d8a7d1b150f3620b8114853300341f487af05173bec3268ef883d7081453481eb037220ca08dcd1d01a6375a006c7dd00c60fa4145800d0912144c05983cd1cae0a6418d80af084a03cc8218a9308720854277811b1e1e24e46b1411b8b5618f44a3811a89df3c3449c8d60879b018c4dd800c82831a247a6411b8f6e38342018d96801b0a2c00683e900c6144c05981410236392a14cc87f1e2a0a646b44141815e0f342778f2f1c2e05040798d9a89df02bc059802d0a720c1472b80f31aed0f360598e4b015e02cc72b831b01e62a4c6cf89051c350e661fa83cc851702cc71b800d07d2018c0158399103202cc1458d2f1ca202cc277428b815e02cc244828b1bed144e345800c87330fa4015800d00c6206401580b3073234bc2778f2901a63c3a277c2991c8d0e6605780b307321244728439987b60fc43cb8df6801b1f740318399016613bc00644fd902237da277ce470947122449c8d2e801b02cc0068e4a876b26ec725413d826e04f43764399801a02cc72589bb00c50e5e2308144801b00341f48063023702cc08d8e46859700b440c411b816634bc050c02d01a500363ee800d07d21e0c01680a111020e5c29582cb1e823cc4079811b1b3d0b2e39d85fc814300b42b6895f143610e422d84bf18323cf453e8da2801b018c1f48783005a0f541658881001a370c6f58de702060a3c5478d70801b0fa401688810732018c1f48783059600b44408397051e0ed423f852b1d9e046c6c381bf011e003444889ef01d602821dac28f07aa040c0598a8f1af103e607c8b6e859709346e1802d0ada286c4af845b08723b446c381bf16dd0ad61fd82ca8533124449c42938912296a115c6f1036d07f64e0867c80c7018c2c4415192162a04571406380c6054477141d589f21e5c5718835121505460318b04829313840a4414580461fd209ec3af01d63eba08dc905076a17847c1813d1fed040e22d8401202e040c1c785210b7a046c299823b0a2d040e22d8401202e0e3c29085bd131d0106105844b008103e621c851281c300bc440406383aa002407c873100c6075407040f980c60754004901701c3079c00484ee80c7018c0ea8dc880c7038403181d500121cc40ea8eed0012362c2be874f0ac90386031822b03aa00240fe800f1d82352c77d80e11dbe220c77f8979028a1a2471f8e09056a3bf42518501053203e2070c411001e103c684861502061b440fc4063845607540048063054205740ea8d4b1dda00240fe8d8b011e0a4c77d888b09fa1f6410880390b8a038443981511c7d0a4e77b81c70c86275c1388ef90f5210e431e406380123b0480b8009067211f43ea82151b16352c0478062845707540fe8f0083ab1f7414981d503fa08ac43f85fc8c2b003c0048515081e0e1437d83208abf002444141d58db6075405f422b801e31120eac6150f3d05160048339093e1f541158237005e10444bc81d50abe057c0a2809483fb07f42c4448f887219520fec1fd0d6a3b8a0fec48f084207f400486b51602362c398ce3f0c83407c411448f8d6a3bb471f8641091d1b2633c863a8d6b1ad458246c195c615141a646bf88b2257a35ac1fd03ce22fc05f864102111a760dc87108c9b081410c46498012083c684876308262a5a0fec1fd1d8209343374641801240f230ac00920e917761488e608b7316e469945559362377a0fec92d0f3d010e221804281af197c06b866082e3156c0b84085810a1a4c04281fd065e088c55282a10d16155436d85b3104d15567768f2b051e0dd42aa45659e121b6c76f45559ece366a2a7c693044514a604e804c827f159418c813e83fb2a94042869303f910ee3488e5484270ff473541fd842607f47608e8312ba06e464d8bed1b1510ae72780ab1c3507f62c4821312ba06e40fe8397051e0642109c0850d1e084a1cbc0b31ca5084e83382131dc60aee7768efb1dfe3f9471f4213a0ce246441741fd8d1602120f0c0ad1ce906ce0bb83f51a8105062369068810b00140d9891902823d9c08881e1042607f4013808483fb00e415d869103fa3b647698ecd1b0e3b5c1cb83f78d1a3b521cbc86d08863b1c35a820f1d9d07f634883ef04220e5c18f842b0b6636840fe8da4872f16cc6d342bb80721a7436d839685433b0436d8ecc84733cbc36d8f00842724640f080390422)))) (q (q (ReplayFast.packedGroup 6 0x1760068691001a042c07082990d260f5402e868d02e203e46f08d1d1b8604646f280a100c635c207cc299001a03e472a868d1c6e079405080631af107966978e53056a393207cc3d5053205c4006868d01f207946b38f2d02323cdc0f5c0ab059638820f2c50d16d235740bb8a8d17f20fc423e865b1e4905c6214817081f3350476b850d17f23b3c21481e480bb003408580e10532017468e8dc31bda379c1028a690372071c0c98de5051236cc4a682bd0eb607aa02ec10b01c20034349805d076a0a6471b800d0d1a190c7278be51a5e395c7298b6b0e8e105c6bc405d82160384006869300ba1a3400680f900720a6432181e50442359c79f8f2d16d60ec479b80ab1b4a09fc71042218a1a2b947978cc11aba3c9c7958a5702ee2dac1028a9314d22454110821707f20c340e28fa283cb3b5c5b48ecc80bb042c1ea851d001a038414c86930d1a0f2c02e8f3f1e9a3d2439680b11cee00b40f2405d8a1a2a3423e8401037e07b410a805d0cc21edc44443cb9db23b5c76a8ed102ee0fc42a18a8d152a00b423e81bf11ed0a66006823b05162b2401c86f90d2603e60588e4b0526395a070c10b001a038407c85b7001a1a4428982990a663d141e58e508a6716cc72a85b309af089424889cf1cad0a6676b83cb1c6d07e610d8de481f30384085851301f234740fc8db301620a646dd41f99bd237bc6e1800d1bce2dac6f281f9091f1a446f641f99bce370c53481b91b6614340bb87d30d8d03e6070810b01f207e472880831c6d07e628981f901620a6473941f9801a1a4426b8539010612441ea851d1db2350476b8d870eb2143404788b10bd622b207cc10b01c2144c00680f90d22123c2998ed31e763d140bb850d03f114ce2488533044a175c4e7864d1e7d175e3268f408b67089424885d7067d14ce2c18ed6891f123c2488ed31ac63cec5b58f32891f123c29982051ac2337c798448f9a82337c76740f99c6e393c3268e5081c3042c00680f90d2203842478de10b6637a2247c0e1091d040e01c80b1020503e6085800d01f2123c2dbcde91bc21a442d9cffd1bd9123e0068691076a0f2c4dd8f2c879714342c18ae51e51040e72b8e5104ae392a07cc10b001a1a4c081869101f21c22081c9ff001903e61ea81030796393c6bc8d2f041603e21e5c0b11ce6160c73b41f987e205ca0f2c48f000505ce1028a9314d2064c18481b905120a1c31082bd0dc905c622c83cf08321e444c5410b8216377c08581711bae0034348857d0a2607946e185b31b6600240b941718216375c006869102e207e41e54171821600240b88dc31a3a36cc6f281c717da05ce6b880b1203e36ea0b8c0091b6602c48158dba82170034289817302e23c143488f23001a17640858e490b6e1a3405582cb1c2916de0068e49016239ac2db85fd8d1a3c7a2dbc00d000220647648f1b1c92356c39680ab1c2a123c78b83b11b3209fe09b822b05aa0b447d7827f0b4a2bac2e0817484572afc376410b9c9216dc76485fd1e361a3411580b11cd6407c6cc820302162c3a2fece491ab602c4735901f1b320ec481e8f168bb33c647248d5b038e17647648a6917da3c6c05880ab1b3239ac70a85f788da20422ecce49001a08ec56485048b6f222c282c0b11cd510a622c836c82e300343488513001a05cc0b8857d1ab210a40078f090012391c05880390d1a141480f8d968a0b3b1c10183b1161e3c34106c10b0ea505c60b9800f0852144c00481711d8e16cc6cb86411c8d05c62db85f70a0a003c00481711e6e39540588039203e36944b08d6682e3003c004820d0b6635e480f8039063e05c2106c00f001200340588039203e17646ce8203161e02ac16a82d11c320a041068faf081a04ec09c82f910b917662d98d0f0156071c2ec868d041a1c446d145f7801a3b3c76b80091c6e150c80f8d871a821a340e3808f1daa005406d85f68b6f003c7668e4b1e4a00240588039203e366c4b08d5c8a0b3b6472b800f001216cc05888d51b4d10a60b980090a260034348807384761f6449282d50b6e197c282807282e7144c0b985fd08523c8c78e8f171d922d142b28f20885305cc2fe8513001a3c8c78e8f170aaa1314160c9cf058210a22fec00d0d2205cc28985fd1e463c747648f210c2b089410c89cf0406081423e8d9914863c6a2fec173001a17c67248385816227fc73542c1927a202a0b9c00d0d220e140b98513001a0f2c2fe82c0879700243b1840f1a1219242e184790796146a0b9c00d0d220e1428985f102e50b0678a8f0f1e123c4c5a28ec682e705cc7968ed71e9a0b047a24173801205cc7698e51016216cc01c83f7a03e36820b9c1731c6e392c1608e5682e700240068615091a05cc5a289cf1d9e085440983f682e7002476c8225016200e480f81731b4d185676688cf016223546cd45fd9e2a3c3c7848f13091a1ef44e7893d157917c61c28513001a283401c80b11c96168e72888f31cad0fbe81681a715910e1628983ef03f2159478a8f0f1e26157c7638225070a08644e7820308fa290c6cb43858c9a3c320fcc4110012003428a8763081e1a441c2832100de07e21f7c0090a260fbc2b28f151e1e3c4c44186d70eb23b1c0dc8bed14d2089432987871b2d1596348800c87df09c4004901713160fbc25f853384323ccc5968d6287df0024006869107de) (ReplayFast.packedGroup 6 0x47c02c81739d0a3a241758e8e80b3047c4898e851d1212242128bd708863a3402c8d82823f003473e8173001a244c08f88ff0e8e10a40be41b588a2115c008c7ab0022057a0bece8f1d0212846004173801a39f4489800d023e23fc2148e931d2e3a3c40d854d0faa29fc10a847d0dd212b208fc9bb1d11042e520803880e70ecc1b884a512661dfa037c50d117a05da02cc67515160e9402c400d801a01bc348807281cb14345fc406f80ba38ac02e859700ba159403780e51d0e003c7448e850012407c3a78d8281cb0174742805d1c5601742b28e9502ee0fd469a407380ba36f402e80731d2a0394715805d1d0e2da474440e580ba3a54039806f051638ac02e8e811d0e02c472c802d110234d474780ab151a37f423e89050866360c21c8a7c80e701bc02e800d001215f474a8d351d1a01cc80f8d83011e38ac3468e931026085403080e501ce25b2039c05d001e246a037c05d1b7a01744898e87001a01cc037810b023e01743498e911d2e3a545a28e88823f0174740410b801240aa039c009207a01be02e8e5915fa01760398db300e60174006806f023e123a037c00d0d2201cc6ef806f1bc200346f6810b1bd205f40b9410b80e6377c004806f1bc2144c02e874f1ae2407c6f08def007221143ca86a51b85036e0558daa80e70034348800d00de042c02e807301b6122449c8d66821701cc037805d0216128c725410b80e6143457280730d7a01bc02e83bd0a1101ce0068073098a003434880731caa01cc037800d02161a440048ed701622c0401c901f1b49042e037800d016203e6506803881b71a44796407381b63924006868d01f201bc28980db1c9601cc08541b38cee19644bd410b80ba01bc72b80091c6e394c580810b1c9a2234424831f0872182427780388217140c727800903a501ce00486bd00e6003207cc06f0a26036c72580f91c6e395c5a28e5081f30034506851300de036c72585a30071036e006868d0216003402e806f0a26036c0da80f91d9202c473581b31e32356c0558e15038e0b2c78d41c7840a0ec47ad81930e6a366207cc0f9104506d67918f1d0aaa2d141608ec88217036c037800d021602c401c817d8d1a05f4004805d036a407c0e341d386da10e458441c780120174580806f077a368c0fe80091b3a204c3738849087218f43338659164d06d60048b010a06407c6cf417d9116002402e901f0e9e361a085c00901b6144c037810b160202c401c817d168a0fda0bed01f1b4d042e004806f00ba00340588039141a042c76940db8a2601bc0068f1701b620ec05880391d9a0024580901f1b35036e7978f290dae06e4058819100720a241f780db1d9905ce0378822821712344ac8d87203e150a06dc225021501be02e800d00de036c247800f1bbe34741fa81771b65036e00680db0876003403781c701b61a4c0b9868d02fa1a440f5417d8d22359c21f8f3682e70034348805d038e036c6b38f3f07ea02ac71080b102fa39dc6d2802d026e3f0c02940db82e6003403780db0d261af40f3864303a6180434681b5041a190c300868d036a19d43b28287061207c410a83b306e218ec2528672836b2f9472b8d2f1ca606d472741d382e601740e981c682e7017406d81c7001a01bc0f2850d0cd614340bb88c107e205cc6b041e58a1a05dc51f892a83a734bc72680d314ea008c6bc41c780de003c00684c500de003c724806f001e003402e80db0d263c8c0d98f190d1a02ac70a81d3059601bc00780db00ba00343468f1f0156385478d872d0162071c735822b1b31074e00786931e4606cc78c868d1e3e02ac70a86bd03ce0b441068f1b040a1cb40588e6b038e366409b8ae71f5d071e225887c836b08145498a69122a26f41868315038a070c0f241b39ab603140e390130bf9036e006806f01b60a2c0c6c6911dad036e037828b1c6e003402e806f01b60a2c0d940db801e3b2407c821280df01bc006848f00de36cc03780db1bbe017408fc17707ea347206dc06f001a017400480db1b862c0480b8d70823736ac346878481b737a401780db1bbe0ef408d40db80121f5419c86910d26085423e8ded139e37ba037c00d00de036c08f843b0d26135c728411f81b601bc02e8e37005e041e0698d2e81b701bc06d843b0019036e0378e51001a01bc06d8693044a0884006810b1cad036e0378e51001a01bc3498e371cae157c724406f80ba003403780db04021a4401680d31acd036e1de86bd01b616cc4b740db81b6160c4ff8ed281b7160c226406f80ba003428980db020e13143488f45016239dc016864d1e7e14642b0806f00121a440588e770156388480b8d671b4a29d41018f37023e2c3a083c6911dae27fc08340db81b606d478e8009202e2c046d0411f88220b5401682850a32127c5c88325023e049c0e98a2f031906d60da82218c2a3c8a0dac2250012042c10c82030162369c80f8e788217002408581b481b7036c76989ff0899036e06d83851d91036e004822113fe3b6436b81b9202e35046c3808f002a036c06e83168443141400480b11cba220c73c42018d22041a0f2c4c71f45042e28388db139d03e611d8ac880bb0174085800d1bae1a4478980f91e1e391c0f28ec707aa14340bb8a8d07e211f410081730cb63c320f2c23b15921aca07ccf13067e143472340e18a1a34ba031c9bb1d99)) (q (ReplayFast.packedGroup 6 0xc5e72583031ca10b06160830d88b21442160cf9d088a0b04115836b12d20c0e2438af0858311145ae42bf88c61fea115c675131107ce22284ea830b06d41e783d3082a1eaa078c2490ef6197a03ac07501e2116483480de81e301d40c08445065e3b44052818480eb01d40788445057e001c80d863903ca11147ce81f3057e08ac003901b014a0b02115c00704550afe15f80a51d810afe05288e283e711140f98007203617ea115ca4f1f7a0fac34a41f3908e029415f40f180ea11140f98007203602942654075833e103c4438f8d0f2e13c427b80f100ea118c3d582e31f1a10e43e2822b0fba02cc72582eb81661ea4728422b9b923bec3d48eec80eb03c444384f71f1a08ac03a84771072136c7cf86d11ef501d60ca888709e23eac27b87c508f61c9c24083eb09c63e7c3bc84ab0b7a172c1f0824f0a5a01d4369838c85c7214433a82f90eea1972078c69101e10afe5a58dd283e73b445a58de6830b2d2c6e6417d8482059e0f283b306e212c441c83cd030901de02c801500ee00ec747407780ee059c02c80072036246a03bc17d002a3a3c02c87c5059613a200ac01500ee3e740f983431f3a07cc15f84450c36111433882e301660424482823f1af10b8e77e82e31b1608244de8c970872142c77d42e384422414160cefb0f5a398215fcf9d03e637bc6e184451b9208fc05a8d71120a36ea11fc31b12cd07ce16081f3047e11141b584450a462d740528ef71a96086c1718efa847f1f9c1608def1bd62834151823f057e066a0f9c2c105d606545dd8445060607cc08443039c7e02c40f98e6085d711143f341f38332075c0f942c1888a186c18684450ce2186c17580b31dfa3bb439682c115f60aa46c5819b06060d32186c10905090b0677e872d15f6362c09b8faf0512155c16086a685d738fc6d98e4b1ca60c6c012872d14d6153457d8d79026e2bac0ce812106ae2a72164ce571ebe3d32160c4e512150a167608efd1dda398418f85c514d501de03b828502cf059c74a8e8d1d0e0d2469a428580ee059c74a8e8700de38aa0b3c6910b1101de02c852300b20cbc02c8007203600e454d8f5d108601dc73f831f02cd01de213844700ee35fa0b3c6250baa07ba0b0c4450ce1005600a805700b211147ce8694802b005402b805902ce058414282c906863c9478b82e31ab90a165a5828505d60b042ae8ed285830b0476542eb85823b6a142cb4b1d9e3b241718d4084ff24bc3824161969609fc348868902c109fe4dd8f2282cf015c02c816704fe0d0c348836a84ff2d2c1608ecd001e3b4a0b3c05700b2005413f828507762eec34882c1014a3bec6c58f7302ce171213fc05700b21a445a58670802b015c02c80150c4a09fc168c4450d290afe0dc8299834629ac15e875a81e31114115401580ae01645a58299057e005407882c986860b0479440f197760d0c0b3889c802b2d2c312827f05320afc35e860101723b3476a8d4108fe0c1c6c3808f033a066414481b901661a8c0788014857f1a4415f83431dd90b065f08fbe857f1a447604299850a189413f869116960a640b0c9bb1dc63b2478f8bbb02c109de10a8fd882c3015c05a8e6b0056058478e8555044e3ddc805827707810a6614c879f01662eec7c684390a2a109424681611ca10a667c684390a2a3b045dd8425091a058477d428b894a1992142c6910c3509fe27c8797151241a4159861906be1aea117c7c11ded08ae20787970d2904fe1d3813e844717d437e4179801a05e2110c57b0e8d022e012808a840f062447341d9810a39f20cac1d903290446088800c83ff2cd4006405d83120172042c085001905fe0bf908483d7143442c405980b236f20e3c22f115d016623580591d0e003473e81c7018e153a0e3c1c71d1201640068e7d1d0e003c74881eb1d06219471541eb9d0e003c74886911d2a21ac71541c780b23a1c21082230d1a01640068e7d038e108448d8e87084223f411141c79d2e003473e8e8103fe3a4469a800d1cfa3a5c740821d0842071c0f58201992a00e20e3c0591d0e003473e8e81043a305474684210446360c08e8e8f0cea1a4410681c683d70164743800d1cfa07ac742821d182a3a3410082cb1d1d080609b801f0842189453b854d01ea178c3b641eb801a39f402c8e8703d63a240078e911f7e060474681c11a6907ae0f58421123601647438421141a088a0f5cd351d2e003473e8e8103d63a440ffc48d0e9507ae02c8e870842088c346800d1cfa3a0410e81ff023a07ac6c141ff9d1e1a4442881fe83d70164743800d1cfa38ac0f581ff982a3a320f5c40f1f1a221c2cc846509e20be47cf850707d61b2c74a41e588d213dc1e941d39f1a221c1eb879909b61eaa06fc00f01be11644c58f8d0a7a16841d48aaa80b301640bec5870d1a3a0a08fca5d061d016602c800d0b1a39f2039c775072901662c380590d223a0a02cc00d00b201cc0e988ff0c02244c3218e7d18563a4c74b8e951d1e3a040be872d18723004011811f057e0b240ff820708fa120c7d18433087218ba0e9c073001a23fc489820d0d2a244c33a81c79cfa3a040b9c21d0e3d01ce006805911fe01cc7498e971d2a3a3c08f847d14fe153440d411f951a38aa039c91300e6085474a800d11f239f202cc11f001a01640b989131cfa3a147448e8109121ed45eb8e8c80b3) (q (ReplayFast.packedGroup 6 0x16046d941679ac6044c7998515118504166b481050283009c4614113837a30542c58215159207d401c83090ab621b452d87170e2a10e4325862d05863cea082cf471bde16046b440f181e20dac07880751c96283424b40f181e201dc0cf8141020a1e5c346868907e2044c0de82550c221b0c24c41138d1a08ba082c0f100ee050403a82f7022606840828955004e00ac0848d4b01823722082c2f7020a3bda0a9c00b20550506078807702ce1a340a08f1902a63b8a0a0c1670d1a01d4078814100ed059e078807700ea044c0a08f191e3e356c2958ee282830bdc0cf81df0a4608e41038ef71a9637244aa8001004200ac7de8d8b0422171434d808f10f1044e03b80f105ee01d40a081e502ce06840d18215057a0644564828900720a1c43681131499050603a807701e205e40be8141007202c46bc8d2f099e393a0becf311abe133c6ce417985ee008434888c31ace3d7c6974167941a17ea0a0c7551591040e2b889a91f7a057a078c07701e21a240818f2d1aba06ec7af8e4a820703c483484390f2e0fc427c88870d1a1a2403b81030282359c0bb8d2e828301dc0dd8075059221b401c802b1185040e6ad8f210e063b8a078c07701e201d46ae81031e4e079415f8011027a0854602413d876617241b84103899e366c01088c281e303c41ea807500ee067c09e861b020605f41b6800b087240ac0a041038772040a09ec0f100ea01dc348813d0596040c013824109262b2418488c3007235842ed8d64823f0afc00841039376379c68e84cf118600846b840f181e21a540818b5c81e301d403b8691027a03c478f811f1ab503c634888871f1a0f5c07884f109ee10e426d82f90e4e3e7c2dd85c70aa605064368038827b395c7a683551ad1047e0dd8f23180a08540c88ac9051200e4405829914b629bc78d4103910e13c427b831081e321440e9407f95de26f203ac07f01e2189403a82c1014a03c403f862500ea0ce408182c11dee38fc6a58bf901d22a8a081c44501e3040c338807700fe03c415080f1027a01fa078c10300ee01fc078811f014a1e8a08fc11f02f205040a987c08283362c4b18ef6823f047c0a98f251bca081c0df8f18823f37242e88ef681e3040c03b80f10f46311405982f31a5d03c6081807f057e0794008819f0cea047c0b384b101e2197410a87750b9a16fc34a81410402009431141419e02050416281a482f30f9c42d846d09e218f433b818c823f0afc0f280110cea063c0bc85c9023e0dc20bcc6750766047e0bc811e831f19d434a81c70d59040e3488103031e01dc7678ed7037a0d62161c78f079d063e081807f00ee063c150c03b02f60a820c7c18f020601dc34882c312c609546d282cd1af10b0e6ce82f717d90a861af82030a6a17446ce418f820601fc03b818f054217dc1618de91bde1eb46dd42c38ba23e5c79c831f1cdd0a8642d84f108da0f9c0c6825d89be18f20dfc5d113763c920c7c10300fe01dc1f3885b09e211b431e8677031a17dc33383f105ee183c01c8f39119a37920c6cf670839040e03f868d020600ec0bd80df085206347648ed31b0e370c1f68d40831b01fc081813d885200ec0bd813d00ed040e03f8103031e063476683031da5063e0818077031e3b2476987c51b8616046a0418f80fe1a3408182bf03ca00442f282e31d91040e081807f00ee0634096c12d0986087c6028d0e825b358c02f8da0820701fc096818d08da2044081418d8d1a0b2a096c07f00ee04b40c68d5b00be36620c6c2bf03ca00442f2868d0f8a0b8c09ec13d03761e8209ec34b1bd216c46d0412d87ce028420781159e3a0bcc6ad407f80fe02360c4801503e501fe08a8ed1022a01dc03f808d1b0e133c6a0408d8046116c4828003011a2ae42de8432822b045403f812d00ed045608a8077040a162c6a587391ad1045603f8077022a04b66b0858b05e606fc1108f3a822b1a34102875f0b1635946b48d1d0fca26f46998439120a142c3d0407f80fe04b408a833f00ed045603f812d022a3b247678d410d220d2476b412d80fe045403b813d1e62358478d81191e4d01fe096807f00ee3b046a086f5058638da03fc077025a01fc34490690872063479f8ef90e0635820c6c2050b1635a43868d5c825b1a3403f80771a8238dc0dd8f5f031901fe0968077037e01fc6b0805f1b3d01fe3d38d0f1aca35a403f8d5c825b045403b812d04ba08147938e4f031e208a12ec58b1aba35a40c787e5007104b60968f271bce26ec78d418f9eba007409b8811080610e403488f5084d04b6102875f025a162c10f8d1906f6346a096c601040a1d7c2c58d231a4e2cdc48a89bd0782295c263825d052e0a54096411580ee04540c782a1067f38dc76789531d810a86150811500ee003c17b813d06963cea150c18f0542063c08a8077027a3c9c1038ef8831f0cfc03b8115037e063a1afcc010ed5063e17b818e867f01dc08a833f1d9e06f43488ed706b33d7c71b433f9ece045403b833f1bce1744798433f80ee045409ec2f714d104560c0840f0f2e1f1403b819f067e045409e82a109d600e410287e50471045644384f7081e1e5c7c6879908ee045426d8f9f1ef61b441eb433f910e13dc278840f0f2e3e343e2833f073e0ebc348824b07ae136c7b4801105f213247cf433f8d22103c1eb870106b10ce622282c1129d) (ReplayFast.packedGroup 6 0x23468e80b501a600b46dd408d843a09ea03acf9d088a0424046816106d6044c03a8bbb002a2d2c6e4801d01a23be40a18751025204747304129949a21b2068ca7701a20a12084c07506d62eec00a8109023b02fc408854d123d044e00a861a81a3153405fc137003e2a64575408d801603c42228ede80eb1114046801500ea01b47608eed1e02362c771844311c61e744368e60811b01d4036801500163b047768f011b16122c22184271df62524212887108fa3be413b83b280eb0d0403680750f3e02fc068808d1609034600a80b3088602946d982eb1a5e047416584ea80eb01b405980bf1af202cc46883f51a5d01b600580f11dbd018e09e9017148601b42c740158d26005201fc48b1df5005601f8343002900fe08980151d82122c77d80630226239200ac1131dda002c76f801507762eec6c580751a9604cc77d85231b92023c01f8897006a07d419887210d92025201fc4431df22c0c080847d09ca00fc09480d0826704cc0b340759dda0eec6c584431776056c7768ee31ed63bec6e4848917ae2c0c77b8ef9032a00d403a401582263bb40058edf1d8200547718b4b1b92001c7b388dc802b002c0898edf002a3bdc1f988d1012e352a00ac11300163b7c2458efb11c6005477c8bdd1a95052e04a831902d216920a2cf09001e3c3a09ec2e71486163c4a1830a822702cc3478df11ca9041616f824a81e3002c4024015832a00543b88199033a075c17640e98e3218ea03ac675027a0ecc25a84d10c7900561b88195049208d4177400b8016163400a400b802a002c349868f00ea3bdc6a58eff03821aa40d1400b81d2005403a8693001603c477140e9820a044c03a80150d26002c0a2868f029603fc0038fbd02a607940af866d155a092413680e882a70d4452780ff0d1e4044556851a82973b946a38eeb03823d7c71d4145822601d400a86931d823bec77b857f1a95044e0828075002a1a4c00587c51dc5041603a80150d26239207fc4f113f103c61b7820e811b001c04640e9833a0aa41764075814a01d42078195002a1a2c074888709e21c0431081b907be1f0a046d01b021101d60058b048023087c519400b802a1634008800b002a1a4c03a805b0cdd01d60058075007603a400a868b0d26004477e8eff1dda0c0c77d80f11dee07ac71f407581d2005434980110016023403a83430575023600a86930022002c6c58ef91d82082464b8efb16463bb4031c4b30cdd004600a87c704ea1624008800b002a042402dc1371006018c3d5805a80c70074232809e802309d400a87c70b12002c00a801100c60292008c01500160424008808d016602940788316802300942b6895f1212284422b84a700220292046c0e9021200543cf80b31c96393c6bc808d1ca903c60f282bf00221dbc258888480eb009c0b240639776065416f822d012a0cc40fd400b802a01d4126801500161a4c0318dc8811b07241048f7312ce111c000854d06121f32031c0150f8e016400586930119002e03a83d5033e054c00a807507aa067c074800b00c61f1c02c8df11bd9002e005903c80c700543e380591696018a046cb4b1d8101d600a86930212372400a87c700b21a4c084807507763b0400a87c716960162043c0cd09c2015203ac0150f8e016404383430212005403a86931d82372477b821d182a352a043c109002a1a4c77689bb106101d603a808d0062021c00140e98d1e0052046c075002a1f1c02c819f030a159c04683f101d211641b9843081d300543e38059033a067c00a87c700b201d404683f1032a06142b385e3055e138c3b9892306fa0f741ed850708fa173a046c68b032a1a3c0c285e50e021a4c59c83cf1776159c2f184e30ee6248c19d828b0a9501d600a87c700b22eec0ca82df012a0cc40cc81f503720e1c1c481a303420af410a838c80b7242c2ab8ae2802b016c7ce805b00ea056c02d8189002a01d40cf808d03e606640b1819d0776167c3b2903103c5023603a805b088a02340cc8163033a06e43b286750b4e3efc399408d811a016a043c19f07aa002a03bc65f0cca136c25a405b81d201d4017830500ee021c27c879720d21a347c1810500b6044a043c07501d2041407f80e900ea00bc1828105065e01dc078811301d201d401781050b5201dc0cf88c3010e358c6978d690d2222e46b3411392aa05f2082c07501d200bc0828077022627fc05289551ded044e4aa8b12820b03a403a8181166103c66ad8f1b099e366202dc457005e06d4078805b1f5a026a07fc45b08020e3c0ae8521028a129c4c74087810e03c40da815910c503c62f284a71241021e2d4832f005e0c1402d80f108a206d434d85e5094e3eac53f85c1010e03fc0a5893f154e076c30f40f18626218c2538ab881d3041403a807701d21a34834843901e2044c0bc879707e20f947718d5b0ec239220bcc2070f52059e2918dc88227358c72881bb1ebe1a247a240e981d20416078807700ea3ca46ae81bb11863efc2b940e980ee03c4082807512d2044c0138f6502ce02cc6a58ee30dea03a464741679ca634bc3838e3e822705e405987b31b91041603a807701e2041408980271eca059c4618d2f1ab63f940c6c6911acd059e4618d628227067c089800b2056169c41181788227059c0c682f71f7e34740898de4831b3e3428a843911861ea468e41799a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x4640508e4c821f002c3f4805f100d04260058956820f0054005846a80a3008c22d8a9509c20142082cdcb1b9e0a946e64015820e005205ec2150b560042046c487127100760cc846d02920f9a00ac0150ff21a4c00e4035812a19e431e401d8d1a00741a1801d141a0eec00a8035011a39b46bd8dfb0e8a39d201ac035017a00745068015020a0424167801d141a08441dd80150a2206740cc8691112e185c234829f0eca06e42f0814d09c619d42f2832b0efa05bc2d388011f7e1362084c19f033a06643b29031206904160cf8e6d1b7606740cc87650cce40c42a390350cea39ca05ec01d004e27240fb825f042a0a6c7b18196806b00d400e8015141a041414880bc820b0eec00e40bd9af637ec73888a91ce902360568e171aee12ec71140759cee31347144035806a0d0c00e4035802a1f4400e8075006a0eec00e801502a63c5c78d8d991ee6202c13b8ac8806b00d40ce4081866a020201ac01500ea00740cf8035033206e481a82691592255c0468027000e15d2046c291011902060158124806b0a6c14f801d006a0a0c0fa4075803a0eec00a801d06de40ac001802707aa0a4403a406380c6163c0cc8a431ece292a00ec1430d1a0074040800f002a02f470e86911c421c2c6fb40bd803a0204007816702f10206040801d002a02f43c08015021237ec082831f005207c410e8daa8213043c0f0893102c1041669580d31c2902f6040801d002a255c016801501a6201a040c081003a0c1c0ad4081803a005408280811c3e38346bb80df026902063028081169602b41978dba8103020406f87ce810300b40408421017a365c78688b50289041600e8015020a387c7068d77026a04240be802d030104d600a8e231c362d2c1048dab137a325c21c850b1c3904163028015003a04d40b0810502ca1bbc0c0c42908b20afc01d83d30a6e1adc28f4165802a05f40b28f1082fb2ce422c8419083a0f4c2f78ff682c302b46994135803a00b409a81090f9d04d600e802d0102041605580bd1c8d02066ac8d651a1e04246b08209137a300464b84391a3a142c6b1401d82861a3400e407d82d2020200ec135020a007400a8b4b1ece36aa00ec07d026a04144b8815b003a04740b384e7078e11040b0822b02f302b42458e7282cf1e745a5846e82c302b4738401d833e007479a8d6502f23054220821f02c23d0a00ec4e7003a2684477401d802a067c0cc819d169640d414f829b1a3a0e843ce801c820b04140b341799e6a3c4444c8d6482cf005470f811d8156394a082c105002a04d40b381791aee00543a78007023905e627383c708861f7a0b3c07d02b700543e8413580fa005409a815b1e123c5c7958e17126235720adc01502b638547068e230e9a38740b38e190456386c5ee8d2a82cf00cc00a80971a55056e0ad8f1f1e22059c6b2848b17ba3d0c1158f3c82cf3d2c3a68f43033e35945ee81619e7a06640ce8acd2069056e3e7815b0c0a1d0421c844102c23c6c245836d1e3905863a0844108721d344988d6306da35820adc4e7078a03140b08d5e826b00543e4801500fa04d47118f151e961d146d3413582ce005403e815b1c2a35dc7068e1f10be110c70d886d0e9a10941e38dfb1c3a11f424481350de5056e03e8167002a056c7888f1f1b46359422181e10c662f4c2128f431bd611f45ee8f3d026b1a4409a415b82b61f3c3a0893102f1059e00a807d02fa38546bb81671c1905f60be8f111e3e368c3928f3482fb05f46ce87451e1505f63e7874106b605e62218d9882cf1c9470c4165815a39ac4988e6882c33c644988f0a82b735643a28d0e80fb005403e87e282ab11a4288415388261d9c20788871f1a178429b8599125e0b9423b8a6d08f104ce22e8e4c821f02b4735407d80fa00540878e15169636ac3ce86d8821f02ac7248155087901f6346807d002a043c6fb8be1002a3d7c098c6911c41043e50780ab1cae34bc05ec0ab1ca6393c5f080bd026204ca05ec4e5017a043c1e8407d8d1a01f40a1c0150fc501f603e8105802a1f2203ec07d002a036e36286d880fb005403e8d2b0d2238846fb88c500de386203ec0ab01b60c0c5a583d5002a067c03e8d1d1bd21a446f683491bca041423e827d07b60fc42f0407da036201c72886911caa0d24726813500fa16aa09ac025116e0db4442816b0b7e06b206dc01501b604d40a182911cd9050e1488e791cea217c73841359b36369c6d18d9f10a635ea06dc01502b2050c0a38153024a00940ad87c9002a2d2c06d813482b72d2c6b84159833a0d7409e4153850606720a3cfed0add050e29b879907a504f644d889f07a504d672b8e4f088e21c421341338e5a1a9a094cdd91bb63fd46ee401d803a14a404a411d969636aa082c3b3076e0412023c4a901b2294444282150b7e011c36786dd0341044e23484f507a5042622c8336820f005404840d1801e0cbc6904015888a0052046cdbb1f7e39ca00ac01507d101d66dd8d7b1ce239ac21a8e6c802b058c00a406d88061bb41378198807f35947298f49118a3cd200ac44500da01d4046800f002a00fc7604015811a01d40688015065e003c00889c5028d034603a808d065e003c7698dc310ca38da046c075011a3b047718d4b1696372401480d2811b02345828075005202cc083408d8f3e00540468f23026a377a046c79f00ea) (ReplayFast.packedGroup 6 0x1dec38286e305a1046608c81988137003404381651f3a05c400e816f000207941ce875102f2026c2318a9e82f3091406acf9d033606c414082d90d29026e122800d1f663eb41f88deb0372074420e84f104fa0f4c04d80d50cca10e4151837f0eee0e2c093854d0f12404c2138de282df00347ce8199166a046412281b705b20b6c34a4087801a00240b7810d03323ef4206808703ca046417c815f048a132437b4087801a05bc0cc81b9020e37ac08683f1166a021c24790131f4105be0068b3500122e9c0b28179033a05bc306828102fa1a5416c85e9010d05f60068179033a059459a816f0c1a0a047ce808682f3003459a8009001e05e4306883d12f612ac0be84851fbe24ea0c0c41f064105f60bc81650c1a003459a883d12f612ac31f817d022e1b7c31f819d0a36269435785ed0ea105f60bc883d001a2cd40b2841f0bda06743578adc82f3003459a8179036618f20bcc00f02e6196423a417393ea2252096c1cf025905be0cc819d048a191c32289a50eca119c39b897a82cf043434e819882cb1a4c3f340fb826e2b8c1a6854509f6178c2b180fa82c31a346f54037841600da043c67b1b91007600e819d03320f9c236808710b5056e5dd80be82a70b54483414d941a22820a2c14501090526086840d081602140cc81e50232057c3b9824505f219920a2cb35014904d640e813503ea094c2ac4143805e0c1209cc265033904d611d81f482631d0c157813906c5031e00a80c6825b269c0cb411b893a3a8208ccbbb0c8d043e3228198820f044c155810d00123ef42068ba702be266c26482450c5103661eb83e10d060ebc204870081a3388c0058f14819312940168569086d030e170838c817b017c70040a1802a163204bc8c71cb5017e0558e3280831b6c758403f9046391a008c011008200fc02f8eed001e1e8a02fc04100be1f1c0088f011a961c740dd82f31df22fb40d08efb012e08542d58ef680230284020803f017a003c00880c30ebe300461c8f97180a080c15e83090d221a3414381431ac211841858a35134a2292061c00f018502f6050804100be1f1c05e8011018630143488d5d1ad2358c5a28d66818737a41798d1c817b02f410e875f0ba2068460281b91abe1d246b040bd818600cc6f081311bce347404b8c05017a3792061c119002a24342c581070a69028601f8f67007e010402f800700ae030c68780a109860342061c7c703760bcc37a890d17da06846d082bd0d220a2410a8a4f095e13243328911050d0286687806f8e9e357202fc10f007e010402f806f01423c3c1798d588143004460280c880df00fc020805f007e001c0208f5d0259017e02f819f00de030c0508d591efa3012050c0c9037629a40d0821d1bce02846f240c98016201a061c06f018617446eb40c3837a002c2e8811a80df3d9c02fc05f023201bc6cb85b11bad01be0dd800b17da1fa202fc06f0016365c02f8d5880df201c1a883f1095e06ec2d68bed1b2e189c6ce4041807e0104023c015065e0162020c015007e11ac00a8e8900163a1402c8f671b06001c3a7403f808e00fc7714037889600dc0204047807e011c3488f211c920d546ad4047807e0054743403f80de032401f8047026a352a037c03f0ff1011e00a8e83007f032401f8047002a031c06180d9028a008c348806f043a01d405888cd1cad01be4ad806e828b005406381451802080c6bd88cd1b4d05166b88dbb083637ba037cdb31bda01bc6f241439ae236946348d78823334742d88d0e818700b40614115989a34ba06cc02901871a444ad80d30231011e00a803f018e03240cf8059122623fc01480d909521a342a680c3008e034c52190171a7234ec69b891d14d5011e00a891300b200a406380d31a7234ec6858047045234da061c91300b2142c21c83bd10ae0f1a01fc0c9022a00fc06181351ab900fe064811501861a343488135007e046209ac1bb073104666b38d5f00de34ba01fc60107e606f408c803f20260632098c7c70ebe1c746f740c38192045434680c3077a04c469581bb0f4a3d7c1cd40c38186201a08ac0c9022a1a4400a8e95002a244c69a83f506920f0c3878e8c822b00540648e89002a3a3c00a8c1a8193032476f800b01921fe2083c21d1802062c0d040c9822a3c1408381151bae005402c87c70d220324346801500b204d42e88f0b0d221f1c0f38675041a1a340b940c99e2a3c4c0648f0e826b1d7c7864115826a00540838059028605142e881491e3210a408a41498ebe3c6a0a2c01500b205140a6817b0292087460081a1040606ec3288d10829305340bd8015029201620a6c01518021d1c25f4145828a10a40a2817b0293174460082031b39051600a8221097e30020a1c68d0e8e002c00a8059028a05241018142828b002c00a814500b105260bd8d70828b108c0a1c58b1a2504d608381351e12005402c8dd71e0a1f1c78a85d10ebe3c343488f0b1e261ed42168f0e826b04240838135043a005402c81a1137606ec6ae41358016237a083c107021f3b7c00587f8820f041c0878f050d223c4c72382cd04aa01bc7854125802a00e2087c0151d0a041e3488107021e04942bd817b001604d40dd8a691c9e3cfc385880c826b359c697870b1ac504960058957024a34ac71083551bed04960058807037629a4092834b101904960558e4b1c9e)) (q (ReplayFast.packedGroup 6 0x1ea421c83d3079e150412e841c80f31a4c46b406d8c7e18ec26d87ee80d7102c23183ce80d314340ee4063918e283472d405b8d1a3aea029c6911d79013e0f687e5016e04a2022c063009e0d34022839f1f5501160278137013a011403c805303d21692027c06300a6013c408807900d2164c0af85c10b4a0d1c7d58053008a01e4034804f00c620442c9815f0b82169402d834706ae0adc358890a80c7014c40885ed0bca1b04034893508b6018c03585a500da242c279807b02e901b603585a500a620442f286c100d20364217406b80c6014c3608079008a184c1d086ec80c7014c40885e50d8201a4217805b00f20114031880f12160d1c1ab84f3056d01a60298079008a2bac1ab80be80c7152436080cb00b601147b382890bca014c408840300f2098c49a842f08c2203c03583570c2605441bf8665044601a4031858903220e4c0de81bb0999018e042818d02f1014e02d881100a615b42a68439008a02142c487c70101014e02788110806016c0228137003e048404e80631ece03d405387b700a617940758a6704ce07542384063803e04dc090809d15d60ccc194806d00c6022c80f809f1216036617f81a0813f016c04280791b82204422d85f7013a10e402780450f5613e41e485cd0b9603ac15b824b05fa0c0404f86211ed9027e758866303050276027881108062b8c1a686c10b32057c0b580a7075e3eaa045caeb0652016c022806301161a2c0a8408b95d60ccc194801f026e048402788110806016c02285990116025415b827309e6299c0af84710b962422045c8110b320ab44b984fa80c7007c09b812100c6100a03dc39f073a016c02282b701f501b63e3805b008a1622034c19309d1018e034901e80b7018c575813700da007c090816900f201140f4832900b620441748f9d00a6025415480fa80c7018c036801500f201142a6807b0ad617042de85a5102210e45dd833d011602062138eb080f720440368403013a018c2c9856f1776225c0a5406380da04dc00f807b0ad2018c22a809e80c7018c03dc06d202e01e40228137003e04840ad807b1211018e2b1815f00da419c00a86c105663aec2b680450a9a018c80b840300d2169418486991d3e29ac7514079880620447d8826b00d60572029c5ed0b320eb2027c40309ba2042022c137008a0cd404080df0b4a170428b901700f22102022c045072e036409581431d61011602980450d1a013c07d845f1021013e14e8275009e004480b82830b4a3b1c40881a10872242c27283c6809f013c2d2818f003e04dc090856303361694196801f026e0c9414e82e9012903ee5718a230699013e80b8137003e0694571834d0a8a1a3407d84fb00d2117c02741a58d26036414482a71d76069448584e5102210e41e389650d4d069614e9017034304dc00f840300d223ec7d583a112e5066e571834d0a8a1a3427d418f803e1a3414180fa80a704ac06c8137003e002c758845b00a504ae09b801f0256407c7ed818f0a9a048403486ec825704ac1d781371f5d063e48f88108257108434982830255063674c8f8b1d6d060e0c684248287002c022c137003e1a4c346901f02560a0c1968ae3069a151427d85e30bde16442cc80451902013a095c13715d616942e0856f0bda16441d640df826e1a4c19a80810b4a17042b785931021036622282d70019020e7f68494807703646278ebf1b0a07647568d3f056a3ad401d8eb908523adc105872d137a275c06f81930c6211240e181c50eba0a5c7d1403b9d7e1a5c3ac80df1d6e116401d8e01156e02b474c8e5b06260c9c095403b82863a6401d80831b81037e35e869704161cb44de89d7032618c4389843903720a24147866706120f3c1e98e9d050e15044e6861c81b31af434b800f0306037c6c281d91a7e3adc06c820b165a3ad20c6c18d1d561234757418d892212247594179922639ea0b0c44f024d04a61b382591051043e6d9810f1bbe1a440ff8d1d1bca03946f6410f801a1a440878b0d0d1a37ac0b0828905460a7c0bc818b00e204a46f6418b80120744298818b098104a66f28deb17aa1bcc35c872d025105e600682a3001204340cc823307e206e40bc818d2026347c4158dac831b34944158dae82f336dc8098db482c30674006413d92762fc419041358c162b2c08b410f8d2637ba046c00d0556043c04688a70269044e449800912f612dc2f285df127502360068009021a00747ce810f022614bc4c5840d073a229c0af813d011a0614430408d8a1e17fc1d540718fce0584006807102ca0c346f0808702f207fc6f481f91a3901c60bc8087001a01c40318b351bd2063468e808d1bc1063668b8dd504363762038c0711bad062e397826080e31a5c0bc81651a3a35c449883f5127223446d583c3078a11f46f0843909ca10c4038863e82f300346ef80870d2e07fc1388179131106160b6812282fb00340cc810d002626220bcc1ff0d2605ba04dc5950c8d021e0438ddf0136003406a81d1037234746f283fb0c1e199c53983da82e31a343fe409b801a067400680d5048a191c14f809b0ff903560cc800c8137003408c800d02ca091404d80d482df02946e4409b801a05947ce819d0eca199c0e8809b054606e404387890c1e0294293409b801a3ecc0b28f9d02de04641228179013607440d583cf07a2118c3d584f10992) (q (ReplayFast.packedGroup 6 0x358c24983350dc1050e6ad8d6700af121c5468d2e806f356c6ae8015006e0ee427440378d26005401b80ad01f100de02b8d691a56050c68789590c661c9423e8d63006e357c12083b31ac1050e022803904ae25ac6b140c79ace031c01490511a7d031e6ad80111a82031c2d48d691ac622e469741418b5203a209fc68f02a901e60cf806300f2021209dcb35010904de04281d1080a225437489d88263018c74c400d848a0032043c009010a2c3434682a3010d04b604285e70f3215e2095c199010904a60428fb307222eec00640ff821a102c07f80838106057a066c7ab06ca0f4a041c7ab02760eb202ac2d9048a1ddc04181b08093326c0cc810d09c203fc7da819d00920eb47dd80548093033402483d282433b247018e990d1a0a8c5868009010d02566d88d151ba203946e5400d90ea003432388eb0129047e10c8dc0823735446aa87b91aad017602e8dc0822712445eb411187e6183a083c647033104061128fe881eb205403140e981ea03a43fc40fb815e20b207ac0af019503ae01780be81d327fc06d40df805e018c470832303ee0a1c10a8ab481b300bc54a845b08023e0c0ae886f094e134a065c063002a11ac70e8d2b00c606ec7df81411b5503160318515118634aa061c20b089604040c9869f0c6902fe4618062816f35746878d5f11a2212c062406380c6024403187f900c6283406d406b80d6044a054ce3d1a923bbc77a80e51dc1021e04380ce80c7018c05b84ed015102de05b800100c608dc0fb40b78152018c5dd84ed063a08dc1bc81f481530214031c06301f9029e34989bd1d7d025e02280968143396c04fcd85008a3802043c0871f550276083811081030e7c040409b84ea0042045ce87002a3ab2043cfad0a7e045a041cfc10cbd01f604e8d9280f301ec1284077883a1782030c5cb0b8e1bda021c10d1156066201ac203168e010a012c03500c2028434980251d3900d60308025006901b67a48f131ace24c47104025966a0092030c0a1010a1a64349808501423a72012c0a1004a1a4c74e8025006b028434c4025806a15b4484895f08a60214012807b00f23ecc08c9067063216d42e5838b09721ca431b8fb6806b1a2c030803480d717d409e40618d26021403d83191f66235a01ac0a50d2601b401a8061010a01ac6c58edf1dda1c9477b40358d260214035819f00c201dc03e863d010609c40048087025a00d2043c245104a3bdc40980a681073b946c48edd1dc2149c468407d833e01dc0308693087200947728edd0a4e0f0a036c693010a01843a181310c7e00940368b05016e3b947748edd13463812036c693010a0e9c03d87430c7e01b40988165087202945e987ba80f707340cc406d80d6234c0308693000a01f404a874300da18ec39486eb0d1e02a2035c693008a007c0cc819d00d62cd444b81cd0d160ae41ce88c901361bac7f9887480ef051434c4025810a1a3c345800900c2407c03b853103fe0bec0128a8704621544239813f025a062a03bc0610d1e002480f817309a20024001802d090a0602035c693008a021439f819d0c7e225c3a182b880c301ac030800b0f8e1a4c427406b8d26018404280fc80c3005403b808b00c201ac75a801500f62fe4347849a80f7005469f406b80ee00547568061811601dc00a808703ca01140b1869301fe1e740358d8502be02fc041814f00c21ec43668aac80c3370403d808f111e0182041c0bf010e079403580ff02be005403b86bf0f3a1a4c75880830652225c04a90310c7a2ab421c8dc10f52046a041c08700d603fc0418123002a01dc3ce8dc10d261a2c347808b1d7601140ce82f503320f440dc83f1013e01ea05fc08b00ee0e7c1d083528117021c0f28195023e15ac045813109c605b40938515002a01dc04381950116079408f813109c61a3c34585e50e021a4c05f83b714da11f41f8849b07b217ca05fc69300ee1a3c0438195011604c427181e5023e1dcc0b681630ad6409412780c281170ca419984e2810f01dc00a8693106d01ee0528d3c80ef1a4c347807b0d1601dc0438009021a05240cc840d1f7a2e9c7fb81cf01060c642cd80a90e51021e03b807b166a021c08c84f101163edc27e83ce810f01dc27286930d1e1a2c59a819d0512021c40f8ee91dd62f5477240878d261a3c03d80770d1613fc05f86bf010d02fe0028231048e15e445d846d11a601f2043c08713761fc205bcd29015e351a03bc3d308d2118c1e8807b166a06640e781cd063201dc20e808302be2ab43b786370e5101de03d8199039a073c18c83d308c6216c570868f0d7e1a4c2f289f900ee02a405b824700fa22ea05bc9f9166a09f433282450232235a054c0e90ee2195c45d4077800200140d480770e46058203dcb3500f5022e08c8333017d01ee34988d70332073405b86eb0136073c18c81b900f6246403886bf0152101c05f83d1051a0fc404540bf88c61eac2b58185019a067205bc199037201ec34784070d7e246403886930d1602a41e783f1016d02a605f89bb1ab901ee59a807b0d2602a205fc91900e102a60528d4a80f71a2c203868f0d2601ec004810d033208cc1f8840b002606e40e680a9013601f40b280b7813e029e0528efc813f21ec052809d9b2a404c6c6408b90f6366a040c39d070617e203ec025048601f203dc6bf1e2e2cd478e891902ca) (ReplayFast.packedGroup 6 0xc24143829f001a01ac81e80da8073015c01f8038808f002402b8039006e00fe099880707e6183c4d0862b0d7100de00080570266201c06081ec805f009c0178b0d11ae001c0e783af073e228c487830f04a100be01380370d1a00bc4598047166a015c01f8070808f06c416e800c807f2034089803e805f074401b868d005d00fe07d8e18807323a449583c2806f06640e8802711ae009c349803700ae07440dc89890266199c088403783a2183402e8271131100ae00d800b0056008201ac0270ff900be01388d68057246406d8027966a11140158045123206640dc8026805711141f44027814a05bc6a58ef70b3a362a010c01b00161f4437f869105463c4c6ac8ac51c8e3c2c072808700ad006e0058019002a380400a805e803300540ce82a301f9002e0ec800101361622003c1e700030004003803500c600640058edf006a018c00080f1003302443fc8007806a018c00a80190042148c02c800f003600046ac8007007d008601a8021004e006c031801500023a1405f8d58804300d400d8063002a00047428f0f1bae089c6028d58803700d400c80630016006c00a80f9006a018c00580190d2600540cf852300b21a340568e1f1c2e388c3488e2110da031421c8e1900720f3a00cc02b006a015c3498001003200bc2108f150126375c1498f95004215342a9814f127a0192017c02f00020064784402f806a000400c89ff058e00047344019806a018c015800b003200dc065804701b6037c017806300160cd40648ac901b221043df404780c6002c70b4037829a1a4403180ad13fe1f5410a80748033108401a80630016005401580570d26006407c8001006a018c3c6829301a100662108a0d015a0062015c057006a00ac0238063002a00dc19a8ac9092608546028912806f00dc031800b028200540854047805600d401380630002005405f8e84806f009c05f4021806a00660928062800300d40008021003100ae13a8691006d00862dc80630d222b246b382150229006e00780e8803300046a587830003000401a4007805602fa000c00701d6006c003801900ae03d405f8eed0002008446e401b80c6001c34681bb0032015c1de801b1e562c7405f81911c2e000401080270512033c6cd80ed1bc1006e346801b0032015c031800703760ef405f80010042009c38d874f1ae2367c7df81fd1b41006e003801900ae02fc00080210e9e368c2e98d9c800f006402b8063002a01640038f671b06006c3a78e888037006402b804700c500660318015003201641dc8912803324e423e83f500c61e941e1843910c6161425e81bb07ba026400d8019180a068c29285af01c6096c5f4817f0c0e110c7ab897104f101760cc81cf166a2664006819d134a0ac44c4873702e5016e197800f04a2019c33f86ab032d00d6338868d006a3a0402e80151d32015c3488b0d00b63b3c0e8818b053e065a02dc0351d02005402d83bd00ba048405c83691342350202ece3700b6017476783f30d2205dc76b405d806a3a0400a8e9903a202243f1405b8ce2017402d8ece80bb00d47408015166a3a6202dc0351d02005474c86911dae3b1c3468ed51a82059c02b80e51c6d014e086840b0746193c306404f833207340048139069e0672020c00900c202040ba403b821a102c2068009077e219c06640358ce21a440c48085005238dc76b82cd0dea3502014c0fd0076361401480351d62018c74c8203001e3ae4197811e8077025c05e40298d261a3475f803b1d4a00d47588ebb0082361434880288083015c01180d31a7d00a60318e99006a3ac402b803b1d4a09d40148dc11d7a313c628820317da0dd441f81ed009e0a5414b8315042e05dc2868a3f039500ee02d80351d62010475b817b031200ea01ac053006a3a94719805d00823adc23683e700b60fc40bb80571f1a00e475a405d806a3a946c2807f00ae022c75c80631d32080c21081890d26050c10c879d00b9022e0208eb700c63a64348868d10a23ad44948bec80ff018c74c8e3300823adc03f8eb90d223af45f6817703720fc451d837680ff0f5464786910935013e0318e990406313c628827517da40640f78375052a0a5c349804f1d7d00e61f88929202500d60c484210072018c74c803500be027a01ac2030d1a3aec80c80351c0100e64638038808301040458ea48083028403f80570262081403181891d3a01040078eb9065e14ec0f640a1826201fc02b868d1d7608140508f8d0872029a050cf8b026101fe098820501423aec1ea80fd0d221a4c24d8ebf00fe0f7201dc6910d2600ec75e40a18d1a03f2045ce33011602c405580a0811703f4061805a8053015c01480d3006d015e0638107018e3a1c02b80110f8e022c6cc80f31e45041e0428eac803b326c00e404d81c20b541d0839d0d261a4464d824503623f0447d804b065a08f432f404b809a2ac402583d281c3067414f8106818f1f841fe8e6b002a3ab470a811916ba0a8c0a940579d92018c08480570117255c022821280af2c1477180570be23c5a02bcd991e0a2c14771842100c6067c04587c71e46005425d80f8806f00dc0638d3f1a96356c6ae808500ae357c0e88089100d015e6b380e100ae358a070cd6710ea1a3415e8d6501c225b20a1c063010a076401c8e991b0a106c75f4037802235040638d4b006e35746ac800b0286)))) (q (q (ReplayFast.packedGroup 5 0x21ec01a8d8e801f001c04280271f6a003c011802f00620664086864300260092019c007010a009c7da800f004600bc0188199021a190c0098d0d0066353c012c025011a05f2019c84d000100be0428009166a407c02480da8047008c013808500122cd4024901f0bb9008e01b802f006e00cc013800f00463c0c6a88b8d1de5008e00380270012021459a8199039a1a1c7da800f0062069c086840b081a013c011403d9a9a354c8098d54806f001c04280271f6a003c0188199039a002459a8025006e261404e8695027e040a019c007010a009c7da800f006206640d381cd021a102c2068009166a00cc012851108d2057c01b86eb0992266a01bc0850332069c06b8efa8067000401782091df100be00380270012021459a8199039a1a1c7da800f0062069c086840b081a013c6c880238cc2061c255808302b20104091400f800202140cc81b9021a0fc459a8fb507aa003c01680230026262c019802f099608246c88001041200d67a88d8c806702140cc810d001e004c4c58b351b9a372c0218dce805f000410c879a804f021401c8026805704cc40380ab07f605dc7104017800239347278d2f1bee35e41fd808f0412005c05d803c804f021459a8145004e0b6416980850ff20fa403d812e804f051402b809513760fa4054903d035604aa010c4450109006e005801b004200ac01a8057004e1a44346880707ea0f141cd817700d900ae00d800b166a002c00d802f0072002c00d8021005600bc0198027006e029470440378012036c05788d8806700fc013842b004e016401981711c3d00ce02c8027007e011c00482bd027638640198b0d0d2204d4710804101ee37dc4b686e701ce0374465403380e200cc70480370372035202cc027007e011c038808f0066016434b84e70a0202bc09d87f700121a4407b813d0bea028c42a80ef1342393202cc94b0d1a0472023cd611a56011c3c98d650d1a02bc6a540479a56347400483f1022e22542e180590982011c26a89d880b300041f8889508fa002415e8d5f00b209c46b18a191472180c31d805b0e561a8202dc0011aca23b453386890d1a0c6c08d4059801e01ba01fc001004e189402c83f1026e00fc01982090896016c6af82a51ac6003c05b405b87fe04ca01fc0270012016431283f1026e00fc68783ff1b39016601380590012036c80f87e880b3112c1e14047800e00240e884c10702016a01fd01f01b500e616a80e0806f1674592402f8016006c010802b006a00040cc81d10372009c087802f006e2c2c306402f804e00bc0cc81b903a21a3401c80010c1a0854013802f033206e40e8810f0d1a011c34881cf03e2) (ReplayFast.packedGroup 4 0x14c018886701fd00260428fb3001e06dc5dd800c800b007c059801f002e02140098021001200143f380571f66003c4dd8eed166a0f8c13f8ef707f62fe407281570a0e3bfc00e8efa803f004c01081451c7d0076371807300aa04a200bc0850026008459a8017014a34b200bc001010a004c0108009000a1f9c59a80571376352c6af8d651aba02d403483e31a66359c6b080450d1e343c11f8d688027021400f8fb500ae004c64d801d0ffa0384349810f166a0e741d089bb0046066447d80510096051c026832d024e005c794814f0922019200fc013003e036a011c5e70bca01da00bc00100ae26ec1128f288027004c48c80da8027021400980570082008c3fe40138026021405987f9166a1a440154013810a004c0ce8017053e1ff200bc085033207340dc8897033a04ec00782b90d261444403813308c6262433386850c1e00341fd860d00ad004e0428b3501b62464052800f0026183402b87f9002e043a009c0851232225c0ac800f068a1fe43498287053e003403c838705e2004c091802d025a051a007c025001e24641f44025801e246401080da801f021401c800e80470564349801301b5003e0428b35014a003a009c0851f6a013c0168123028e16ec2de86f6801f37240198027004600bc0428199037204341f88b35001e)) (q (ReplayFast.packedGroup 3 0x4c010800300ae001c004800d202e407c49b8831000226ec7788eef02023bca006c0070006015c0a28085000a2cd40098021001e002400683f1079e10e400b8ef9000200746c689031b210076000857714fa08946a84017800235bc6e6820902090036000800d1ade372c6e78dcd1ea215dc0dc81ae801b0d8402b40078006051404280050026008408c83a10012015c042807113762cd40038b391dde24dc66f8d48800f015c1f8887707b618f422c8936800700040a2808500263ecc0028b3504fe008400788b30c1a04340248003037208541f8807d007a15dc43d80711b99000e0038085166a0124001800f0076) (q (ReplayFast.packedGroup 1 0x1600280290005001604281890007006c0058015000602f400c800380061a343fe80031f3a0212001c0130006246401083e8800705140428005166a) (ReplayFast.packedGroup 0 0x3000a205c00280110001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34783 : (runProg 6 (evenMask 217) (s34783,get4 s34783 0) p34783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h53 h66 h68 h75 h86 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u159 := (R Z3608 u196 196)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s34783 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1100,(R Z5464 u86 86),Z1100,Z1100⟩,⟨Z1837,Z6308,Z1837,Z1837⟩,⟨Z2628,(R (R Z7220 u41 41) u105 105),Z2628,Z2628⟩⟩,⟨⟨Z347,(R Z4801 u86 86),Z347,Z347⟩,⟨(R u121 Z1284 121),Z5696,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z1980,Z6504,Z1980,Z1980⟩,⟨Z2888,(R (R Z7505 u41 41) u105 105),Z2888,Z2888⟩⟩,⟨⟨Z618,Z5087,Z618,Z618⟩,⟨(R u96 Z1452 96),Z5849,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2186 u105 105),Z6692,(R Z2186 u105 105),(R Z2186 u105 105)⟩,⟨Z3101,(R (R Z7717 u41 41) u105 105),Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5305,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1603 96),(R (R Z6073 u41 41) u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),Z6951,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3831,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1162,(R Z5501 u86 86),Z1162,Z1162⟩,⟨Z1871,Z6352,Z1871,Z1871⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7276 u41 41) u105 105),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨(R Z400 u68 68),Z4854,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1339,Z5733,Z1339,Z1339⟩,⟨Z2015,Z6552,Z2015,Z2015⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7584,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z666 u73 73),Z5148,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1489,Z5869,Z1489,Z1489⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z6744 u68 68),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨(R u121 Z3138 121),(R (R Z7780 u41 41) u105 105),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5355,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1645 96),Z6118,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),(R (R Z7018 u41 41) u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3341⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3881,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1190,Z5548,Z1190,Z1190⟩,⟨Z1930,Z6402,Z1930,Z1930⟩,⟨(R (R Z2786 u86 86) u114 114),(R Z7347 u75 75),(R (R Z2786 u86 86) u114 114),(R (R Z2786 u86 86) u114 114)⟩⟩,⟨⟨Z472,Z4916,Z472,Z472⟩,⟨Z1370,Z5764,Z1370,Z1370⟩,⟨(R u48 Z2038 48),(R (R Z6601 u41 41) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3006,(R (R Z7636 u41 41) u105 105),Z3006,Z3006⟩⟩,⟨⟨Z714,Z5203,Z714,Z714⟩,⟨Z1516,(R Z5978 u68 68),Z1516,Z1516⟩,⟨(R u112 Z2279 112),(R (R (R Z6822 u41 41) u68 68) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3191,(R (R Z7826 u41 41) u105 105),Z3191,Z3191⟩⟩,⟨⟨Z999,Z5405,Z999,Z999⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6166,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2431 112),(R (R Z7100 u41 41) u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3455⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4757,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1216 32),Z5583,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1960,Z6448,Z1960,Z1960⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7437 u41 41) u105 105),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z519,Z5020,Z519,Z519⟩,⟨(R Z1410 u75 75),Z5814,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u112 Z2074 112),(R (R Z6639 u41 41) u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,Z7697,Z3044,Z3044⟩⟩,⟨⟨Z746,Z5263,Z746,Z746⟩,⟨(R u96 Z1561 96),(R Z6024 u68 68),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2329,(R (R (R Z6864 u41 41) u68 68) u105 105),Z2329,Z2329⟩,Z3228⟩,⟨⟨(R Z1039 u68 68),(R Z5434 u86 86),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1796,(R Z6260 u75 75),Z1796,Z1796⟩,⟨(R u48 Z2471 48),(R (R Z7145 u41 41) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1105,(R Z5470 u86 86),Z1105,Z1105⟩,⟨Z1844,Z6319,Z1844,Z1844⟩,⟨Z2648,(R (R Z7241 u41 41) u105 105),Z2648,Z2648⟩⟩,⟨⟨Z351,(R Z4807 u86 86),Z351,Z351⟩,⟨Z1307,Z5705,Z1307,Z1307⟩,⟨Z1990,Z6516,Z1990,Z1990⟩,⟨(R u121 (R u113 Z2921 113) 121),(R (R Z7539 u41 41) u105 105),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨(R u9 Z624 9),Z5103,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1466,Z5856,Z1466,Z1466⟩,⟨Z2206,Z6712,Z2206,Z2206⟩,⟨Z3108,(R (R Z7741 u41 41) u105 105),Z3108,Z3108⟩⟩,⟨⟨Z883,Z5312,Z883,Z883⟩,⟨(R u96 Z1607 96),Z6084,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),Z6983,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1173,(R Z5506 u86 86),Z1173,Z1173⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6372,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2749,(R (R (R Z7300 u41 41) u75 75) u105 105),Z2749,Z2749⟩⟩,⟨⟨(R Z405 u68 68),Z4865,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1347,Z5742,Z1347,Z1347⟩,⟨Z2019,Z6568,Z2019,Z2019⟩,⟨(R u121 Z2973 121),Z7596,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z671,Z5183,Z671,Z671⟩,⟨Z1502,Z5879,Z1502,Z1502⟩,⟨(R u48 Z2248 48),(R Z6755 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3155 u117 117),(R (R Z7799 u41 41) u105 105),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z968,Z5368,Z968,Z968⟩,⟨(R u96 Z1649 96),Z6136,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),(R Z7037 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3397⟩⟩,⟨⟨⟨Z282,Z3885,Z282,Z282⟩,⟨Z1194,Z5557,Z1194,Z1194⟩,⟨Z1940,Z6416,Z1940,Z1940⟩,⟨Z2797,(R (R (R Z7363 u41 41) u75 75) u105 105),Z2797,Z2797⟩⟩,⟨⟨Z498,Z4932,Z498,Z498⟩,⟨Z1378,Z5775,Z1378,Z1378⟩,⟨(R u48 Z2045 48),Z6610,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R Z7653 u41 41) u105 105),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z720,(R Z5211 u86 86),Z720,Z720⟩,⟨(R u32 Z1522 32),(R Z5992 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),(R Z6831 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3203,(R (R Z7830 u41 41) u105 105),Z3203,Z3203⟩⟩,⟨⟨Z1009,Z5414,Z1009,Z1009⟩,⟨Z1749,Z6188,Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R (R Z7121 u41 41) u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3462⟩⟩,⟨⟨⟨Z331,Z4767,Z331,Z331⟩,⟨(R u96 Z1232 96),Z5649,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1967,Z6460,Z1967,Z1967⟩,⟨Z2841,(R (R Z7446 u41 41) u105 105),Z2841,Z2841⟩⟩,⟨⟨(R u9 Z528 9),Z5053,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1419 32),Z5825,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2158 u41 41),(R (R Z6648 u41 41) u105 105),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3060,Z7702,Z3060,Z3060⟩⟩,⟨⟨Z764,Z5267,Z764,Z764⟩,⟨(R u32 Z1575 32),Z6036,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,(R (R (R Z6868 u41 41) u68 68) u105 105),Z2336,Z2336⟩,Z3235⟩,⟨⟨Z1044,(R Z5438 u86 86),Z1044,Z1044⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z6267 u41 41) u75 75) u105 105),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2475 112),(R (R Z7154 u41 41) u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨Z160,Z3760,Z160,Z160⟩,⟨Z1119,(R Z5479 u86 86),Z1119,Z1119⟩,⟨Z1850,(R (R Z6323 u41 41) u105 105),Z1850,Z1850⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7255,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z365,(R Z4811 u86 86),Z365,Z365⟩,⟨Z1317,Z5720,Z1317,Z1317⟩,⟨Z1996,Z6532,Z1996,Z1996⟩,⟨(R u121 (R u113 Z2934 113) 121),(R (R Z7548 u41 41) u105 105),(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨(R u9 Z631 9),Z5114,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1477,Z5860,Z1477,Z1477⟩,⟨Z2214,(R Z6727 u68 68),Z2214,Z2214⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R Z7751 u41 41) u105 105),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z5323 u86 86),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1629 32),Z6100,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),Z6988,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨Z244,Z3864,Z244,Z244⟩,⟨Z1180,Z5529,Z1180,Z1180⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6376 u41 41) u105 105),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7323 u75 75),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4893,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1351,Z5746,Z1351,Z1351⟩,⟨Z2023,(R (R Z6576 u41 41) u105 105),Z2023,Z2023⟩,⟨(R u121 Z2982 121),(R (R Z7605 u41 41) u105 105),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z694,Z5188,Z694,Z694⟩,⟨Z1507,Z5946,Z1507,Z1507⟩,⟨(R u48 Z2255 48),(R Z6779 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3165,(R (R Z7818 u41 41) u105 105),Z3165,Z3165⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5376,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1653 96),(R (R Z6144 u41 41) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),(R Z7057 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3433⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R Z4736 u86 86),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z1198,Z5564,Z1198,Z1198⟩,⟨Z1951,(R (R Z6423 u41 41) u105 105),Z1951,Z1951⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z7379 u41 41) u75 75) u105 105),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4948,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1388,Z5785,Z1388,Z1388⟩,⟨(R u112 Z2058 112),Z6624,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z3028 121),(R (R Z7668 u41 41) u105 105),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z735,(R Z5221 u86 86),Z735,Z735⟩,⟨(R u32 Z1533 32),(R (R (R Z6002 u41 41) u68 68) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2304,(R Z6835 u68 68),Z2304,Z2304⟩,Z3207⟩,⟨⟨Z1019,(R Z5418 u86 86),Z1019,Z1019⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6212,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2456 48),Z7126,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3467⟩⟩,⟨⟨⟨Z335,Z4778,Z335,Z335⟩,⟨(R u96 Z1245 96),Z5668,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1971,Z6472,Z1971,Z1971⟩,⟨Z2865,(R (R Z7469 u41 41) u105 105),Z2865,Z2865⟩⟩,⟨⟨Z588,Z5062,Z588,Z588⟩,⟨(R u32 Z1430 32),Z5829,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2177,Z6664,Z2177,Z2177⟩,⟨Z3073,Z7707,Z3073,Z3073⟩⟩,⟨⟨(R Z773 u75 75),Z5279,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1580 32),Z6048,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2343 u105 105),(R (R Z6894 u41 41) u105 105),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3252⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z5442 u86 86),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1818,(R Z6276 u75 75),Z1818,Z1818⟩,⟨(R u112 Z2479 112),Z7159,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3764,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1152,(R Z5486 u86 86),Z1152,Z1152⟩,⟨Z1865,Z6336,Z1865,Z1865⟩,⟨Z2674,(R (R Z7272 u41 41) u105 105),Z2674,Z2674⟩⟩,⟨⟨Z378,Z4843,Z378,Z378⟩,⟨Z1327,Z5727,Z1327,Z1327⟩,⟨Z2007,(R (R Z6542 u41 41) u105 105),Z2007,Z2007⟩,⟨Z2958,(R (R Z7571 u41 41) u105 105),Z2958,Z2958⟩⟩,⟨⟨Z652,Z5144,Z652,Z652⟩,⟨Z1483,Z5865,Z1483,Z1483⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z6739 u68 68),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R u121 Z3132 121),(R (R Z7776 u41 41) u105 105),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R (R (R Z932 u66 66) u81 81) u86 86) u114 114),Z5334,(R (R (R (R Z932 u66 66) u81 81) u86 86) u114 114),(R (R (R (R Z932 u66 66) u81 81) u86 86) u114 114)⟩,⟨(R u32 Z1640 32),(R Z6108 u75 75),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2385 112),(R (R Z7002 u41 41) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3333⟩⟩,⟨⟨⟨Z263,Z3877,Z263,Z263⟩,⟨Z1186,Z5540,Z1186,Z1186⟩,⟨Z1924,Z6392,Z1924,Z1924⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7342 u75 75),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z459,Z4904,Z459,Z459⟩,⟨Z1356,Z5751,Z1356,Z1356⟩,⟨Z2028,Z6588,Z2028,Z2028⟩,⟨Z2991,(R (R Z7614 u41 41) u105 105),Z2991,Z2991⟩⟩,⟨⟨Z703,(R Z5193 u86 86),Z703,Z703⟩,⟨Z1512,(R Z5960 u68 68),Z1512,Z1512⟩,⟨(R u112 Z2269 112),(R Z6803 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3181,(R (R Z7822 u41 41) u105 105),Z3181,Z3181⟩⟩,⟨⟨Z989,Z5391,Z989,Z989⟩,⟨(R u96 Z1657 96),Z6156,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),Z7071,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3439⟩⟩,⟨⟨⟨Z308,Z4749,Z308,Z308⟩,⟨(R u32 Z1206 32),Z5576,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1956,Z6434,Z1956,Z1956⟩,⟨Z2823,(R (R Z7404 u41 41) u105 105),Z2823,Z2823⟩⟩,⟨⟨(R u9 Z513 9),(R Z4959 u86 86),(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1404,Z5792,Z1404,Z1404⟩,⟨(R u112 Z2067 112),(R (R Z6634 u41 41) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,(R (R Z7672 u41 41) u105 105),Z3035,Z3035⟩⟩,⟨⟨Z739,Z5252,Z739,Z739⟩,⟨(R u96 Z1548 96),(R Z6014 u68 68),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,(R (R (R Z6841 u41 41) u68 68) u105 105),Z2311,Z2311⟩,Z3222⟩,⟨⟨Z1030,(R Z5430 u86 86),Z1030,Z1030⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6244 u75 75),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2461 48),Z7131,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3533⟩⟩,⟨⟨⟨Z343,Z4794,Z343,Z343⟩,⟨(R u9 Z1260 9),Z5683,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z1975,Z6484,Z1975,Z1975⟩,⟨Z2870,(R (R Z7473 u41 41) u105 105),Z2870,Z2870⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5068,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R u96 Z1445 96),Z5833,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2182,Z6678,Z2182,Z2182⟩,⟨Z3080,(R (R Z7713 u41 41) u105 105),Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5298,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1599 96),Z6062,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2347 u105 105),(R (R (R Z6925 u41 41) u75 75) u105 105),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3256⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u117 117),(R Z5455 u86 86),(R (R (R Z1093 u81 81) u86 86) u117 117),(R (R (R Z1093 u81 81) u86 86) u117 117)⟩,⟨Z1825,(R Z6292 u75 75),Z1825,Z1825⟩,⟨(R u112 Z2483 112),Z7192,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3710,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1101,(R Z5467 u86 86),Z1101,Z1101⟩,⟨Z1839,Z6310,Z1839,Z1839⟩,⟨Z2645,(R (R Z7231 u41 41) u105 105),Z2645,Z2645⟩⟩,⟨⟨Z348,(R Z4802 u86 86),Z348,Z348⟩,⟨(R u121 Z1287 121),Z5700,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z1984,(R (R Z6506 u41 41) u105 105),Z1984,Z1984⟩,⟨Z2890,(R (R Z7515 u41 41) u105 105),Z2890,Z2890⟩⟩,⟨⟨(R u9 Z619 9),(R Z5089 u86 86),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1456 96),Z5852,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2187 u105 105),Z6696,(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3103,Z7723,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5306,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1604 96),(R (R Z6074 u41 41) u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),(R (R Z6952 u41 41) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3832,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1163,(R Z5502 u86 86),Z1163,Z1163⟩,⟨Z1873,Z6356,Z1873,Z1873⟩,⟨(R Z2680 u114 114),(R (R Z7277 u41 41) u105 105),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z401 u68 68),Z4857,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1341,Z5738,Z1341,Z1341⟩,⟨Z2016,Z6556,Z2016,Z2016⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7587,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z667 u73 73),Z5160,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1497,Z5870,Z1497,Z1497⟩,⟨Z2242,(R Z6745 u68 68),Z2242,Z2242⟩,⟨(R u121 Z3143 121),(R (R Z7781 u41 41) u105 105),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5357,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1646 96),Z6120,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),(R (R Z7019 u41 41) u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3393⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3882,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1191,Z5550,Z1191,Z1191⟩,⟨Z1931,Z6404,Z1931,Z1931⟩,⟨Z2787,(R Z7348 u75 75),Z2787,Z2787⟩⟩,⟨⟨Z475,Z4921,Z475,Z475⟩,⟨Z1374,Z5765,Z1374,Z1374⟩,⟨(R u48 Z2039 48),(R (R Z6604 u41 41) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3009,Z7642,Z3009,Z3009⟩⟩,⟨⟨Z715,Z5204,Z715,Z715⟩,⟨Z1517,(R Z5980 u68 68),Z1517,Z1517⟩,⟨(R u112 Z2280 112),(R Z6823 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3193,(R (R Z7827 u41 41) u105 105),Z3193,Z3193⟩⟩,⟨⟨Z1001,Z5410,Z1001,Z1001⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6168,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2432 112),(R (R Z7111 u41 41) u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3456⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4758,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1218 32),Z5585,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1962,Z6452,Z1962,Z1962⟩,⟨(R Z2838 u115 115),Z7439,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z522,Z5023,Z522,Z522⟩,⟨(R Z1411 u75 75),Z5816,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2076 112),(R (R Z6640 u41 41) u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3050 u115 115),(R (R Z7698 u41 41) u105 105),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z747,Z5264,Z747,Z747⟩,⟨(R Z1570 u86 86),(R Z6026 u68 68),(R Z1570 u86 86),(R Z1570 u86 86)⟩,⟨Z2330,(R (R (R Z6865 u41 41) u68 68) u105 105),Z2330,Z2330⟩,Z3229⟩,⟨⟨(R Z1040 u68 68),(R Z5435 u86 86),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1798,(R Z6264 u75 75),Z1798,Z1798⟩,⟨(R u112 Z2472 112),Z7150,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3735,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1114,(R Z5473 u86 86),Z1114,Z1114⟩,⟨Z1845,Z6320,Z1845,Z1845⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7242,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z352,(R Z4808 u86 86),Z352,Z352⟩,⟨Z1309,Z5706,Z1309,Z1309⟩,⟨Z1991,Z6520,Z1991,Z1991⟩,⟨(R u121 (R u113 Z2924 113) 121),Z7541,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨(R u9 Z625 9),Z5104,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1471,Z5857,Z1471,Z1471⟩,⟨Z2208,(R Z6717 u68 68),Z2208,Z2208⟩,⟨Z3109,(R (R Z7748 u41 41) u105 105),Z3109,Z3109⟩⟩,⟨⟨Z894,(R Z5313 u86 86),Z894,Z894⟩,⟨(R u96 Z1608 96),Z6088,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),(R (R Z6985 u41 41) u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1175,(R Z5507 u86 86),Z1175,Z1175⟩,⟨Z1899,(R (R Z6373 u41 41) u105 105),Z1899,Z1899⟩,⟨Z2750,(R (R (R Z7313 u41 41) u75 75) u105 105),Z2750,Z2750⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4868,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1348,Z5743,Z1348,Z1348⟩,⟨Z2020,Z6570,Z2020,Z2020⟩,⟨(R u121 Z2976 121),Z7597,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z676,Z5184,Z676,Z676⟩,⟨Z1503,Z5906,Z1503,Z1503⟩,⟨(R u48 Z2249 48),(R (R (R Z6757 u41 41) u68 68) u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R (R Z7800 u41 41) u105 105),Z3158,Z3158⟩⟩,⟨⟨Z970,Z5371,Z970,Z970⟩,⟨(R u96 Z1650 96),Z6138,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),(R (R Z7046 u41 41) u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3399⟩⟩,⟨⟨⟨Z288,Z3886,Z288,Z288⟩,⟨Z1195,Z5560,Z1195,Z1195⟩,⟨Z1943,Z6418,Z1943,Z1943⟩,⟨Z2807,(R (R (R Z7370 u41 41) u75 75) u105 105),Z2807,Z2807⟩⟩,⟨⟨Z501,Z4934,Z501,Z501⟩,⟨Z1379,Z5776,Z1379,Z1379⟩,⟨(R u48 Z2047 48),Z6612,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7656,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z721,(R Z5213 u86 86),Z721,Z721⟩,⟨(R u32 Z1523 32),(R Z5996 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z6832 u41 41) u68 68) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3204,(R (R Z7831 u41 41) u105 105),Z3204,Z3204⟩⟩,⟨⟨Z1014,Z5415,Z1014,Z1014⟩,⟨(R (R Z1759 u97 97) u114 114),Z6192,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2436 112),Z7122,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3463⟩⟩,⟨⟨⟨Z332,(R Z4769 u86 86),Z332,Z332⟩,⟨(R u96 Z1235 96),Z5652,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1968,Z6462,Z1968,Z1968⟩,⟨Z2853,(R (R Z7454 u41 41) u105 105),Z2853,Z2853⟩⟩,⟨⟨Z531,Z5055,Z531,Z531⟩,⟨(R u32 Z1420 32),Z5826,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2159 u41 41),(R (R Z6652 u41 41) u105 105),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3061,Z7703,Z3061,Z3061⟩⟩,⟨⟨Z765,Z5272,Z765,Z765⟩,⟨(R u32 Z1576 32),(R Z6040 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,(R Z6869 u68 68),Z2337,Z2337⟩,Z3236⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),(R Z5439 u86 86),(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R (R Z6268 u41 41) u75 75) u105 105),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2476 112),(R (R Z7155 u41 41) u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨Z161,Z3761,Z161,Z161⟩,⟨Z1121,(R Z5480 u86 86),Z1121,Z1121⟩,⟨Z1852,(R (R Z6324 u41 41) u105 105),Z1852,Z1852⟩,⟨Z2671,Z7256,Z2671,Z2671⟩⟩,⟨⟨Z366,(R Z4812 u86 86),Z366,Z366⟩,⟨Z1321,Z5721,Z1321,Z1321⟩,⟨Z1997,Z6536,Z1997,Z1997⟩,⟨(R u121 (R u113 Z2937 113) 121),(R (R Z7549 u41 41) u105 105),(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨Z634,Z5139,Z634,Z634⟩,⟨Z1480,Z5861,Z1480,Z1480⟩,⟨Z2223,(R Z6731 u68 68),Z2223,Z2223⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R Z7752 u41 41) u105 105),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z5324 u86 86),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1631 32),Z6102,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2376 112),Z6989,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1181,Z5534,Z1181,Z1181⟩,⟨(R (R Z1920 u97 97) u117 117),Z6380,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z7325 u41 41) u75 75) u105 105),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4900,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1353,Z5748,Z1353,Z1353⟩,⟨Z2024,Z6580,Z2024,Z2024⟩,⟨Z2984,Z7608,Z2984,Z2984⟩⟩,⟨⟨Z695,Z5189,Z695,Z695⟩,⟨Z1508,Z5951,Z1508,Z1508⟩,⟨(R u48 Z2259 48),(R (R (R Z6786 u41 41) u68 68) u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3166,(R (R Z7819 u41 41) u105 105),Z3166,Z3166⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5380,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u96 Z1654 96),Z6148,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7061 u41 41) u75 75) u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3434⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4742,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z1199,Z5565,Z1199,Z1199⟩,⟨Z1953,(R (R Z6424 u41 41) u105 105),Z1953,Z1953⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z7380 u41 41) u75 75) u105 105),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z508 u73 73),Z4951,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1395,Z5786,Z1395,Z1395⟩,⟨(R u112 Z2061 112),Z6628,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z3029 121),(R (R Z7669 u41 41) u105 105),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z736,Z5230,Z736,Z736⟩,⟨(R u32 Z1534 32),(R (R (R Z6004 u41 41) u68 68) u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2305,(R Z6836 u68 68),Z2305,Z2305⟩,Z3208⟩,⟨⟨Z1022,(R Z5422 u86 86),Z1022,Z1022⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6224,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2457 48),Z7127,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3510⟩⟩,⟨⟨⟨Z336,Z4779,Z336,Z336⟩,⟨(R u96 Z1247 96),Z5669,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1972,Z6474,Z1972,Z1972⟩,⟨Z2866,(R (R Z7470 u41 41) u105 105),Z2866,Z2866⟩⟩,⟨⟨Z590,Z5064,Z590,Z590⟩,⟨(R u32 Z1432 32),Z5830,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2178,Z6668,Z2178,Z2178⟩,⟨Z3075,Z7708,Z3075,Z3075⟩⟩,⟨⟨Z774,Z5280,Z774,Z774⟩,⟨(R u32 Z1581 32),Z6052,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2344 u105 105),Z6895,(R Z2344 u105 105),(R Z2344 u105 105)⟩,Z3253⟩,⟨⟨(R (R Z1089 u81 81) u86 86),(R Z5451 u86 86),(R (R Z1089 u81 81) u86 86),(R (R Z1089 u81 81) u86 86)⟩,⟨Z1821,(R Z6280 u75 75),Z1821,Z1821⟩,⟨(R u112 Z2480 112),(R Z7174 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3827,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1159,(R Z5487 u86 86),Z1159,Z1159⟩,⟨(R Z1866 u68 68),Z6340,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7273 u41 41) u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z379,Z4846,Z379,Z379⟩,⟨Z1335,Z5728,Z1335,Z1335⟩,⟨Z2009,(R (R Z6543 u41 41) u105 105),Z2009,Z2009⟩,⟨Z2959,Z7579,Z2959,Z2959⟩⟩,⟨⟨Z654,Z5145,Z654,Z654⟩,⟨Z1484,Z5866,Z1484,Z1484⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z6740 u68 68),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3134,(R (R Z7777 u41 41) u105 105),Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5336,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1642 32),Z6112,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),(R (R Z7009 u41 41) u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3335⟩⟩,⟨⟨⟨Z267,Z3878,Z267,Z267⟩,⟨Z1187,Z5541,Z1187,Z1187⟩,⟨Z1925,Z6396,Z1925,Z1925⟩,⟨(R (R (R Z2782 u86 86) u114 114) u117 117),(R Z7344 u75 75),(R (R (R Z2782 u86 86) u114 114) u117 117),(R (R (R Z2782 u86 86) u114 114) u117 117)⟩⟩,⟨⟨(R u9 Z460 9),Z4910,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1359,Z5752,Z1359,Z1359⟩,⟨Z2030,Z6592,Z2030,Z2030⟩,⟨(R Z2998 u114 114),(R (R Z7615 u41 41) u105 105),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z704,Z5196,Z704,Z704⟩,⟨Z1513,(R Z5964 u68 68),Z1513,Z1513⟩,⟨(R u112 Z2273 112),(R Z6805 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3182,(R (R Z7823 u41 41) u105 105),Z3182,Z3182⟩⟩,⟨⟨Z992,Z5393,Z992,Z992⟩,⟨(R u96 Z1658 96),Z6160,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),(R (R Z7075 u41 41) u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3451⟩⟩,⟨⟨⟨Z309,Z4750,Z309,Z309⟩,⟨(R u32 Z1209 32),Z5580,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1957,Z6436,Z1957,Z1957⟩,⟨Z2833,(R (R Z7416 u41 41) u105 105),Z2833,Z2833⟩⟩,⟨⟨(R u9 Z515 9),Z4984,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R Z1407 u75 75),Z5794,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2070 112),(R (R Z6636 u41 41) u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z3037 121),Z7674,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z740,Z5253,Z740,Z740⟩,⟨(R u96 Z1549 96),(R Z6016 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,(R (R (R Z6849 u41 41) u68 68) u105 105),Z2315,Z2315⟩,Z3223⟩,⟨⟨(R Z1036 u68 68),(R Z5431 u86 86),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6248 u75 75),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2462 48),Z7134,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3536⟩⟩,⟨⟨⟨Z344,Z4795,Z344,Z344⟩,⟨(R u9 Z1266 9),Z5684,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z1976,Z6488,Z1976,Z1976⟩,⟨Z2872,Z7492,Z2872,Z2872⟩⟩,⟨⟨(R Z614 u75 75),Z5071,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1446 96),Z5834,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2183 u105 105),Z6680,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3086,(R (R Z7714 u41 41) u105 105),Z3086,Z3086⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5302,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1600 96),Z6063,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2348,(R (R Z6939 u41 41) u105 105),Z2348,Z2348⟩,Z3257⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R Z5459 u86 86),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1828,Z6296,Z1828,Z1828⟩,⟨(R u112 Z2484 112),(R (R Z7195 u41 41) u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,(R Z5468 u86 86),Z1102,Z1102⟩,⟨Z1840,Z6312,Z1840,Z1840⟩,⟨Z2646,Z7239,Z2646,Z2646⟩⟩,⟨⟨Z349,(R Z4803 u86 86),Z349,Z349⟩,⟨(R u121 Z1293 121),Z5702,(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨Z1988,(R (R Z6508 u41 41) u105 105),Z1988,Z1988⟩,⟨Z2891,(R (R Z7524 u41 41) u105 105),Z2891,Z2891⟩⟩,⟨⟨Z621,(R Z5092 u86 86),Z621,Z621⟩,⟨(R u96 Z1457 96),Z5854,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2188,Z6700,Z2188,Z2188⟩,⟨Z3104,(R (R Z7734 u41 41) u105 105),Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5308,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1605 96),(R (R Z6076 u41 41) u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),(R (R Z6964 u41 41) u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3858,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1164,(R Z5503 u86 86),Z1164,Z1164⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6368,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2734,Z7282,Z2734,Z2734⟩⟩,⟨⟨Z403,Z4859,Z403,Z403⟩,⟨Z1342,Z5740,Z1342,Z1342⟩,⟨Z2017,Z6560,Z2017,Z2017⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7590 u41 41) u105 105),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z669 u73 73),Z5167,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1498,Z5871,Z1498,Z1498⟩,⟨(R u48 Z2243 48),(R Z6746 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u121 Z3144 121),(R (R Z7797 u41 41) u105 105),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5359,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1647 96),Z6124,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2401,(R (R Z7020 u41 41) u105 105),Z2401,Z2401⟩,Z3394⟩⟩,⟨⟨⟨Z275,Z3883,Z275,Z275⟩,⟨Z1192,Z5551,Z1192,Z1192⟩,⟨Z1932,Z6408,Z1932,Z1932⟩,⟨Z2795,(R Z7349 u75 75),Z2795,Z2795⟩⟩,⟨⟨Z478,Z4926,Z478,Z478⟩,⟨Z1375,Z5767,Z1375,Z1375⟩,⟨(R u48 Z2041 48),Z6606,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3018,Z7643,Z3018,Z3018⟩⟩,⟨⟨Z716,(R Z5208 u86 86),Z716,Z716⟩,⟨Z1518,(R Z5984 u68 68),Z1518,Z1518⟩,⟨(R u112 Z2281 112),(R Z6829 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3194,(R (R Z7828 u41 41) u105 105),Z3194,Z3194⟩⟩,⟨⟨Z1003,Z5411,Z1003,Z1003⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6175,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2433 112),Z7119,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3458⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4760,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1219 32),Z5586,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1963,Z6454,Z1963,Z1963⟩,⟨(R (R Z2839 u115 115) u117 117),Z7440,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u9 Z524 9),Z5040,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R Z1412 u75 75),Z5823,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2136,(R (R Z6642 u41 41) u105 105),Z2136,Z2136⟩,⟨Z3052,Z7699,Z3052,Z3052⟩⟩,⟨⟨Z748,Z5265,Z748,Z748⟩,⟨(R u32 Z1573 32),(R Z6028 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2331,(R (R (R Z6866 u41 41) u68 68) u105 105),Z2331,Z2331⟩,Z3232⟩,⟨⟨(R Z1041 u68 68),(R Z5436 u86 86),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1800,(R (R (R Z6265 u41 41) u75 75) u105 105),Z1800,Z1800⟩,⟨(R u112 Z2473 112),(R (R Z7152 u41 41) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨Z158,Z3758,Z158,Z158⟩,⟨Z1115,(R Z5476 u86 86),Z1115,Z1115⟩,⟨Z1846,(R (R Z6321 u41 41) u105 105),Z1846,Z1846⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7250 u41 41) u105 105),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z353,(R Z4809 u86 86),Z353,Z353⟩,⟨Z1312,Z5707,Z1312,Z1312⟩,⟨Z1993,Z6524,Z1993,Z1993⟩,⟨(R u121 (R u113 Z2928 113) 121),(R (R Z7546 u41 41) u105 105),(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩⟩,⟨⟨Z628,Z5106,Z628,Z628⟩,⟨Z1475,Z5858,Z1475,Z1475⟩,⟨Z2209,(R Z6720 u68 68),Z2209,Z2209⟩,⟨Z3115,(R (R Z7749 u41 41) u105 105),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z5314 u86 86),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1624,Z6092,Z1624,Z1624⟩,⟨(R u48 Z2363 48),Z6986,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3862,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1177,(R Z5508 u86 86),Z1177,Z1177⟩,⟨Z1901,(R (R Z6374 u41 41) u105 105),Z1901,Z1901⟩,⟨Z2754,(R Z7319 u75 75),Z2754,Z2754⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4877,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1349,Z5744,Z1349,Z1349⟩,⟨Z2021,Z6572,Z2021,Z2021⟩,⟨(R u121 Z2978 121),(R (R Z7598 u41 41) u105 105),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z680,Z5185,Z680,Z680⟩,⟨Z1504,Z5930,Z1504,Z1504⟩,⟨(R u48 Z2253 48),(R (R Z6768 u68 68) u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3163,(R (R Z7801 u41 41) u105 105),Z3163,Z3163⟩⟩,⟨⟨Z979,Z5372,Z979,Z979⟩,⟨(R u96 Z1651 96),Z6140,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),Z7047,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3405⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z4733,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1196,Z5562,Z1196,Z1196⟩,⟨Z1945,Z6420,Z1945,Z1945⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z7377 u41 41) u75 75) u105 105),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z504,(R Z4937 u86 86),Z504,Z504⟩,⟨Z1380,Z5783,Z1380,Z1380⟩,⟨(R u48 Z2048 48),Z6616,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z7660 u41 41) u105 105),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z723,(R Z5214 u86 86),Z723,Z723⟩,⟨(R u32 Z1531 32),(R Z5998 u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,(R Z6833 u68 68),Z2295,Z2295⟩,⟨Z3205,(R (R Z7832 u41 41) u105 105),Z3205,Z3205⟩⟩,⟨⟨Z1016,Z5416,Z1016,Z1016⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6206 u41 41) u105 105),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2437 112),Z7123,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3464⟩⟩,⟨⟨⟨Z333,Z4773,Z333,Z333⟩,⟨(R u96 Z1236 96),Z5658,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1969,(R (R Z6466 u41 41) u105 105),Z1969,Z1969⟩,⟨Z2861,(R (R Z7461 u41 41) u105 105),Z2861,Z2861⟩⟩,⟨⟨Z565,Z5056,Z565,Z565⟩,⟨(R u32 Z1425 32),Z5827,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2162,Z6656,Z2162,Z2162⟩,⟨Z3066,(R (R Z7705 u41 41) u105 105),Z3066,Z3066⟩⟩,⟨⟨Z766,Z5274,Z766,Z766⟩,⟨(R u32 Z1577 32),Z6042,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2341,Z6887,Z2341,Z2341⟩,Z3248⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z5440 u86 86),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6270 u75 75),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2477 112),(R (R Z7156 u41 41) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z3762,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1148,(R Z5483 u86 86),Z1148,Z1148⟩,⟨Z1856,Z6328,Z1856,Z1856⟩,⟨Z2672,(R (R Z7258 u41 41) u105 105),Z2672,Z2672⟩⟩,⟨⟨Z374,Z4817,Z374,Z374⟩,⟨Z1322,Z5723,Z1322,Z1322⟩,⟨Z2002,Z6540,Z2002,Z2002⟩,⟨(R u121 (R Z2942 u105 105) 121),(R (R Z7550 u41 41) u105 105),(R u121 (R Z2942 u105 105) 121),(R u121 (R Z2942 u105 105) 121)⟩⟩,⟨⟨(R u9 Z637 9),Z5140,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1481,Z5862,Z1481,Z1481⟩,⟨Z2232,(R Z6737 u68 68),Z2232,Z2232⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z7753 u41 41) u105 105),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R Z930 u66 66) u81 81) u86 86),(R Z5325 u86 86),(R (R (R Z930 u66 66) u81 81) u86 86),(R (R (R Z930 u66 66) u81 81) u86 86)⟩,⟨(R u32 Z1636 32),Z6104,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),Z6990,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z261,Z3874,Z261,Z261⟩,⟨Z1184,Z5537,Z1184,Z1184⟩,⟨(R (R Z1922 u97 97) u117 117),Z6384,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7328 u75 75),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4901,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1354,Z5749,Z1354,Z1354⟩,⟨Z2025,Z6584,Z2025,Z2025⟩,⟨Z2985,(R (R Z7612 u41 41) u105 105),Z2985,Z2985⟩⟩,⟨⟨Z697,Z5191,Z697,Z697⟩,⟨Z1509,(R Z5956 u68 68),Z1509,Z1509⟩,⟨(R u48 Z2260 48),(R (R (R Z6799 u41 41) u68 68) u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3175,(R (R Z7820 u41 41) u105 105),Z3175,Z3175⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5381,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u96 Z1655 96),Z6152,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2409 48),(R Z7062 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3436⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u86 86),Z4744,(R (R Z299 u66 66) u86 86),(R (R Z299 u66 66) u86 86)⟩,⟨Z1200,Z5573,Z1200,Z1200⟩,⟨Z1954,Z6428,Z1954,Z1954⟩,⟨Z2821,(R (R (R Z7381 u41 41) u75 75) u105 105),Z2821,Z2821⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z4953 u86 86),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1397,Z5787,Z1397,Z1397⟩,⟨(R u112 Z2064 112),(R (R Z6632 u41 41) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,(R (R Z7670 u41 41) u105 105),Z3031,Z3031⟩⟩,⟨⟨Z737,Z5242,Z737,Z737⟩,⟨(R u32 Z1535 32),(R Z6008 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2309,(R Z6837 u68 68),Z2309,Z2309⟩,Z3210⟩,⟨⟨Z1024,(R Z5423 u86 86),Z1024,Z1024⟩,⟨Z1765,Z6228,Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z7129,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3528⟩⟩,⟨⟨⟨Z341,(R Z4784 u86 86),Z341,Z341⟩,⟨Z1254,Z5678,Z1254,Z1254⟩,⟨Z1973,Z6476,Z1973,Z1973⟩,⟨Z2867,(R (R Z7471 u41 41) u105 105),Z2867,Z2867⟩⟩,⟨⟨Z591,Z5065,Z591,Z591⟩,⟨(R u96 Z1440 96),Z5831,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2179,Z6672,Z2179,Z2179⟩,⟨Z3077,Z7710,Z3077,Z3077⟩⟩,⟨⟨(R Z775 u75 75),Z5287,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1582 32),Z6054,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2345,Z6896,Z2345,Z2345⟩,Z3254⟩,⟨⟨(R (R (R Z1090 u81 81) u86 86) u117 117),(R Z5453 u86 86),(R (R (R Z1090 u81 81) u86 86) u117 117),(R (R (R Z1090 u81 81) u86 86) u117 117)⟩,⟨Z1822,(R Z6284 u75 75),Z1822,Z1822⟩,⟨(R u112 Z2481 112),(R Z7175 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,(R Z5493 u86 86),Z1160,Z1160⟩,⟨(R Z1869 u68 68),Z6344,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7274 u41 41) u105 105),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z382,Z4847,Z382,Z382⟩,⟨Z1336,Z5730,Z1336,Z1336⟩,⟨Z2010,(R (R Z6544 u41 41) u105 105),Z2010,Z2010⟩,⟨Z2962,(R (R Z7581 u41 41) u105 105),Z2962,Z2962⟩⟩,⟨⟨Z659,Z5146,Z659,Z659⟩,⟨Z1485,Z5867,Z1485,Z1485⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R (R Z6741 u41 41) u68 68) u105 105),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3135,(R (R Z7778 u41 41) u105 105),Z3135,Z3135⟩⟩,⟨⟨(R (R (R (R Z934 u66 66) u81 81) u86 86) u114 114),Z5337,(R (R (R (R Z934 u66 66) u81 81) u86 86) u114 114),(R (R (R (R Z934 u66 66) u81 81) u86 86) u114 114)⟩,⟨(R u96 Z1643 96),Z6114,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),(R (R Z7016 u41 41) u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3337⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3879,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1188,Z5543,Z1188,Z1188⟩,⟨Z1927,Z6398,Z1927,Z1927⟩,⟨(R (R (R Z2783 u86 86) u114 114) u117 117),(R Z7345 u75 75),(R (R (R Z2783 u86 86) u114 114) u117 117),(R (R (R Z2783 u86 86) u114 114) u117 117)⟩⟩,⟨⟨(R u9 Z463 9),Z4912,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1360,Z5757,Z1360,Z1360⟩,⟨(R u48 Z2032 48),Z6596,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2999,(R (R Z7616 u41 41) u105 105),Z2999,Z2999⟩⟩,⟨⟨Z706,Z5198,Z706,Z706⟩,⟨Z1514,(R (R Z5968 u68 68) u75 75),Z1514,Z1514⟩,⟨(R u112 Z2274 112),(R Z6807 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3184,(R (R Z7824 u41 41) u105 105),Z3184,Z3184⟩⟩,⟨⟨Z993,Z5394,Z993,Z993⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R u112 Z2429 112),(R (R Z7088 u41 41) u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3452⟩⟩,⟨⟨⟨Z310,Z4751,Z310,Z310⟩,⟨(R u32 Z1210 32),Z5581,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1958,Z6440,Z1958,Z1958⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7427 u41 41) u105 105),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u9 Z516 9),Z4993,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1408,Z5812,Z1408,Z1408⟩,⟨(R u112 Z2071 112),(R (R Z6637 u41 41) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3038 121),Z7688,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z741,Z5255,Z741,Z741⟩,⟨(R u96 Z1557 96),(R Z6020 u68 68),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2318 u41 41),(R (R (R Z6856 u41 41) u68 68) u105 105),(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3224⟩,⟨⟨Z1037,(R Z5432 u86 86),Z1037,Z1037⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6252 u75 75),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2463 48),Z7135,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3572⟩⟩,⟨⟨⟨Z345,(R Z4799 u86 86),Z345,Z345⟩,⟨(R (R (R Z1276 u17 17) u57 57) u153 153),Z5694,(R (R (R Z1276 u17 17) u57 57) u153 153),(R (R (R Z1276 u17 17) u57 57) u153 153)⟩,⟨Z1977,Z6492,Z1977,Z1977⟩,⟨Z2873,(R (R Z7494 u41 41) u105 105),Z2873,Z2873⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5072,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1450 96),Z5836,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2184 u105 105),Z6684,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3092,(R (R Z7715 u41 41) u105 105),Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5303,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1601 96),Z6064,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),Z6940,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3258⟩,⟨⟨Z1096,(R Z5460 u86 86),Z1096,Z1096⟩,⟨Z1832,Z6302,Z1832,Z1832⟩,⟨(R u112 Z2485 112),(R (R Z7208 u41 41) u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1104,(R Z5469 u86 86),Z1104,Z1104⟩,⟨Z1843,Z6315,Z1843,Z1843⟩,⟨Z2647,Z7240,Z2647,Z2647⟩⟩,⟨⟨Z350,(R Z4805 u86 86),Z350,Z350⟩,⟨(R (R Z1301 u73 73) u81 81),Z5704,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1989,Z6512,Z1989,Z1989⟩,⟨Z2892,(R (R Z7532 u41 41) u105 105),Z2892,Z2892⟩⟩,⟨⟨Z622,(R Z5101 u86 86),Z622,Z622⟩,⟨(R u96 Z1458 96),Z5855,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2189,Z6710,Z2189,Z2189⟩,⟨Z3105,Z7740,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5309,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1606 96),Z6080,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),(R (R Z6975 u41 41) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R Z5505 u86 86),Z1167,Z1167⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6370,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2748,(R Z7297 u75 75),Z2748,Z2748⟩⟩,⟨⟨(R Z404 u68 68),Z4863,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1343,Z5741,Z1343,Z1343⟩,⟨Z2018,Z6564,Z2018,Z2018⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7592,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z670 u73 73),Z5178,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1500,Z5872,Z1500,Z1500⟩,⟨(R u48 Z2247 48),(R Z6747 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3147,(R (R Z7798 u41 41) u105 105),Z3147,Z3147⟩⟩,⟨⟨Z967,Z5360,Z967,Z967⟩,⟨(R u96 Z1648 96),Z6128,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),(R (R Z7021 u41 41) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3395⟩⟩,⟨⟨⟨Z277,Z3884,Z277,Z277⟩,⟨Z1193,Z5553,Z1193,Z1193⟩,⟨Z1934,Z6414,Z1934,Z1934⟩,⟨Z2796,(R (R (R Z7355 u41 41) u75 75) u105 105),Z2796,Z2796⟩⟩,⟨⟨Z497,Z4928,Z497,Z497⟩,⟨Z1376,Z5772,Z1376,Z1376⟩,⟨(R u48 Z2044 48),Z6608,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z7645 u41 41) u105 105),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z719,(R Z5209 u86 86),Z719,Z719⟩,⟨Z1519,(R Z5988 u68 68),Z1519,Z1519⟩,⟨(R u112 Z2285 112),(R Z6830 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3202,(R (R Z7829 u41 41) u105 105),Z3202,Z3202⟩⟩,⟨⟨Z1005,Z5413,Z1005,Z1005⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6186,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2434 112),Z7120,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3460⟩⟩,⟨⟨⟨Z328,Z4763,Z328,Z328⟩,⟨(R u32 Z1221 32),Z5603,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1966,Z6456,Z1966,Z1966⟩,⟨Z2840,Z7443,Z2840,Z2840⟩⟩,⟨⟨(R u9 Z525 9),Z5046,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1418 32),Z5824,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2156,(R (R Z6644 u41 41) u105 105),Z2156,Z2156⟩,⟨Z3054,Z7701,Z3054,Z3054⟩⟩,⟨⟨Z749,Z5266,Z749,Z749⟩,⟨(R u32 Z1574 32),Z6032,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,(R (R (R Z6867 u41 41) u68 68) u105 105),Z2335,Z2335⟩,Z3234⟩,⟨⟨Z1042,(R Z5437 u86 86),Z1042,Z1042⟩,⟨Z1809,(R (R (R Z6266 u41 41) u75 75) u105 105),Z1809,Z1809⟩,⟨(R u112 Z2474 112),(R (R Z7153 u41 41) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨Z159,Z3759,Z159,Z159⟩,⟨Z1116,(R Z5478 u86 86),Z1116,Z1116⟩,⟨Z1847,(R (R Z6322 u41 41) u105 105),Z1847,Z1847⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7253,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z354,(R Z4810 u86 86),Z354,Z354⟩,⟨Z1316,Z5712,Z1316,Z1316⟩,⟨Z1994,Z6528,Z1994,Z1994⟩,⟨(R u121 (R u113 Z2930 113) 121),(R (R Z7547 u41 41) u105 105),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨(R u9 Z630 9),Z5107,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1476,Z5859,Z1476,Z1476⟩,⟨(R Z2211 u41 41),(R (R (R Z6724 u41 41) u68 68) u105 105),(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3121,(R (R Z7750 u41 41) u105 105),Z3121,Z3121⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z5317 u86 86),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1628 32),Z6096,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),Z6987,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3863,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1178,Z5526,Z1178,Z1178⟩,⟨Z1906,(R (R Z6375 u41 41) u105 105),Z1906,Z1906⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7321 u75 75),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4887,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1350,Z5745,Z1350,Z1350⟩,⟨Z2022,(R (R Z6574 u41 41) u105 105),Z2022,Z2022⟩,⟨(R u121 Z2979 121),Z7601,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z692,Z5186,Z692,Z692⟩,⟨Z1506,Z5938,Z1506,Z1506⟩,⟨(R u48 Z2254 48),(R (R (R (R Z6772 u41 41) u68 68) u75 75) u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3164,(R (R Z7802 u41 41) u105 105),Z3164,Z3164⟩⟩,⟨⟨(R Z983 u81 81),Z5374,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1652 96),(R (R Z6142 u41 41) u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),Z7051,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3432⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4734,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1197,Z5563,Z1197,Z1197⟩,⟨Z1950,(R (R Z6421 u41 41) u105 105),Z1950,Z1950⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z7378 u41 41) u75 75) u105 105),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4940,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1383,Z5784,Z1383,Z1383⟩,⟨(R u48 Z2050 48),Z6620,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z3026 121),(R (R Z7667 u41 41) u105 105),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z724,(R Z5217 u86 86),Z724,Z724⟩,⟨(R u32 Z1532 32),(R Z6000 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2303,(R Z6834 u68 68),Z2303,Z2303⟩,Z3206⟩,⟨⟨Z1017,Z5417,Z1017,Z1017⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z6208 u41 41) u105 105),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2453,Z7124,Z2453,Z2453⟩,Z3465⟩⟩,⟨⟨⟨Z334,Z4775,Z334,Z334⟩,⟨(R u96 Z1244 96),Z5661,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1970,(R (R Z6468 u41 41) u105 105),Z1970,Z1970⟩,⟨Z2864,(R (R Z7468 u41 41) u105 105),Z2864,Z2864⟩⟩,⟨⟨Z567,(R Z5058 u86 86),Z567,Z567⟩,⟨(R u32 Z1426 32),Z5828,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2176,Z6660,Z2176,Z2176⟩,⟨Z3067,Z7706,Z3067,Z3067⟩⟩,⟨⟨(R Z772 u75 75),Z5277,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1578 32),Z6044,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2342 u105 105),Z6890,(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3251⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z5441 u86 86),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6272 u75 75),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2478 112),(R (R Z7157 u41 41) u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z3763,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1151,(R Z5484 u86 86),Z1151,Z1151⟩,⟨Z1858,Z6332,Z1858,Z1858⟩,⟨Z2673,(R (R Z7265 u41 41) u105 105),Z2673,Z2673⟩⟩,⟨⟨Z377,Z4825,Z377,Z377⟩,⟨Z1325,Z5726,Z1325,Z1325⟩,⟨Z2004,(R (R Z6541 u41 41) u105 105),Z2004,Z2004⟩,⟨Z2946,(R (R Z7551 u41 41) u105 105),Z2946,Z2946⟩⟩,⟨⟨Z647,Z5143,Z647,Z647⟩,⟨Z1482,Z5864,Z1482,Z1482⟩,⟨(R Z2236 u105 105),(R Z6738 u68 68),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7769 u41 41) u105 105),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u114 114),Z5330,(R (R (R Z931 u81 81) u86 86) u114 114),(R (R (R Z931 u81 81) u86 86) u114 114)⟩,⟨(R u32 Z1638 32),(R Z6106 u75 75),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2378 112),(R (R Z6994 u41 41) u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3331⟩⟩,⟨⟨⟨Z262,Z3875,Z262,Z262⟩,⟨Z1185,Z5538,Z1185,Z1185⟩,⟨(R (R Z1923 u97 97) u117 117),Z6388,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2774,(R (R (R Z7336 u41 41) u75 75) u105 105),Z2774,Z2774⟩⟩,⟨⟨(R (R u9 Z429 9) u41 41),Z4903,(R (R u9 Z429 9) u41 41),(R (R u9 Z429 9) u41 41)⟩,⟨Z1355,Z5750,Z1355,Z1355⟩,⟨Z2027,Z6586,Z2027,Z2027⟩,⟨Z2988,(R (R Z7613 u41 41) u105 105),Z2988,Z2988⟩⟩,⟨⟨Z702,Z5192,Z702,Z702⟩,⟨Z1511,(R Z5957 u68 68),Z1511,Z1511⟩,⟨(R u48 Z2261 48),(R Z6801 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3180,(R (R Z7821 u41 41) u105 105),Z3180,Z3180⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5388,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u96 Z1656 96),Z6154,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2410 48),(R Z7066 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3437⟩⟩,⟨⟨⟨Z300,Z4745,Z300,Z300⟩,⟨(R u32 Z1203 32),Z5574,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1955,Z6432,Z1955,Z1955⟩,⟨Z2822,(R (R (R Z7382 u41 41) u75 75) u105 105),Z2822,Z2822⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4957 u86 86),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1401,Z5788,Z1401,Z1401⟩,⟨(R u112 Z2065 112),(R (R Z6633 u41 41) u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,(R (R Z7671 u41 41) u105 105),Z3032,Z3032⟩⟩,⟨⟨Z738,Z5249,Z738,Z738⟩,⟨(R u96 Z1546 96),(R Z6012 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2310,(R Z6838 u68 68),Z2310,Z2310⟩,Z3211⟩,⟨⟨Z1028,(R Z5427 u86 86),Z1028,Z1028⟩,⟨Z1770,(R Z6236 u75 75),Z1770,Z1770⟩,⟨(R u48 Z2459 48),(R (R Z7130 u41 41) u105 105),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3531⟩⟩,⟨⟨⟨Z342,Z4793,Z342,Z342⟩,⟨(R u9 Z1257 9),Z5681,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z1974,Z6480,Z1974,Z1974⟩,⟨Z2869,(R (R Z7472 u41 41) u105 105),Z2869,Z2869⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5067,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u96 Z1444 96),Z5832,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2180,Z6676,Z2180,Z2180⟩,⟨Z3078,(R (R Z7712 u41 41) u105 105),Z3078,Z3078⟩⟩,⟨⟨Z777,Z5293,Z777,Z777⟩,⟨(R Z1598 u159 159),Z6056,(R Z1598 u159 159),(R Z1598 u159 159)⟩,⟨(R Z2346 u105 105),(R (R Z6910 u41 41) u105 105),(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3255⟩,⟨⟨(R (R (R Z1091 u81 81) u86 86) u117 117),(R Z5454 u86 86),(R (R (R Z1091 u81 81) u86 86) u117 117),(R (R (R Z1091 u81 81) u86 86) u117 117)⟩,⟨Z1824,(R Z6288 u75 75),Z1824,Z1824⟩,⟨(R u112 Z2482 112),(R (R (R Z7181 u41 41) u75 75) u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z3830,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1161,(R Z5499 u86 86),Z1161,Z1161⟩,⟨(R Z1870 u68 68),Z6348,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7275 u41 41) u105 105),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z383,Z4850,Z383,Z383⟩,⟨Z1338,Z5731,Z1338,Z1338⟩,⟨Z2014,Z6548,Z2014,Z2014⟩,⟨Z2965,Z7583,Z2965,Z2965⟩⟩,⟨⟨(R Z665 u73 73),Z5147,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1486,Z5868,Z1486,Z1486⟩,⟨(R Z2240 u75 75),(R Z6742 u68 68),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u121 Z3137 121),(R (R Z7779 u41 41) u105 105),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z936,Z5353,Z936,Z936⟩,⟨(R u96 Z1644 96),Z6116,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),(R (R Z7017 u41 41) u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3339⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z3880,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1189,Z5547,Z1189,Z1189⟩,⟨Z1929,Z6400,Z1929,Z1929⟩,⟨(R (R (R Z2785 u86 86) u114 114) u117 117),(R (R (R Z7346 u41 41) u75 75) u105 105),(R (R (R Z2785 u86 86) u114 114) u117 117),(R (R (R Z2785 u86 86) u114 114) u117 117)⟩⟩,⟨⟨Z471,Z4915,Z471,Z471⟩,⟨Z1369,Z5759,Z1369,Z1369⟩,⟨(R u48 Z2035 48),Z6600,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3005,(R (R Z7617 u41 41) u105 105),Z3005,Z3005⟩⟩,⟨⟨Z707,Z5202,Z707,Z707⟩,⟨Z1515,(R Z5976 u68 68),Z1515,Z1515⟩,⟨(R u112 Z2275 112),(R (R (R Z6811 u41 41) u68 68) u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3189,(R (R Z7825 u41 41) u105 105),Z3189,Z3189⟩⟩,⟨⟨Z997,Z5404,Z997,Z997⟩,⟨Z1723,Z6164,Z1723,Z1723⟩,⟨(R u112 Z2430 112),Z7090,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3454⟩⟩,⟨⟨⟨Z320,Z4754,Z320,Z320⟩,⟨(R u32 Z1215 32),Z5582,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1959,Z6444,Z1959,Z1959⟩,⟨(R (R Z2835 u115 115) u117 117),Z7435,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z518,Z5007,Z518,Z518⟩,⟨(R Z1409 u75 75),Z5813,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u112 Z2073 112),(R (R Z6638 u41 41) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z3041 121),(R (R Z7690 u41 41) u105 105),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z742,Z5260,Z742,Z742⟩,⟨(R u96 Z1558 96),(R Z6022 u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2319,(R (R (R Z6863 u41 41) u68 68) u105 105),Z2319,Z2319⟩,Z3225⟩,⟨⟨(R Z1038 u68 68),(R Z5433 u86 86),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6254 u75 75),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2466 48),(R (R Z7138 u41 41) u105 105),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3589⟩⟩,⟨⟨⟨Z346,(R Z4800 u86 86),Z346,Z346⟩,⟨Z1281,Z5695,Z1281,Z1281⟩,⟨Z1978,Z6500,Z1978,Z1978⟩,⟨Z2879,Z7504,Z2879,Z2879⟩⟩,⟨⟨(R Z617 u68 68),Z5083,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1451 96),Z5837,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2185 u105 105),Z6688,(R Z2185 u105 105),(R Z2185 u105 105)⟩,⟨Z3100,(R (R Z7716 u41 41) u105 105),Z3100,Z3100⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5304,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1602 96),Z6068,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),Z6947,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3260⟩,⟨⟨Z1099,(R Z5463 u86 86),Z1099,Z1099⟩,⟨Z1834,Z6304,Z1834,Z1834⟩,⟨(R u112 Z2487 112),Z7216,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34783 ok34783)
