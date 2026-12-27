import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s14427 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 1071965570347909190) (lf 1122313) (lf 1122313)) (lf 43435743043599) (lf 2105593) (lf 1744994316)) (node (lf 125905692598437) (lf 8389369941) (lf 3473761) (lf 127550328553486)) (node (lf 16174686377) (lf 136905372803303) (lf 8855391997673941401616) (lf 127550328750100)) (node (lf 1548473) (lf 139104664330421) (lf 9298113876334496874550) (lf 1126030756914511898))) (node (node (lf 43433863667727) (lf 16174948557) (lf 3457297) (lf 129749620047884)) (node (lf 22542605918217) (lf 14967070927) (lf 3211631) (lf 1126035154961088526)) (node (lf 65424633258023) (lf 1941613) (lf 8855148809891132719132) (lf 1126035154961088532)) (node (lf 1468220762757857351) (lf 136905775440087) (lf 3355713562) (lf 9224416962136467374116))) (node (node (lf 14429708441) (lf 1098999269854716100) (lf 3522857) (lf 1044943972181000204)) (node (lf 8560118009301034107016) (lf 942187) (lf 3309943) (lf 1044925280483049492)) (node (lf 16711622825) (lf 13503521126143666798638) (lf 7379454321087469649950) (lf 108856349179930)) (node (lf 119310502125765) (lf 69827377979499) (lf 74771756908552) (lf 1044943972181000242))) (node (node (lf 1302559) (lf 14564384981) (lf 3342663) (lf 134148203380750)) (node (lf 16040468655) (lf 16577798375) (lf 7600743184681767469072) (lf 137447141163028)) (node (lf 8523341879) (lf 9445818464107210014896) (lf 7822347321140702724136) (lf 1062958370958917658)) (node (lf 1679437) (lf 9445872513899808129212) (lf 1107960283043086344) (lf 1071986461069115442)))) (node (node (node (node (lf 1188989886728962057) (lf 1126030756914511946) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 130855844044998) (lf 3482023) (lf 4966219788)) (node (lf 125356406571173) (lf 14832853197) (lf 3195235) (lf 135247849472014)) (node (lf 7717969971) (lf 132506789159081) (lf 7600770210677578252312) (lf 135247849668628)) (node (lf 1613893) (lf 1135041811574325428) (lf 9298113886230101524552) (lf 8781397866791225835556))) (node (node (lf 1187857) (lf 14631485652) (lf 3359007) (lf 91262820859916)) (node (lf 89464347826477860678582280) (lf 17114587343) (lf 3375473) (lf 107756703137812)) (node (lf 16577388711) (lf 59930564993069) (lf 7379472334386467536924) (lf 1107975676205760538)) (node (lf 127007486189767) (lf 1144050661371723958) (lf 129749620105242) (lf 1071947978161668134))) (node (node (lf 14362787998) (lf 1777879) (lf 3522881) (lf 1071986461069115404)) (node (lf 1417261) (lf 15906709733) (lf 3375485) (lf 1044926379994693652)) (node (lf 137451705696443) (lf 1144046262788341966) (lf 7379517371482252951582) (lf 130849266090010)) (node (lf 128107668906183) (lf 138555311210682) (lf 74770146344968) (lf 1107994367903711282))) (node (node (lf 270367) (lf 14564368585) (lf 3195211) (lf 3355656206)) (node (lf 16040583343) (lf 16040911047) (lf 6198817656675055681552) (lf 1062957271447273492)) (node (lf 12819325087) (lf 7986913395) (lf 9298113868637915480104) (lf 1126008766681628698)) (node (lf 59928551710789) (lf 140204578889951) (lf 8560181037701221892104) (lf 1108016358136594482)))) (node (node (node (node (lf 24740957921293) (lf 9224480049914646020200) (lf 24740957921293) (lf 24740957921293)) (lf 7583965263) (lf 3211529) (lf 135247849226252)) (node (lf 161631833489447) (lf 14832803997) (lf 3342691) (lf 1098986069003108366)) (node (lf 64324987412501) (lf 9150666052579047833768) (lf 7600842268271616311320) (lf 1126027458379579412)) (node (lf 125908377215173) (lf 69826975260727) (lf 9298239990318203011150) (lf 1107975676205875236))) (node (node (lf 96767761850504) (lf 1744981) (lf 3260709) (lf 129749620244492)) (node (lf 128104447402149) (lf 106390194915959185433296928) (lf 3178869) (lf 129749620047892)) (node (lf 8120639543) (lf 13429788191944845393964) (lf 9297978754052024352796) (lf 891803990382395418)) (node (lf 126458200178887) (lf 66528440393833) (lf 74768132980744) (lf 8781695105466144456742))) (node (node (lf 6107144219) (lf 1761479) (lf 3227973) (lf 90162369560590)) (node (lf 15906218149) (lf 16443613413) (lf 3473789) (lf 107756703334420)) (node (lf 12685107357) (lf 1974385) (lf 7379481348182792060968) (lf 891820483057057818)) (node (lf 8560226109437932765320) (lf 114852675792889672658419804) (lf 747672308289945608) (lf 130849266286642))) (node (node (lf 1319071) (lf 14564270233) (lf 3375445) (lf 90163309215758)) (node (lf 3288719401) (lf 15503777959) (lf 7379472327789397770256) (lf 1126007667169984532)) (node (lf 17114325175) (lf 7986896947) (lf 7379517380278345973806) (lf 1108013059601661978)) (node (lf 130306155323589) (lf 9445881521099733975230) (lf 1062924286098489352) (lf 1126035154961088562)))) (node (node (node (node (lf 1207006484530167821) (lf 9224480056511715786868) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 14027448521) (lf 3211535) (lf 107756703137804)) (node (lf 126456052383911) (lf 6376087639) (lf 3342697) (lf 1071986461069115406)) (node (lf 134153036562613) (lf 7315742795) (lf 6862900449926877265948) (lf 1126029657402867732)) (node (lf 125358554316997) (lf 13798732086666477846582) (lf 17247191060) (lf 9002902910864219226148))) (node (node (lf 417819) (lf 16443449557) (lf 3211559) (lf 137447141163020)) (node (lf 97318121808009) (lf 1810649) (lf 3342709) (lf 137447140966420)) (node (lf 16711622839) (lf 1135037413527748780) (lf 8855364982673246896156) (lf 1098969576328445978)) (node (lf 57729259986953) (lf 9445854497302812229816) (lf 747672307484491784) (lf 1044942872669356082))) (node (node (lf 15944730714125) (lf 5973385289) (lf 3162439) (lf 4966219790)) (node (lf 1433647) (lf 16443547813) (lf 3506559) (lf 129749620244500)) (node (lf 16980091053) (lf 132507192107241) (lf 9297978760649094119464) (lf 1107993268392067098)) (node (lf 1486237360290627659) (lf 139105067245805) (lf 891787497708077064) (lf 1071984262045827122))) (node (node (lf 1351717) (lf 16846135515) (lf 3424599) (lf 1125990074983677966)) (node (lf 7583703057) (lf 62129453998121) (lf 7600977371862391160848) (lf 1071965570347876372)) (node (lf 96718788214909369626001440) (lf 13724936103172250681396) (lf 9150485879449511854132) (lf 1108015258624950298)) (node (lf 129757137707204) (lf 1056893) (lf 8781713103371979554824) (lf 1062957271447322692))))) (node (node (node (node (node (lf 40133852274697) (lf 8781713137456840015942) (lf 40133852274697) (lf 40133852274697)) (lf 61028197556239) (lf 2105585) (lf 3355607052)) (node (lf 98967590600869) (lf 6241820701) (lf 3490145) (lf 129749620244494)) (node (lf 3691421747) (lf 136904835915977) (lf 9298113855443775946768) (lf 129749620441108)) (node (lf 1548465) (lf 1135043461982748884) (lf 9298239977124063477814) (lf 1108019656671526938))) (node (node (lf 1216014782356914191) (lf 14027432081) (lf 3522833) (lf 130849265893388)) (node (lf 57727112241189) (lf 17114587355) (lf 3244399) (lf 90162369609748)) (node (lf 12416639143) (lf 68727060930667) (lf 7600815248872875294748) (lf 747687700647411738)) (node (lf 179225630408775) (lf 136905775440055) (lf 10804936730) (lf 9224443983734231646244))) (node (node (lf 14429905049) (lf 1761367) (lf 3506485) (lf 1062958370958917644)) (node (lf 1433773) (lf 23757471850) (lf 3449251) (lf 1071946878649925652)) (node (lf 16711622809) (lf 13503584176538449985582) (lf 7822176178857304195102) (lf 4966465562)) (node (lf 128106595147973) (lf 140204578660539) (lf 1044909887320129544) (lf 1062958370958917682))) (node (node (lf 10551960982613844549658) (lf 14564384969) (lf 3375433) (lf 135247849226254)) (node (lf 131403519221927) (lf 15638257863) (lf 7379400270195359711248) (lf 891820483057057812)) (node (lf 4228243487) (lf 9445818464107209818288) (lf 8855364989270316662824) (lf 1071965570347876378)) (node (lf 44535388921925) (lf 69827243729007) (lf 1125974681821003784) (lf 1099008059235991602)))) (node (node (node (node (lf 92369178460297) (lf 1126035154961088586) (lf 92369178460297) (lf 92369178460297)) (lf 130856783577295) (lf 3514795) (lf 127550328307724)) (node (lf 1368103) (lf 16980353243) (lf 3228003) (lf 137447141163022)) (node (lf 1482805) (lf 9150666052579048063176) (lf 9297870665461944008728) (lf 137447141359636)) (node (lf 178125984563269) (lf 2023543) (lf 9298239987019668127816) (lf 882795691481907236))) (node (node (lf 9346855575561) (lf 1753300) (lf 3178789) (lf 107756703334412)) (node (lf 97318121824421) (lf 17114587295) (lf 3408241) (lf 108856348983316)) (node (lf 1107989974287311014) (lf 62129722466349) (lf 7822203199355556839452) (lf 1125990074983677978)) (node (lf 117661570236615) (lf 1117028512710705334) (lf 129751030005786) (lf 1125991174495420454))) (node (node (lf 10330573028833030774804) (lf 14967038151) (lf 3547567) (lf 1099008059235991564)) (node (lf 59926403915789) (lf 16443580645) (lf 3391869) (lf 1062940778772611092)) (node (lf 4094074925) (lf 1144046262788341934) (lf 9298059819944828796958) (lf 134148203626522)) (node (lf 114912455598217) (lf 139654822838458) (lf 891787497707880456) (lf 1126008766681628722))) (node (node (lf 270365) (lf 16711885013) (lf 3244363) (lf 107756703137806)) (node (lf 131404458746023) (lf 16040911015) (lf 7379454313390888255504) (lf 1071964470836232212)) (node (lf 17114325179) (lf 8255348851) (lf 9298239969427482083368) (lf 137447141359642)) (node (lf 42336231399437) (lf 140204578889919) (lf 8707754990291166740488) (lf 1126030756914511922)))) (node (node (node (node (lf 42333143965709) (lf 9224444023316650246252) (lf 42333143965709) (lf 42333143965709)) (lf 7583965257) (lf 3326217) (lf 137447140917260)) (node (lf 161631833538599) (lf 16980353229) (lf 3178857) (lf 1107993268392067086)) (node (lf 64324987297813) (lf 9150666052578913616040) (lf 9297942723055982067736) (lf 1071986461069115412)) (node (lf 116561924391109) (lf 65428660084791) (lf 9298239993616737894484) (lf 1125990074983792676))) (node (node (lf 114361021759633) (lf 64327135043605) (lf 3309861) (lf 130849266089996)) (node (lf 97318121824393) (lf 1827037) (lf 3195253) (lf 130849265893396)) (node (lf 12416639157) (lf 1135039063399366860) (lf 7600959364060951412764) (lf 1044926379994693658)) (node (lf 1646665) (lf 136905775554793) (lf 74771756859400) (lf 8781713119864653971494))) (node (node (lf 3959676955) (lf 2023639) (lf 3260741) (lf 3355607054)) (node (lf 15906349229) (lf 15906676933) (lf 3506557) (lf 108856349179924)) (node (lf 12685058221) (lf 62129856946281) (lf 7822203205952626606120) (lf 1044942872669356058)) (node (lf 8560262138234951729288) (lf 114852675792889672658288700) (lf 747672309900558344) (lf 135247849668658))) (node (node (lf 1319069) (lf 16711884953) (lf 3424597) (lf 1071946878649925646)) (node (lf 7583703087) (lf 9076870068535266164902) (lf 8855220860888101011472) (lf 108856617779220)) (node (lf 17114325167) (lf 8255332403) (lf 9298059828740921819182) (lf 1126027458379579418)) (node (lf 130306960629957) (lf 9445881521099197104318) (lf 1071931485487448072) (lf 891820483325509700)))) (node (node (node (lf 25840603766799) (lf 16174948559) (lf 3244303) (lf 108856348983308)) (node (lf 126456052433063) (lf 8523604047) (lf 3178861) (lf 1108015258624950286)) (node (lf 134152768102564) (lf 8255299691) (lf 7526983236581629083676) (lf 1108016358136594452)) (node (lf 1630279) (lf 13798705064518622036022) (lf 3355713556) (lf 1062939679261278244))) (node (node (lf 3557007381) (lf 14832804037) (lf 3227943) (lf 891820483057057804)) (node (lf 101716168319113) (lf 1810641) (lf 3211639) (lf 747687700647411732)) (node (lf 12416622761) (lf 62129856929871) (lf 8855392004271011168284) (lf 1107976775717404698)) (node (lf 57729259970569) (lf 9445854497302006923448) (lf 74770146295816) (lf 1062957271447273522))) (node (node (lf 85837127663781805736280084) (lf 8120901717) (lf 3211591) (lf 127550328307726)) (node (lf 34637770711055) (lf 15369543845) (lf 5829855753602429288464) (lf 130849266090004)) (node (lf 16980091037) (lf 132507192107217) (lf 7600959370658021179432) (lf 1126007667169984538)) (node (lf 1486246156383649867) (lf 139105067180221) (lf 74771757154312) (lf 1099005860212703282))) (node (node (lf 160531650773029) (lf 16846151899) (lf 3318163) (lf 107756703334414)) (node (lf 11879702701) (lf 1621361844068098088) (lf 8855364976076177129488) (lf 1098987168514752532)) (node (lf 1564861) (lf 13724918087124272185396) (lf 9150548929844295155764) (lf 1126029657402867738)) (node (lf 1695823) (lf 1056881) (lf 9224443968341068857352) (lf 1071964470836281412))))) (node (node (node (node (node (lf 40134926016521) (lf 1071986461069115466) (lf 40134926016521) (lf 40134926016521)) (lf 61028197523471) (lf 3318163) (lf 107756703088652)) (node (lf 125355869667493) (lf 8389369885) (lf 3514795) (lf 130849266089998)) (node (lf 63225610018867) (lf 136904835915945) (lf 9298239956233342550032) (lf 130849266286612)) (node (lf 1515697) (lf 1135043461982748852) (lf 7600959380553625829434) (lf 1126034055449444378))) (node (node (lf 1216014783430656015) (lf 16174948553) (lf 3424537) (lf 135247849275404)) (node (lf 57727112241161) (lf 14967070879) (lf 3285391) (lf 91262015455252)) (node (lf 16577405111) (lf 68726792478797) (lf 7822176177757792567324) (lf 90163309215770)) (node (lf 179226167279687) (lf 136905775308983) (lf 8657453082) (lf 9224480012531250675748))) (node (node (lf 14362591384) (lf 1540295950055702615) (lf 3350935) (lf 1071965570347876364)) (node (lf 1532079) (lf 1892581) (lf 3187075) (lf 91262820859924)) (node (lf 16845873339) (lf 140203907735783) (lf 8855193846986918133790) (lf 127550328553498)) (node (lf 110514274869385) (lf 139654890217690) (lf 1062924286098046984) (lf 1071965570347876402))) (node (node (lf 10551960982613844549646) (lf 16711885015) (lf 3539273) (lf 137447140917262)) (node (lf 12819226791) (lf 15638257831) (lf 8855139796094808195088) (lf 107757106135060)) (node (lf 12819325111) (lf 9445818464106941382832) (lf 9298086847040151207976) (lf 1098987168514752538)) (node (lf 59928820162635) (lf 115457138711704186097745982) (lf 882780298721918984) (lf 1108015258624950322)))) (node (node (node (node (lf 109962438246537) (lf 8781713156148537688168) (lf 109962438246537) (lf 109962438246537)) (lf 130856783569094) (lf 3547567) (lf 129749619998732)) (node (lf 30239724216359) (lf 14832804045) (lf 3260771) (lf 1044942872669356046)) (node (lf 29140480991253) (lf 9150666052579048063144) (lf 8855193843688383250456) (lf 1062977062656868372)) (node (lf 178126521434181) (lf 66528440377399) (lf 8855365009061525962828) (lf 891802890870865956))) (node (node (lf 82209907429036952849072136) (lf 1786068) (lf 3195173) (lf 108856349179916)) (node (lf 101716168335525) (lf 778333) (lf 3457393) (lf 4966268948)) (node (lf 3825655849) (lf 68726792233005) (lf 9297942725255005323292) (lf 91262820859930)) (node (lf 126457663258823) (lf 1144050110474928310) (lf 74768132964360) (lf 1062940778772906022))) (node (node (lf 10330573028833030774792) (lf 1827031) (lf 3178821) (lf 1108016358136594444)) (node (lf 11879686309) (lf 15638241477) (lf 3416479) (lf 1071947978161569812)) (node (lf 8389107741) (lf 1080995317645164718) (lf 8855392005370522796062) (lf 135247849472026)) (node (lf 119310502109321) (lf 2072701) (lf 1044909887320178696) (lf 127550328750130))) (node (node (lf 270361) (lf 14564368537) (lf 3293515) (lf 127550328356878)) (node (lf 1071961176731410598) (lf 16577781959) (lf 7600815242275805528080) (lf 1098986069003108372)) (node (lf 12819292335) (lf 7852679219) (lf 9372080988917983051816) (lf 1062977062656868378)) (node (lf 59928551710733) (lf 140204578824415) (lf 8781541966586139164680) (lf 1108019656671526962)))) (node (node (node (node (lf 42334217707533) (lf 9224471046013926146158) (lf 42334217707533) (lf 42334217707533)) (lf 7583965201) (lf 3178765) (lf 91262015455244)) (node (lf 100067236446375) (lf 14832738461) (lf 3211625) (lf 1126007667169984526)) (node (lf 93091568025198314593337364) (lf 7449976939) (lf 8855337958876459368472) (lf 1099008059235991572)) (node (lf 125358017413317) (lf 69826975031351) (lf 9372062999808240975958) (lf 882795691884707876))) (node (node (lf 221205) (lf 12544308438262711230484) (lf 3326245) (lf 134148203626508)) (node (lf 101716168335497) (lf 1827033) (lf 3277173) (lf 134148203429908)) (node (lf 12416639145) (lf 1135039063399366828) (lf 9298059818845317169180) (lf 1062940778772611098)) (node (lf 57729259987013) (lf 136905775554777) (lf 74768535683080) (lf 891820483057057842))) (node (node (lf 6107160603) (lf 5973401685) (lf 3293509) (lf 107756703088654)) (node (lf 130304007577765) (lf 15906676901) (lf 3539325) (lf 4966465556)) (node (lf 16980091061) (lf 111225898279995991730552880) (lf 9297942731852075089960) (lf 1062957271447273498)) (node (lf 8560262142083443769480) (lf 114852675792889672121417788) (lf 8781397851398063046664) (lf 137447141359666))) (node (node (lf 1319065) (lf 1794139) (lf 3473749) (lf 1098968476816801806)) (node (lf 3288670225) (lf 1908841) (lf 7379517363785671557136) (lf 1044943972181000212)) (node (lf 17114325151) (lf 2007157) (lf 9298086850338686091310) (lf 1071986461069115418)) (node (lf 120960239378628) (lf 9445881518900173848766) (lf 1125974681821200392) (lf 8707755023276515573828)))) (node (node (node (lf 43432789811215) (lf 14027448465) (lf 3293455) (lf 4966268940)) (node (lf 1384489) (lf 6375989279) (lf 3244397) (lf 1126030756914511886)) (node (lf 134153036538020) (lf 7449960523) (lf 7600770212876601507868) (lf 1126030756914511892)) (node (lf 47834058006599) (lf 13798732086116386258998) (lf 10804936724) (lf 8781695104366632828964))) (node (node (lf 5704687637) (lf 16443482325) (lf 3309863) (lf 1062957271447273484)) (node (lf 128104447385737) (lf 1777873) (lf 3252619) (lf 90163309215764)) (node (lf 12416622745) (lf 62129856700463) (lf 9298239962830412316700) (lf 1125991174495322138)) (node (lf 99135754527527676485861384) (lf 9445854496202495295672) (lf 882780298318872584) (lf 1071964470836232242))) (node (node (lf 120958896832669) (lf 5973286937) (lf 3227975) (lf 129749619998734)) (node (lf 61026049777679) (lf 9003074085041038983332) (lf 6420151563962208682000) (lf 134148203626516)) (node (lf 1564735) (lf 132507192107185) (lf 8855337967672552390696) (lf 108856617779226)) (node (lf 1486246157188956235) (lf 9445872513900345131196) (lf 1044909887320375304) (lf 1108013059601662002))) (node (node (lf 160532187643941) (lf 137453853442267) (lf 3408225) (lf 108856349179918)) (node (lf 11879686289) (lf 1621357445551554600) (lf 9150512881256066826256) (lf 1107994367903711252)) (node (lf 1564857) (lf 13724936101522781667380) (lf 9298086854736732602422) (lf 1099009158747635738)) (node (lf 52232104534087) (lf 2105599) (lf 1342291980) (lf 8781695121958818873412))))) (node (node (node (node (node (lf 1188989886728896521) (lf 1126029657402867786) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 122059751022790) (lf 3350935) (lf 108856348934156)) (node (lf 125356406538405) (lf 14832853205) (lf 3162467) (lf 134148203626510)) (node (lf 7717953587) (lf 136904835899561) (lf 6420178589958019465240) (lf 134148203823124)) (node (lf 9445588753034933305504) (lf 1117027413064843444) (lf 9298086864632337252424) (lf 1126035154961088538))) (node (node (lf 1216014783430770703) (lf 14027399313) (lf 3490077) (lf 90163309215756)) (node (lf 57727112224777) (lf 17114587351) (lf 3309935) (lf 3355656212)) (node (lf 12819292327) (lf 68726792478765) (lf 9297915703657241051164) (lf 882795691481792538)) (node (lf 179226167328839) (lf 1144050661371723990) (lf 17247387674) (lf 91264431570982))) (node (node (lf 14362787992) (lf 14564384967) (lf 3440961) (lf 1098987168514752524)) (node (lf 12483674284) (lf 1884388) (lf 3219847) (lf 91264431472660)) (node (lf 16845889723) (lf 132507192058031) (lf 9297915704756752678942) (lf 129749620244506)) (node (lf 114912455614601) (lf 139654890217658) (lf 1071931485487005704) (lf 1098987168514752562))) (node (node (lf 122058542678175) (lf 14564384921) (lf 3162443) (lf 91262015455246)) (node (lf 16040452263) (lf 16577847527) (lf 9297861653864642740240) (lf 1044942872669356052)) (node (lf 12819325103) (lf 9445818463007429755056) (lf 8855392010868080934952) (lf 1107994367903711258)) (node (lf 51132458688581) (lf 140204578889967) (lf 891787497976676360) (lf 1126029657402867762)))) (node (node (node (node (lf 109962438312073) (lf 9224444021117626990696) (lf 109962438312073) (lf 109962438312073)) (lf 1712209) (lf 3178761) (lf 130849265844236)) (node (lf 161631296618535) (lf 16980353237) (lf 3309923) (lf 1071964470836232206)) (node (lf 64324987412517) (lf 9150634525732254580904) (lf 9297915701458217795608) (lf 1099005860212703252)) (node (lf 178126521466949) (lf 66528440148023) (lf 8855392031758801862734) (lf 1071946878650040356))) (node (node (lf 82209907429036952849055752) (lf 1786070) (lf 3227941) (lf 127550328553484)) (node (lf 92919941079177) (lf 778329) (lf 3539313) (lf 127550328356884)) (node (lf 3825655833) (lf 13429734148749316948012) (lf 8855256896282189807644) (lf 882796790993436698)) (node (lf 126458200129735) (lf 2039929) (lf 74770146230280) (lf 1071947978161864742))) (node (node (lf 972878685320454280) (lf 16577650887) (lf 3195205) (lf 1744994318)) (node (lf 12684992677) (lf 15638241445) (lf 3441021) (lf 1125991174495322132)) (node (lf 12685107381) (lf 1144045712428351662) (lf 9298239963929923944478) (lf 137447141163034)) (node (lf 128106595131529) (lf 68727732084845) (lf 1125974681820807176) (lf 129749620441138))) (node (node (lf 270353) (lf 16711885001) (lf 3342667) (lf 134148203429902)) (node (lf 1450033) (lf 16577781927) (lf 8855193839290336739344) (lf 1107993268392067092)) (node (lf 12819292319) (lf 8255365235) (lf 7600959372857044434988) (lf 1099005860212703258)) (node (lf 59928551661581) (lf 140204578824383) (lf 1044909887320571912) (lf 1126034055449444402)))) (node (node (node (node (lf 42334217805837) (lf 9224480053213180903534) (lf 42334217805837) (lf 42334217805837)) (lf 14027448525) (lf 3326221) (lf 3355656204)) (node (lf 126455515512999) (lf 16980353181) (lf 3309929) (lf 137447141359630)) (node (lf 103366442524836) (lf 8255283307) (lf 9298239960631389061144) (lf 1108015258624950292)) (node (lf 125358554284229) (lf 13798732086666477846614) (lf 10804740116) (lf 8560181053094384680996))) (node (node (lf 417813) (lf 14564368581) (lf 3162407) (lf 135247849472012)) (node (lf 128104447402121) (lf 1827025) (lf 3309941) (lf 135247849275412)) (node (lf 12416639129) (lf 1080994217999302828) (lf 7822347314543632957468) (lf 1071947978161569818)) (node (lf 40136939708425) (lf 136905641238745) (lf 738665108095533064) (lf 107757106135090))) (node (node (lf 6107389979) (lf 5973401673) (lf 3342661) (lf 108856348934158)) (node (lf 130304812884133) (lf 16443547845) (lf 3383707) (lf 127550328553492)) (node (lf 12684992669) (lf 111225898279994892218925104) (lf 8855256902879259574312) (lf 1071964470836232218)) (node (lf 58829174317131) (lf 114852675792886373586534460) (lf 882780298319118344) (lf 1062977062656868402))) (node (node (lf 1319057) (lf 67626072629275) (lf 3490133) (lf 1107975676205760526)) (node (lf 7583703081) (lf 66528037642281) (lf 7600959357463881646096) (lf 1062958370958917652)) (node (lf 466993) (lf 66528305913909) (lf 9298113871936450363438) (lf 1099008059235991578)) (node (lf 129756332400836) (lf 1056895) (lf 8781695088973470040072) (lf 1044942872669405252)))) (node (node (node (lf 43433863553039) (lf 14027432137) (lf 3326223) (lf 127550328356876)) (node (lf 26940786663461) (lf 14967070935) (lf 3309933) (lf 1108019656671526926)) (node (lf 1499191) (lf 8255266891) (lf 7822131141761518780444) (lf 1126034055449444372)) (node (lf 1468220762757857351) (lf 140204444672231) (lf 17247387668) (lf 9076843009546522525732))) (node (node (lf 46731190542357) (lf 16443416773) (lf 3326247) (lf 1098986069003108364)) (node (lf 8560118009301034123400) (lf 9445732885817342951584) (lf 3277175) (lf 891802890870751252)) (node (lf 16711622837) (lf 13503584177088541573198) (lf 6420223629252828135454) (lf 107756703334426)) (node (lf 114912455614661) (lf 2056315) (lf 891787497707831304) (lf 108856617779250))) (node (node (lf 120958896832669) (lf 8120901657) (lf 3293511) (lf 130849265844238)) (node (lf 11879702695) (lf 16040927463) (lf 6715299469142098378768) (lf 135247849472020)) (node (lf 4228309023) (lf 132507057856689) (lf 9298059825442386935848) (lf 1044943972181000218)) (node (lf 1486246157188972619) (lf 9445872513900345000124) (lf 1062924286098292744) (lf 1126027458379579442))) (node (node (lf 160532187676709) (lf 6241820749) (lf 3440993) (lf 4966465550)) (node (lf 16174686381) (lf 1621361843598065704) (lf 9298086833846011674640) (lf 1126008766681628692)) (node (lf 1564849) (lf 136905641205973) (lf 8855392018564662329398) (lf 1108016358136594458)) (node (lf 61028197556295) (lf 2105597) (lf 3355557900) (lf 1062958370958950470))))))
set_option maxRecDepth 524288 in
private def p14427 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12b60da84ac913306d444c487390e6068a44cc89903450a4616a82c684cf04e41dd415184da099c115405f8522054402f48eb850e09f2474c353116e0cba17dc3b105f5239e0ff81da91cb00dc37548e382420242470c24311bf08c411548dd806e1aca46dc2df058d08a611882288cd719ec01c866a91b3060c0c28118917707a445d48d782a603ec0c348d587620bfa1bcc3b106f1234e0f681e90c550d8e07f836291a3122c161846b08be1252465c2e51195233e10081da919b06dc2e648cb8162025a05fc13b017d23261198824918f09d440f48c584ea08bc12188368393094443281af043206bc11781c91169230e1e483c702e2074a1dcc13907711256100849503452306126822e917f07a445ec48b058611ac22a88bb83ba09d411688b98462063a44ec243113922de24d8486916b09e413d82be916708ec11648b1847e08aa444c2c304022222457c1ff107922b622f81a491570d4c17e48a985960b1a0e1c1c5032d06b617181c3035921e643c88369103085c0ca45cb85c6172a41bc1ff034d067e0ff819e903b09d40ef45cb838606ba284c8790349141e0f4883c89b3219c45344d7859a0b1a266c82b03b5120e0da81a487cb120c1f244c78376172a262c0af01050dee1d8837a8987080441981da852f0b6c044415b852e056c02f40e385d6038c0558096897b086c0808366896b029c03d444781e6111a258c83703b51296228847f0661127604e80d9012d120e24184d8892b076c0d981e10329124e0f681da891f08040d342b186260ac21fec3fd11010a56283829487ab0fe41ea444587f6135a02dc06b00b50f961fb83e4805f01bc017435787f60d5a025c06d00950f4e1fc83d287af0fe41eb43d187f20f4220bc445082d104e222841288f3130c23c4481894a12d223fc4bd093911f626384948823131c208444b898a12c2224c4c509250b0e24782c285631204158440388fe0ac2200c47d05610ffe1f1831b0685018e0348062805b01bc016406580d2019207ec21301f9074e1fe81d280e70ffc039403380ee00ca1c0c07707010fd61fd84cc80e301c4284403180ee00c21b2c40306c90d8e201836286c3100c1b0404f80ea013a1dec40107790fce1fe83f4877710041dd43b988020ee2033c07100cd0fc61fe83f287c30ff41f843df87fe0f821eec3ff07bd055e1ff83dc80bb055c02e417982f2112c22444a381460242106c2c3103a128a104c20d056e0822453c1e90315229618e81da9147068c22d842c890f121c1614823880a077c13a8823045d228618e883a9047090c411489f880a077c44ec275045d226e43981a4906320c40ef444d88b21314226487590ea068a44cc873031511ee0158024883f111420f441d88f610721cdc3b1073521360528090897f129425f442b858621342154897912a1172445c88b08b9225625e84a29127206c227489190ce063a447c31f04ee077a446c31b07c6222e25e84a30685222622f81a6891b123416148878b4e0242250c4c70941124624882c2891312241614885836a062a410c2c31042068a07ec3fb01ee0be41ab403381fa00ca253c31d0682076c23684a683a70a8c1fa41d183a20af40e94883843e0a2415f435587f60d521c0c227006501ce1c0828f07bd017e039805e87ab05341ea488185920aac0ba848507e921ae166886a90ff0b4c0ca487d85a6066243dc10f02261b4a210c2b10842012a21fc43f01210136036804c89a70b2c242c2e1058d109e2698485084d21a616b82c6889b11340c7447785b6065a212c4c30849111e22381788817102c23b44d781e60d5a210c425098611fa204c409084112a6254842989ae10a2239c86908e512ee26384ba90d7073c0ca442390d601f2206c40d084521e641082c2907b0b0c41e81da895b062c435807a86271024256431186260b141884441881a110243bc0bd010921d60c6887390521162266c0f9042a0d5a265c4cd099521c60c7845710df10d403f486d90a60242435c43308ab11ec22a48698986133a433c2c3089a21362628486907307ac41c440f898a103a21fc43f109a0692432c251036114461fe82a9057d14260b480668a0f007c00e850683830a8428481c086cf100c1b34509850e0a240cc42958a12006c288420786a60d020e0c219057e0704103405d80e60a5402e44838816120c158486385920b1a20cc419098e11a221cc2c30872023a430c02710bf106c22e485d903611a242dc2e7058d216621d841b897a106a42bc3e705ce0eb23cec2e905c61e7242ac2d9058d126e262849a908f211c0d1445f88f6117a429c843086d214641881a2880f101c21f484f887e069c426c40708c1212e263841890930944024484584022112423c45f08f610f2422c319107720ec161446b897a11aa21ac4070869169e16184398872131c244459f814601f2049c0dd012516662cc85a7006a167a420c1ed1081210e262842a882b131420a4841863220fe20281dc907b2074235483b891e11b40ef483983ba20de415818a88db11ec236440588da0b0c202848e906b07fc0ef8833834e20c622d8468905f07a4416c1dd031e20ae2338829898a1132413c11f0125016606581ed00b20062412c1e9031d208e16181a71043122422dc4c708b5122e24582c2903f0944117481d897a122a40dc4c70871166601b80390b31) (q (ReplayFast.packedGroup 6 0x5fe1ec8953078e247c0bf81d287e708cc1aa417582ea0fca07dc31b01f5204e1ec89a112a520261ec8388900f04840494805900a0c7c18e8812900b201c18d88048ed70c7418d876a8d8f0344044442f8d9e0c7c363439d862a20221c3c10b085d03ee24684bf073901d603a80fa82db0ecc1c3413b87660e9a07dc91d11da02bc4828099010e03ec0b6813b0239268e1b88373102d26861e2899f82d60fca4cec389070604fc278499b836606aa38dc3710e3526661b883730e41265e344836f0d1526563a6899386de1d3a3ccc7e906de1faa088c1110f3120be18c882e9323044c1aa498f829e04623cdc3150f35263618e84908f5f0c643d7498b863a080c41d4989863a0b0a253c203094d20c609c83bc8ff30804418848e8f370d4c1a047958f2a0b6c169879a8f2b1fe416a87948f5f0c543d749878d5e0b243584985862a1c123f1c3170e151f6e3f182d105921f6a3f1c7d705961f8a31ec2d705a218f24c1c437108625ea4c0c6a305b61aa24bec1130fc512be35a82d10d6111064be8486815302a422084ae92ff07bc442486190c2068a4bec82911090c961198113064925ee086807c90e706dc439442f879a10ba09ac09b026a025a4bcc9790dda0b34387497985960b5c373487390e62492060c097013604d406047a586e20dcc3d249778146240a0e6c1b70345064e0e6819292eb10d448143418682257c483432b836a210c414844900f6221419582fc90f30a84475447f863a21e2217c07f066211fc217497382ca04724b8c2c5048e09a411544d9863206dc26c48af862a07a4457424184560904117496d862a0b0a330c07d0cc225b43434241850e09024b7c2530755194601b8650913f090c44f496d821e044c3294419883222ee135822a91270a1c0c04891875e12f2437c45f08aa2542229c0a3021e01f21bec0370cb50cb6449818c865323a44b64327863222ea192c32d064a063c22b8453086a1204193807e864b0ca4192886e865b12342488891090210d41be832d00fd22fe18c88be92db0c640f4889092d706d447a4423814606d421148e98462005a1c0c0af070108561fd8214804f0c7401348ab862a23a2283c31511550dee18c850683930b8c0e441f9815e07e21bcc36906f10d561b4837a81e703cc1aa496985ce23f2185c2e106150c36170830c861f0a14187426381ce098a1eac28507a9259e17881b091af050c46b43a584ca0e921e1c16b0785259616d819492c706d44b0c38f05fd198603e810f021a19821cec36f0739257e44a843a92bb0bbc094809a87e304f408c4355867a0d521ebc2a307e10ac614283d6842b085415883f492b703440634959890e112c1be494585be135a106c31b04190e761f1839c8b2f00dc2cb4479847e08b2185c2cb07660c2a186c2cb07660c32201c317128909162018479048914260da850892af09b40274027840603740134219835e08640d84327864e0df24aac153022d254e1ec83c892a3062c0eb81a2929f0c54243494d85c2135a4a5c0cb00f5252617580e70699251e1d98384928b0f3c1b588b6861f05341e9422785960ecc187404b884a012a09dc13b02660262005c00b001e089c01949438592236a473c31d11cd006e00d816300c925060b48067049a0a94117426984d209840d740d581ae035408e407382aa01ca49fc40f000d24f6093809a92170b6c04341f9870204f409b81f9010d0e0600583811215232e465893b9276080c10287be92771f4410087c4927305d41558066926f0a2c1ef4935926a025a1dcc2eb077124d6162808491971a1433e81ff0cfd02c605882cf010a030c465493381a20b5419b4931859e12121e1c2a307860f82497c26f04d611da496c16b07c1070614f81c0865f0d4c197492b81a20b5419c44cd83d613340c74929811204ec0424927844a0d9248ec0af02f5060e3e081b70f7105ee0428153010d03b616a80cf030605ec0638089010a03b40aa80b112390aee48280af03f30b1404c41f783f20aec0fb4925836e062a490c92105fd0d3e06f8101012d098e175834e8383098c0e049238406077a20cc13911fa0ef2013c1df0832009a03bc233031901d603b8075015e002a490c45f092d247e162891d8672246e19a891984420d92294c0e705d6026a25ec2e707ce0e9a1dcc34b069e12f404b438f9036116c0d2838f01210e961d283b889e309941dd44e385be22a200bc253045500561398143009d004e00a8013002e13c200ac529002a138a24cc0a505fe1264048427184c609c402348d784e60ef245ac2df06b20d32441c289051a08b22ccc359066d0e562cc88d6839316640e442bf8b3222d20e0c5991105061e2cc81c08303166415f411d8b32061a08dc11d0302046a1a1c3950685245e22a84b690df0df443784b88847108c0c648ab891211f44554915814a023a489c36f0585126e24d846692230c6441e490f83d620f2106c3ff06de083245bc8b70661113622681a6921b0804428490b815e003a484c44b090d241e051808e920b02bc0424903822601f2480c369058523fe16982c690a7028c03d8853011d1266203849891fb0b441634821836a20821cbc3b1072d23ee22f81a291f310cc03d439b86d20e6a47bc0dd011d23d6433818c91e70dac1d883e311e30e6425f848c91df07fc18e885190a2076a476c0af012d) (ReplayFast.packedGroup 6 0x20da30ec181057e230203bc1b500ed16d616888088833028c43643a5897a25a442d83a510ad0d2616f8348874b0b2416283a5083115ee11d81808af30da44848354845306d44598482834306dc4a881a103be090c13a82290319131e023801507550a36146818089830a7c13e40eb81d60ee40b8809a896b0c6430e4207840a081a239c31d12450a8617681b1849e08bc11581b104320a84143826903010f4e1e9847304690dfe0a7837e89670a8410b818082770b8409d40fd85ce03f2258c201034507be0f7892483b7080c18e81eb03b512a60dc88a309690f7e084810710d90c8e051811b8912121c40d88430236024212ec1eb096100a60d7832304ba0b3c014803700720f7c1b886af0d561d7435643df807200dc35b8323005200dc01c88d70d590c8e12e82c5052200dc16ec0390d610976014825d058a00dc01c86b50d4606bc08786ab05ba261c0da81a5086612dc260807d013a028c3528141013212a435b42dd807200dc014825d0d6a1a8c0878601019601fc21984af0d5906461b8836d0f0504e609c81b5119904e6263875e8237040c03e4029806e00e401482f9059a1aba014c0370072260401c803700521aa416986b0805300e412e80370d6a0bd412e807906420b7401c803706da043c014807d0646210c4a78487062e1adc1298017046e1acc09c86b8805301e404e80a701461a942da814105ea0b1404c812307be025c06c81af0d56046c35b83b1115a08ac2bd823103220d542bc800d09660674014884b004a193a456c11f0486010c1cd800f098206cc456432380fa10b4218884308fa120424382fb06460de24b9c0a3024221b20ddc1bb093125c6117822b04ea08c4417496f834a0b0a4b3c2011045249e18f88bc90330dcc1b68818895f115425744998242126246bc31904a6235c00b490d858a25ba436c86d00f9237e08786fa91af07a4416c231045e09d441641a588be11540d288b38486237c0c6489b840222623aec31903d2110230ec1e9121910460ff88fb1311007e208845b0372007c0d144a9823e0d54470839a8283094c0a08016835f09440d7442b84022442201c36d0855097612e82d705f300dc01c86a884bb12a4201825d048600dc01c82f903d2224c12886aa85f3097412884a90806090c01c875d05f21872449c1b511362212441c2c3105212be236832689530b2c210c03700721aba201c03706ea00e425742f9836a226c4bf401f803e001a12ec2d105ae00dc01c822f045609d411886b10d5220bc35641af835e08ba0afc1ed080505260a78165029103f61f3834a81e709e4459406d80da0a0c01f8420815303f400282f901510196079802102c612a2026c15f053a0192001c003025e097402648818542082a42cc17307c11ec601c86c5806a1b123c4c1210b2d1b0616084c2888f051c08e42b1829a0ac2184c1010612249a033c2a500cd0fee1fd844686930d641a446bd807200d435e46bb840a037442c44a9895201922ecc7b1014e1e222e8c6bb014a1b022dcc5d1006e16e22ebc5d7036a176243cc0a30b71060e0c1884f837206ec3da4597930602420b7c16f00cd109e01b86b880b7109c02d45118d6a04343a544cd899a04344be44cd8db2043c38a426d80721b1212fc7bb03d61f3a025c25f00950726178896704320a840c0418785420a1c11b8181030e2202027c045009209b402740b585c6219412881c9099902ce05980b5023913361158879045d0ef611f8199833208aa1cac84f011d06662cb819881c3165c070437f8b2e25ca06ac59701a90c1e2cb83948393165c0e442bf8b2e0afa0c3c597030d07162cb85108303165c0c0411d8b2e04720d7c597058a06c41508219045625c4449412586fe09ac46b83bd024a011a0a0c2c5025202641d5830702820dfc13583bc83530b042664137808a013e09b804e832b165c0e28251035606bc1628195032e207c4418217046e26b20cac2c5035206524dbc2db010926d60ff888e907f0c7c1b9883e912f0b4444b440b81a2102a103c315040d124e18c849293670c64402420d81ba08324d8c843120526be0f089649353028403e493785ca135a42cc02510b2023a2d1c23f002d1676175829089330ec424c45978b3a00e42cb459d8b3a00d42d1492f859e26a245dc92f077513c60f5882c87bf0eec27888ba82af055c49b813107bd21de167887682df05bc0234443842e07d40fb82930669102e16a808484ff08840fa425b819a08f605c8084826308f41164115814606d444c81a310ea1164230827f10861124203807d05fe02440a5813104b60ddc081803d022a110c205823492e704cc4b9493d81d624f2074c1290131038607480e0926b0bac1a7834a87bb0b5419a428f8156033406f893484df0e241c1826f027e0eea0acc3370666056414783dc827312f442d885702720b341de41998332065a0e0c1eb03b906660cc81c1045926b61508180934706d44a8447b81ba11ea4d0c2ed0f3d085603782148f33268c3cc41f9830a07e21cbc369072d251e165894684230b2c4d040f3842203ca4d5c0e705d6025a070c0e102390d8e1ec83c4844b08941b149a9817a021a3ffc3150ffd225e1ec8338840f081c44b81a2934f044c1f9491f87b2247a4d2c0d107b20cd234bc69d063a1a5a4d0c3b307051dae3b5831f0f011fae18e831f0fd5))) (q (ReplayFast.packedGroup 6 0x65e0df819683a70b8c43141cb83e2072c43f41c981a20a5a001c23f000507161188198834f005c129882c831b1ae4473412d88de04b2075c2f1045603ac11741858bc60c5c2ef40ab815602b408e417980561aea035c06b070e08420bbc1e9066105d60d782c682e726cc4028317073905c6162834b069a033615483e0810703340414169805218c40b3c02902ce0b14148862682cf06bc047415386de0c7c248408f805205a431a808f02a600a431b415382e200a40a9862d036a069425b89a70c05023e0a0808f005218a2047c153011e028c0b3864305a2191c04880a3086e210c481860682cf054c04784a3087a117c22a822902a6023c25184371086028c0b389030c1a0b4c302408f811e054e0148152811f00a4047862880ef01dc48b83f2811f00a40b88169023e028c31a862d036a023c216844f00fa06341bb89210451023e40d808f01b211f422d82c5036a120c0d182ff05fa090c0fd83af071e0d4419e83ab069a19320b8c02902e20b4c3184171805218aa0b6c151048105a6168816882d711841144169805218c20b3c63d0c960b4c31f4161863220940f484a482bb0dc424341538c620b24317414d863e0c74407413b80521f6a096c457064d045e1648598816702cc04b4111869e0d9a07fc3b106d223c207dc0a511ed03e64718121013a0e641d7831081ef0ecc09d83ab02e20f5a07ac385071209ac13340f181ba129a077c1b9014a11f44b040eb850e09a40e440a7814e01f206fc31d1069035603c85d881530bac075408d909e175a020c041052d00760a6801c80df0dc440c406d81be24d2035c2cb02d901a6175893c80cb0aac0ba405d86de03ea02dc36907360d541d882fb06f20e5c17f82130502058412c81a7090e0cec14d83c107c901361d982cb070605540b6404185b621f40398338807f0c244b2403380721ad2016c0390c01006e00d87c710f61e32010c5ed0bd60d4c2f4401d861e0a1402d401b8036043446f401b82221afa00ac2bf045d00162d384a2800716d40b5815305a20f641c1813f000603fc08e814705a20f641e383eb07de001418082c6800b0d9415e83ba800716d40b582d107b20e0c09f832106ea0efc19980f905ea08441db8069008201b400182c712860b94181812b01520f241e3806f07fa03540e9818100660574107805d011a045c035801b007e0054010801d01e20f540bb812d09a2001426f401d81de142c28b802d0a25006e141801b01de019411a847108ea10a418980f70a9e160c026801d0a09019615782590a96162c032857280370a0c03580f1029a0f5409683d309920abc12c842909ea152400d8570802b003400a40f187f205341ea84d109aa0c4c0bc80f701e203d4279402d853a0192002c409062600b407b80050a2901c61528070815316d416883d9070604fc0b581470151045e0b983d509921344214831301ee045a046c16702d214d4273853d0a5a0234298417f854e267a0b9c5890b261604281808d0aed045e2c7854d0afe045c280416987a20994156853b0a6e14ac032851e82cf132426884290626059c07bc0f706ad059e29c852f0a42139408bc01d009900ce111803281df161c2be857509fe02342c8406f87920a8c1e3406d82a604fc182839e80d3250c0b94041842e12cc0e2836280070b441ec838301f20edc10882f5066616d40b58153027e0c841ba83bf04560b1c4a182e5060604ac0b9806f078e0d8c08b805d02fe083c1118069008205a408e80ef0006059c2b4856d0abe1564293850f07ee09640978565053601b20b3c26505621492001c4cf09a2109418983570aba143427780030aad01be17a8321077e0ff406a82a70302083c111805d00d301a4156806f0956132c1e88565053a151a037c06f053a13b41fa856280df1514222853e80d301a4291855b09da158c2b08565050a096410a406980de01a42b5855500ca151a037c54300de154a034c06904ca06142648259085215042a8801b09d501be032856680d301a403784e88257230c0b2812a822f059c18340f987b20b4419985b5070604fc00b83bb04de16d40b5815305a20f641c1813f022e0882046c0f9011905be0b783ed0ba1099614083d0830b0fe4140818484430ae415e81f4830b100426583d082e70acc144881281ab05cc18340a981aa2552046c12d011a02a20bfc289053e06020b5c2d107b20cd41c1816b0602218a0b5c89702d60d8c14485b507b20b4419a8221070604fc0bf8185077606041d183a1054a0122010c29509c2136c01084dc830b0b441ec838302d616d40c283c6822f11dc08b418584ca053c19a813f022e0214080837f023a05a4024417f82d616d41ec83c7029e0b441c1813f073d05ae44b82d107b20cd411083830b6a05ac14482a303020edc1da817f058d05ae44b82d107b20cd4110813f12a6053c0b5811d06be0d740c283451025061615a8184873f215408b4345873e0b1a0bfc2d107b20cd41e1834502fd0cbe18a832e817307b445540838172020a419c1b911f6244a184c40b061224ca364c1b3135d17de01a86168b6f0b5c1de43ed8142029c36443e98e9a09ce01b86b6830b0fa41f683bb030a0d920b7c5c310f216da022c16f0089050e1398143077517662fb85d90ba917de05080a30bed202641981d88973044c1aa80a312ea12e235cc46908b6) (q (ReplayFast.packedGroup 6 0x28c25c88e100b5067e0da82c3060225ac22f8231096208ac121819f0c460bac33341c3847e070a131c2370c3903060ff80c084ab03741ff40df802e0b9406f8356843700dc39640df802e037c17083e881bf0a3400b82e305be0cc410d82c902ba037c14e421b851a005c16f82e30662086c1b8874906e21cfc12a86690c2e024c42e81da84ab0dc4160811101ba19a210dc28d002e0b7c17183310592057618e812481bf08fc06f411187260e4414540cd85f61cea060c1a90462037a00bc017049e0572036c0e700d203041a7806d019a252207ec3e701ce098c07e821b022109163a086690e8e10ac0f6861682bb05744348191051a05740ba829f048a0c641898668848b23fc3a34191853a06443a6423b828a02ca0aec15d049e005a110c45108d6239a0f3c2870e55078e3a389430e9106fe258866883630d343a2415d855206c414681bf058e05d4153815d063205740f381e306e219a4144874083c705740f182f483cf1d143af837103c506fe0d8828d058e0a9c163817505ae0bd401483210cd2080444c81eb02cd06c615a82a8824b07fc161883b08be231200bc0170549023e0d1887508ba08c4235881d045901de3a485c901f619a200bc1b1011e01dc0f38125002e094c11d8237045e06fc13e412583ce01dc0ba81b1011e0a3414288ff048a028c47f801704a609ac11082c7024a243408f84a3110e10dc0b088430b2e0d2a122c76f0e8a1db41b683190689088618e83190ee9079e03b85a3011d06fe15181be8363023c4a6807682c31ad41b686a6811f058403b828d011e1c9c3ad831f03621d4c051873f06e6221c08f801704a608bc11083ac83630a343ad831f10c61d5439f8373016a1d44245846b0052216c3ab81ff09261862047c1e7051a0584047807711ae06c20f1c3010eba187a0d8c28d064e0e2c3b685ab0b5206c40f181750ec1079e047816100ee079c12281fd84aa07f43c2425586d60db43a742458596216c12982aa83cf0a34194828d064e0c0431041b18ef60dcc3a3408f90c6023a0d2c0a30349023e190816100ee0a3447e82c7036209e40f3831f011e0dac0fec3730e95079e3c2874f0ed20ab43b9408f8602023a0f1c44112d6142441081e303ce09540fe824486bf1e041b9874886bb1da41b98740859323743a442ab81ee08ba0b0c2c7054e0a3403b8161055605d416382c911ae0572164c2c70592094c1d242c991fa0a3416b82c90efa1d8c3a482ad836a0ab2164c0a3063a0b240d2c1b503fe069408a88f885931d943a0840305910af60ff889882c301dc43182c702ba0a9c46b828c821706dc15e89a880d707a418c806b0462058443883cd0216251a03bc07705490d5e39680370d490d562448491103610d41a581210122028c1a6c0370d5d0d2e3a2874b12ee1a9a1a2c75f12ce19b219ec6b10f121d1a157c0a5110d083e11f88b108f2083c260407780ee0a34155833d055e1dc447f8779063221a43c180a30e9a0644248843506890abe19e82ab00ee0a341a588ff053a0abc16382d7014600a43a38319092225d435342af853a1dbc3bb82af0e950d2e4348076868b01f4087874c867b135c03b40df845a08ac13a824301bd091e12388b086730ce419dc3230e990ce61b9874c866706d443743318e820cb601b86aa865707a44674327863e0c643bd4325863e109c3a743138912116c3a08201113e123a188c0370c9d0c3e23e87450e82028c4b1430983d62212183c37113250c16446843a860707ac44d430183d622f217dc3710e590576014874680ef0a340ba80770ece1ca439d875902ba1dc4051874d05f61de40f4875d0656221421b8457094610d4082859e85f706d447e8783055b069408784330b3d05763a6815d115206420aec8630ef207a418c8729058611b40ae8783064a1ada0aec4e311ce1dfa03bc175051a0ab4391872f02ba1cc439787330e5a0dc43ae873511fa1ce408780770d490576431873506321cb41b8888302b90ae60f58616855b0ae414682b505560bec16382ad05ae028c0da81a5086610f403d88e3022a080433442ad8ebe1d84156874085f723f416382f505ae028c0da81a5087a125c47188d50e950bd6014874085af00a43a242c98ebe1d942298740857b069421942b5856a0ae614f873e856b0a3443188a9056a0c6414f8746856b0a7424382c3105211b414f83270e8d0ace39f82b1806e1aa2157c0a302420c6444342ad82420dc418c8004855709e416342a9858e00a43a642a780521cfa152c72d053f00a4163429d86e20da43a5429b8242221a074c2ef01d1016e03e842d0862210c22d847d0976120402d4293840a03741ca41f5852607d2127c2ef02820b1a069c0d3018d091e127824b048e0b5c11f820f032e060214ac10f12e50a363a180370d590a2e41b81ff111509e60148724826309e40984289836a12d2143c3730e490a1639280370d4509ae17383e7097a09ac0df4283812206d41964281842e0a32137c1ff121d09a63a18267806a1b52132c0350dc109860dc88471229096617588fc846b22ac3648506845300d43854223910208ba110c2a311d501060688040837f0e9c41883ac832709440d5881f037e0a942bd822a826f08dc0c94049826e012210ac2971252263a109c2610af508461a98640841f0b5c4ce828b08f105fe1e4817f0789) (ReplayFast.packedGroup 6 0x20420a9c7e702a61f920ecc1d906d60da43f841d98fda0dbc3f741cb83c2017a0e2c195009501c640f8849127201c41e341ad85b6085207bc2e101ed03f617780fc82cf0b444d241338642059a004c079001104ae099812a82ff0b340bf40eb84a203aa0cbc25105c60864111886482ff172c0d6823f0496065c105417d8072000a0b7c0350005052e01a86da826f099c001412f863a0c642fc412583ce0894186411b87be046a08ac1e90db103ee18e80c10249036e18e83191005029e0bf822e811f097400140778be60c542f8406785c2218a004c0090005017e10188a480a307fc18e808e809f0b4c0e580f304c60662025c81f04a209ec1158045009e255c0be8066803f00dc32b4009806a0454028808b00be01dc01c803502de03ec10085bb0dae06e425482610962036c00f845908c210b42078449080e029c00482fd05fe21342cd814b025e012c1fd40fb806a00e42dd86d70da603ec085c2e902e903ee01a80390db6207c07d827504d501de01c826680bf00e402f805104ce00d403b84e31286251409b86d1036e042c25a84cc826f17142de831912e207a412184c280ef017c133803500ee028436d80b591ee0a4c21e824308da08bc13a847280ef014403b405f807202d2028c039038a099c1078201006a180c36b828101461b4409b805103b220242338243108608ac117894b046e0afc0e586d880a309d402a805100ae08bc116894100be0934109851d042e146a09bc1e103da04dc36c80f304f1083e10080350c060a04368894510d6253436d81e10dbe0c74473820f08d10a060f5828304ea01540288057045e08b44a0805f0492093428d82810a390a0e0f5880903b209ce1218467045620a445c41c5816a097440f817504ea0ba401a86d70db61b5405181c508e509ae42e847284bb00d436940b5806a02d4369424581ba0c7421c422786321242107c0dd0402116c40d84a1091e0d0c04941fd86320caa0f3c2e1044d076e01c87d0838b217447b41c383b60c7420241b1831e20ac0ed405784ea015c02a805107960f2449c815b0a31067e49f8458831326843cb416191220bfa0a1c62f0c6e134c31a41158072194a083c0350dad037e01a86d080ef00d42dd4065807200d4329405b83fe2282023c04705da0b9c3b140478efe0ba43b3401785461cdc17887628007005c001804705de016c032873d06e61cb2032c00300b607f400b804705da0d7414682e706be079c0d881a50b6e1d6c1b9873e80b7005c02382ef06ae005c14681b1008e0b9c14280030ed60bb4243884300b6019406f85b706460d2a032c2ad0e7d016e191805a808f0fa4146801701be000c0d88285008e01940a18107021a122422d848b08d6121c22582c50566083c03b8199092a08c41354077858a071403b40658286041c0868064822706d40474107863e1dac175873c80ef1aac3b281130af101960cf8114808f0fa41468003064a0a3406f800303620a140238077021a019203bc10d00ee1e1c18f833a80ef043405180770eb61cfc18f829a80ef0434051807702420c8c18f8769036a0a0c470843e808f000c08682850362037c00b828d008e041a086c995060e0dcc3c3404783120ba4023410780060a3400b82e90ed60a140d8810d060e000c0d88285051a005c174876b021a041c051848910360ba447182a8821b0ce43c341078ed60c8c39f4065841e0d52001c017007a043400b803d054e0a3400b803d0362041c032828d002e0a140d8803d020e05840a182c5000623744c4846d08be0c7415880370385075e0dc841083870b1424a864e80071d343a4873f063a1a9c001874b022607142bc4003800609120b0c33102870bc41ab4107820e04361758356820f041c17782ed0e621cdc0da831d03fe097430a4107820e0b0414f829d036a07fc15e825d05720dc43124107820e04340a1819f063a23720a1c763063a0456180861a821b1d243a0831d033d041e0cd82f10e6e0c7414f83010c2900f6146801701be0a140d8803d05da0b9c083810d022a0ac401b85b702c1045639f8749014616dc1a5842d103623dc334410d85ce0ab405187490e7e263421a86a712060452083c05b065a0694359810d11d2108a02dc749034a1d0201ec1b1051a005c06f8285007a0ba408380650146016c13980370242221c18c886d021e1aa419e80030a21016e2d285a10e9a1cfc3a086a700b604562db874a820f005c14680df050a06c401e82e9022a041c3a68741061e06d422782b903150456142803d05d201dc08a80a3006e0c8c0488143087a0ccc3b341438146238c21e845f08aa268c3554115824209ca03bc0a30e9a1d0418781b5085a113c244818b00f6075c08a403d807a011c032c191054a16dc39f404781160bcc05182c5008e019401b8887063a1aca032c12105561dfa023c7490e7e263421a840700ee070c1a5403d856a0a9404582f3056a1d3402380a30832024421e84550d4e00f415c818e808f047c1c88393071a21241288065008e050c2ca42b585520ab646e82ab863a0c8a154c749063a0c0430b41b181be06c2153c2ef06ad0a961b88272820f041c0848418853f0334178829e85470bac1748730853f1d041b88766853b1d241b8877e8517207c128827504560a1e41d823104fb07ec4cd88f484f3072c30e426b8c9e2644337405b8226)))) (q (q (ReplayFast.packedGroup 6 0x1fe047804f02fa00ec0018035117e1b5201dc7b70c56234c065805908ce1054421801900fe00ec368407181be1cfa02cc2010925015e4c28702809f013c0be8057049e16dc0388688809f0164169812f02fa015c0038059011e066c33f8685119626242368003111e013c345405982fa015c341867f044e000c20b817d00ae194c02c85fe80af000c02b817d006a16dc109c6dd049e016a02bc21300ae0b4c09742158daa0c7c370405782fa084c00189ab013a015c2438843006a1b644a5860280af001c109817d000600d402b80eb0da9015e01a82eb011e034c02b86d9108a1b52109c17d000e023c001819b1196084c169804f02ae00d446886d482af1fac0ab4213832600d441186d4832705340c940b385d602ca107c03906210126024896e83271f3c18a87d082af1f4418d87d4809b0ecc1c1804d02ad04ce44e847e81fb0dcc38f406d836e104202ac9130bc1001e001806502fa023c00385b7006a1b5410085bb0da206dc02886db04b2068c22c8829114e1b62003c08f02fa015401a806d0daa16ec36d86d1025e08040c98413036e039c1758035012e027425a80070db200ac099406d806a1b542dd80510da10156047817d006a015436a86dd0db603f412782eb128a01b207ec2eb040224dc47f80fd0db20c64411805b86d21b7a02ac08f02fa00d42dd8205041e0c7436e824f0dbe180c1b489010056016c20e80550045083e0be86d483b3093c0ec420d8072193a105c201111d080e18d831d0be907ee12e874083eb07ac3fa408f82fa003404741e185ca22a20d8c1eb0361074e0f584ac83971f2c1b787c8838f1f6431983090f79071601b80390d5504be17582c6809301243e9804906e6202a06dc0db0ffe200203bc12f00ed06be197849b11cd06ae0ff8492834306d40db85ee833306dc0cbc1eb11dd065613b805a83271184237845703410606403895f030101460db805081df0da4077412985de04a412984c683130b9443141878836212c22e8469092906061028254802b08dc00a417f836a142447088f481df03bc244404b86b2012c08b4175900e217402f4151923e0b1a0a6c31d06321f82078c35301e1051e16a86c681a7051c073823a8167039c03480b3028a034a095c5f3063617d2085c6bd000503fe3d6831d0f6503d645a8859069101c61b4868680c300d4146404b83ea0cd2024c36f06e21f52006c00d04d20034022c039051900f6146802780721e9a00bc039084d003615080170216003401e808b009209440e28027103e08ac0f3827504f608c40228151002a012c0e381ab03f6077c233846d1052018403888250d260dc433d40718d060dc434d4061801a042c0f382c2809300f402482d9077a0034030800d0cd600340858193051501860c4899680930124037800d0216064c00b828b0d1e1a54349867b0d220f8c09080ff032e1a32023c121055d0036150810b029a00f400b808b001a009e16a8251103e09ec0228151004e0714120402783a60f64038812b01e90036085800d06320c743f080390ee90036006810b002e009c03087e8804f005c006819b007205d440f8275004e011a006c10b029a005c0c3817f04a2207c115813104ea09ec02582310472009c0c081c7035607ec10e81df001a11a404e881b11c61ef441787e0830f05340e2814d04a2207c13d816d00890406068803f08160f740808918829b0a840858017009205343f58187103e09d401387990515061e03087bc829b05340858049002e2394030c8c7004f0374239802708d2018440d882710910536085881f04ea00dc4cc898b029a0a2a024c1af04a2065411780490331054e0688443126501ee18f8718807b005c03d800902a600f40e2878a807b005c03d80390079054e00b810b00f6002401e80390f1e094440f831d045609d411884f10c4d043e18e80cd806a1c7203dc2a1021e033403d86890d160dbc18f8251103e22c41158275050e19ea03dc10b019a005c0ba82c505c6083c0c387eb002e028c03d87990406037447b83410f36214c21e840706a2054c064846d03950336066817505d20b8c3288189002e0df4051820b086a101c4bd88e30cc505fe0bf824683130dc41b986a0819b005c066817505d206243d282148313028c1ef80a3006e0c8c122814d863e1c72066c017033605d417482e3019a1e741068188819b05340f080cc821f005c0ba82e905da0b8c037810f0fd6124421a82130d0219c40518660842705d4174810f0fd60b8c176806f002e083c03d81878f221e4c0c3878e80f7005c2488407086a028c483807b110e0364064811f018e2504424420f8fba1f7c0c387d8821f05d4176806f05c60ba400b820f06fa082c08786770ce619d433c8217024223ca087c407086a005c051807d021e238c34f420f85da0ba410782130429085e18e831f0f45085601b881f04ea262c361421381460914191831f102e0a5440a420f85c60bb4174814d019a1e743cf820d8f42035610180dd060a201a066c08b0586046c2368251103e08ac13a823108e6033406a81950ff9082e4c68491063e1a720c9c31f0d2d061e101820c81d70c6418f87e680df01bc0ec40cd84fa20ea00bc0eb002e1b143964017854200e40cd8175103e09d43338017019a262a024c187046e064c02441e786320c7434c41cb83960cda0f0c37106e6) (q (ReplayFast.packedGroup 6 0x1b41b6819306320b0c236800b014a07b402c8220814b18140fe85fc80170c64161846d0922101c0c980a511c602740bd8085010e046409e800a814b216c37781fd0cc501b60c986030da207ac03686d901a221dc329889b0dad01b60c986d1063207ec18c832106d2240441e845504020872007c193001e011602286d4801f003c03680a503260b72052c36d03260c64468820c801f064c00786d900db06fc47f400f8326005c00786d70c060c640f6806d10b61b6c078865280db064c36f836911a2194a00bc017032601b4047c0290da501b60c98017059e0b5416d80470dca1b5430485c10e061c041b681c7011e02940e78709023e02f2023c193059e0b6c16a80290c061b4436c86d7003f0c640cd40178326005c00f80470df21bcc36986070dc60db40e18656808f064c05380450326029c1b68047032601b401c80b9036e065c35940b982ba1baa036c60f00da1812023c5ad0b7a052c2e3401f802e064c00f86d30b7e1b8c42d86fd0376236c37a401f802e064c00f8193008e074c05c81930072193c100819f05f102e62de88db03f1011e30185bb0da206c4329401f81721b5200bc017032626dc04e8047017e1be437986d306da091400f40bf835a0a5c494811901da26dc04e8193017e1c4c2e2860d02f2197205fc9b7013a064c05f86090b821c140bc8658817f26dc04e8193063202fc1b688d1091617f42358226817f064c30186db0b7605e43294047802e0a5c04588d9136e251405f40178326034400b804701de1c0c37485c50c1a1c4c0cc86f681df064c0e280bd814e0db405e86e50c12170402b81c6817b0c64245846b0432136437581ab0c09029e36a86030db616ec0cc86d0808f03440c98017017a011c38186e90b8a183437b81eb10e6080432e404786da029c42d88db008d029e05380b98b82216c384808f11b61c02053c8db06da0c641618455014e136442d86e7011e1bba053c5ad0b7a25fc2e1401781a2064c07780170e06171430687130dee0c740ff865d030e11ea00bc0ef0172064c068814d06da005c37c86f30c0e036c24581ed08d6017c00f401786da03240c980170c121704382896d083a1964102847a802f0db40c9831911a217f40af81ed1082005c45b8275090a0f34053414d8daa1b4c30186db029a07b40ff848500b620f205cc0d10192064c05c87030b8a1c4c37b870d0db20db40eb40b9835e0db410b81ef0df2181c05c86f4842f085c2e041ef86da0c6424588d108d608640f7822783da0886473865e843316b40d585c6835f1b5436986030db606bc36b42178e021c14052823483df183c0eb860a81df251407741cf86321f8a077c19301a202f407785c50dee1c34047885b0e2d03be0c9836d10b603bc023c6f30b7e1bd437e8319008d03be1b6819301de1c0418c89670cb503be0c980ef011e02940dc86110e1205ac33140ef86da17042d8831912cd02f636a86d90da616ec18c885b0dbe03bc46d86d6801f21dc05e892f039e033c1f8800e837f0b6c06881c9035a24a4063811902aa03b41a38334832700dc0f78061042e064c00681c50bee06fc038823303d6063c11080de837f0b5446d8071046607ac0c78035020e113c0da845b037d085e030800d038a064c2fb822700fe01642338829119201c20c9c2db042e064c06881c9035a24a40768118832700340e28061042e064c113822f12ce0862117c5f703da00d406f807f032203c4498810684330574342421785b60b1c10b80d1039206b4494895b02320d1c10c4217801a071416d885b0472085c1174239844e0c64030422f85b61224161845b08da018424a807e844f00d43a342258f8e1ed436988c90f85088e01b80fc843b19ec329868711921a0a10cc1550669085e01a819081fb0db407e41f583da07d20fdc1a70dbd07160e281fa835f07b40d7421386d60f3c18b895883f307ac2e1889b0b61049605e812510ed07be01a874a83c3069c37e41d984a603da0e9c037005903de07b822e838f219c0f741c1851a0c7c2e741b18402067a0d1c76b0519067e0f5887281d703ac3e783170fa9066e0f581b51126227441c41698f8a00e43b1416183d207ac0b4411f836a0b9c1f38161023e215c1d48243075e24842414161812210fc21b8243089205820bbc039119505ae015819f0961052e18e826e80e30be4038412f863205da088c381000d03e60fc800681a70dc407c40b785820442059c2011075023e0dc8498809f0c7c4b34007800e042a01dc45702d5001e1278007007605f4345804f0cf619fc18f8689122611b4001831f04ee07042ff407f80ca19a2003c24f009e00ec0be867b000e023c344807f0d0a19fc2ff831d04de07ac1b482bd0d0e0784340407f85d626ac07380d30cfe027405b80c70d0203240e985fe80932084317403b82fa00ec047812f00fe000c059803504b2250c10a86d503b20804024890f0c5d02ce003803b016604be0478003006a05f40cd88cb00fe00ec027812e809306d443a8231045608b412182750ff2093c024412f8312041c0da8875034608c422c845d045a20a423582750daa11cc0e34107820e1d1206fc14b0e9101fe0be804f00e100ee027817d011e001c01d87bb0c621f3c12f820111321f5c05b89ab0fc2063447081b0807701fc047804f02fa00ec00180350daa084c14481e10dad) (ReplayFast.packedGroup 6 0x1c00f831f00321b82003c0010016000c00380390da9001e000800b02dd0006000800704da1a92003c001006a086a000c001005a16740034001802a000400e803c8003001c000803e803b0c7418f801d019a068a00ec04b063a005402b8001805a000402c80d100c1005600e831d003e009c0048014804f0074005831f021e000a00ec00b051a042c004801d063608a200ec1db05190056005878e800300b401381f303e2000430e824900290006000800b000600d401c8214800300cc003802d05a6000402480d70112053c073895a800302c4006802d004e07c400e8001081604040e4807302aa11dc05581d5024e09c2013c02710fa00b201fc0690345009e01f8027008200b201fc003000e009c03b8094804f009c18e806d00ee00fc001800700a900fe01f802c804f01b4016802700f600fc085407b80f2001a013c28d00ee009a036c237005a03cc30e82d300ee0d6c19b807b00f200b447f82eb00d901ee08580d1005901de00c800b005a0b4c11f800302b201a411b800d00ee00b400e800105be0d6c0ea887e80ef23fc01640698072055a024c0e300d20474091804880c300b416a8929011202c446c811907b602b202bc0770d990126175806901560262019c42f006e01ea016c02d00c200cc0458049014d00ce019828d006a015a019c061005a00cc147808b0162079c006801d06320c74324802b101a0d8406d81b9013a02940b582ef0939027600e81b900020804015816b041200c427d84f7013a0bdc0e884fd121604fc45d40a5803a08040dc802510be12c2045c0e705d60a3c05881350152023c08e80cf018d00ce18c80490065018600380490006009c0018007014a012600c802d81d600dc030401d805a0c7c024801d026d012600e817c805b012400e8003005a007c13240498116012418f828d005a025601a842e811701240168094803b002c024802d01720c7c045801c8173002c01e8049805a001c05c80d105aa241402480e70a52256c0a481468173001c016817305d6039c47681c10072061205ac2d501a202b648d892a812b1eac045c0370d9d020e2e680350b8501ee3d5831f0f4d01de01a873680c3073c03d8702809300b4101812b063e17ea016c04900ee00b4005808b0176102c04a404980ee00b404180490016018404ac095015a002c01340ad80160c64019c0330129029e04a8027014b0c6401940958e6a0c64146406181a2256c07083db07ba0d1c1484049805a020c03b800b0092018406882d501da21dc11e808902a20462041c02d028a023c045825b01060b6408c408b805a01dc00585b880ef00b40458095015a102c4d58076812b00b4058808b051e023c04a80c712b6033c03b80a90239025614780e501ce04740768076811f0514223408b851e02bc4d580f901160b14476809901ca030c062811d098a055407488c2811703e4057828f120a2474061811d024e0252025c31d000e012c085402d805a0216003806d800605f436240618ba60c742ea4055806a1b32025c00902fa1ea2024c7af01fd011607c8118802b00541154033806a1b2a016c0090215007e005817c803b0c7c3d540198012005e085800b8066002c022400f836a208420882010cbd002e00680170066002c00c800f00b20074024804b003e1bfc37e86f901aa195a00fc017003a0064005800f00b2012c01c80170066102c04e864f016a1aca00ec00b002e003c02c80190066007430386ff0dc607ac1b98926803b00cc0078019007200b417c86af0606193a00cc0170066002c30186d301a216dc368805903d61b8418f80191132214436b81b710ee16ea00cc2010ca5005e0198045001a007c01982dd001e007c01980170dc607a418c88bd06e2078200bc01f0066006400b801c80a3060432a401783da002c16c88db063224c417c80170e3622f200ec00b05b2236c302860f03d207fc43985ad024a18440ba85fc8033007c005831900660b641ba805503da00e4028837302120be40968417080e024404e80850192006400e812f095e127a02ac6050c160a242fe40518d521104357401f8066003c36880510c061b6400f86d700160b6400b88db0db5005e0f481ff031a005c4574051801a1b4a019c00d0065012617088fc80670714030803700da00cc024800b001e0164028805501a2029443b808b032e06dc01a85c8811700cc007806d0092002c02c805100aa0294190803503c501563f580d10c6618e40ff88210c5e21dc2d781cd08ba11ac4da861680a3002c045808f03d61fac06888fd014e21dc033879911ce014423680550bc5029e3f581eb034e0bca047c7eb00160dd4319863903fe0dbc0898142809301b4007803300160164025808f0092029605280a68097034416c8359022e012c0a982b7043e0c2c07a40a7806a1d12052c1eb11321104100831f0d1501262ff863904020c7c4a18048811f002c16c885b006a0432036c00f00e101660688167026209fc44b4033806e00ca023c373026620fa019c0350e8e003c2fb8033006a234c18c807101be04b40d388af031a101c334874d0726024a019c319006a002c16c88db0e7e066c083401791c206a2007c5b700170034005819300661b72005c1930016023c0c980470089002e0e280170326003c022806d0016064c01c802d05f207ac35880d110ee193c44d86ae8017))) (q (ReplayFast.packedGroup 6 0x4c2038201000e0004007800900ee01fc050813b03d618bc242879901ba024c05b81428003001c005800100ca000a000c00d005601dc0008011001e001c005801b003f05bc36e401b8b6e01c2000c01b001a005c0158013083e08040038021004e000403d891106f6116c14c81ed03ca12c412b803900da00a404f81bd08c61194214840d005e008c012816300c5006e00b800f0022001c004806d006e028c018899880230034008802a80330dcc03b401183d20282007c0070016000c01a8007001600ac001801f002e00340048019005a11b4370820b0ca5003600f8007002e0024015800d00221f2c3e080a30da6003c3e385b70f6a18b403981eb00d2072a008c011001a001c00b8009039600ac00d85b70f6a01cc316401b80220034003801700121f2c0e5802b0016006c3e189430f8a00cc13b8002806700b4236800d005611cc33e401b802e0034003802b003608c41168275108218b200dc7c700121f2c005801b042500461708067000e005c004800d09a6135c008802d08aa00ac0068224806325e442d8004802f005c0034015800e005401d8435080e167c08284a28057007c134402980ae001a010c087000d004e100846108de123c44e803c80231f2c0e5836b0129003e1b5808a800b0014003800b02160024014802b001e1c4438f84d30e41003e00780130041003e0158029001a0014003800b021600c400786f50df61bf437980670dee01ac0658606801f001c005810b005600a400280090066003c36f8999009e198a007c007000a00a40158031006600440078067007e1b7438a81e9008d003e36b8373009e003a01fc007000a00a4015800b021600c401981ff00120b2c07b8067009a090c118847f06e6045422640338016042c00487010e0e07643844031805600a4008800d000a001c005810b00121b9c37186ed0dca1bbc07b824308fe0dcc368402b80620dbc0158021801a008437c402b80620044006800700561b8c02886d0805700c4003800d000a00cc3038007000a00c4019836f00ea180c015860a80670dbc00680730e021bcc36a802b00e900c600880070016042c004871d0de21c2c00380090cca003437f80770182184a015c1b306e6009c40d8049097e010444a83e30242034c02e8351033a00ca014c011001a006401486e30de6003403986068053006400880290dd605743724029803e00a2010c0210e09007e00f80068053006436d86d50296180a010c0770cbd0066003800b021600241b5836d0dc1004e1b986da8023001c005810b000e16dc006800900160042002c0070016042c0518009000a004c04884070031004e003800b0216002400280a3002601f421a801980320dcc07e85b7001a1bc401d86fe80331b841b586dd001a16dc369803b0da1004e00280070016042c00481050db61b841b586dd001a16dc36986d1034a1b52002c0070016042c0518045000a004c421807d02061a9a009c0070016042c0518045108601f4002804108d6002408180df001a1b4c36a89b50dc100460e28003006a00e436e86db0daa02643704007801a001c01b80390022071414680770c9d004600380370072027412783710d6d001e010809d010a0a3c0038019005200fc0c4801d01a202d4015890507b2056c01882f1127616dc00980110f9a17743ec87c10c5e060c0cb401183a20824046856f0a6613dc02c807f002218b2009c1d10f721edc3da862b011a004c02a403f800e16dc038809d00560bc40148269007e18c43f080fb0f8500fe00385b7013a0b94178802911a6022406f82bd038900ae0038855010900a60038085013a0bac42a4019810a02740108018800f09a4003809d003a016c00680770389001e0108085000e0272010c08505b2027416d828f0052030c006802102220aec021816c8043007404282db059e074404e80e70412031406c82d500f2008414680a5005607140d081db040a2184029858480571e543fb87f30ff606e41034021810a0b6c04e80e700e20274042828f059e0b5416d803106c2012c0b08275007e119c414818b0272008405081b70055008610481770041012e0b0822d0462063c228846b00c2017c0b44029801a021404e828f058a04d404b8081018e023c16d82cf05b200a4037807102c2071402580888057012c0414029810a027414782c5026a026c04b8081018e059404782cf05aa00a44ae802a80530b3c16288ed12ba00a402c40a58be6179c2d985ef0be217940d0820680b31efc46587d50bb61f3402c87d280570274042828f01ce0ee4063808f125a05c415b8366804307dc05280a7004207d401584f8814f190c1088644814b07dc2c681f50c8607a431d40a180c209cc360409d8f620d5a04cc36b0329025626987c6811726c402240898842041a037c14100dd016e0948191006a016c36e4087814201b2000c001016501fe000811280f7000444440778002259a03ac00112dd0016000800480e70004180406d8002046a034c001034d018600088ce80b30004419405780020c8a02ac00110a1012e00084408093000424640458002121a020c001091500fe00081dc807b00040ef403380020cfa016c0010585009e0008488800f001c48e8044801f000432a865b001e196200ec20f00fd0066177807502510056000817e800f02bc04340018002002c00180350002) (q (ReplayFast.packedGroup 2 0xb9c002400b803a00ac006800b0b6e000c00380170012004400c86f0802300dc001400b8016000c000800f002e00a401b80050e1e250c38a400b8006001c00b80090445000e00780070016000c2db801e800701c4015800d003a0804000800f000601dc03f80a1027607ac46d862e8007003400e802b002e) (ReplayFast.packedGroup 1 0xf001a001c00b80090056000400e80030016005403b813b06e20dcc16380370e42)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14427 : (runProg 6 (evenMask 217) (s14427,get4 s14427 0) p14427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h69 h74 h75 h85 h89 h105 h117 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14427 := ⟨⟨⟨⟨⟨⟨Z141,(R Z7772 u101 101),Z141,Z141⟩,Z1990,(R u112 (R u96 Z3309 96) 112),(R (R (R Z6902 u70 70) u74 74) u77 77)⟩,⟨Z922,(R u48 Z2360 48),Z3761,(R (R Z7122 u71 71) u89 89)⟩,⟨(R u96 Z1245 96),Z2659,Z4885,(R (R Z7266 u74 74) u101 101)⟩,⟨(R u96 Z1648 96),Z2991,Z5691,(R Z7485 u77 77)⟩⟩,⟨⟨Z320,(R u112 Z2070 112),Z3395,(R (R Z6941 u70 70) u77 77)⟩,⟨Z992,(R u112 Z2429 112),Z3820,(R Z7172 u71 71)⟩,⟨Z1375,Z2734,Z5069,(R Z7292 u74 74)⟩,⟨(R (R Z1787 u3 3) u33 33),Z3033,(R (R Z6305 u77 77) u89 89),Z7556⟩⟩,⟨⟨(R u75 Z545 75),(R Z2188 u74 74),Z3515,(R Z7003 u70 70)⟩,⟨Z1041,(R u49 Z2499 49),Z3856,(R Z7209 u74 74)⟩,⟨(R u96 Z1457 96),(R Z2810 u51 51),Z5198,(R (R Z7435 u77 77) u89 89)⟩,⟨Z1846,Z3107,(R (R Z6756 u74 74) u101 101),(R Z7699 u89 89)⟩⟩,⟨⟨Z724,(R u112 Z2269 112),Z3651,(R (R Z7050 u71 71) u74 74)⟩,⟨(R u85 Z1178 85),(R u113 Z2603 113),Z4743,(R (R Z7247 u74 74) u89 89)⟩,⟨(R u32 Z1579 32),Z2888,Z5390,(R Z7456 u77 77)⟩,⟨Z1924,Z3208,(R Z6837 u89 89),(R Z7723 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7814 u101 101),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R (R Z2026 u71 71) u101 101),Z3335,(R (R (R Z6909 u70 70) u74 74) u101 101)⟩,⟨(R (R Z934 u66 66) u81 81),(R u112 Z2376 112),Z3767,(R (R Z7126 u71 71) u89 89)⟩,⟨(R u9 Z1270 9),Z2673,Z4929,(R (R Z7270 u74 74) u101 101)⟩,⟨Z1712,(R Z2997 u121 121),Z5772,Z7497⟩⟩,⟨⟨Z353,(R (R u105 (R Z2130 u97 97) 105) u121 121),Z3460,(R (R Z6960 u70 70) u89 89)⟩,⟨Z1014,(R u112 Z2435 112),Z3826,(R (R Z7192 u74 74) u77 77)⟩,⟨(R u75 Z1406 75),Z2744,Z5092,(R Z7409 u77 77)⟩,⟨Z1797,(R Z3047 u121 121),(R Z6329 u77 77),(R Z7584 u89 89)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R u105 (R u75 Z2219 75) 105),Z3619,(R Z7027 u70 70)⟩,⟨Z1095,(R u113 Z2549 113),Z3873,(R Z7221 u74 74)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z2834 u117 117),Z5248,(R (R Z7440 u77 77) u89 89)⟩,⟨Z1852,(R (R Z3156 u117 117) u121 121),(R (R Z6782 u77 77) u89 89),(R Z7703 u89 89)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2279 112),Z3663,(R (R (R Z7071 u71 71) u77 77) u89 89)⟩,⟨(R u85 Z1189 85),(R u113 Z2613 113),Z4768,(R Z7252 u74 74)⟩,⟨(R u96 Z1601 96),(R u49 Z2895 49),Z5401,(R Z7460 u77 77)⟩,⟨Z1930,Z3249,Z6850,(R Z7728 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z261,Z7842,Z261,Z261⟩,(R u48 Z2038 48),Z3352,(R (R Z6915 u70 70) u74 74)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2387 112),Z3774,(R Z7134 u71 71)⟩,⟨Z1317,Z2679,Z4971,(R Z7282 u74 74)⟩,⟨Z1752,Z3012,Z5833,(R Z7520 u89 89)⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z2136,Z3493,(R (R Z6987 u70 70) u89 89)⟩,⟨Z1019,(R u48 Z2471 48),Z3842,(R (R Z7197 u74 74) u77 77)⟩,⟨(R u32 Z1420 32),(R Z2759 u50 50),Z5136,(R Z7414 u77 77)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3054,(R (R Z6731 u71 71) u74 74),Z7619⟩⟩,⟨⟨(R u9 Z625 9),(R u105 (R u75 Z2230 75) 105),Z3635,(R (R Z7039 u71 71) u74 74)⟩,⟨(R u85 Z1128 85),(R u113 Z2553 113),Z3877,(R (R Z7238 u74 74) u89 89)⟩,⟨(R u96 Z1548 96),Z2840,Z5330,(R Z7444 u77 77)⟩,⟨Z1867,Z3179,(R Z6807 u89 89),(R (R Z7708 u89 89) u101 101)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2286 112),Z3707,(R (R Z7084 u71 71) u89 89)⟩,⟨(R u32 Z1206 32),(R u113 Z2617 113),Z4803,(R Z7256 u74 74)⟩,⟨(R u96 Z1605 96),(R u49 Z2908 49),Z5522,(R Z7477 u77 77)⟩,⟨Z1962,Z3260,(R Z6858 u101 101),(R Z7732 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z7852,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u112 Z2061 112),Z3384,(R (R Z6936 u70 70) u77 77)⟩,⟨(R (R Z986 u67 67) u81 81),(R u48 Z2402 48),Z3800,(R Z7163 u71 71)⟩,⟨(R (R Z1356 u74 74) u89 89),(R u49 Z2687 49),Z5062,(R Z7286 u74 74)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z3021 u51 51),(R (R Z6176 u74 74) u77 77),Z7536⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R u105 Z2165 105),Z3500,(R (R Z6991 u70 70) u89 89)⟩,⟨Z1027,(R u112 Z2477 112),Z3849,(R (R Z7201 u74 74) u77 77)⟩,⟨(R u96 Z1446 96),(R Z2785 u117 117),Z5168,(R Z7420 u77 77)⟩,⟨Z1828,Z3101,(R Z6751 u74 74),(R Z7691 u89 89)⟩⟩,⟨⟨Z676,(R u48 Z2253 48),Z3642,(R (R (R Z7045 u71 71) u74 74) u101 101)⟩,⟨Z1148,(R u113 Z2557 113),Z3885,(R (R Z7243 u74 74) u89 89)⟩,⟨(R u96 Z1560 96),Z2867,Z5361,(R Z7451 u77 77)⟩,⟨(R (R Z1893 u5 5) u33 33),Z3189,(R Z6830 u89 89),(R Z7719 u89 89)⟩⟩,⟨⟨Z883,(R u105 Z2327 105),Z3719,(R Z7094 u71 71)⟩,⟨(R u32 Z1221 32),Z2647,Z4868,(R Z7261 u74 74)⟩,⟨(R u32 Z1642 32),(R Z2968 u50 50),Z5614,(R Z7481 u77 77)⟩,⟨(R (R Z1975 u70 70) u101 101),(R u48 (R u32 Z3280 32) 48),Z6874,(R Z7743 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z7787,Z159,Z159⟩,Z1993,(R u112 (R u96 Z3310 96) 112),(R (R (R Z6906 u70 70) u74 74) u89 89)⟩,⟨(R (R Z930 u66 66) u81 81),(R u48 Z2361 48),Z3762,(R (R Z7123 u71 71) u89 89)⟩,⟨(R u9 Z1257 9),Z2662,Z4887,(R (R Z7267 u74 74) u101 101)⟩,⟨(R u96 Z1649 96),(R Z2993 u121 121),Z5703,(R Z7486 u77 77)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R u112 Z2071 112),Z3399,(R (R Z6942 u70 70) u77 77)⟩,⟨Z993,(R u112 Z2430 112),Z3821,(R (R Z7188 u74 74) u77 77)⟩,⟨(R u75 Z1394 75),Z2736,Z5080,(R Z7398 u77 77)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3034,(R (R Z6306 u77 77) u89 89),Z7563⟩⟩,⟨⟨(R u75 Z548 75),Z2189,Z3569,(R Z7004 u70 70)⟩,⟨(R u85 (R u69 Z1071 69) 85),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3861,(R Z7211 u74 74)⟩,⟨(R u96 Z1458 96),(R Z2813 u51 51),Z5201,(R (R (R Z7436 u77 77) u89 89) u101 101)⟩,⟨Z1847,Z3147,(R Z6758 u74 74),(R Z7700 u89 89)⟩⟩,⟨⟨(R Z747 u11 11),(R u112 Z2273 112),Z3652,(R (R Z7051 u71 71) u74 74)⟩,⟨Z1181,(R u113 Z2604 113),Z4758,(R Z7248 u74 74)⟩,⟨(R u32 Z1580 32),Z2890,Z5393,(R Z7457 u77 77)⟩,⟨Z1925,Z3222,(R Z6838 u89 89),(R Z7724 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z7817 u101 101),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R (R Z2027 u71 71) u101 101),Z3337,(R (R Z6911 u70 70) u74 74)⟩,⟨Z936,(R u112 Z2377 112),Z3769,(R (R Z7127 u71 71) u89 89)⟩,⟨Z1307,Z2675,Z4935,(R (R Z7271 u74 74) u101 101)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z2999,Z5784,(R Z7512 u89 89)⟩⟩,⟨⟨Z354,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z3488,(R (R Z6982 u70 70) u89 89)⟩,⟨Z1016,(R u112 Z2437 112),Z3827,(R (R Z7193 u74 74) u77 77)⟩,⟨(R Z1408 u89 89),Z2750,Z5108,(R Z7410 u77 77)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z3049 u121 121),(R Z6331 u77 77),(R Z7587 u89 89)⟩⟩,⟨⟨(R Z588 u11 11),(R u105 Z2226 105),Z3620,(R Z7028 u70 70)⟩,⟨Z1114,(R u113 Z2550 113),Z3874,(R Z7222 u74 74)⟩,⟨(R u32 Z1530 32),(R Z2835 u117 117),Z5275,(R (R Z7441 u77 77) u89 89)⟩,⟨Z1857,(R (R Z3157 u117 117) u121 121),(R Z6784 u77 77),(R Z7704 u89 89)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2280 112),Z3665,(R (R Z7072 u71 71) u77 77)⟩,⟨Z1192,(R u113 Z2614 113),Z4789,(R Z7253 u74 74)⟩,⟨(R u96 Z1602 96),(R u49 Z2898 49),Z5413,(R (R Z7467 u77 77) u101 101)⟩,⟨Z1931,Z3250,Z6851,(R Z7729 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z262,Z7845,Z262,Z262⟩,(R u48 Z2047 48),Z3359,(R (R Z6916 u70 70) u74 74)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2388 112),Z3793,(R Z7135 u71 71)⟩,⟨Z1327,Z2680,Z4977,(R Z7283 u74 74)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3015,Z5848,(R Z7521 u89 89)⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z2156,Z3495,(R (R Z6988 u70 70) u89 89)⟩,⟨Z1021,(R u112 Z2472 112),Z3843,(R (R Z7198 u74 74) u77 77)⟩,⟨(R u96 Z1440 96),(R Z2781 u117 117),Z5149,(R Z7417 u77 77)⟩,⟨Z1818,Z3080,(R (R Z6740 u71 71) u101 101),Z7623⟩⟩,⟨⟨(R u9 Z630 9),(R u105 (R u75 Z2231 75) 105),Z3637,(R (R (R Z7042 u71 71) u74 74) u89 89)⟩,⟨(R u85 Z1130 85),(R u113 Z2554 113),Z3878,(R (R Z7239 u74 74) u89 89)⟩,⟨(R u96 Z1556 96),Z2841,Z5333,(R Z7447 u77 77)⟩,⟨Z1868,Z3181,(R Z6810 u101 101),(R (R Z7710 u89 89) u101 101)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2287 112),Z3710,(R Z7091 u71 71)⟩,⟨(R u32 Z1210 32),Z2626,Z4822,(R (R Z7257 u74 74) u101 101)⟩,⟨(R u96 Z1607 96),(R u49 Z2911 49),Z5549,(R Z7478 u77 77)⟩,⟨Z1967,Z3261,(R Z6859 u101 101),(R Z7733 u101 101)⟩⟩⟩,⟨⟨⟨Z308,(R u112 Z2064 112),Z3385,(R (R Z6937 u70 70) u77 77)⟩,⟨(R (R Z988 u67 67) u81 81),(R u48 Z2409 48),Z3810,(R Z7165 u71 71)⟩,⟨(R (R Z1357 u74 74) u89 89),(R u49 Z2692 49),Z5064,(R Z7288 u74 74)⟩,⟨Z1765,(R Z3023 u51 51),(R (R Z6189 u74 74) u89 89),(R Z7541 u101 101)⟩⟩,⟨⟨(R u9 Z465 9),(R u105 Z2167 105),Z3501,(R Z6992 u70 70)⟩,⟨Z1029,(R u112 Z2478 112),Z3852,(R Z7202 u74 74)⟩,⟨(R u96 Z1450 96),Z2790,Z5174,(R Z7421 u77 77)⟩,⟨Z1834,Z3103,(R (R Z6753 u74 74) u89 89),(R Z7692 u89 89)⟩⟩,⟨⟨Z694,(R u48 Z2254 48),Z3644,(R (R Z7047 u71 71) u74 74)⟩,⟨Z1165,(R u113 Z2558 113),Z4734,(R (R Z7244 u74 74) u89 89)⟩,⟨(R u96 Z1561 96),Z2869,Z5374,(R Z7452 u77 77)⟩,⟨(R (R Z1894 u5 5) u33 33),Z3193,(R (R Z6831 u89 89) u101 101),(R Z7720 u89 89)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u105 Z2333 105),Z3756,(R (R Z7118 u71 71) u89 89)⟩,⟨(R u96 Z1229 96),(R (R Z2650 u50 50) u51 51),Z4879,(R Z7262 u74 74)⟩,⟨(R u96 Z1643 96),(R Z2970 u50 50),Z5640,(R Z7482 u77 77)⟩,⟨Z1977,(R u48 (R u32 Z3284 32) 48),Z6880,(R Z7744 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,(R Z7808 u101 101),Z160,Z160⟩,Z1996,Z3326,(R (R Z6907 u70 70) u74 74)⟩,⟨(R (R Z932 u66 66) u81 81),(R u48 Z2364 48),Z3763,(R (R Z7124 u71 71) u89 89)⟩,⟨Z1258,Z2663,Z4899,(R (R Z7268 u74 74) u101 101)⟩,⟨(R u96 Z1652 96),(R Z2994 u121 121),Z5709,(R Z7487 u77 77)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R u112 Z2073 112),Z3434,(R (R Z6944 u70 70) u77 77)⟩,⟨Z999,(R u112 Z2431 112),Z3823,(R (R Z7189 u74 74) u77 77)⟩,⟨(R u75 Z1396 75),Z2742,Z5081,(R (R Z7400 u77 77) u89 89)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3035,(R (R Z6307 u77 77) u89 89),Z7566⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R (R Z2212 u11 11) u41 41),Z3613,(R Z7005 u70 70)⟩,⟨(R u85 (R u69 Z1082 69) 85),(R u113 Z2506 113),Z3866,(R (R Z7216 u74 74) u89 89)⟩,⟨(R u85 Z1501 85),Z2818,Z5204,(R (R Z7438 u77 77) u89 89)⟩,⟨Z1848,(R (R Z3152 u117 117) u121 121),(R Z6759 u74 74),(R Z7701 u89 89)⟩⟩,⟨⟨(R Z749 u11 11),(R u112 Z2274 112),Z3660,(R (R Z7052 u71 71) u74 74)⟩,⟨(R u85 Z1185 85),(R u113 Z2605 113),Z4764,(R (R Z7249 u74 74) u101 101)⟩,⟨(R u96 Z1599 96),Z2891,Z5395,(R Z7458 u77 77)⟩,⟨Z1927,Z3235,(R Z6840 u101 101),(R Z7725 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z7833,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z2029 u71 71) u101 101),Z3339,(R (R Z6912 u70 70) u74 74)⟩,⟨Z941,(R u112 Z2385 112),Z3771,(R Z7131 u71 71)⟩,⟨Z1315,Z2676,Z4948,(R Z7278 u74 74)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3003,Z5792,(R Z7513 u89 89)⟩⟩,⟨⟨Z378,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z3489,(R (R Z6983 u70 70) u89 89)⟩,⟨Z1017,(R u48 Z2456 48),Z3829,(R (R (R Z7194 u74 74) u77 77) u101 101)⟩,⟨(R u32 Z1418 32),Z2754,Z5113,(R (R Z7412 u77 77) u89 89)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z3051 u121 121),(R (R Z6714 u70 70) u74 74),(R Z7607 u101 101)⟩⟩,⟨⟨(R Z590 u11 11),(R u105 (R u75 Z2228 75) 105),Z3632,(R Z7032 u70 70)⟩,⟨(R u85 Z1122 85),(R u113 Z2551 113),Z3875,(R Z7223 u74 74)⟩,⟨(R u32 Z1535 32),(R Z2836 u117 117),Z5294,(R (R Z7442 u77 77) u89 89)⟩,⟨Z1859,Z3158,(R Z6787 u77 77),(R (R Z7706 u89 89) u101 101)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2281 112),Z3668,(R (R Z7076 u71 71) u77 77)⟩,⟨(R Z1199 u71 71),(R u113 Z2615 113),Z4791,(R Z7254 u74 74)⟩,⟨(R u96 Z1603 96),(R u49 Z2902 49),Z5417,(R Z7474 u77 77)⟩,⟨Z1934,Z3251,Z6852,(R Z7730 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z263,Z7850,Z263,Z263⟩,(R u48 Z2050 48),Z3372,(R (R Z6933 u70 70) u77 77)⟩,⟨(R (R Z983 u67 67) u81 81),(R u112 Z2389 112),Z3794,(R Z7136 u71 71)⟩,⟨Z1330,(R u49 Z2682 49),Z5017,(R Z7284 u74 74)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3018,Z5861,(R Z7523 u101 101)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z2159 u41 41),Z3496,(R (R Z6989 u70 70) u89 89)⟩,⟨Z1023,(R u112 Z2473 112),Z3847,(R (R Z7199 u74 74) u77 77)⟩,⟨(R u96 Z1444 96),(R Z2782 u117 117),Z5155,(R Z7418 u77 77)⟩,⟨Z1821,Z3081,(R (R Z6749 u74 74) u77 77),(R Z7688 u89 89)⟩⟩,⟨⟨(R u9 Z631 9),(R u48 Z2243 48),Z3639,(R (R Z7043 u71 71) u74 74)⟩,⟨Z1134,(R u113 Z2555 113),Z3879,(R (R (R Z7240 u74 74) u89 89) u101 101)⟩,⟨(R u96 Z1558 96),Z2865,Z5338,(R Z7448 u77 77)⟩,⟨Z1869,Z3182,Z6814,(R (R Z7711 u89 89) u101 101)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z2295,Z3712,(R Z7092 u71 71)⟩,⟨(R u32 Z1218 32),Z2628,Z4839,(R Z7259 u74 74)⟩,⟨(R u96 Z1608 96),Z2946,Z5564,(R Z7479 u77 77)⟩,⟨(R (R Z1972 u70 70) u101 101),Z3262,(R Z6862 u101 101),Z7736⟩⟩⟩,⟨⟨⟨Z309,(R u112 Z2065 112),Z3388,(R (R (R Z6938 u70 70) u77 77) u101 101)⟩,⟨Z989,(R u48 Z2410 48),Z3813,(R Z7169 u71 71)⟩,⟨(R (R Z1358 u74 74) u89 89),(R u49 Z2693 49),Z5065,(R Z7289 u74 74)⟩,⟨Z1770,(R Z3025 u51 51),(R (R Z6190 u74 74) u89 89),Z7553⟩⟩,⟨⟨(R u9 Z469 9),(R u105 Z2168 105),Z3505,(R Z6996 u70 70)⟩,⟨Z1031,(R u112 Z2481 112),Z3854,(R (R Z7204 u74 74) u89 89)⟩,⟨(R u96 Z1451 96),Z2797,Z5188,(R Z7422 u77 77)⟩,⟨Z1844,Z3104,(R Z6754 u74 74),(R Z7693 u89 89)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R u48 Z2260 48),Z3645,(R (R Z7048 u71 71) u74 74)⟩,⟨Z1167,Z2574,Z4737,(R (R Z7245 u74 74) u89 89)⟩,⟨Z1572,Z2870,Z5378,(R (R Z7453 u77 77) u101 101)⟩,⟨(R (R Z1896 u5 5) u33 33),Z3206,(R Z6833 u89 89),(R Z7721 u89 89)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z2345 u77 77) u101 101),Z3759,(R (R Z7119 u71 71) u89 89)⟩,⟨(R u96 Z1241 96),(R (R Z2651 u50 50) u51 51),Z4880,(R Z7263 u74 74)⟩,⟨(R u96 Z1644 96),(R Z2971 u50 50),Z5685,(R Z7483 u77 77)⟩,⟨Z1988,(R u112 (R u96 Z3300 96) 112),(R (R (R Z6884 u70 70) u71 71) u74 74),Z7755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z7811 u101 101),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R (R Z2025 u71 71) u101 101),Z3328,(R (R Z6908 u70 70) u74 74)⟩,⟨(R (R Z933 u66 66) u81 81),(R u112 Z2375 112),Z3765,(R (R Z7125 u71 71) u89 89)⟩,⟨(R u9 Z1264 9),Z2669,Z4923,(R (R Z7269 u74 74) u101 101)⟩,⟨(R u96 Z1658 96),(R Z2996 u121 121),Z5766,(R Z7488 u77 77)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u112 Z2074 112),Z3456,(R (R Z6948 u70 70) u89 89)⟩,⟨Z1005,(R u112 Z2433 112),Z3824,(R (R (R Z7191 u74 74) u77 77) u89 89)⟩,⟨(R u75 Z1403 75),Z2743,Z5086,(R Z7401 u77 77)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z3046 u121 121),(R (R Z6308 u77 77) u89 89),(R (R Z7580 u89 89) u101 101)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R u105 Z2217 105),Z3616,(R Z7006 u70 70)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z3868,(R (R Z7219 u74 74) u101 101)⟩,⟨(R u85 Z1507 85),Z2820,Z5206,(R (R Z7439 u77 77) u89 89)⟩,⟨Z1851,(R (R Z3153 u117 117) u121 121),(R Z6760 u74 74),(R Z7702 u89 89)⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),(R u112 Z2275 112),Z3661,(R (R Z7069 u71 71) u77 77)⟩,⟨(R u85 Z1187 85),(R u113 Z2612 113),Z4766,(R Z7251 u74 74)⟩,⟨(R u96 Z1600 96),Z2892,Z5399,(R Z7459 u77 77)⟩,⟨Z1929,Z3248,(R Z6848 u101 101),(R Z7726 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z7839,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z2030,Z3351,(R (R Z6913 u70 70) u74 74)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2386 112),Z3773,(R Z7133 u71 71)⟩,⟨Z1316,Z2678,Z4950,(R Z7280 u74 74)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3009,Z5819,(R Z7518 u89 89)⟩⟩,⟨⟨Z379,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z3491,(R (R Z6986 u70 70) u89 89)⟩,⟨Z1018,(R u48 Z2457 48),Z3832,(R (R Z7196 u74 74) u77 77)⟩,⟨(R u32 Z1419 32),(R Z2757 u50 50),Z5134,(R Z7413 u77 77)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3052,(R (R Z6720 u70 70) u89 89),(R Z7608 u101 101)⟩⟩,⟨⟨(R Z617 u74 74),(R u105 Z2229 105),Z3633,(R (R (R Z7038 u71 71) u74 74) u77 77)⟩,⟨(R u85 Z1126 85),(R u113 Z2552 113),Z3876,(R Z7226 u74 74)⟩,⟨(R u96 Z1546 96),(R Z2839 u117 117),Z5308,(R (R Z7443 u77 77) u89 89)⟩,⟨Z1860,Z3163,(R Z6792 u77 77),(R (R Z7707 u89 89) u101 101)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2285 112),Z3670,(R (R Z7079 u71 71) u77 77)⟩,⟨Z1201,(R u113 Z2616 113),Z4795,(R Z7255 u74 74)⟩,⟨(R u96 Z1604 96),(R u49 Z2904 49),Z5465,(R Z7476 u77 77)⟩,⟨Z1943,Z3252,(R Z6857 u101 101),(R Z7731 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z267,Z7851,Z267,Z267⟩,(R u112 Z2058 112),Z3380,(R (R (R Z6935 u70 70) u77 77) u89 89)⟩,⟨(R (R Z985 u67 67) u81 81),(R u112 Z2390 112),Z3799,(R (R Z7151 u71 71) u101 101)⟩,⟨(R (R Z1354 u74 74) u89 89),(R u49 Z2686 49),Z5052,(R Z7285 u74 74)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z3020 u51 51),(R (R Z6174 u74 74) u77 77),Z7533⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R u105 Z2164 105),Z3498,(R (R Z6990 u70 70) u89 89)⟩,⟨Z1025,(R u112 Z2474 112),Z3848,(R (R Z7200 u74 74) u77 77)⟩,⟨(R u96 Z1445 96),(R Z2783 u117 117),Z5165,(R Z7419 u77 77)⟩,⟨Z1822,Z3092,(R Z6750 u74 74),(R (R Z7689 u89 89) u101 101)⟩⟩,⟨⟨(R u9 Z637 9),(R u48 Z2247 48),Z3641,(R (R Z7044 u71 71) u74 74)⟩,⟨Z1139,(R u113 Z2556 113),Z3881,(R (R Z7242 u74 74) u89 89)⟩,⟨(R u96 Z1559 96),Z2866,Z5359,(R Z7449 u77 77)⟩,⟨Z1874,Z3184,(R Z6829 u89 89),(R Z7718 u89 89)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z2315,Z3713,(R Z7093 u71 71)⟩,⟨(R u32 Z1219 32),Z2646,Z4860,(R Z7260 u74 74)⟩,⟨(R u32 Z1636 32),Z2962,Z5570,(R Z7480 u77 77)⟩,⟨(R (R Z1973 u70 70) u101 101),(R u48 (R u32 Z3274 32) 48),Z6870,(R Z7742 u101 101)⟩⟩⟩,⟨⟨⟨Z310,(R u112 Z2067 112),Z3390,(R (R Z6940 u70 70) u77 77)⟩,⟨Z990,(R u112 Z2428 112),Z3816,(R Z7170 u71 71)⟩,⟨Z1360,(R u49 Z2698 49),Z5066,(R Z7291 u74 74)⟩,⟨(R (R Z1786 u33 33) u51 51),Z3030,(R (R Z6192 u74 74) u89 89),Z7555⟩⟩,⟨⟨Z472,(R u105 Z2170 105),Z3506,(R Z6998 u70 70)⟩,⟨Z1040,(R u112 Z2487 112),Z3855,(R Z7206 u74 74)⟩,⟨(R u96 Z1452 96),(R Z2808 u51 51),Z5194,(R (R Z7434 u77 77) u89 89)⟩,⟨Z1845,Z3105,(R Z6755 u74 74),(R (R Z7697 u89 89) u101 101)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R u48 Z2261 48),Z3649,(R (R Z7049 u71 71) u74 74)⟩,⟨(R u85 Z1175 85),(R u113 Z2602 113),Z4739,(R (R Z7246 u74 74) u89 89)⟩,⟨(R u32 Z1578 32),Z2879,Z5380,(R Z7455 u77 77)⟩,⟨(R (R Z1897 u5 5) u33 33),Z3207,(R Z6834 u89 89),(R Z7722 u89 89)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u48 Z2359 48),Z3760,(R (R (R Z7120 u71 71) u89 89) u101 101)⟩,⟨(R u96 Z1242 96),(R (R Z2652 u50 50) u51 51),Z4881,(R Z7264 u74 74)⟩,⟨(R u96 Z1645 96),Z2986,Z5689,(R Z7484 u77 77)⟩,⟨Z1989,(R u112 (R u96 Z3306 96) 112),(R (R (R Z6890 u70 70) u71 71) u89 89),(R Z7771 u101 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14427 ok14427)
