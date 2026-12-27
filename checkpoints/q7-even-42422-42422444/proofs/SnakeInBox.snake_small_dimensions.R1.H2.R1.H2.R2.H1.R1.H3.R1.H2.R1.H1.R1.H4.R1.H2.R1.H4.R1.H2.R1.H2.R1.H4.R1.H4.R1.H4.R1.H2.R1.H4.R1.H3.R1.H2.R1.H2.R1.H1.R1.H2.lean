import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s34301 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375433) (lf 9224471006431507546150) (lf 155653)) (node (lf 131403519221903) (lf 8043735265026314502172) (lf 131403519221903) (lf 131403519221903)) (node (lf 43435743043599) (lf 9372062999808240975958) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722466349) (lf 8781559980984648679432) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671497359) (lf 3539325) (lf 1071965570348187718) (lf 10671497359)) (node (lf 34638307680295) (lf 9371927861033094037534) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206611) (lf 1071945231530573838) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028021) (lf 6125057700878335901710) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10404368998033204142098) (lf 6715371531134182948888) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8389107771) (lf 9298140892434703007788) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 97867339956274) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372081034555501002938) (lf 9002749782979330211866) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 98967590600869) (lf 9371909843336049639448) (lf 98967590600869) (lf 98967590600869)) (node (lf 42336097181701) (lf 8043681236124437119030) (lf 42336097181701) (lf 42336097181701)) (node (lf 778329) (lf 9002641686692668473352) (lf 778329) (lf 778329)) (node (lf 3408145) (lf 7748524313849688014884) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13745036271621) (lf 3391829) (lf 8781560004074392862770) (lf 13745036271621)) (node (lf 11879702697) (lf 8043537107742221467678) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491847) (lf 1157533965012746248) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735783) (lf 6567734521552385032204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114908697059469) (lf 7379400270195359711248) (lf 9076870052035007725642) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 7379517376979811090472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 945844442769276954) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775538359) (lf 747675610717143054) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10478164982626875817996) (lf 6641611576436974796824) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16980091037) (lf 9150422825756193669166) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675210) (lf 141303216980036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609204125884) (lf 9076599809669085937690) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1035927981531660455) (lf 8043492070646436053020) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023109831) (lf 9372026953419035902006) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810593) (lf 6567734519353361776648) (lf 1810593) (lf 1810593)) (node (lf 3277083) (lf 9224317882944665042980) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110512261177481) (lf 3260783) (lf 1098987168514752580) (lf 110512261177481)) (node (lf 133602945179827) (lf 7527091324072197799966) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448525) (lf 747686058225090572) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161132323012656) (lf 747674508521160716) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 12080873624) (lf 7527172381168909221904) (lf 1126035154961088620) (lf 12080873624)) (node (lf 12416639129) (lf 8043681228427855724584) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 141298250580004) (lf 5973401625) (lf 5973401625)) (node (lf 2039929) (lf 1071934784022282254) (lf 2039929) (lf 2039929))) (node (node (lf 4228112399) (lf 6863008534118911098904) (lf 4228112399) (lf 4228112399)) (node (lf 12819292335) (lf 9298086850338686091310) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 1157560357452955718) (lf 14832853205) (lf 14832853205)) (node (lf 9445881518900173848766) (lf 1107970178648211482) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11879653513) (lf 7379472334386467536924) (lf 11879653513) (lf 11879653513)) (node (lf 50033081294923) (lf 8043735281518988918842) (lf 50033081294923) (lf 50033081294923)) (node (lf 565285) (lf 9224110701968642834440) (lf 565285) (lf 565285)) (node (lf 3457321) (lf 9224173768856100552742) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112711552868493) (lf 3408249) (lf 135247849947204) (lf 112711552868493)) (node (lf 12685058227) (lf 7896107270340352737310) (lf 12685058227) (lf 12685058227)) (node (lf 120410953392339) (lf 1157560353560641548) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 1098955282677530636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1252047977422454802) (lf 6420178589958019465240) (lf 1252047977422454802) (lf 1252047977422454802)) (node (lf 138001394393267) (lf 9371765739143089799212) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711884953) (lf 141298384797734) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979451) (lf 1071934784022609934) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270353) (lf 7896107267041817853976) (lf 270353) (lf 270353)) (node (lf 1564849) (lf 9371765743541136310324) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 141303619682412) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 7453286336677250744356) (lf 3293443) (lf 3293443))) (node (node (lf 846773498580074636) (lf 7527109337371195686940) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 42336231399437) (lf 8855419052257054507084) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174882985) (lf 9076599799773481287688) (lf 16174882985) (lf 16174882985)) (node (lf 3424565) (lf 7748542329347709157414) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 4630585349) (lf 3260747) (lf 945853783786160178) (lf 4630585349)) (node (lf 1071953480082833550) (lf 9371927859933582409756) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 61028197523471) (lf 9372063014101892137072) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 9076743914961557405704) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892968591) (lf 3473791) (lf 9003083073541012045894) (lf 13892968591)) (node (lf 7986405427) (lf 7600833269868454576168) (lf 7986405427) (lf 7986405427)) (node (lf 1098999269854716114) (lf 1107974028549603342) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982863540) (lf 7453223274187839537166) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 120407194837147) (lf 7600815246673852039192) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094009373) (lf 7379508373079091216430) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 1157555958064201778) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 747682205102555162) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 9372080980121890029592) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 9371864823832450269238) (lf 46734412128261) (lf 46734412128261)) (node (lf 1056861) (lf 6051171642093026263048) (lf 1056861) (lf 1056861)) (node (lf 3522833) (lf 9076689887159191650340) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852209157) (lf 3490139) (lf 9002956961756329164850) (lf 40133852209157)) (node (lf 11879686289) (lf 7527046288075924013086) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 1071945231127920648) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485231) (lf 6125057699778824273932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7674638256168252850312) (lf 6862900443329807499280) (lf 1098993765584830546) (lf 7674638256168252850312)) (node (lf 1107989974220161190) (lf 8043600163634562908200) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122609976631495) (lf 1157555956453589018) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310421719) (lf 9224119712466432475150) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10537361549) (lf 7527055291976643887128) (lf 10537361549) (lf 10537361549)) (node (lf 4228341791) (lf 7600959373956556062766) (lf 4228341791) (lf 4228341791)) (node (lf 9224362949183415074970) (lf 135247849619489) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69826975227999) (lf 945840589646626842) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10920724719606218129416) (lf 9371657643955939688476) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1646665) (lf 7822320309438543102010) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 9076491713382424199176) (lf 2105553) (lf 2105553)) (node (lf 3440925) (lf 1125990074984267812) (lf 3440925) (lf 3440925)))) (node (node (node (lf 15944059559941) (lf 3375473) (lf 111057922768964) (lf 15944059559941)) (node (lf 133053390684339) (lf 7379535385880762466334) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027432137) (lf 88520081833996) (lf 14027432137) (lf 14027432137)) (node (lf 16174948529) (lf 9076545758776975998988) (lf 16174948529) (lf 16174948529))) (node (node (lf 116560313417880) (lf 9372080975723843518480) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622837) (lf 9150512894450206359592) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 909817295487451172) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950812216) (lf 7453376396575170412558) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 105014032031887) (lf 7822239225953552613400) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 9298122879135705120814) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 141300801044554) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 6567788577942053109796) (lf 1056889) (lf 1056889))) (node (node (lf 163831125229612) (lf 7379481341585722294300) (lf 163831125229612) (lf 163831125229612)) (node (lf 120410416455883) (lf 9298140900131284402234) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892519) (lf 7748380183268449107976) (lf 1892519) (lf 1892519)) (node (lf 3309867) (lf 91266713419814) (lf 3309867) (lf 3309867)))) (node (node (node (lf 112161729937549) (lf 3506553) (lf 1126030756914511940) (lf 112161729937549)) (node (lf 16443154611) (lf 7600977379558972555294) (lf 16443154611) (lf 16443154611)) (node (lf 133055269994707) (lf 747686058359308302) (lf 133055269994707) (lf 133055269994707)) (node (lf 68727597867061) (lf 9224263826554996965388) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028833030774792) (lf 7379409281792660979736) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 138001528610971) (lf 8855274919476792344620) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626341195859) (lf 1157536166049300518) (lf 67626341195859) (lf 67626341195859)) (node (lf 13946306041455445753914) (lf 9076870019049658892302) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 1319057) (lf 9298059816646293913624) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 7896107282434980642868) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 1157559260625666158) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 9002812838871671652388) (lf 3416479) (lf 3416479))) (node (node (lf 103365704188044) (lf 8043618171436002656284) (lf 103365704188044) (lf 103365704188044)) (node (lf 100344827939109294114897932) (lf 9372081008709192351820) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131956832010408) (lf 945830694041976840) (lf 131956832010408) (lf 131956832010408)) (node (lf 3375425) (lf 9076707902657212792870) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1171593) (lf 3457357) (lf 1107983372787417138) (lf 1171593)) (node (lf 3288719405) (lf 6641584558137745408030) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 141303216980001) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856700463) (lf 1125974681821478920) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175854089) (lf 6198790635077291409424) (lf 945866979670638666) (lf 26939175854089)) (node (lf 101717107957927) (lf 6715425583125804515368) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401671) (lf 738678859909857306) (lf 5973401671) (lf 5973401671)) (node (lf 2023543) (lf 9002749776382260445198) (lf 2023543) (lf 2023543))) (node (node (lf 119857371906203) (lf 8855193843688383250456) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685107373) (lf 7896026214343152943150) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 1157562555134066738) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792889672658288700) (lf 747682207786909722) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 161631296618535) (lf 6641539521041959993372) (lf 161631296618535) (lf 161631296618535)) (node (lf 1468220762757857351) (lf 9371873831031705026614) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 7305550239107557474312) (lf 1827037) (lf 1827037)) (node (lf 3326231) (lf 8781559996377811468324) (lf 3326231) (lf 3326231)))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 1125997771565662258) (lf 40134926082057)) (node (lf 1466419) (lf 7379481342685233922078) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 1125988426656464904) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762366017742) (lf 7453223273088327909388) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 679955) (lf 6862963493724590800912) (lf 9076870056433054236754) (lf 679955)) (node (lf 8120639543) (lf 7600896320263237877800) (lf 8120639543) (lf 8120639543)) (node (lf 999917878962176198) (lf 1125988427864424474) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204310192311) (lf 7748434229762512535566) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12684861581) (lf 8043564126041450856472) (lf 12684861581) (lf 12684861581)) (node (lf 8523341879) (lf 9150485876150976970798) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 1157536168196784198) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711701987074490430) (lf 1107970178647883802) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11879653543) (lf 6862945485923151052828) (lf 11879653543) (lf 11879653543)) (node (lf 12101460473106039095304) (lf 9298059835337991585850) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1990887) (lf 738665110243147784) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 9224471005331995918372) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42334217707533) (lf 3482023) (lf 1126010965704917060) (lf 42334217707533)) (node (lf 64324987412517) (lf 8043618172535514284062) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 945844441829752844) (lf 14027399313) (lf 14027399313)) (node (lf 16443662547) (lf 8781451896792614846476) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691241497) (lf 6420169582758764707864) (lf 3691241497) (lf 3691241497)) (node (lf 1531963) (lf 9372026945722454507560) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 90170758889508) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554777) (lf 7748542316153569624078) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 999887088878043278) (lf 9297978751853001097240) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 516153) (lf 9371927869829187059758) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 1157562556744679498) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 7748380198661611896868) (lf 2105593) (lf 2105593))) (node (node (lf 1417261) (lf 8855220867485170778140) (lf 1417261) (lf 1417261)) (node (lf 1053962173398221003) (lf 9372026955618059157562) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577781959) (lf 9076545756577952743432) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 1125991174495567910) (lf 3457325) (lf 3457325)))) (node (node (node (lf 25840603766799) (lf 3277179) (lf 909835983628353606) (lf 25840603766799)) (node (lf 12685058213) (lf 9150512888952648220702) (lf 12685058213) (lf 12685058213)) (node (lf 64327403610195) (lf 88520216051726) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389566549) (lf 9076897039547911536652) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437673631771) (lf 7895918115857467949080) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 7896107278036934131756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694859) (lf 1071947981584711718) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067163867) (lf 6125057707475405668378) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 3557105701) (lf 7896134288639582126104) (lf 3557105701) (lf 3557105701)) (node (lf 1515681) (lf 7379535399074901999670) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 1157560360539963508) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 909817289648930852) (lf 3547567) (lf 3547567))) (node (node (lf 3288719375) (lf 9371783744745506291740) (lf 3288719375) (lf 3288719375)) (node (lf 990906280989769868) (lf 9371927887421373104206) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040943819) (lf 1107960283043233800) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 9076743931454231822374) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1630351) (lf 3227987) (lf 8781541989675883348018) (lf 1630351)) (node (lf 3288670225) (lf 7527028273677414498334) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 1157503178686709768) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648386740299874350) (lf 6051171644292049518604) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 82209907429036952849072136) (lf 5829873768000938803216) (lf 1098989367538319434) (lf 82209907429036952849072136)) (node (lf 135802505322675) (lf 7896017203845363302440) (lf 135802505322675) (lf 135802505322675)) (node (lf 5839151175) (lf 88521021358106) (lf 5839151175) (lf 5839151175)) (node (lf 69826975031351) (lf 747675608032788494) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 6420241640352802766872) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 7600896323561772761134) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855819) (lf 115459526115396) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 7305712378589747757082) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11745435815) (lf 7526983236581629083676) (lf 11745435815) (lf 11745435815)) (node (lf 118211393167559) (lf 9150548930943806783542) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 9002650693891923230728) (lf 1826977) (lf 1826977)) (node (lf 3490073) (lf 945846088949710884) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13490069641) (lf 3514795) (lf 909835981346619460) (lf 13490069641)) (node (lf 1378131176279400466) (lf 7379508364282998194206) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 5436448785) (lf 1157509776025010188) (lf 5436448785) (lf 5436448785)) (node (lf 9372026984762097385646) (lf 9002749775282748817420) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12147990681) (lf 7896026197850478526480) (lf 1108016358136594540) (lf 12147990681)) (node (lf 8120639529) (lf 7527172394363048755240) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951430) (lf 1157522971775352868) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372063017957968232630) (lf 891790796243107854) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 2080595983) (lf 6715425574329711493144) (lf 2080595983) (lf 2080595983)) (node (lf 12819325111) (lf 7896134300734210031662) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 1071965573770756166) (lf 8389369941) (lf 8389369941)) (node (lf 140204310388927) (lf 9224263834251578359834) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879653541) (lf 8043537106642709839900) (lf 11879653541) (lf 11879653541)) (node (lf 13490512009) (lf 8043708259921224646714) (lf 13490512009) (lf 13490512009)) (node (lf 892997) (lf 738665112927502344) (lf 892997) (lf 892997)) (node (lf 3260711) (lf 7453286337776762372134) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 1108000964973576260) (lf 42334217805837)) (node (lf 101716973740197) (lf 9371783745845017919518) (lf 101716973740197) (lf 101716973740197)) (node (lf 1522266157846528083) (lf 1157555955514064908) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16577880243) (lf 891789696731480076) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838725139) (lf 7600761203478323494936) (lf 5838725139) (lf 5838725139)) (node (lf 67623924949019) (lf 7600842279266732589100) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 1157560355171254308) (lf 16711885013) (lf 16711885013)) (node (lf 16712114361) (lf 8781596013080202592270) (lf 16712114361) (lf 16712114361))) (node (node (lf 1318945) (lf 7896044216647034552344) (lf 1318945) (lf 1318945)) (node (lf 466993) (lf 9298276001523035996206) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 1157560358258262098) (lf 6376087631) (lf 6376087631)) (node (lf 3227907) (lf 9076545771971115532324) (lf 3227907) (lf 3227907))) (node (node (lf 7315234829) (lf 7379517370382741323804) (lf 7315234829) (lf 7315234829)) (node (lf 128657491869899) (lf 9372026963314640552008) (lf 128657491869899) (lf 128657491869899)) (node (lf 16711999657) (lf 7748434226463977652232) (lf 16711999657) (lf 16711999657)) (node (lf 3277107) (lf 8781541983078813581350) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1215997190170869775) (lf 3416479) (lf 9224281872839343685702) (lf 1215997190170869775)) (node (lf 1499191) (lf 9371909846634584522782) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 945844441963970574) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905641320629) (lf 7748326143371455447054) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 50029859659795) (lf 9297870665461944008728) (lf 50029859659795) (lf 50029859659795)) (node (lf 1548349) (lf 9371864818334892130348) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 1107976778603741222) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 138005018534075) (lf 7453223280784909303834) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 3557072901) (lf 9371873814539030609944) (lf 3557072901) (lf 3557072901)) (node (lf 2105505) (lf 8855274924974350483510) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 5682227753418909384712) (lf 17114587343) (lf 17114587343)) (node (lf 3293453) (lf 1098968476817063972) (lf 3293453) (lf 3293453))) (node (node (lf 4228243471) (lf 9150485866255372320796) (lf 4228243471) (lf 4228243471)) (node (lf 44535523139655) (lf 9372062995410194464846) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194637) (lf 9002902895471056437256) (lf 7584194637) (lf 7584194637)) (node (lf 3227975) (lf 1107976775717978150) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 17314234372) (lf 3490121) (lf 9224480013630762303526) (lf 17314234372)) (node (lf 131404458746023) (lf 8855419025868775440412) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104534031) (lf 9372081014206750490710) (lf 52232104534031) (lf 52232104534031)) (node (lf 8389501005) (lf 9224281838754483224584) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745239183) (lf 3359103) (lf 1098987168515063878) (lf 11745239183)) (node (lf 4228309043) (lf 9372026940224896368670) (lf 4228309043) (lf 4228309043)) (node (lf 14832804051) (lf 1157555955648282638) (lf 14832804051) (lf 14832804051)) (node (lf 136905641074869) (lf 6567779558648170446862) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10404369013426366930962) (lf 6862945483724127797272) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4094074925) (lf 9371927868729675431980) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 141299190104114) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034554964132026) (lf 9076536759274302636058) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 11544101029) (lf 9298140881439586730008) (lf 11544101029) (lf 11544101029)) (node (lf 5704851525) (lf 9150485880549023481910) (lf 5704851525) (lf 5704851525)) (node (lf 778321) (lf 9076428662987640897544) (lf 778321) (lf 778321)) (node (lf 3440913) (lf 891802893421166628) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541129293829) (lf 3424597) (lf 9224281861844227407922) (lf 22541129293829)) (node (lf 11879702673) (lf 9150341752166807830558) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297862) (lf 945844441561317384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 693631312992616460) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114908697043081) (lf 7600761199080276983824) (lf 9076897073632771997770) (lf 114908697043081)) (node (lf 1107989974287311026) (lf 7600878305864728363048) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 119311441748167) (lf 1157540563290570778) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672215) (lf 8781397854696597929998) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10478164998020239958042) (lf 6715398552731947221016) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564735) (lf 9297996778346138517550) (lf 1564735) (lf 1564735)) (node (lf 8191345281055680184474) (lf 134148203773985) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2089087) (lf 9224173762259030786074) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 8855148809891132719132) (lf 1384489) (lf 1384489)) (node (lf 14430101703) (lf 9298276005921082507318) (lf 14430101703) (lf 14430101703)) (node (lf 1777873) (lf 693629113969360904) (lf 1777873) (lf 1777873)) (node (lf 3293467) (lf 1071946878650515492) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 1107994367903711300) (lf 110512261243017)) (node (lf 133603213615283) (lf 7896026205547059920926) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448521) (lf 1157516373094875148) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132188794928) (lf 7305658327697637818380) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14228357272) (lf 7600977371862391160848) (lf 9224480053213180903534) (lf 14228357272)) (node (lf 16711622839) (lf 9150485872852442087464) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 891802890870751265) (lf 5973385289) (lf 5973385289)) (node (lf 66528440393817) (lf 1098956382189158414) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 6375596047) (lf 7379517368183718068248) (lf 6375596047) (lf 6375596047)) (node (lf 12819292319) (lf 9371873826633658515502) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 1126008769299300422) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 1125984577426128922) (lf 2105473) (lf 2105473))) (node (node (lf 6789194545579406164104) (lf 7527046286976412385308) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181424653697099) (lf 8043744288718243676218) (lf 181424653697099) (lf 181424653697099)) (node (lf 1958119) (lf 6567788562548890320904) (lf 1958119) (lf 1958119)) (node (lf 3195179) (lf 891803990382641190) (lf 3195179) (lf 3195179)))) (node (node (node (lf 112711552966797) (lf 3424633) (lf 137447141638212) (lf 112711552966797)) (node (lf 134702859460787) (lf 8043681222930297585694) (lf 134702859460787) (lf 134702859460787)) (node (lf 133605361361107) (lf 1125988426924900364) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007157) (lf 1107962482066489356) (lf 2007157) (lf 2007157))) (node (node (lf 1252047979033067538) (lf 6641539518842936737816) (lf 1252047979033067538) (lf 1252047979033067538)) (node (lf 138001394393243) (lf 7379535393577343860780) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 891803996489564198) (lf 1794139) (lf 1794139)) (node (lf 68727731871803) (lf 1098956382189486094) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319071) (lf 8043681219631762702360) (lf 1319071) (lf 1319071)) (node (lf 1564833) (lf 8043618184630142189620) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 141303753916524) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 7748434241857140441124) (lf 3318163) (lf 3318163))) (node (node (lf 103365905588388) (lf 7600896313666168111132) (lf 103365905588388) (lf 103365905588388)) (node (lf 59928551710733) (lf 9298140910026889052236) (lf 59928551710733) (lf 59928551710733)) (node (lf 16711753897) (lf 9224173752363426136072) (lf 16711753897) (lf 16711753897)) (node (lf 3359035) (lf 909818391442309158) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 2483134469) (lf 3293515) (lf 97863783186482) (lf 2483134469)) (node (lf 1071961176731410574) (lf 9372026939125384740892) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 100949364644900102929465358) (lf 9372081028500401651824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 1071931485487726600) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354318991) (lf 3506559) (lf 9076897071433748742214) (lf 927837191354318991)) (node (lf 4228309031) (lf 6641611585233067819048) (lf 4228309031) (lf 4228309031)) (node (lf 1761367) (lf 1157560353694859278) (lf 1761367) (lf 1761367)) (node (lf 1117027414004367540) (lf 7748371179367729233934) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 120409073885339) (lf 7822176175558769311768) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107757) (lf 9297969756748374245422) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139035) (lf 1098976176418750514) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084845) (lf 7305658335394219212826) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30239724216359) (lf 6198817663272125448220) (lf 30239724216359) (lf 30239724216359)) (node (lf 5167947781) (lf 7896134305132256542774) (lf 5167947781) (lf 5167947781)) (node (lf 1056857) (lf 6124958618387998687240) (lf 1056857) (lf 1056857)) (node (lf 3211543) (lf 9224263839749136498724) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40134925950981) (lf 3539291) (lf 1071954575231909938) (lf 40134925950981)) (node (lf 16174686381) (lf 8043555122140730982430) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 1157559253780561928) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407411798191) (lf 6567779557548658819084) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7674638256168252833928) (lf 7526983229984559317008) (lf 1108000964973789266) (lf 7674638256168252833928)) (node (lf 1515577) (lf 9150404808059149271080) (lf 1515577) (lf 1515577)) (node (lf 135804653068499) (lf 1098966830100152346) (lf 135804653068499) (lf 135804653068499)) (node (lf 135805995245751) (lf 801718803561332750) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12684861595) (lf 7600842268271616311320) (lf 12684861595) (lf 12684861595)) (node (lf 8523341883) (lf 7822320302841473335342) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956382669815962) (lf 141303753916484) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138711704186634747966) (lf 84669643653146) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 97318121824421) (lf 6420223628153316507676) (lf 97318121824421) (lf 97318121824421)) (node (lf 40136939708425) (lf 7896107285733515526202) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 9224065665972369047560) (lf 1712289) (lf 1712289)) (node (lf 3490077) (lf 9076870031144286797860) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42332338626565) (lf 3408241) (lf 1071967769371164740) (lf 42332338626565)) (node (lf 133053390700723) (lf 7527109338470707314718) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948557) (lf 141296639967244) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731607728) (lf 801717704049704972) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 2080579603) (lf 5829873772398985314328) (lf 2080579603) (lf 2080579603)) (node (lf 12416524441) (lf 7896161319033439420456) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 909817293339967524) (lf 5973286937) (lf 5973286937)) (node (lf 13872528070710259286072) (lf 891790798793261070) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 122606218076303) (lf 7896026202248525037592) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 9371909855430677545006) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 1157555959674814538) (lf 16980353237) (lf 16980353237)) (node (lf 1056881) (lf 747687702660694052) (lf 1056881) (lf 1056881))) (node (node (lf 19998818348) (lf 7527055294175667142684) (lf 19998818348) (lf 19998818348)) (node (lf 129206509478091) (lf 9371927876426256826426) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577847527) (lf 747672312182259720) (lf 16577847527) (lf 16577847527)) (node (lf 3326251) (lf 1071947978161815590) (lf 3326251) (lf 3326251)))) (node (node (node (lf 112161730035853) (lf 3539321) (lf 1108019656671526980) (lf 112161730035853)) (node (lf 12416622757) (lf 9371864810638310735902) (lf 12416622757) (lf 12416622757)) (node (lf 133055538430163) (lf 1157516373229092878) (lf 133055538430163) (lf 133055538430163)) (node (lf 8121131093) (lf 8781559983183671934988) (lf 8121131093) (lf 8121131093))) (node (node (lf 14563877001) (lf 7526983234382605828120) (lf 14563877001) (lf 14563877001)) (node (lf 138001260109979) (lf 9297996777246626889772) (lf 138001260109979) (lf 138001260109979)) (node (lf 52232909905947) (lf 945847192018108454) (lf 52232909905947) (lf 52232909905947)) (node (lf 1702428837122097210) (lf 9224443971639603740686) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1351717) (lf 9371846792941266337816) (lf 1351717) (lf 1351717)) (node (lf 1548449) (lf 8043681235024925491252) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 1157560360137310318) (lf 14967070935) (lf 14967070935)) (node (lf 3449251) (lf 9076599815166644076580) (lf 3449251) (lf 3449251))) (node (node (lf 846773498580074636) (lf 8855274910680699322396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082829) (lf 8855401038958056620110) (lf 114912724082829) (lf 114912724082829)) (node (lf 136354878521512) (lf 74774039003144) (lf 136354878521512) (lf 136354878521512)) (node (lf 3408193) (lf 9224281855247157641254) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1368201) (lf 3490125) (lf 1125997771565334578) (lf 1368201)) (node (lf 3288719377) (lf 6715371534432717832222) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 137449759055994) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438094895) (lf 9076870015751124008968) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44531361898505) (lf 6346364587667236257808) (lf 9076743951245441122378) (lf 44531361898505)) (node (lf 135802102669491) (lf 7379508369780556333096) (lf 135802102669491) (lf 135802102669491)) (node (lf 52232641470535) (lf 747686059164614682) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827109511255) (lf 9076536752677232869390) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 981886983952629915) (lf 9150341748868272947224) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107357) (lf 9150404811357684154414) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356811) (lf 108862456250436) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672121417788) (lf 9076545766473557393434) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 161631833489447) (lf 6715326497336932417564) (lf 161631833489447) (lf 161631833489447)) (node (lf 179225630408775) (lf 9371900852629469298742) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827033) (lf 7748272096877392019464) (lf 1827033) (lf 1827033)) (node (lf 3408153) (lf 9002920925262728740900) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205152083120300036) (lf 3440993) (lf 9003083062545895768114) (lf 9740205152083120300036)) (node (lf 32439284441139) (lf 7600842271570151194654) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 725157614727577612) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762366017710) (lf 7748371178268217606156) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3422773267) (lf 7379472327789397770256) (lf 9076897078030818508882) (lf 3422773267)) (node (lf 3825639449) (lf 7822257249148155150376) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101266) (lf 1157562553523453978) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 135805189939383) (lf 801718806245687310) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14832345229) (lf 9150368770466037219352) (lf 14832345229) (lf 14832345229)) (node (lf 4228243487) (lf 9298059828740921819182) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 945864784204152902) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889967) (lf 1125984577425801242) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 12416524455) (lf 7379454319987958022172) (lf 12416524455) (lf 12416524455)) (node (lf 12101460473106039078920) (lf 8043699252721969889338) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1990891) (lf 7305649318299359805448) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 9224480012531250675748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 24740957888517) (lf 3506545) (lf 115455969345604) (lf 24740957888517)) (node (lf 11363464596172608782372) (lf 8855274911780210950174) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16174948497) (lf 1157540562351046668) (lf 16174948497) (lf 16174948497)) (node (lf 16443662515) (lf 9002812825677532119052) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838725145) (lf 6862891440528599253016) (lf 5838725145) (lf 5838725145)) (node (lf 4228341811) (lf 9372062974519473537064) (lf 4228341811) (lf 4228341811)) (node (lf 16711885015) (lf 141298250907684) (lf 16711885015) (lf 16711885015)) (node (lf 16712130777) (lf 909805197302775822) (lf 16712130777) (lf 16712130777))) (node (node (lf 999903581619609754) (lf 9371765728147973521432) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 499769) (lf 9150666020136072118318) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 141301337915474) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 747687705345048612) (lf 2105585) (lf 2105585))) (node (node (lf 4094009381) (lf 9371729701549977747484) (lf 4094009381) (lf 4094009381)) (node (lf 119860593524939) (lf 9372062984415078187066) (lf 119860593524939) (lf 119860593524939)) (node (lf 16577781927) (lf 9224119709167897591816) (lf 16577781927) (lf 16577781927)) (node (lf 3506477) (lf 7453376409769309945894) (lf 3506477) (lf 3506477)))) (node (node (node (lf 43432789811215) (lf 3309947) (lf 8781560015069509140550) (lf 43432789811215)) (node (lf 134702859460773) (lf 9371873817837565493278) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158341) (lf 891801246435426318) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566517) (lf 9224470992137856385036) (lf 8389566517) (lf 8389566517))) (node (node (lf 50029859676187) (lf 8043492068447412797464) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004373065261210) (lf 9150485875051465343020) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 50033349713947) (lf 1157555957258895398) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067032763) (lf 6567779565245240213530) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 2751766533) (lf 8043708241229526974488) (lf 2751766533) (lf 2751766533)) (node (lf 2105529) (lf 7600896327959819272246) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 1126035157578367094) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 945846087204765732) (lf 3383707) (lf 3383707))) (node (node (lf 4228243495) (lf 7527172387765978988572) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989769868) (lf 9150666037728258162766) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846250187) (lf 1125974681821151240) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 9224317884044176670758) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1630375) (lf 3277139) (lf 9002902918560800620594) (lf 1630375)) (node (lf 7583703081) (lf 7600815249972386922526) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491851) (lf 747686057956655112) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735787) (lf 639588117464072204) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 82209907429036952849055752) (lf 6420169578360718196752) (lf 1107996566927278154) (lf 82209907429036952849055752)) (node (lf 135801968418983) (lf 8043591156435308150824) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986667603) (lf 891801247240732698) (lf 7986667603) (lf 7986667603)) (node (lf 1684412239320891446) (lf 7305658328797149446158) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 33537051025421) (lf 7379472332187444281368) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091061) (lf 7896044228741662457902) (lf 16980091061) (lf 16980091061)) (node (lf 120410684874907) (lf 7248314401) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975676) (lf 7748434236359582302234) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12282306727) (lf 7600770212876601507868) (lf 12282306727) (lf 12282306727)) (node (lf 127007486189767) (lf 9298122883533751631926) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810649) (lf 9076437670186895654920) (lf 1810649) (lf 1810649)) (node (lf 3522841) (lf 8781596025174830497828) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11342651529) (lf 3539297) (lf 945864778902454340) (lf 11342651529)) (node (lf 1378133375302656018) (lf 8043591150937750011934) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 7583965257) (lf 738678858970333196) (lf 7583965257) (lf 7583965257)) (node (lf 9372022478413690945710) (lf 9076536751577721241612) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14295474329) (lf 9371765723749927010320) (lf 1126030756914511980) (lf 14295474329)) (node (lf 8120639513) (lf 7600959370658021179432) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 90164517175329) (lf 1777753) (lf 1777753)) (node (lf 9150697582724241866934) (lf 909805195021025294) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 4228112411) (lf 7379508360984463310872) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 8043708253324154880046) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 1157555959406379078) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099734106334) (lf 909811794372542490) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101716168319113) (lf 9150341751067296202780) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270217) (lf 8855364999165921312826) (lf 14564270217) (lf 14564270217)) (node (lf 892965) (lf 8781388844198808289288) (lf 892965) (lf 892965)) (node (lf 3309863) (lf 801732000385220646) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9887797121270329483268) (lf 3277175) (lf 1126015363751493700) (lf 9887797121270329483268)) (node (lf 12416622771) (lf 7527172388865490616350) (lf 12416622771) (lf 12416622771)) (node (lf 1522263958689046546) (lf 1098966829160628236) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 16846315731) (lf 909804095509397516) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921747) (lf 8043483061248158040088) (lf 5838921747) (lf 5838921747)) (node (lf 8254873627) (lf 8855220876281263800364) (lf 8254873627) (lf 8254873627)) (node (lf 14564368537) (lf 1125990077601628196) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812229816) (lf 9002956941965119864846) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270367) (lf 8043618169236979400728) (lf 270367) (lf 270367)) (node (lf 96718788214909369626001440) (lf 9372062977818008420398) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 1157562557281550418) (lf 8523604059) (lf 8523604059)) (node (lf 3252619) (lf 9224119724561060380708) (lf 3252619) (lf 3252619))) (node (node (lf 90673421238059478307602444) (lf 8043600157037493141532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 9372062992111659581512) (lf 1679437) (lf 1679437)) (node (lf 15503794345) (lf 801715507710803976) (lf 15503794345) (lf 15503794345)) (node (lf 3309875) (lf 9002902911963730853926) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1216014782356914191) (lf 3441021) (lf 945864780647383110) (lf 1216014782356914191)) (node (lf 31339772796967) (lf 8855419026968287068190) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711230532) (lf 1157540562485264398) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104664576213) (lf 693632415188598798) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50031738740763) (lf 9371657641756916432920) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 8855364991469339918380) (lf 4094124085) (lf 4094124085)) (node (lf 104575551798932480008470554) (lf 1157560355305472038) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 138004481663163) (lf 7748371185964799000602) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10773132750418941878276) (lf 7896161310237346398232) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 9445588753034933305504) (lf 9297996782744185028662) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 6051162634893771505672) (lf 14966972575) (lf 14966972575)) (node (lf 3211535) (lf 1107975676206022692) (lf 3211535) (lf 3211535))) (node (node (lf 7449468943) (lf 7600977378459460927516) (lf 7449468943) (lf 7449468943)) (node (lf 44535523139599) (lf 9372081009808703979598) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194605) (lf 9076689871766028861448) (lf 7584194605) (lf 7584194605)) (node (lf 3260743) (lf 1125991174495895590) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 872488965) (lf 3195211) (lf 891810587452407858) (lf 872488965)) (node (lf 855780697969049742) (lf 9150566931048665137180) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556239) (lf 9298239996915272777818) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389500973) (lf 945830695786921992) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892722831) (lf 3383707) (lf 1107994367904022598) (lf 13892722831)) (node (lf 3691405351) (lf 9372080983420424912926) (lf 3691405351) (lf 3691405351)) (node (lf 16443416787) (lf 1098966829294845966) (lf 16443416787) (lf 16443416787)) (node (lf 139104664330421) (lf 738668408778031118) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10404369013426501148690) (lf 7379454317788934766616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4094074909) (lf 9372026947921477763116) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 891810593559330866) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 9224110711864247484442) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12080971941) (lf 9372026936926361485336) (lf 12080971941) (lf 12080971941)) (node (lf 4899512325) (lf 9371846809433940754486) (lf 4899512325) (lf 4899512325)) (node (lf 761945) (lf 9224002615577585745928) (lf 761945) (lf 761945)) (node (lf 3457297) (lf 8781541981979301953572) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133315338245) (lf 3359063) (lf 945853785531105330) (lf 40133315338245)) (node (lf 16174686383) (lf 6862963501421172195358) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 1157540562082611208) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735727) (lf 693631315676971020) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7674566190327676371080) (lf 8043483056850111528976) (lf 9224480033421971603530) (lf 7674566190327676371080)) (node (lf 1107986675685277862) (lf 7822239234749645635624) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135804250415315) (lf 88521021685786) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672183) (lf 9002758783581515202574) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 85837127663781805736280076) (lf 6862972505321892069400) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341815) (lf 9371783754641110941742) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 134151224066116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827243729007) (lf 891797393312874522) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 22542605918217) (lf 9150296715071022415900) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 9372062982216054931510) (lf 15503909063) (lf 15503909063)) (node (lf 2105561) (lf 7748326140072920563720) (lf 2105561) (lf 2105561)) (node (lf 3375389) (lf 1098968476817391652) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900812294652559497) (lf 3309935) (lf 1126008766681628740) (lf 900812294652559497)) (node (lf 102266796671155) (lf 8043600158137004769310) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 801729253753634828) (lf 16174948559) (lf 16174948559)) (node (lf 16175194321) (lf 7453232280287582666764) (lf 16175194321) (lf 16175194321))) (node (node (lf 14228553880) (lf 9371864802941729341456) (lf 9224480056511715786868) (lf 14228553880)) (node (lf 12416622761) (lf 9298059825442386935848) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 891802894830452772) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393785) (lf 1107963581578117134) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6375858207) (lf 7527091320773662916632) (lf 6375858207) (lf 6375858207)) (node (lf 17114325175) (lf 8855401021365870575662) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 1157562556476244038) (lf 16980353243) (lf 16980353243)) (node (lf 1056895) (lf 9076870025646728658970) (lf 1056895) (lf 1056895))) (node (node (lf 3959808045) (lf 8043555121041219354652) (lf 3959808045) (lf 3959808045)) (node (lf 181425459003467) (lf 8855419042361449857082) (lf 181425459003467) (lf 181425459003467)) (node (lf 2023655) (lf 747672309497905160) (lf 2023655) (lf 2023655)) (node (lf 3244331) (lf 909818389160558630) (lf 3244331) (lf 3244331)))) (node (node (node (lf 94568470151309) (lf 3449251) (lf 1099009158747635780) (lf 94568470151309)) (node (lf 12148170917) (lf 9150485867354883948574) (lf 12148170917) (lf 12148170917)) (node (lf 1089990970954121427) (lf 725164211931660302) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8389599349) (lf 1125976880844406796) (lf 8389599349) (lf 8389599349))) (node (node (lf 1252047979033116690) (lf 6715326495137909162008) (lf 1252047979033116690) (lf 1252047979033116690)) (node (lf 105015911276699) (lf 7527109346167288709164) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626206978131) (lf 1157533967026012198) (lf 67626206978131) (lf 67626206978131)) (node (lf 69827243499579) (lf 1107963581578444814) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319069) (lf 8855337958876459368472) (lf 1319069) (lf 1319069)) (node (lf 2105535) (lf 9371783757939645825076) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 137449758998636) (lf 8523604047) (lf 8523604047)) (node (lf 3326211) (lf 801730900873592868) (lf 3326211) (lf 3326211))) (node (node (lf 96768634421388) (lf 7822257242551085383708) (lf 96768634421388) (lf 96768634421388)) (node (lf 59928551661581) (lf 9372026965513663807564) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355549855944) (lf 891787497708224520) (lf 136355549855944) (lf 136355549855944)) (node (lf 3473723) (lf 8781559997477323096102) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 4630618117) (lf 3342667) (lf 1071954575231582258) (lf 4630618117)) (node (lf 8781505959783715618958) (lf 9372080982320913285148) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300615) (lf 9372081032898448162936) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574799) (lf 1098953083654602760) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187857) (lf 3539327) (lf 9224471024023693590598) (lf 1187857)) (node (lf 7986470967) (lf 6715398561528040243240) (lf 7986470967) (lf 7986470967)) (node (lf 48934106587207) (lf 1125988427059118094) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513849524) (lf 738668411462385678) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 120409073901723) (lf 7895963151853741735960) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107741) (lf 6863008546213539004462) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 1157559256599134258) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727329366109) (lf 7453232287984164061210) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1324087980348211239) (lf 6346391615862070296604) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5704818693) (lf 8855364996966898057270) (lf 5704818693) (lf 5704818693)) (node (lf 729121) (lf 6567680476157833232392) (lf 729121) (lf 729121)) (node (lf 3227927) (lf 7748542328248197529636) (lf 3227927) (lf 3227927)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 1098976173398786098) (lf 22541666230281)) (node (lf 16174686377) (lf 6715398556030482104350) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092016033906830) (lf 1107974028146950152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 738667309266403340) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 221203) (lf 8043492064049366286352) (lf 1126015363751706706) (lf 221203)) (node (lf 3825655861) (lf 9371765736944066543656) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 1157559254988521498) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 7305712371992677990414) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14832345243) (lf 7822203197156533583896) (lf 14832345243) (lf 14832345243)) (node (lf 4228309039) (lf 7896107279136445759534) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 137449758998596) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 1071941381092048922) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101716168335525) (lf 6641584557038233780252) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453641) (lf 8043681238323460374586) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445732885817342951584) (lf 6125057697579801018376) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359007) (lf 9224443983734231646244) (lf 3359007) (lf 3359007)))) (node (node (node (lf 24740957921293) (lf 3441009) (lf 1098989367538040900) (lf 24740957921293)) (node (lf 1482805) (lf 7600896314765679738910) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 891801246301208588) (lf 14027432081) (lf 14027432081)) (node (lf 16577896691) (lf 7453286323483111211020) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691192339) (lf 6198808653873847435288) (lf 3691192339) (lf 3691192339)) (node (lf 16711622825) (lf 8043744278822639026216) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 945846092506480676) (lf 8120901657) (lf 8120901657)) (node (lf 13872528070710125068344) (lf 9076689875064563744782) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 122608365592731) (lf 8043600154838469885976) (lf 122608365592731) (lf 122608365592731)) (node (lf 9371806279240076607646) (lf 9150566940944269787182) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832803997) (lf 1157559258209747018) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 7305658340891777351716) (lf 2105599) (lf 2105599))) (node (node (lf 19998916652) (lf 7600842270470639566876) (lf 19998916652) (lf 19998916652)) (node (lf 129207314784459) (lf 9150666026733141884986) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911047) (lf 8781397851398063046664) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 1098969576328691750) (lf 3391789) (lf 3391789)))) (node (node (node (lf 918828892453732493) (lf 3219847) (lf 1126034055449444420) (lf 918828892453732493)) (node (lf 134702591025317) (lf 7896134291938117009438) (lf 134702591025317) (lf 134702591025317)) (node (lf 133055538446547) (lf 801729253887852558) (lf 133055538446547) (lf 133055538446547)) (node (lf 8121131061) (lf 9002920912068589207564) (lf 8121131061) (lf 8121131061))) (node (node (lf 972878685320454280) (lf 7600770210677578252312) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 855787295844221082) (lf 7527172396562072010796) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909840411) (lf 1157540564095877158) (lf 52232909840411) (lf 52232909840411)) (node (lf 1702429936633724986) (lf 9076897040647423164430) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 24741763391493) (lf 7600977376260437671960) (lf 24741763391493) (lf 24741763391493)) (node (lf 2105533) (lf 9371864822732938641460) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 1126030759531855982) (lf 14967070927) (lf 14967070927)) (node (lf 3482023) (lf 9224173767756588924964) (lf 3482023) (lf 3482023))) (node (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 9150548944137946316878) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355549610152) (lf 1071931485487398920) (lf 136355549610152) (lf 136355549610152)) (node (lf 3440961) (lf 945847188461338662) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1630345) (lf 3359055) (lf 7453376416366379712562) (lf 1630345)) (node (lf 3288702993) (lf 6862945487022662680606) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 725156514947497992) (lf 122609439695047) (lf 122609439695047)) (node (lf 1648386740367253550) (lf 9224470989938833129480) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 44531361882121) (lf 7379382255796850196496) (lf 9224317903835385970762) (lf 44531361882121)) (node (lf 135802102669479) (lf 7600869298665473605672) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054867) (lf 1157516374034399258) (lf 6376054867) (lf 6376054867)) (node (lf 69827109511223) (lf 9224110705267177717774) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119859250954395) (lf 9297915701458217795608) (lf 119859250954395) (lf 119859250954395)) (node (lf 16980091067) (lf 9371765740242601426990) (lf 16980091067) (lf 16980091067)) (node (lf 122610245001371) (lf 111061479538756) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852675792886373586534460) (lf 9224119719063502241818) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 161631833538599) (lf 6862900449926877265948) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167279687) (lf 8043744286519220420662) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827025) (lf 639585921125171208) (lf 1827025) (lf 1827025)) (node (lf 3424537) (lf 9076707901557701165092) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10268844169) (lf 3473761) (lf 9076870038840868192306) (lf 10268844169)) (node (lf 11289668611578937106450) (lf 8043564129339985739806) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5436465169) (lf 1157503178955145228) (lf 5436465169) (lf 5436465169)) (node (lf 8855513644349823500462) (lf 738667311950757900) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570256915) (lf 7600833256674315042832) (lf 9224471030620763357266) (lf 5570256915)) (node (lf 8120639541) (lf 7896044225443127574568) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068102) (lf 747687700647411745) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9372063017957968363734) (lf 8781451897892126474254) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8117414157133615939724) (lf 9297942723055982067736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341871) (lf 7896125293534955274286) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 108862456561734) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889919) (lf 8781541976481743814682) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11342766217) (lf 7600815248872875294748) (lf 11342766217) (lf 11342766217)) (node (lf 14027399367) (lf 8855355991966666555450) (lf 14027399367) (lf 14027399367)) (node (lf 16242262246) (lf 7453223270889304653832) (lf 16242262246) (lf 16242262246)) (node (lf 3211559) (lf 801731997700866086) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42333143932933) (lf 3539313) (lf 1071972167417741380) (lf 42333143932933)) (node (lf 11363716799950966136882) (lf 9150422816960100646942) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1728595) (lf 141296640294924) (lf 1728595) (lf 1728595)) (node (lf 16846348531) (lf 9076599801972504543244) (lf 16846348531) (lf 16846348531))) (node (node (lf 5838921753) (lf 7379400274593406222360) (lf 5838921753) (lf 5838921753)) (node (lf 3959840795) (lf 9372080988917983051816) (lf 3959840795) (lf 3959840795)) (node (lf 14564384921) (lf 1157555957124677668) (lf 14564384921) (lf 14564384921)) (node (lf 16712130745) (lf 9076707889463073259534) (lf 16712130745) (lf 16712130745))) (node (node (lf 8191210140627843104910) (lf 7379535382582227583000) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 499761) (lf 9298239972726016966702) (lf 499761) (lf 499761)) (node (lf 1826911) (lf 1157555960211685458) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 8781397866791225835556) (lf 3195139) (lf 3195139))) (node (node (lf 3020201997) (lf 8043591149838238384156) (lf 3020201997) (lf 3020201997)) (node (lf 128656686547147) (lf 9150539933640156676168) (lf 128656686547147) (lf 128656686547147)) (node (lf 15503777959) (lf 801715505026449416) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 7748524314949199642662) (lf 3195187) (lf 3195187)))) (node (node (node (lf 43433863553039) (lf 3342715) (lf 9002920943954426413126) (lf 43433863553039)) (node (lf 16443154597) (lf 8043735266125826129950) (lf 16443154597) (lf 16443154597)) (node (lf 12544200349672429731908) (lf 1157533965415399438) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727329169461) (lf 6051225688587089690638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738724379) (lf 8855148807692109463576) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126003273486450842) (lf 7600977387255553949740) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626072694811) (lf 1098969579348983846) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578857179) (lf 738675005847797786) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 3557138469) (lf 9150512885654113337368) (lf 3557138469) (lf 3557138469)) (node (lf 1450145) (lf 7896044233139708969014) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 1157562559697469558) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 90167201792036) (lf 3211529) (lf 3211529))) (node (node (lf 3154436111) (lf 7896107269240841109532) (lf 3154436111) (lf 3154436111)) (node (lf 120960239378572) (lf 9298239990318203011150) (lf 120960239378572) (lf 120960239378572)) (node (lf 137454927306954) (lf 7453376393276635529224) (lf 137454927306954) (lf 137454927306954)) (node (lf 3547567) (lf 1071947978162143270) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 108862792384648) (lf 3293523) (lf 9224263847445717893170) (lf 108862792384648)) (node (lf 7583703057) (lf 7822176178857304195102) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 1157516372826439688) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192090831) (lf 639588120148426764) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 79724190736521) (lf 6715317483540607893520) (lf 1126010965705195594) (lf 79724190736521)) (node (lf 135802505322663) (lf 9150395800859894513704) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986733143) (lf 1157533966220705818) (lf 7986733143) (lf 7986733143)) (node (lf 1684415537855774774) (lf 7453232281387094294542) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 51129237069837) (lf 7527046284777389129752) (lf 51129237069837) (lf 51129237069837)) (node (lf 12684992669) (lf 8043618181331607306286) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855771) (lf 10805411908) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345000124) (lf 801725403315453978) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15503532199) (lf 7822131141761518780444) (lf 15503532199) (lf 15503532199)) (node (lf 13893181639) (lf 9371909859828724056118) (lf 13893181639) (lf 13893181639)) (node (lf 1810641) (lf 9224011622776840503304) (lf 1810641) (lf 1810641)) (node (lf 3195163) (lf 9002956954059747770404) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13490135177) (lf 3211631) (lf 108858899480644) (lf 13490135177)) (node (lf 1378133375436873746) (lf 6863008537417445982238) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 5436416017) (lf 738667313360044044) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 9224110704167666089996) (lf 1974385) (lf 1974385))) (node (node (lf 14295670937) (lf 8043618164838932889616) (lf 1108019656671527020) (lf 14295670937)) (node (lf 12416639157) (lf 7822320299542938452008) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 90170758561828) (lf 5973401685) (lf 5973401685)) (node (lf 9372063017957162926262) (lf 945833992576860174) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6375596059) (lf 7600869289869380583448) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 8855364992568851546158) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 1157559257941311558) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099733975230) (lf 9076743924857162055706) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12416524453) (lf 9371702679952213475356) (lf 12416524453) (lf 12416524453)) (node (lf 972891882211819656) (lf 9298086856935755857978) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 958533) (lf 9002749773083725561864) (lf 958533) (lf 958533)) (node (lf 3326247) (lf 8781451911086266007590) (lf 3326247) (lf 3326247)))) (node (node (node (lf 95118293082253) (lf 3342711) (lf 130849266565188) (lf 95118293082253)) (node (lf 134702591025331) (lf 7600959365160463040542) (lf 134702591025331) (lf 134702591025331)) (node (lf 1522266157712302098) (lf 1157559254048997388) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 16846315699) (lf 945832893065232396) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921759) (lf 6198817661073102192664) (lf 5838921759) (lf 5838921759)) (node (lf 94905178124558541550665754) (lf 9297942734051098345516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 1157522971909570598) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 9076743918260092289038) (lf 2056315) (lf 2056315))) (node (node (lf 270365) (lf 7600959361861928157208) (lf 270365) (lf 270365)) (node (lf 1564861) (lf 9372080992216517935150) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 141303216980076) (lf 6376087583) (lf 6376087583)) (node (lf 3260675) (lf 801730898189238308) (lf 3260675) (lf 3260675))) (node (node (lf 97318390243469) (lf 9371765730346996776988) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688581) (lf 9372081006510169096264) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712081609) (lf 8781451894593591590920) (lf 16712081609) (lf 16712081609)) (node (lf 3326259) (lf 9076689888258703278118) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1216014783430656015) (lf 3473789) (lf 9002956972751445442630) (lf 1216014783430656015)) (node (lf 3825655859) (lf 9150566932148176764958) (lf 3825655859) (lf 3825655859)) (node (lf 134704738771155) (lf 88520216379406) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576181) (lf 8781343811501069385742) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50031738707987) (lf 6420223625954293252120) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094124077) (lf 9371873825534146887724) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961242) (lf 1125991177113255974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034555501134042) (lf 738675008532152346) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 99517413531813) (lf 8043744270026546003992) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 7822320307239519846454) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 6124949611188743929864) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 1125990074983940132) (lf 3244303) (lf 3244303))) (node (node (lf 61026049777679) (lf 9371864809538799108124) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806791) (lf 9372026969911710318676) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727060930637) (lf 9224263824355973709832) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 9076870032243798425638) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 2483101701) (lf 3244363) (lf 909824986230325298) (lf 2483101701)) (node (lf 1071961176731410598) (lf 9298140883638609985564) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61029271330887) (lf 9372026973210245202010) (lf 61029271330887) (lf 61029271330887)) (node (lf 7315497005) (lf 9002956938666584981512) (lf 7315497005) (lf 7315497005))) (node (node (lf 13892837519) (lf 3441023) (lf 1126008766681940038) (lf 13892837519)) (node (lf 65424633258023) (lf 7379472340983537303592) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443449557) (lf 1157559254183215118) (lf 16443449557) (lf 16443449557)) (node (lf 1135043461982863572) (lf 7305649321597894688782) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 102815008792731) (lf 7527028270378879615000) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107765) (lf 9372080991117006307372) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 141299190431794) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372076526007534436538) (lf 6567788572444494970906) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 12081004709) (lf 9372062965723380514840) (lf 12081004709) (lf 12081004709)) (node (lf 5704884293) (lf 9298077847537477845046) (lf 5704884293) (lf 5704884293)) (node (lf 761937) (lf 5682236760618164142088) (lf 761937) (lf 761937)) (node (lf 3490065) (lf 9002902910864219226148) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666164741) (lf 3359067) (lf 8781596032871411892274) (lf 22541666164741)) (node (lf 11879686313) (lf 7379472335485979164702) (lf 11879686313) (lf 11879686313)) (node (lf 8781587041621250719886) (lf 141296371859464) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191861423) (lf 9224065668171392303116) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7674638256168252850316) (lf 6346391609265000529936) (lf 1071972167417954386) (lf 7674638256168252850316)) (node (lf 1107989974287311014) (lf 7896026211044618059816) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415303) (lf 141297579819034) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775308983) (lf 9076545759876487626766) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478164998020239958028) (lf 7379481339386699038744) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228341807) (lf 7527172397661583638574) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029609626) (lf 141303619682372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243728991) (lf 909811792090791962) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 10920724719606218145800) (lf 9297870667660967264284) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1035945575865450695) (lf 9372080996614564446262) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1777825) (lf 9002704737087451774984) (lf 1777825) (lf 1777825)) (node (lf 3391773) (lf 1107975676206350372) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1155085) (lf 3342703) (lf 945866977925742660) (lf 1155085)) (node (lf 133053122248883) (lf 9371765731446508404766) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448465) (lf 801717708143345676) (lf 14027448465) (lf 14027448465)) (node (lf 16175194289) (lf 747674511205515276) (lf 16175194289) (lf 16175194289))) (node (node (lf 14228553884) (lf 9372026932528314974224) (lf 14228553884) (lf 14228553884)) (node (lf 12416622745) (lf 7822347321140702724136) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 1157533966891794468) (lf 5973385241) (lf 5973385241)) (node (lf 13872528070710259515480) (lf 1125977980356034574) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 86441664369572614550798350) (lf 7600878297068635340824) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 9150548926545760272430) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 945866983227408458) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 9224480007033692536858) (lf 1056893) (lf 1056893))) (node (node (lf 163831125229612) (lf 6862972507520915324956) (lf 163831125229612) (lf 163831125229612)) (node (lf 181425459019851) (lf 9150566947541339553850) (lf 181425459019851) (lf 181425459019851)) (node (lf 1892551) (lf 7305658325498614562824) (lf 1892551) (lf 1892551)) (node (lf 3260715) (lf 945847186716393510) (lf 3260715) (lf 3260715)))) (node (node (node (lf 112160656195725) (lf 3473785) (lf 1108016358136594500) (lf 112160656195725)) (node (lf 134702322573477) (lf 9298059819944828796958) (lf 134702322573477) (lf 134702322573477)) (node (lf 119861130461395) (lf 738678859104550926) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727597867093) (lf 891789699281633292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253401) (lf 6862900447727854010392) (lf 1253401) (lf 1253401)) (node (lf 138001528610995) (lf 8043618180232095678508) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626206978075) (lf 909818394999078950) (lf 67626206978075) (lf 67626206978075)) (node (lf 1702429936701104186) (lf 9003083042754686468110) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1319065) (lf 9150485864056349065240) (lf 1319065) (lf 1319065)) (node (lf 1548473) (lf 7822320306140008218676) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 141304022384748) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 8781451909986754379812) (lf 3350935) (lf 3350935))) (node (node (lf 103365905588364) (lf 7896044218846057807900) (lf 103365905588364) (lf 103365905588364)) (node (lf 100344237589254090412032012) (lf 9372062994310682837068) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136355549855912) (lf 909801896486141960) (lf 136355549855912) (lf 136355549855912)) (node (lf 3350935) (lf 9002920926362240368678) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 4630814725) (lf 3391821) (lf 1098976173398458418) (lf 4630814725)) (node (lf 1071961176664227982) (lf 6346436652957855711262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405666967755) (lf 88520216551438) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574767) (lf 1107960283043561480) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9346855575561) (lf 5756068777307456864272) (lf 9224480031222948347974) (lf 9346855575561)) (node (lf 7986405415) (lf 7379481348182792060968) (lf 7986405415) (lf 7986405415)) (node (lf 5973401683) (lf 1157562552718147598) (lf 5973401683) (lf 5973401683)) (node (lf 1135043461982617780) (lf 8781388847497343172622) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 102265185861787) (lf 8043537104443686584344) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685107381) (lf 7600878309163263246382) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356819) (lf 1157560356110778418) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727329366077) (lf 7748380193164053757978) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1324087980348211239) (lf 6420178592157042720796) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1630279) (lf 9150512902146787754038) (lf 1630279) (lf 1630279)) (node (lf 106390194915959185433296928) (lf 639585918440816648) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277079) (lf 909817291930681380) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 1107983372787744818) (lf 40133852274697)) (node (lf 16174686353) (lf 6862972508620426952734) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 1157560353292206088) (lf 5436465229) (lf 5436465229)) (node (lf 140203773255855) (lf 7305649320498383061004) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 417811) (lf 6420241635954756255760) (lf 9003083080138081812562) (lf 417811)) (node (lf 3825655833) (lf 7379535391378320605224) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 1157560354500165658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323383) (lf 7453286324582622838798) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 121506572230797) (lf 7895990173451506008088) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228309023) (lf 8043681231726390607918) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 141304022384708) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186097745982) (lf 1098962979258925082) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11342766245) (lf 6715371533333206204444) (lf 11342766245) (lf 11342766245)) (node (lf 48933166964745) (lf 9150485882748046737466) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 6567779555349635563528) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 9076897052742051069988) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42333143965709) (lf 3457393) (lf 1107996566926999620) (lf 42333143965709)) (node (lf 64325524299827) (lf 7896044219945569435678) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948553) (lf 909815644810723340) (lf 16174948553) (lf 16174948553)) (node (lf 16846332147) (lf 801717706734059532) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838675987) (lf 6346382606463792283672) (lf 5838675987) (lf 5838675987)) (node (lf 16711622809) (lf 9150548923247225389096) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 1157540563961659428) (lf 14564384981) (lf 14564384981)) (node (lf 16712130805) (lf 9224263827654508593166) (lf 16712130805) (lf 16712130805))) (node (node (lf 855771900802187406) (lf 9150404799263056248856) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 516157) (lf 9298140893534214635566) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 1157560357721391178) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 7453232293481722200100) (lf 2105597) (lf 2105597))) (node (node (lf 19998916654) (lf 8043564128240474112028) (lf 19998916654) (lf 19998916654)) (node (lf 129207314800843) (lf 9298239979323086733370) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911015) (lf 9002758780282980319240) (lf 16040911015) (lf 16040911015)) (node (lf 3440941) (lf 1107976775717650470) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1171471) (lf 3244411) (lf 1126035154961088580) (lf 1171471)) (node (lf 16443187381) (lf 8043708244528061857822) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 1157522970298957838) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 1107962482066817036) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269787) (lf 7822131139562495524888) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261234) (lf 7822320301741961707564) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626341195803) (lf 141298385125414) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204713140459) (lf 9224470993237368012814) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 3020234789) (lf 7822347312344609701912) (lf 3020234789) (lf 3020234789)) (node (lf 1515697) (lf 9372026952319524274228) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 1157562559160598638) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 891802890871013412) (lf 3514795) (lf 3514795))) (node (node (lf 3288719399) (lf 9297996768450533867548) (lf 3288719399) (lf 3288719399)) (node (lf 120960239378634) (lf 9371909873022863589454) (lf 120960239378634) (lf 120960239378634)) (node (lf 16846282987) (lf 1098953083654275080) (lf 16846282987) (lf 16846282987)) (node (lf 3473729) (lf 8781596026274342125606) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1368207) (lf 3195219) (lf 891810590002561074) (lf 1368207)) (node (lf 7583703085) (lf 7379454321087469649950) (lf 7583703085) (lf 7583703085)) (node (lf 131405532717255) (lf 1157502079175065608) (lf 131405532717255) (lf 131405532717255)) (node (lf 1648379043718479918) (lf 9224479997138087886856) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 82209907429036952849072140) (lf 7526956208386795044880) (lf 1071967769371443274) (lf 82209907429036952849072140)) (node (lf 105015642841255) (lf 7822230227550390878248) (lf 105015642841255) (lf 105015642841255)) (node (lf 65426781003847) (lf 1157522971104264218) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440148023) (lf 6567788565847425204238) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 119859250970779) (lf 9371702677753190219800) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685058221) (lf 7527109347266800336942) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356763) (lf 141300800766020) (lf 138003676356763) (lf 138003676356763)) (node (lf 139105067245757) (lf 801725400631099418) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100617059377319) (lf 7379409283991684235292) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167328839) (lf 8855401025763917086774) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105567) (lf 8781289765007005958152) (lf 2105567) (lf 2105567)) (node (lf 3473689) (lf 9224281854147646013476) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11342585993) (lf 3490145) (lf 9224480020227832070194) (lf 11342585993)) (node (lf 1378133375436881971) (lf 9371729702649489375262) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965261) (lf 725164211797442572) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762365821102) (lf 8781388846397831544844) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5570453523) (lf 7527055287578597376016) (lf 1099009158747635820) (lf 5570453523)) (node (lf 3825541145) (lf 8043618178033072422952) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101254) (lf 1157516374705487908) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9372063017957968363702) (lf 9224173755661961019406) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302559) (lf 9371729699350954491928) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 9298077843139431333934) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 141300532609094) (lf 6241820749) (lf 6241820749)) (node (lf 140204578824383) (lf 9076689881661633511450) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 97318121808009) (lf 7895963154052764991516) (lf 97318121808009) (lf 97318121808009)) (node (lf 14564270279) (lf 9298077849736501100602) (lf 14564270279) (lf 14564270279)) (node (lf 958573) (lf 7748371176069194350600) (lf 958573) (lf 958573)) (node (lf 3227943) (lf 7305712385186817523750) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42334217674757) (lf 3211639) (lf 1098993765584617540) (lf 42334217674757)) (node (lf 11363716799950966136868) (lf 9297996769550045495326) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 1071945231396356108) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 9224173754562449391628) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691241491) (lf 7526974227183351070744) (lf 3691241491) (lf 3691241491)) (node (lf 8254873651) (lf 7527055302971760164908) (lf 8254873651) (lf 8254873651)) (node (lf 14564368585) (lf 1107975676205760545) (lf 14564368585) (lf 14564368585)) (node (lf 16712114393) (lf 945833994321805326) (lf 16712114393) (lf 16712114393))) (node (node (lf 999903581619609742) (lf 7600896311467144855576) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1056829) (lf 9372026949020989390894) (lf 1056829) (lf 1056829)) (node (lf 6376087639) (lf 1157559258746617938) (lf 6376087639) (lf 6376087639)) (node (lf 3219847) (lf 9002758795676143108132) (lf 3219847) (lf 3219847))) (node (node (lf 7315234853) (lf 6863008536317934354460) (lf 7315234853) (lf 7315234853)) (node (lf 128657491853515) (lf 9150548940839411433544) (lf 128657491853515) (lf 128657491853515)) (node (lf 16175128777) (lf 7453286321284087955464) (lf 16175128777) (lf 16175128777)) (node (lf 3227955) (lf 891803992932794406) (lf 3227955) (lf 3227955)))) (node (node (node (lf 43433863667727) (lf 3391869) (lf 9076707920249398837318) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 8043744273325080887326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711230546) (lf 1157536164438687758) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7852433461) (lf 693632412504244238) (lf 7852433461) (lf 7852433461))) (node (node (lf 32437673615379) (lf 9150296712871999160344) (lf 32437673615379) (lf 32437673615379)) (node (lf 1126004372998078618) (lf 8043699245025388494892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 67626072629275) (lf 1157559255793827878) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578660539) (lf 7305649328194964455450) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3020201989) (lf 9298086838244058185752) (lf 3020201989) (lf 3020201989)) (node (lf 2105521) (lf 8043618185729653817398) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 5239505895649074839560) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 1071946878650187812) (lf 3244301) (lf 3244301))) (node (node (lf 7449468967) (lf 8043681221830785957916) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 9372026966613175435342) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 891787500258377736) (lf 8389533805) (lf 8389533805)) (node (lf 3211591) (lf 1098969576329019430) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1122313) (lf 3342675) (lf 909824988512075826) (lf 1122313)) (node (lf 11879702701) (lf 7895963155152276619294) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717199) (lf 88519813398536) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090799) (lf 8781289767206029213708) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 97316511015053) (lf 6862891436130552741904) (lf 9003083075740035301450) (lf 97316511015053)) (node (lf 855785096552530086) (lf 9371756729744811786280) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 7986667591) (lf 1157536165243994138) (lf 7986667591) (lf 7986667591)) (node (lf 136905775538391) (lf 7748380186566983991310) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10478020867438799962124) (lf 7600833261072361553944) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091053) (lf 8855274920576303972398) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 17247862852) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606779068) (lf 8781451904489196240922) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12282355879) (lf 7895918118056491204636) (lf 12282355879) (lf 12282355879)) (node (lf 14430052551) (lf 9150666024534118629430) (lf 14430052551) (lf 14430052551)) (node (lf 2105565) (lf 6125012661583527231496) (lf 2105565) (lf 2105565)) (node (lf 3244315) (lf 9076743930354720194596) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13490266249) (lf 3244399) (lf 1071965570347876420) (lf 13490266249)) (node (lf 102816619602099) (lf 7379517371482252951582) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 1157515273583230988) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132323242032) (lf 6567788564747913576460) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 14295670941) (lf 9297996761853464100880) (lf 1126034055449444460) (lf 14295670941)) (node (lf 12416639145) (lf 7896107275837910876200) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 90168611078180) (lf 8120901719) (lf 8120901719)) (node (lf 9372058511608756486326) (lf 78072573886478) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 52228882915343) (lf 7896017195049270280216) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 9150512897748741242926) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 1107994370789785670) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099197104318) (lf 1098962979259252762) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11342749833) (lf 6862963500321660567580) (lf 11342749833) (lf 11342749833)) (node (lf 1663051) (lf 9371873833230728282170) (lf 1663051) (lf 1663051)) (node (lf 958501) (lf 9076536749378697986056) (lf 958501) (lf 958501)) (node (lf 3424553) (lf 9076599816266155704358) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112710479126669) (lf 3375481) (lf 134148204101700) (lf 112710479126669)) (node (lf 103915996995749) (lf 7822320294045380313118) (lf 103915996995749) (lf 103915996995749)) (node (lf 1522266157846519826) (lf 1107974028415385612) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16309182643) (lf 76973062258700) (lf 16309182643) (lf 16309182643))) (node (node (lf 1252030385236410386) (lf 6346391613663047041048) (lf 1252030385236410386) (lf 1252030385236410386)) (node (lf 103916399648923) (lf 9371729710346070769708) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564270233) (lf 91270270189606) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979483) (lf 9224317870850037137422) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270361) (lf 7822320290746845429784) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 7379517383576880857140) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 134151224066156) (lf 6376054863) (lf 6376054863)) (node (lf 3285391) (lf 7305712384087305895972) (lf 3285391) (lf 3285391))) (node (node (lf 103915460010125) (lf 7379535384781250838556) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 9371900864724097204300) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712081577) (lf 9002812823478508863496) (lf 16712081577) (lf 16712081577)) (node (lf 3391797) (lf 9224263840848648126502) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1216014783430770703) (lf 3506557) (lf 9224317901636362715206) (lf 1216014783430770703)) (node (lf 3825655847) (lf 9298140884738121613342) (lf 3825655847) (lf 3825655847)) (node (lf 14564368595) (lf 141296774512654) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028053) (lf 9002704740385986658318) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10404224882845128286226) (lf 6641584554839210524696) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4094124061) (lf 8855419034664868462636) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 1157562554328760358) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372081034555501134010) (lf 8781388854094412939290) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 98967590600869) (lf 9150548914451132366872) (lf 98967590600869) (lf 98967590600869)) (node (lf 5167980613) (lf 7896107283534492270646) (lf 5167980613) (lf 5167980613)) (node (lf 778333) (lf 630578719186059272) (lf 778333) (lf 778333)) (node (lf 3293455) (lf 7453376408669798318116) (lf 3293455) (lf 3293455))) (node (node (lf 131403519221927) (lf 8043708243428550230044) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556295) (lf 9372026971011221946454) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930605) (lf 909801898767892488) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342663) (lf 9076897053841562697766) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p34301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213c42887ee9ca7195c2364e51800204143d0875f10120f1a437c81909f3216443744918932124427c858f104e2214417478f81be1e3c3af87b90325311e13282691c7130f632c85b4902b21244428814904b091412586590cba09947d947cda2260f1213fc27f004612860fa828ba1f2072a13fc023004204e40fa916f051609fc142811901220584002800703a20c2425081270f4e1da43f5835b0b1230f488e8c468b130234032457f84ea061a250c1390042000401181f522de09e4142828f04fe0a2c8b980e109160c24003800502c202440e88119011a162429a835b0fd61da43e681db03221ed43db87570eb61e7440b877d020a01fc16882db0942102424c85b700ca15fc12586530cba197c85a457f9ca2395472b8e530d9e19542e586ba894314d42c4835b0fd21dcc412853b0b0a15fc000845d094145ce0fa80230f1e1d7c3dc8190a2e31f7c3f087690ed61fac3d4835b0b12049a8b7c001031a037c8b6c7b922d3210c3c74bf58ea61d3c3a68bfb0c1e2fd265cc37706ca17c4103418f831e17bc65c865d22d216d28b5d0cb07251ff641687fca2d3170c0c747678f7a117c3b3881ea2cf07d40e75165a23e1e7a3e5c7670f95458e3e4876380061d863b18760a2c30f1c8aed113039d44268848392a2b71d9c3de514f8f7a0e5c8a1c7670ffd32e60c785ef0e9e1d341b68365197219548a1513590da1dea681d135032932e60c785ef0ea61d3465c8365031e17bc3a7874d06da340c1768702a1e31d4c3a885e50bce0ea40d183930322432e3fe882d0f75340e1fb8d03031e1d4c3a884e321e2146420b90cb229e456c6ac915d0eae1fdc1c983a922bf170c2f2515d8ea21d3c40b845d08de34ac2398d710c9e1a1a8adc5ef0ea61d443a7874d050e456c3ab87d5047a0b4437f85b10c6607b40ca87bb0ec61ff486ed0dd0725456e3a987510f6a1fdc0c9839303460ea42f6514fa196063c3a987511a82327414382d515ba1f543ab85c30bce1ed48a650f186ca063c2f7874f0e9a167c2cb836d21e2148a681c18f0bde1d3c3a6836d06ca340c3279142a293117c87acba3072d43c632d9142a1bf170c2da4d3d8ea61d3465cc5c30c61329e24b8397219a2e8e3fb880790da205a338c859100d063e3a7874d031e19c438186fd0cba452256ec287047919c63388ba3031e16d4327865d1a051f1632e85b48ce32b742d88cb90ce243d486f4671831e1d3c3a685b10dfe32e43a890f321c60b442718671195a433c3e2875b103234f4866467185a2138c2db818906ca0ddc10387510e9e329c87880b503ee1f143ad881908ba19ac3388b5899732e8c65c8d039a1a16dc6834cb98e9e16c45d187510d1209d468185c119712e8e0c7874f0e9a2e8c2d8914f0dfd2e36309860f171934f62e28d71092e171c69e5159850e125c8a051578cd2199c8aac23b227e11728a9c82d103945460288c54a29f08c48a4c36d06ca0bb28a2c84310352e8e56e91450c9e19545d190de973f1d4c3a8874d174a2e7c3068b8e97472e8c6b085b91a4d2e8e8659149031208c41b283730542138c3a9875117461d7c3dc85e7229b068c0c9514b83ee072a5d1c7510e9e1f6440d8239174611728a4c2871ae2451e2db8d62a28b08c40c7874f0e9a0db41b2914385da1bfa865c0b72195450622f823d227f207441687daa27b07f40ca4add831e1d3c3a6865b0a322b7437f513b90da1f5289ccd6b07fe35025d1c66f0cea2e8a89bc193226b1ed43ab87d5047944ce14282350faa21b43da8192a2631d4c3a885a90b4a171c897c3bd0bd944b686987d4a257171c211512984a208ea893c7510e9e1214343512590861f62891c3c52243000c403911f90b21d62881c03901512b7616884e306ee0db41b282ed15ba352c6ae911f2206078a88fd11f039a1f243b1880b078a0f7c690511f83ae335488ec265030d440e88a9102a23717146b54add8b6a0db41b282ed05a2138c56e51198d322d6a88bc69717f143962db8d3c95bb2b7488a85c721ca433c68b87c907fe43ea88ac7510e9e099c34450fba2220f1a56ecd17219e1f243b1880b03ee0db41bb81e303120d9410383c5078e0ffc56e85c71a6d2b763a9874f21f62b72889c7c9222320b440550ff87be0f1287bc23f0d6d063e3a7874d0b6617cc87b87011a2e138c2d985af0ea61d4487f8ca71aba07dc88883c7100a202c3ab87630f6a1f2487882d51a0e063c1255111880a0ffc63f80191a6d443e1ff910d878e442e1cb9109a1d2201287fcd1703120d941bb820721fe441e2dc8d20a20b0b5411e51038b6e35a287fc4e30b5e07dc87f87570f6a43ae3a9875121d544060e881caa1d743ac0c8418f84f243ac0c750ff8f8620140e583c521f71d4c3a786010c122d5268bcd490b72345a56ecadd0bfa2b6a87bc2d10b5e1d443a990f721c643ac87d50fd8b6e35c2871d0e31ad143ee0fb90cf21f31f0c3ab87b5032143968728d3ca1ef16cc1b6836505da43d63a8874f21e709a434450f1a19e3572877d0d5039d43b63e481cea1d7068c2f350e990da1fda873c8590f8943962db8d36a1c716dc6ae50e18c02182460250df9aae16dc6a950dd8752179286dc1f721b3433c86bc19521ab1f0c869c86d0f6943461ff8396a19f07dc0e750cd816a117a865c0b3194543266aa81f719d9431e21d821b0c81) (ReplayFast.packedGroup 6 0x40428b8c2fb055a08cc1ad917104a5299e49b807512f1296e4918075128d2366490807512792346468807511b1289e03781670ef612ec2c9859b0b4a136c26f84e109aa054450b8a6114be29944cb8749017228e433782b50486127429b853914b6299c190837b026a0c8c0318a27060646ce12b835b22e31f7c43c87ea893b1d2423d88210ed220c4430858f093a1b22121c2270442289c248830304ae1f7c3b487eb03f20d6a0e3c13901de0084011809102c201bc0028007038e1b7412182ab06be0d9c8d891b311ba0b1415f88e311ca45c417991aaa3670d9c1af82cb236e0bcc50a479f88ba1b1e082881904ff21643cf4243803e00848d98139004a001c002800902c2024c01181c704fe23a446e91b506c20d748e986c7038617242f1835d0d8e090a8ebc01b0779090e47b835d0dba03bc16d88e706720cfc17a824311ca23ec35b91bf8d2a3dea363c6dd01de099417a86c6a36b007c01091b3023203048da830f0d8d46d636e80ef236933066608cbd06f546d617986c785b6239a13fc6dd02321dec25d859b0b4a136c26f84e109aa46d40638a6114be29941ae853b0e9209fc8df866308f620843b4883110c2163c24e86c6a37f1c747bc866714cd09fe36e80ef04ca0bd416d8a48838f04e40778021004601bc0048005000e071c13f835f236204648df836f06ce0b1c16591d502fe38b28eac18503c147262f088f484ff007c00380050012058404980230042009413f81c7236604e48e488dd1c5a06bc72051d3823203028e8c2e7052e197412551c982321dec25d84db09be138426a80c7142e298452f8a650a761d248e88a27061247228e8c17d1c59473e2f188f6987f30fc61d837aa39b089c18b91cb82fa07828dac1190ef646d425d84db09be138426a8a2714c2297c53283090a761d248e4c1270f4e1ea43b4876b1062208c2478474a2e30c148b851c782ce1dec2d2837aa38b05f40f151c3824e095c3d488650fc1470632a85b4a36703bc0378163029e03bc8d780f5236516260be831704ed071e0e38119027203bc0108023012205840378005000e16241af836723620bb48d591b7237f23748dec2c5018146de17f82ab058e0b2c1608a11142645c6119832522e2094a2c4c589023204e401280210046023400f91b700c946ee2ea85b4a36f03bc03791b723730d741b081e2a36f46c48da80c111ba0c5c11381e2a36b059c3bd85a509b6137c0638a17212b0c5c113837a8b13425408c8588a3670d8c0378151068e164c2b8857b0ef624c403a8972a363058c0a751af86c601bc0a8833d068e164c2bd877b235b255c03a8924a357285416588e6a3531eac1ad876f0fe1425608c909504d603048d1c2cb03094256046811900ce007c0378023004200940778139038e077c84a82ff03ba0584002880704ea05f48d18365234e46943a3853f024e1eac3b7887f0e2616dc38851a78a9e1c828d2c91519962b128d1d1a3029e0dec46e85a50ef5468e0b1816711b946862db900ea33f17242da519785aa3ed284ad197212a0d7c1b8826b029e03041658a14a32f0bb48cd835f100e05f450b8ccb11b9461e19c82eca12b201c0be890319962aba403c0c1212a031a248ca31199623820e3c491023204e40108007003e00040e386590cba197c8c38fb31f42126c070845f100e1e2a8c3c2650182031c0c2917d85964252880c7a11437210c3e341c78922046409c80210002286c0e38075230d071e010808d0002071c13c80df0f161d5c3e18805220245f20e3c08d0002092c16881050f421d7c3e3880922fa0b440e3517d80da0f6c1e24a1ba2fa124413f8119027203bc0108023011a01bc004800700ca019c0e88f71197a3d2c00d8f6f232e072c03a919f052e066c0a78a210792286a8cbc00700021f0c3e387570ebe1e2c3d080e101be041424f827905a220928bec49102720084000917d04f2037c3c587570f3a041416882650491425626d877aa0ff09940604491892207b413f81190012001c00f907f0cba3df432e8fd10b6242541209196a12b3f4469681a104ca06b484a51838b9e16d284ac0c12306031a83fc49101ea09fc08c8139004202340048007000201940e8909520fe467e0f6824b06223d2c0fd8f7703c6173c11381a0a33b173c0d050958232023403281d101ea04e4010800122fa41fe13c80df0f161d5c3e181cc9997059c26f80ec8ef7059c07641c783a2071a248c53501ea09fc08c81390042024c0b0808d0012001c000806503a2071c3e187570ef61e2c03f80e101be09e4245855907ee138c665849109e6100484a865d0cbe3fcc00d907ea12b11b412382651ea2006c7c04ccb87b216cc2f9824704ca3df2248c49122fa196432e865f214a126c84a44919e9e332c00d84911efd466e0b1833d029d46663bd886d1009465e0cd8184a32b174c2e8801ca327201c3da51918ce220628c7c001020a1bac3d1882d10e5463624a87f8a3172e8c22f51898b9a16d28c3c3c71ca22014168875704961e2c13c80dea30b196462f8e3b04ca031c060818509b60b2c076518389b603b28c0c07f22ff1edc24ac8590ef9123e24a848f0b1d45f61328246a2f7172c2da51798fee1d5c40283c28f1f0004147878ea2ef17bc2da51758b861ccc35f51738e8a1594398516f8e8a1cc2889c8790f4d43e63a5864106b6)) (q (ReplayFast.packedGroup 6 0x2abc5618aa113660bfc3a482b106a746a408f41c5818e0d841a989c913b227d44fc89df0d2e11d40be81c5138111d60e185c90d7a3dea1a9c36106ba0c8c1a9811f0f4e1ea43b4876b0fd620c4411875702fa09d43ce853b08ea11ec40787d1038a1c84598866716651f4657887d115e5203e5d58baf0fa31d24247479d95de2ea40e28b2a8eaf070c2e486bd00363dbc7bd8cbf093e0d6c5eb82b116fd0d4e1b0835d06a60bfc186830917522eac5d78bb115c614ec24e817d0cc6070c13b91d10e39154e29685470a9a23cc47783578aae47e20e3c32522e1053e0b080930122008c01080250272071c0a7806f01de0d7c8d8835711ba23a400f83e986de0d7c03783e711c201d447681b30f9d0f9e0cc820486af0d9c15580ef0012001c00082c705960b04167898b1426284451180bb143a19bc262828d06060bec50780ff08f21e7450c87570a6e1e2c24e80e0851b1d2412b87df0ed21fac430835b051a1b220a7c3e70fa20d841ae81390042007c00380050012058404980910046009407781c7144e053c465816511d2237405f88ef101e237c1ab88eb07d20c2c40888f90aa604d21f4c3e9239120460468357003e001c0048021004a05840498091004603bc09c81c7144e053c46e87d106c20f9c407806886af04e4010801f000e00240b080930122008c01280ef038e289c0a788cb11ba1f441b083e7101e237c05f88ef11d201bc1ab881111da0e743e7819d033212440e280090002239c07f833f0f3a23ec3ab87450f1603842b091e10892109421583cb23d317843194811864623a40b0807509220d041a488e511f617842f188f511ee183415890f886af007c003800902c2024c0488023004200940778139038e289c0a788cb07ce1f441ae81650aa223741b0880f11be02fc477836511d201bc000835705fa0c2c47380ff11f20ce419f833b0f3a239447d84910eae01d43c588ed01c21f3c24586990ac2067440891e18ada23cc29791f8902311242d684dd0d7a469c13a8f7a901f04e4474806f02fa070c2ed801b03323dbc248807511da110c1de859309a2109421588f10be2126424f85b51ee6195c7bd447982ca1544031813487cf007c00380050012058404980910046008401280ef0272071c513814f11d21f4447191f1092201d4476836506ba232c0b288dd07ce237c18185e111ea47a48f081350a9a154447783e911d50f9e3e8835d0272008400f8007000a00240b080930122008c01280ef038e289c0a788cb02ca47b447791f5026a14b42a385510aa623cc47588f9101e1d1c33a91f30dc61c4443d887d0ed61db4411881108f213cc1f351f5827200840a7801f000e00240b080930122008c01280ef038e289c8f688ef11d21f448f8849100ea23b4221836511960594000813300c623ac29b880f23e60b448fa88fb069a1d1413c80df0f161d5c3ce81010ab647e447884d10ae616b28fcc4bd08ae163c23a91f79062208643c8820a3eb110c1b28323068a15e447285ad22e213743a488f6a3e70c8c00088e701fe0ce419f879d11ca23ec3ab82ad0e8a1e2c1ad80e10fe212f42b088378ede20dc2c751f1867647c4473480f8a6e1f44191814f003e001c002800902c2024c0488023004200940778139038e289c000835705f6239c07f8339067e0cec3ce88e511f612443ab80750f16038425e85610d32163c41788310ee61da4441880f0e5a0f9c728c4f71ca147b63e883650272008400f80070012058404980910046009407781c7144e053c465816511d22374037854d09ae47b416891f1092201d447684430f9e16b40cd8579069947c619183410692239447d91ef8e8a45c28f6c01f000e00240b080930122008c010802501de04e40e38a27029e23a426b87d111ce0cec248807511da47ae22191dd873a0ef23e8c1390042007c00380050012058404980910046009407781c7144e053c46587d10632059447488dd00de02fc47787d311be076c1bd8221092201d440988ec87d314dc30083e8902706c43e7c39d0039076e3a787510ea623e447b88f50a720c2c33384c50bfe11ec0ed882310ca1f3a3e9c319044e05f466047d18272008400f8007000a00240b080930122008c01280ef038e289c0a788cb0fa20c7409881871c590fa60ed83e90fa620e440947d182c202440108139038e007c00380050012024c011802501de289c0a788e323ba232c0b288e911ba0dec113822d0442237c47a849106061d2c03a88ed23d2478409a852d0a9a15442a988ef11d623e433a860903b61c543e8885110f947860b2813323c147a63a58303000215542bc857311f623c419a860f23ce037c3c587570f3a071407f51e7855a1a648f2c35b22de478e3f48885910a220a8f0c4430b5a477e26b80c4a3bb001c00087430e9a1d3c3a888fb11f223dc1838669056a095c3ef87690fd60d6c195833101fe037c3ce91db90da1e2a8ecc7430e9a1d3c3a888fb11f223dc19a91af860e0ad43c7c6692365053e00f80070012058404980910046008401280ef0272071c513806f02c6053c0a88343068e0d2c8d783230b2616542bb857b14b6299c3a2917111b2474c3c788fd00ea24228e9c92700ea25723c7c361003e1e3c8dbd1d7038546d634a869912fd465e7d084f31f2d1e3e0108023001209942f185db035e1af48cb878f050a) (ReplayFast.packedGroup 6 0x3bd404686bc820f007c3bd84db0b4a059c06f814f004602340048005020e031c84a8065025a043c1688009000a001c716824d0012001400081ab04ca392c8998e40825b1dec26d80c7025a471a083c77b09b616940b3808d020d04260468109067e043c77a86bd900e388c0cec17d00c904263bd84db0b4a059c08480c7212a01943bd84db018e135427085a50b26044408786f7061e1cf439f86910b96067435d823f05dd06768c282ee825b0c3c0874121824201d40398a30824329740388b2882131dec26d85a502ce041e063909500ca388a06fc14f0042008c048809302c201bc0048005000e058c06f810905560d7c8d881570aaa15c42bb857b0afa0484083812d122e243c48689030e8a0cac372819d05860af448988ff0d260bec247c72d088b478c1ad419d922e1d144868475121624040e380bf11fd04b61b7835f00de0b1415f82cd136e0f9c0b088d914b6071c8d6412180de058c1af81570afa15dc2b885910aaa0dcc1b38161237a233448b890f121a1d1429a84750242242c3d287a70ee61da441388310b1e123c25f84fd12261b7436f87311229042606f80250042008c037801f0d7a0d0c1a38109120a23f403a89090af6110c1ce842b233a0072084c71d0d7a0d2c1a38343067a0d941ae832301be058c01280210122024c0b0806f0012001c00f88d10af60544084819d12d62554493894306ae258c3a286e50ab604b422285ad097625944b386950562209439688830ee61fa442f835b0d920bf433185891235259626c84d312be11d44b044458ab61d1422289650c1e1cbc4ddc8830ee62124320419d88860e74212842b0be21f3c0ce91e891a31af41a583470686037c0a780250042002452d91d314ce23442bb814d0bc646d435c8f3091a3008406f86bd068e0d0c52d834b14ce00948e9801f0e3a058c0378009000a054446884d109ba46d435c87e291a3299c52d806f0bc626ec40786950fc5203e35c91950d6e195c1cf84b08fc704a4731471d8d7a0d2c1a38343067a0d9419180df02c6053c0128021004602440b080050e3a241446689171206240447e874505fe01d408f89090f4a1e9c2bd84430ee61da43f187eb06b60ac413e891305ba137437286e10b5a243c2a289148e3b1af41a58343067a0d941ae832301be058c0a78025004202440b0806f000a203c38e88d10af627640a848d186960d1c1a1833d0646234238ec8d512d625544a1874505fe047c3d287a70ee61da43f187eb06b60ac413e896705ba1b7437286e112c625a434085450e3927664ec84d70185276622185ad022a150406148d182c2296c8e98a67235a23443a282ff023e1e9c3b487eb06b60ac42f189bb92ea01d4499435786ae25aa48fc425085617c431946bd81be058c012802100460244049816100de00240028007003e46c40ab85910b2e15c42bb857b0afa247c08389bb0d7a245c487890d0e8a11d405f890a8d7b0c641bd806f0442474c35e85e313ea09044c181b1054d260e8ca86b48d7b08848d68a670632296c2f191b5104a04a44c186b98d7216c435e49839caa38ec14281ab1c91209612588250ca6197437286e10e3a260a4ddc161137623fc48b890912061d1403a81c711fa24040cf829f054e272632c8248937726ec4e4434f93b20d3a4e4c1611392088446c91ad038e296c4ec89f583360a7a4ecc2490cb2066c15349c982560dea48fc06f02c6055c2be85770ae2165c2c8855501be053c0108023012605840048005101e247c4668917121e24343a2853508ea048448587a50f4e1dcc3b488271062163c24784bf09fa244c36e86e50dbe1a0c4818915061e1c7248fc06f02c6055c2be80df004a008448f89bb8e8a26dc2f1896a923f00140488021004a053c06f880f123e01bc8d8816302ae15c408a491f80de058c0ab857d0af615dc2cb855502c20c3c1bd82270442474c53388d10bc6247c184811f0f4a1e9c3b9876911061fac4dd8a5b047e0a8c14f82ef0ba626f632a86b493770cc48da916f06b607ec1588932923f246403a891e936f1d143a48986935f0b5c11e49ad8ee220ea407c0df01811cc633f871c86af1d140e2434f832e0a7a0e2c9431276071c4aa40df82c604dc0a7802500460244049816100de00240028007003e0714155835f06de0b1c16582c1059e46c40ab85550ae215dc2bd857d069e037c08380bb06ae1cc40e38aa9154e11d45524731956a2adc23a8ab286af2a6c54b84751531037e011834f01be04521a7c7450e922b4a06fc2d1029e00840118091012605840378005000e0d5c1a780df023e26f44db89ad135e0cc48f3860b0415037e00380010f4e1ea43b4876b0fd61f841ad873104a60a0c06f823d0f1744ec3c54731953e0cc4548434f869e203c4de89b7135e26ec34a84bf0416182c398888713571b2c408c76b10c5203e1828a9b153a2a6429a84bf0fa304843abc58f0f4e21e4418435782c20d5c3ab8305023e1e9c3d487690ed61fac3f0835b04a60a0c556833515191d5e4da807513550d5e5458075152907160b1877b0976164c2cd85a509b6137c27084d502a2055c191833d06860d1c1a581c5021202e43ab879d06ae1d143a48bda86af1f44297835716d245c45bf47d196d645c45c0479d97aa2d9c5be874922e11d5e5d7874917522eac5d684758a5e0d5a0e2c323038a))) (q (q (ReplayFast.packedGroup 6 0x1af43c788f30a8e25923c7c7450a5e1b941a6c58f069a1cb23c6c31902ca08841bd834911f6154c47288f10d32178c12146bd8aca1d14224844f11d623d429b860d0b1e45bc1a6c885105d076e0b0808d00de23440ed85930b36169426884dd09ae23c447b88ef0e9211d4479878d0aaa23dc47888e50d2e1af41a6478d86320594409837a869b1ae41a6810b1e611af622186bd073a1f8c39c842a8d7b110c18c8165026a06741e4839d00d210ac0be87391e05076e221835311e2178c47b8749017e23bc23a88f305f20d940ed87d311bd15561ce819b003912fe3a686b911a9123e47b874908860be44798475017e23ba17cc1650f1d038600f8007000a002404980910046008401280df020e047c0a7816100de03840a0814300e6123c25f84bb0b4a134426e84d70aaa04b42a9822102ca1af44a5897f12f60ab43a4866f038e0a344ac82f912c51af6110816501ba253c4a48749056a1e34337847506f612744a6853711b22512096c9710aa604b225fc2210d7a12fc22185e30922154c0b2879d129625fc3a481c712b20c4c19d837b0e9a1ae44c0869511a91e7606e894f0f1a1e743a689530d721a4c46accaf119b04a4630479d82ca0dec1a4833b12a62504349834f129a1e3e2a389168f1b0ad43a482f906420d6c4a887eb0cd21da43adc7df04ad12fe11081650aa6251c156875b0bc625d43a481c712ae0c4c1bd874f097e25da3adc349067625e48f789568d7b24f42488555927e037449c85538682154a248c4430ae60e6425884b70856195c2e2862b0b69123e038816100de2344490848f0976134426e84d7125e24cc4968749056a19bc23a849d126214dc4418928891f110c0388143028205842f189330e920ad41a9892f01ba0424248848f0e9e24d425fc3070f1d123e0b2848f0b5912462a3854d126211d4496448f897e0ad43a4856d0af224c449b8693069e249435e822712320c0c1ad89ab0fd90d3e15a8749091d038600f8007000a002404980910046008401280df020e047c0a7816100de238c1a781ed044247c42a988e5239e041c0b280df004202440b0800700021d2415a81c70922239c03f83130efa0dec3ad874f0f1a23e407083070cd212fc1464553844214b60cb820489230ad43a48165038e239c189837b0e9a1d3c3a988fb11f223d41988695060e18342229172869f0584468849123be059447191d90bc623dc3a4844306a623c41a7852d0aa616b2296c2b50e9215542b6857911e623ec34983350a5a1af4473848f85f61b9424746bd82ca0c4c19c837a8a5b0cd415a8749044e08b446f88f50606183c8f2435388860e641de434f91c605948ec85e311ee1d2415a844311e212fc1a788ef0cde127423a852d122e23ca1a7c8f711ca23c434b844302ca15342d6857904871ae4090c7e31e61047e0b0877b199602e405d84bb0b26166c2d184e109aa047c0388141024208843ce834f04860d4c15682b517050d3e1a0834e86a7090c1a986bd0e922f5c06e8b828f3b0c4c19d91c68d7b45c43ce82fb170619bc8d9435396e203745d5424396be03745b4412182c204845958b2d16122cc433782b50e92127423a8537165e2c9c1e4819d02520fc20cec6bd0a45047e3bd84d509c202ec05c8ccb0232298452f8a2714722994337812b056a1d241218475238e298c191810b14920bec8d9410781be053c0128021004602440b08005020e0aac08f819d120a285c4d982c7059e050454988e11585067615582c505960b3449d88e911aa25ac4b3411f820e0dbc1af82ab01be053c0108023012205840378005000e007c0ce811f11ba2334038814100e623f4484825306a60c1447f82bd0592240410580dd0c5e243426885730732203c25b42538e921d2c48985dd1221047e155816109be0b1c16082cf023e050403991eb04a50a0e1b3835f05da0bcc32e824684a72a5456488e11369047e4c58a111446284c1828749023e1e9c3d487690ed61fac3f0835b0506094a4b5c14111c30c143a483528fa301d403988e0833b041c16591bc820f037c0a780250042008c0498161000a007c083819d120a285c4d9877b028612ec26d84e1157a2b0c29d87490fa1067608380df0042008c00f8ccb11ba01cc0ce890892c70cec1bd492b8c9e16d238ec21f03cd0676665892a820f037c012802100de041c0ce871d11d201c44938221021e255619d83e692071fdc1ca471d8e3a067408380df004a008400f8902922f15b42d649038186043c19d891711a323443f4471d8e3a067408380df004a0084046806f0012001c00f890312aa258c08749658ad616b24b1c221000e00141878205035e30fa4aac8d10fd224ae48b80c292470a241478e3e92373124625837a922f110c26b91dc92070194113817d062e330246cc56d08860d941b18543079216b41db842491a301d40398490910711241ce856d104b0f24212435786920cec1a083568fd323b4038892a8e631fac1ad419d8e3a053c0048005000e388c046819d1de91c7608380c0825b03744a3410991ca01c4491410781be053c012808d00de00240028007003e1dec2c985a309b6137c27084d50212041c1b0812d018e1c74088810f05ca0ce439886b91c96398c1448b8316fe1a4c5c2473180ca019c0be83c90386006c212471d82420cec08746bd88ce11a432d8526825b) (ReplayFast.packedGroup 6 0x347c10d84cd12a6010c55685c1035112ee15c82bb155a010c4a9421b984e0ee43a687531742010404e884d0ed6218c3a88ba50e8612ec365409d8e9a1d4c5d087430b52167c2cb86430c7e10dc219843f0c162e245c888bb07ea02742154041843608745568041117512ee348874d0b4a165c1dc8d37096e127c5ce449d887e026a248c21d087e190a247c30d0a7e1b3438a886108eb21e443b43e9817a254a1abc5a906f20ddc1ab439ba262179a1abc06101550d4e33384c50a721b341a7c47710422182198c7710f350cb60be85e6864303d43718cb285f331540ea8cd2859b18e42d78636829f196c0a742ab8cba0bac125428d9aba07dc67742839a8a0ffc6b742538ca64452121c0b72281076e22f81c78006206c421875c838b172c318419d85d6043a0bfd0e71031053e3a7874d0dfa14740c741438f7a450c1ca412b86ee0d9400d8019040904861428d02823f13c422e4109865a0ab41ad4107844e05f40e140e188920ef206fc757024d024e2cb874d123d02461b2859702a90086012802100460244049816100de00240028007003e037c08380e105560dcc08f810911ba2414038807311fa24241298121121604ac25d84d109ba243448980dd08ea240448782bd11fe19bc24e85371106241a090c44306e605942a684d70b5a15cc0bf4109823e058403782bf021206740a0814300e604844a181db12b9048616682bf058a0aac090814f038a071c166897f057e252c1b7835f040a082c0d6862f0d7246fc4c041c789a212420e2c2cd057e0b141b7893d128e25d43a481c712aa255a0a7c48b01ba1af44a38939129e1314337849d0e9214dc24788831289048616682bf058a0dcc0b2854d09ae07140a78443092216b44a5893f12fe15e43a486b91302071c34a812112b1053e0a78970838b135c2a682cd057e0b141b98165091603744a38939129e110c17c85ad129a15e435c89530d260d3c4a08121824204a471d839d035a00720cec06f059a0afc162836f02c2238c47288f70e92071c4aa91aa829f0e7c0e24121857e0b141414109857e047c3e881090fd2048403880dd124e24bc26883528243047c1f488e8823f0dbc1b382ab02c20b1c16582c1059e04840a18073029e2a4c5508ac30e92071c55780bb157a1314337828d0606047c543414f859e0b0416582c706e60aac26f80bb029e110c17c819d06a62a645678acb159a1d24262866f0a5e0c8a0cec0dd15522a445528aab0a5e1314337849c829f0dbc1b382ab15922a545518ac70e92131433781c7051a2ac4181811f1511048616782c105960b1c1b78367055628445098a230e92071c05d91ab143a1314337828d0606283c08fc28302524752070c10701be053c012802100460244049816100de00240028007003e038408f88dd120a01c40a0814300e623f44848121033a1d0c3a78751234a244c05f83311215067612980bf025613440bfc90d01ba24040cf87ce824323fc09087430e9e1d448d291af1225048647f8905088605941298121121604ac25d859309a21374486891301ba11d415a866f1202243c24e83410a7214dc48a890706420f241bd842508520e6c31581ff0b6a0a9c096c659053d04ae485844305f20d4c48784751219048648284d7120a110c0b2854d0b5a15cc48680dd12020d04090837b043e05fc77a81291c59048618e817f02563bd208fc16502c201bc3bd8ccb017202ec25d85930b36168c2d284e109aa285c5498abd15862afc03880730cde1d2415a80dd08ea2a3c55d849d15422b0429c853706822b1455c832107920dec214819d043e18bc0ff812902fe0a9c14f8e390ca6260a070c10702ca037c012802100460244049816100de0024003801f023e038447480710282050c039892712ba08840908319025a0dec1a0894303b703744b083a3038b066400e412d8e861d3c3a8896912ce02fc198895e824308840b2893b06ae04841bd87430e9e1d444b491af12cd04861ab822106260c844b487470a5a0712070c01f000e001400480930122008c010802501be041c08f8165029e038418c81db025a169426884dd048608841bd834906821ae42a9894b130246d4090455386920d0435c80dd12a6253c3498120848701c403788d1125e03742aa8108825b01cc0a1814102c201bc121812d0e861d3c3a880bf0aa612444ba897712de0cc626283308aa7154c3a8874d0d721e344a58981236a23523c6c7510e9a03744a9894f0d26233479846bd929203744bd412d84420c640b2837b06920cec1a085e3136e04b4248897912ae251c4ba8695056202fc4b784c50f1e25cc2a3856b0b5a11244b68537097f163c4d58832825b0c640b2822106f60d2419d83410bc626dc096844305f202fc247894b12fe26044ac897b12fa13148da878e891f03744a484751299090e0a1807102c223441a9892f017e24b425e82430e861d3c3a8893512660cc633385390647163c8fb847a8487110c17c893108ea1d242f1893283b70c640b2816100de076c110855311ca0c8c2d284d109ba0dec47888f706921a5c12143238aa6239419188ed092223c42f188f70d2e12fc24788f08647154c47283230e861d343a8875311f623dc47a856506621a5430689bb22dd0c8e2a988e504420c640b2837b06460d2419d88fb11ce15943c685e311ee1a5405f88ef098a)) (q (ReplayFast.packedGroup 6 0xa9c0ab877b00821d6c3c489870d2e26023c4c74d01aa034453c4553802a004c092809d0ea61d443a685a50b2e0dcc1b286bd0c9a194432984af054e154c020875b0f1217f4604869717fd1e263a8874f0e9a303434b8c028d7b1d443a78689017e1a1a31fc58f0d9a20444194125824a1af43c0874f0e9a1d4c31f8c0b013a1d441bb836d0bda00e401e8067018207ac13485530977180458341258d7a1e04008801500261d3c3a6863f141a1d4c605809d0ea216a42cb837706ca049401f85e5097623242e1804f041a10ac62c8b5d0c222fea3c0c275018200ec0c246bd8c7e0dcc35e8275100d1af604e878100ce1af23c0c7510ea616a42d2837906ee04940548019225d1af63a7874d0ea6302c2d4837906ee0db405581eb11922c1c028860118a918fe04e86bd01821e0401d803500ce18fa31cc7530e9a18e231fc7530ea21d3c3a6837706da1a240c286530c7d1e061bb837306da0d948e3475786ee0dcc1b683650026471a35ec27504d21af41cd801b0c6e1d4c3a885a50b5244ba1cdc7530ea20ddc1b981c307351af604e87530e9a0ddc1b686bd0eae12ec31f475b9a1e0a1467d47578ea61d442f646bd813a1d4c3a6837706da00e4033863f8aa607ac31cc5fd0c122c1225dc5a90b4a0ddc1b9812500ce0df401f91b686fb1d4c3a8874f06fa179405f84ba8c6f1d4c3a885a90b4a0ddc1b981c3077a17242f241258b520de41bb8373006e04940e142558cd20c1c12a86cd0fbe21e4430409d8ea61d345f2874f17d217dc04e862b893a334a0dac7530ea217240da85e68aab194c87945539a0e0dcc1b2801319de0a7c14280408a5b1dc43c4449d8b82347a17cc377013a1d343a78be90ea62f941b681eb15f217fc17c409d8e9a027424e44bb8b621a2204ec09d0e9a1d445f3874f17d212ec334866716da2f7c0be80bf00d512ee04e804702d61d443a68be70e9e2fa425d88c50a5a27f4035853f061a05f45b682b502ba470a296c09d0e9a1d3c5f4875317ca017457c85ff0afe358225dc74d0e9e2fa43a98be5097605f457c85ff04ea358225dc74d16da1d443a68be7056a1d3c5f483070ea62f9421f821d02c20274023816b0e86165c1bc836504ae1f7c3b487810fd6025c1ad806f0282055c535409d8ea21d345f3874f17d21d4c5f284bb16da14b42a9817d013a2be44fe85ff1ac202fc3338bde8aa71d3424ec75117ce1d3c5f486650ea61d442f3874d0a5a12ec5b6849d04ca3432296c74d097609d45b6409d8e9a12ec5b6874f17d21d4c5f285a906f20ddc0be81bf15f202ac04e88c489a31d4c3a885c9035e179a25dc7510e9a2f9c3a78be90ea60dcc1b2824d0cd212ec6b082530d12341c2d8864d0bce358c0d783e987d233ba25dc74d0e9e2fa43a985f717c91276118837306ca17242e28cf71ae20fa61508357850e010210bc7a710f21e4a0a2c76d109d049600b80a8813b04640e885ff009a01b462a40438b8a1724617828f183901063a987510e9e1d343a18ba717422e940208b850876132404e895302be0aec0a28ae1042e17fc321884d0ed61e540748043008e1d3404e895300822e142d4837906ee007c01780ab1175010e3a68753174201045c2843b0ea22e943a78ba7028a2b842ff8743042e190c427876d106a1fbc42587690f4e0fa46b0866916c202744a982bb02be049426480bf008627720a2c74d0ea22e94020874f174e0ddc1b681450cd22d840f187530ea205f42f641458e9a02744a983e90ea62e843a78ba70b52167c6b085fd17120d5c0a283f486af1d3404e895300822e1400f802f06ae22ea04ec1250e9a1d445d28041170a13243a78ba70e860ddc1b684bb093a02f405d8b6113ba0c1c15a86cd013a21840f5876902d61d6a24ec1250e9a1d445d2874f093a2e9a25dc3e9024a1d343a98ba10ea22e943a78ba715c217fc6b0849d8cd202f45b043e9824a1d343a98ba10ea201045c2843b0e9e2e9c3a186630bca16c434483e915c2085c2ff830b0c86212c3b488770e2a14fc05f89dc87d31d443a78753008217942d886890b9217b433181250e9a0ddc1b9836d020e05f400f81eb07d20516023874d0ea62e843a88ba500822e14264843b0e860aec36688630ed602740af878313ba017445d821d01350276023874d0ea62e843a88ba500822e14264874f174e1d0c247809d0bfa22ec0308b88824b1d3c3a68ba70ea22e945c986670ea62e840208b850b5216942cf8373028a2e241fa804706fa35842ff8ae100c2018c45d89dd024a0ae415d8aad12a600ec3bd437d8ea61d443a7821b8d0e16c42f241458bfa0df468f40418082007c2d285a9077a1d34020801f0b2e0de41bb837306da0d9400c839f02ae471c5ce8a4701a6254a04ec74f0e9a2e9c186853f0ea62e8421f821d02c21d445d2874306f20272092c74f0e9a2e9c186853f0ea62e8421f821d02c21d445d2874306f2199c262809d8d9a218443187690ed61e9c3c18833024a025c2c780ef027e01bc0488a4680871d3c3a68ba70e86165c1bc83650a7e0c342c7812506b605140778153148d01063a6875317421d3c5d385a90b3e01042ff85fd15c22e241fa804700c2018c45d89dd02c2087429f830d00861e043b487a7024d010e02380611176058424e40418e9a1d445d28c2709760ee43a98ba100820274426876b0f7e) (q (ReplayFast.packedGroup 6 0x55a04ac4e30092046408880ef077e1d3c3a6875318160c3429f815d02461e943b9882709f6115404a85af0b6602ee2cb836506f2055c3a987510e9a16943e98019002e261425886b5069d02562cb836506f2012408c811102ae021c1ec4049877e01743a9874d0b2e0de41b281531506012460380f30aba30e411a89850e9a1d443a98c09057613343a78c0b061a14fc0ae805d0e8616a41bc837702461e9c3b48793106203a42c7801f012a02ea11ac74d0ea60d942cb837902a62a0c2ae80f30e9e302c186853f02ba0db442b8123195a1e943b9882709fe1b743718bd10aaa0bc2024c74d0ea601742d4859f009208d44c28857195a1a3e1fa8124846b01243a6875306ca165c1bc815315061d3c6058751181216942cf80d301a22ffc02082350d1e2ff42308525096617cc35586fe8d1f0aec266830d0a7e05743a8874f0e860dcc1b2846f0cce32b4091868f04d21e9c3af82a2846b1d343a983650b2e0de40a98a8301a2034c06587511812133402484e30e9e302c186853f02ba0b4411a878517fa199c65681230d1e09a43d48c970ed6450423bc82308ed01263a6875306ca165c1bc8153150603c45e8823500911e163a6875306ca165c1bc81531506169406980d117fe010423088bb09651d7e3b4869110c21b2211ac36d06ca17cc17940498e9a1d4c1b2859706f2054c541813900ba0ddc1b9836d0092220c04e83d50f0a231c0278c350022005c8e38c17038621dc4c24049827204642d28373118a01243bd88570f02321a024c7530e9a02b42d4837706f2017405388c7027230d402480030eba1d7c3ec80f10232261406080d1049a099411a8c6e918b1d4c3a6837706e60db41b280110032005c8e3898501a603441a78bff008222ee2e286ab0b69220e02e85a90b3e0fd243cc3f30976027212bc669056a095a43bc02d15a11fb629f812782ba049a3efcbff0d2e01023e8c15f0a7e1f7a3e0c7510e9a174c14d87958cb21ada359c8510f81161e43287948ac71fb41ad453d840a2d5a21cc7510ea616a41bc8377015200e401b85ec86ab1d4c3a685a901260b321a9c7530ea2457a185c37706ca0f9a12ac7530e9a165c1bc83650032055c54188830d65037e3a9874d0b2e0de41b2839d00322fdc60c815700e62a0a048c5c30bcd01763a687510ea630243e8898505761334023874f18160dcc1b6809106aa0c34183830b14162dbc582812908f2017404e88c708720df400f802d15a2041c0be801b0c6d02463a687510ea630243e8898505761334023874f18161d0c1bc80df0b0e14fc29c853d14162ff404e8129017e018c02f8b6f160a231c334821504aa024454183530d990df60af80e901361e54432878286a7057c431876b0f061fb404b814106b509563a7874d0ea6302c3a88c09017e2dbc33489850b4a006400880e117b20df40178c2a81bf1d343a8875318121f444c282bb099a1d0c06f8019002e09543658691069d09563a687510ea630243e88985057613340af80470e9e302c3a185a50b2e0de41b9836510c21da43d387df141604a40a98a8301a603445ff804109620a7c22a823106a6095421bcbfd017e2dba1a7c7530e9a16942cb837306ca12dc153813f97fe035402040df8e9a1d443a98c090fa22614266815f008e1d0c2d485a50b3e165c1bc836502ae2a0c09f834f01a62ffc4418425096212dc5fb8657224e158c2308c0707de02741e084371a9231dc06f84bb00e6282c02e88c68ac71f443a7874d0ea6302c3a88c0917fa030c33381290ac50d3e3a687530b2e0d941bc815715061f444c2834f0d67034c5ff434f8e9a1d4c2cb836506f2055c541875118121f444c282bb099a1d0c2d28883096212dc22a86910d66198c24286c9069e2ff2359c5970b4a1d343a987d1130a0d941bc81571506220c25b86910962195c3a88c09057613340af80470e9e302c3a185a901a2010443b86b308d622ec049819f003a007c07488130f2619a443c48bb8e9e1d343a98c0b06ee0d945fb83d90be617c41058b5700ee321c63f870b191d220e3a9874d0b520de41bb83a3002a0e7c5fb80a917b2231c0178073183121e65b78769017e1e9c3ef8a0a90ef1d343a9859706ca0de40ab8a830e9e302c3a88c090b4a12c4230851b17fa199c2b1ccad0272321a09fc74d0ea6165c1b2837902ae2a0c3a78c0b0ea230242d485a50aba159c2b18c0717ee2ffc1d184b1084a118428d83c917fa04943338cad027e321a42bc74f0e9a1d4c60587511812199c3348bfd017a2dba426c1fb19e51f461bb837306da0d948e387530ea21f42415c04707e9208624c8bfe90270aec36480e910d21e6641c87988fd333940fb8d3a8fc734840fb8ce08fbf0c3409344378ea61d3421b842f17ed00fe2f2803f0bcd1e162d4837906ee0214053476d8eda1e123e9c5a50b2e0de41b983650ef600440ab47718ee220aa3e8c03d007617b23d6c7730f5a051a3dec69d0faa1e7643688568f37116c89f82388f1f341c1b983650546358c3c6c28900811e263dc912504711af60df81848c7334dc6a984971ac512ee3a9874f0e9a18e425d8c0a8aab1d443a785548aa716cc34343e99a0e358c1b9836507d102ee05588c681731d443a780bb01721a3a092c1250aa61d443a685a90b4a165c1bc837306ca0df435e83bd073e193432980190036) (ReplayFast.packedGroup 6 0x2eca3c3c74d00862d443718b248f0b1d443a680430efb19945ad477395b6183456c4771937e013c458476f98860764677476b8e9a2bf42d483bf0b3e0fcc3a98af515f62b6430786f88ed316a42cb85cf0baa108a3afc3e303b218423abc5a90b2e11ec214471598b207646ae46f998b20f8c6ae46ab95ce1b8458046118f9a073202ec3bf0b3e165c29383c507861a3c02e80958c261844024405d8ea602543068b1f13a21b9402e468f995213dc6b7467b99520b6c6b745db87fe171c63a453d916e230c03b88aa8a7301cc03a8a348a4702d422e44fb97c62f842ff8af688f716bc2d4859708f6173421244c9815a04e4262c07f0006447c3be447b8ea61d341bb8365059a18c42e7820482bb057415b80e888ef19ec2da40a78452029a229c61707864444422443b8ade1d021f8cb1322322d1a1d8d0d5039108be229822f01510e76220882486f311242a185ac86171d2c32043078e9e0b2434086da82a70c343894109860e1d1c10886090212054c18543538ee21ec2185c7470a7219d438a40ff8006459407f40938ca21214235404381261d4c3a8874f0e9a16a42d2837706e60d940088019002e0ef45ee8353040e2d742f287e30fd217141d582a700862e9a15cc1430325095e15c81a881db146c25740938e9e1d342cb836501da004c00a801f00921d440498bdd08761d4c3a185a906ee10e42f688c9007608744c4830b0c82182c215820d04ad0c2e3a7874d0ea2303415d84c9009210ec3a185a50b2e213c42988511072219c40186cb07621a4424f83f081db1d3c3a6809317ba0de42d485a50b2e0ddc1b9836501522324185801b01da055c4c48a85005e30640388353041a2d72185c74d0e9e16a41bb83790152232404987530ea2165c1b285ed06a610ac12b81990419095e3a7874d17f601245ae86110615024e3a985a904ae0e7423b85c301261d4c3a8837706ca0f9e1f385e686171d3c3a68bfb0ea62d7416680751905095e3a7874d17f6131412b847b11921d4c1bc85a50b2e0dcc1b280ed02ae262454280731832320c01682cd06162b52262c257009210cc3a6874f08f6232410e81610e860de42cb8365003e055c54280730c82026442984bb90721e1a23dc3790b520ddc88142578e9e1d3402487510b4a165c1bb83650c1618445ae820d0eae067c009801b13122e9c407825688ef16a42cb839d085510de10e843f012d0fc625b8c0284af12dc12b434f8c9a0c862e285b485f31d4c3a885a90b2e10a421285c3073a179212bc74f0e9a0354601425588de1a1a11ac8390f55085e32685b482a711d43f540df81be28244f880fb1351037e06f8a5901e62f2a09fc5c70b6904962e08c3e8247048c16d82d51a21048e65982d7192d037e07a80f1150102563a6809513a502ee16d81cc8173173431840958e9e1d345ae8b5106422c9202ec0f51965012604a80150e9a1d443a98c090092282c05d805d017226140af8095003e1d0c26688130d2216942cb837306ca004c15384b70fbd017604a80bb00ba0de43a687530b52165c1bb83650022004c0538c8702ae231c54180710a79025602e859f012a16a41fa40958e9a1d4c2d4837706f2017405588c7017616941b9812518560254568802d0ef6261205dc74d0ea60124505874f18161d4460486670cd210da04ac74d0ea616a41bb837900ba02ac46380950e9e302c3a88c0901762dbc334805d024a317404e8d6107ca349a04ac09d00ba1d4c3a68b0509764542024c05d0e9e1d343a98c0b0ea230242d4837906ee0dcc1b68365012a02ac8e388c7130a012404e804f182e00b4568812518ba19a45b780bb0976315205dc37706da472a024c5a900ba01242cf83f2812b1d343a9801f01762ff409189850e9e302c29f830d01be1d4460484cd0129048e06f80490e9e1d343a98c0b061a14fc0ae805d0ea230243a185a90b3e0ddc1b68857017a2dbc09187a90f561dac3b787e110fe095c38a816b03d621e206fc04900ba1d4c3a685a90b3e165c1bc836501de054c54180f101e62f4460385270a461bec37c8785130a215c8938c5d1a4e35341f883e1013902ee024874f0e9a1d4c605830d0a7e1d4460487430b3e165c1bc83650cce131405d80ef02a62a0c0798c070a4e148c36e84550e2221ec3b5847681771d343a88753181213143a78c0b0cce0124186853f02ba01743a185a90b3e048c3d487ab0ed61dbc411887f08f61c541f8809d024a0f9462e409582ba0aec0748217024501263a687510ea6302404a8bfd098a1d3c605866701760124077830d0a7e057408c87430246030c3d3803b0ed22b4443082b90d99025602487530e9a0254603851b00ba16a42d2859f0d1e122205dc7530e9a012407780bb0ea230241bb836506da0dcc8e389850576133404a8c070a36147c3a78c0b061a14fc0ae87430b4a165c09187a70ed2218436686cb0cc619a43488b6f0cc212cc120813e81771d343a9837706ca0db41b991c7130a16a41bc805d0156231c0248095180e146c2d28597046a037c0168ad104aa176c25880bb17fe034c54140df8e9a1d4c2d4837706f2017405588c70b4a305c06f804f01c20be211ac74d0ea60ddc1b2836d06e6471c4c285a906f2017405588c70b4a165c5ec802f04aa30942588821184102563a687530b2e0de41b280950ab215745fb8a83010e))))) (q (q (q (ReplayFast.packedGroup 6 0x20a6672849719d9209e1cb8825a1d21f0a411c405081234c240dcd3b092e3552405c4011a95200e3a9874f009230143708bc48fef0e5c30b87ad0ff11f86414883911151ec68b581948bb7176c1cb447b88f61fe23d6c859107d1ea689083c68f1b13cc653478780861da62fb80488ec316dc6ab475b99e60a146844757832a1c9e00187610f75190616c81208bb71fe4392847b90b220fc30c440b893e35aa1fccbf9167e183c5f942838ea61d341418b3880bb171402e435783aa073202ec5c900b907ce5c5869517d907be24c881480bb01740f785c70b5e1d342d8874f0dfe1bf427185c306ae0b440f982eb031e325467d8ce507f233a428c8ced016a125c22f881b10861f1c0e78095194d0fe61ff9161078e0a34405882d0f9216dc0e68cf703ae094c65b41f386ee0d9410387530b52165c1b9836d05420bb428f842303e601045c687e1161e44e46a7435785a233cc6b5818f029e0bac6aa8d09050e090c24b80191a7509561fb81ed059907ce401875b051233720f7c74d0b6216bc3a7805d0dfa138c37f82d106ee0dcc1b2820518d6322c0c7814f0a3e0bac63d8c770eae11ec1508c6f19060a1c12181f70bb61a4c5cf405d8b920172086c7fd072d03b6376886f08bd01762e385c506ca0dcc153837706ca170c10381ef01da01742d887530e9e1d342d2859704960d5c25b810d03e60fc46a082551ab202c424c8b4b168a2d2430686df229109562d8851b08d907ce2cb85a5096e16c43a8874f0e9a1ec43f4809503ee1c940218769093e0e5c5f78c010fee0f24436846d102e432433280b119ee095422d410d8b2e169425b80ef0ea61d3c3a18c111a7633cc6b583f1093e0a3c0f98041172e2e6c39386df172a146c0868d55148602c422f8147102e1ebc43688390fee1ed44298395218e064a1abc5a50b2e1eb46ba84b707e103b60f785c300ba0ddc1b9836501da17542e8820705420fe400c836506e60a846418c6b191631bc392835687f317442ea85af0b4a165c64787ad1aea10641f883d90a3612ca076c5c90b8a01742e181ef06da0d941778377040e1ea41fc837305421e340768d0f05ae190420540ed8b4a165c39283f101da1e1a3c6c36506e60a842e187b103ee1e323d4c7ad0b8a16942cb837306ca0a846ba83f1095e146c3d443f99ade17141b98365054235ac2d28597096e0fe23d2c0950ea61d345dd860f177d07be2e485c506ca0db417987a503dd208643687b50fd70654219c279049507be1bb83650b86081c1b682f300ba0efc1b982a102461fac0f786410f6210cc679878d99ba1c943c64815872e204e00187f710da1d523b4c049008602742fe828c8c830d941b982a10ea61d3c3a68b2516462c7c58686df163a0f2458b85fd0ed110ce1b2837305421d4c3a787b103ee34241438b7b16f217dc6ae41ef86ca0dcc150874d08161ec40f78cf30e4a02545df440b8ea61d443a68b19164a2c8458f8b0d0d2a18346b541ef86ca0dcc15087530e861ec40fb81ef1a120a1c0208b7916e61c9c2198641102a102a3f5ccff0f5a1faa407c86d1205200e147875a8fd732cc6ba8d1101661f8e1438d0280bb01742e485c50b86352c67481f706ee0d941038d4f0b8e1f862d2859706e60d9425b82a707e101762e2805c8fbf2c7c3708b548fa71d3c3a68b4316821b8436f91608f5b35bc0fb8cfe80bb172402e46978e4a18621f8c7510e9a0fc21fccd3b1a12127c16b828916e90a0e5f7860f17d5017602e85c30ea21d342d485a50b2e0ddc1b98365040e0a0c2e38423096e0a9c1fc87ad07e30fc434b86950d262c4234bc74d0ea20fc4020869716951eb61b98365054e165c2d284b70e9e1d3489c8b0f16862d0459c875b0dbe03743d28b3b021a28ca1fcc37306ca0a9c2cb85a5096e1d343d887e90fa61e941fc80950e4a127c5f743f981de1d4c3a78743182233cc0f781f3051e127c0208b9717362e2c39386df07f22e54320810d10921eb452147d38e9a0db41b282ef0fa607dc04a872519ba0b5c5df47d399e6342414382d7093e2dd23e6c86d10791ec66b581f719f50a0e3a8874d0b52165c6b78cff1aea07dc2e384231a8a0a0c59f8b430d2a1a4c3d5d14f0329176e3a685db16851ea62d885a50b2e12dc23647a58b620dcc1b282a704951e4e24583968ed333bc6b182871a0d1a3e37286e30085017602e86138b3e165c293836d06ca0bcc2e186131aa2352c1bb83650b92171410387931a9d184e2e387690b86167c2cb852706da0d94179874d0b520ddc21187a50c2617242e2820722722c7459287250d1d1e9e6ae83ff1a6d1e961b6836505e60ddc33d82db0b9217141038caf0f271c943c347698b86171c3a8874d0b5216942cb837706ca108c14185c90b8a081c6ba8b3f16861a4c25b8b3880bb0db41b282f30b8601742cf85970a4e354464f8d4b05b607dc04a8ce90ed2184a02ec5c30b3e165c293836d06ca0bcc2d4805d0f4a1ea43c980952256184a3c9c7530e9e35743478ae7178a17fc5e446138e9e1d345dc8bbf0dbe2ef202ec5c303da167c2cb852706da0d9417981d10f4a1ea40e687c9105a202c309805d08f21e4a309c613078e1a3c27b87a68c271d4c3a7874d07822f2c5e28bc90c2617f46ae47a98cf60b6c3d3c1f70b9232523d2c5c31ade07dc2e48cfe8f271d3c04e8bb70dbe) (ReplayFast.packedGroup 6 0x16dc74849038e461a7247fc01b078123f60038dec91f70b4441a412f8222059409785ac91e3063c3e448d1838e116a1e0c8f111a216ec2fd81f7078216e422988f9880a3a141ff88f780323dba1e0c8d111e216ec2fd81f707be126c30385f903961f0c3e490d30f9a454c30b882d07823bd422f80b7032a21847ae45fb8b723dda229c3c308a620342fd87038f96072a380c7030b661c0247ac1fb039523c62f785c30b7623be2dc85b70b6a193c7bc48ed851e0652474c129021d23962dc8e8491c707d40ca48e1a1ae072a46fc5b71ead236626986da91ab1f248a9882c91a316ec466c5b91e95232600780071b8910ce1688432918f19742f79188918b07d40e548bb8346060a45bc40122160f0a458c7630fb608e2174c2e305d11cde32785ef0e0e1c1439b871706f5220e22680a885d30ba41bd487b89c2031243cc2d1039921de1a1815690e311bc126868a90db138c41a486584d220ea431c0b71eb9218613c82aa8ef31de43e4485b863e1c8242cc1ed0395215e04780050c721ddc02d485185aa2072427c2d5109b08ec0e6824d03a2061a424c5ef0b9a24aa421c31103cd20f641b888a90771974175824890731a4c1ca480f901e056a41ac129022920ce11c878b01c520c61f183c2905b13cc86647e788020e5a397c69d08be1c8c271870682bb131c0ae41538e8e054a366c7490d991b2e3a486ca8e5b1d14396472b8e8a1cba364c7450e55190e3a486c88137058404d409782c2025a0afc74b0c8503a60af80e88e231d1c38847138e8e1c4a3d7c8390f5d000e3f380028fbb1f9c3ee47918fce1e423d1c82d0f451de641687788f43210c3d0477790b21dda3bac86d0ee9163e41d858e905f20d42c747f19066163a3f7c8310b1d1d96417858e86b71fc41ad47558fde0d6a001c7650005056e3aa8002828f056c0a3409982c202621cec56d073910ee3a6843a814f05a4053443782c210da248c74b09210d5602e835481c3135c0704107858a041a414c74f234d16261628588904702545fa40ab82d202aa052c169014902a60b480a8826b059409a415782c6055a325c7530c951c863a787208e831d343a046db8ea21b6a0a8c16302a105560b181548e7f1d3439f473d8e9a1cf239dc74d0e751c7e3a7871e8e371d3c38d47198e9e1c62117c169045d11e618e84788f7f21943df481d847a1f640e647f386b6163c4d687f28feb0d6c3fa87f2903708f40e787d994361f62405c46f09c6117231bc3c72322117a216c49709e24432213c0b722b1083e2168595084d08261048361041d06d6268805d0ea61d442f381b50c6d01062cb85a9085635ac641828300811f4e09c8a328f6b010404a83f08eff19442da47438e8633ca3aec0b708b507ce32d85b4808301043a8874d03e51d663ae80028e8734241438d6a8d2743a43ea467b99de184e2db8cf6895f0174878448f89ea117222cc4f508bd0ac613c848b0f5508368c08194831f20b43bf414f893e0e5a091c4f5219901063a8874d0246445c02041238d261a645c7405d8b92053c09185c700b9048e0c785b10b5e1d3c3a6836d06ca1bfc37e851d05d9017602e85c3107e165c2d4806f08560ddc1b28205031e16bc3a7874d06e60db4177812309260a0c5a18b4116321b842e28d750542123a091c36d06ca0bbc02e85c3107e165c2d4806f08560ddc10287530ea21d340918b19163e2c8459284590c1a1a54257414f8b8e063c02e806f0b6216bc3a7874d0b52165c2e1842b029e124c106851d0df908362cb85a900ba01bc215837706ca081441f82830b8a08346a787d31ae908362cb85a900ba01bc215837306ca1a44153848e829f01742e1883f0b2e16a4037842b06ee0d9410285b10e9e1d341b6814f05620bcc2e2824b04f211645a18b41163208343708d7488b3017441f8459032a1ed443687c30c2635142048d6e8c27184c33d82db08123272309c83f039d08363a7874d16862d0458c820d0dc233fc3d58d44829f01742e1883f031e16c42d7874f0e9a0a0c30986ff0dfa053c16884e322c233a2309c05d0b8620fc30946398eb2000a257c5c32235124e28d83d8891f2c3c3a8874d16861a5459f42b1831e16c42d7874f0e9a146437e42819086216a13dc84310e1063e2e3818e841b1d443a68b430d262cfa0c7c5c9031d07ce0f98bee831f17140c7805d00de1d443a687430b5216942cb837706e60d9425782a10b8610ac106883f07e2350467d8d0f1ab235ac2048b39161e2d0c59f848d092609ec14082b10d961b74431872d10ca221a0c7c5c5031d1166672840919e50a0e411880b1a75063e02e806f0b6216bc3a7874d0b5216942cb837706ca12bc22c8d4119f6356410285c3085635ac2048283091a0ac437f82eb031d0ac63a7805d03ea2d043a88b3f0e9a2d0c3a98b3d0e860db41b28d750dc21b7c58c916716760bcc08587c3139a21b43da913d0cca0ac42fb848e88b316942cb84af00ba01bc2d4837706ca08142e1842b107e0fc413c8459103620a489e87b510da1f0c0e58639107a094c40e840921c920763a9874f167a17fc5a0445987e209e42cb85a900ba01bc21585b10b5e1d4c3a8874f0e9a2ce45a28b4b16922d1c3068cf31a7635540ca84010f76352c41683d9103a138c22c846f0cce1a1c6b4483f83ea213241ec6390396075c6678497198d)) (q (ReplayFast.packedGroup 6 0x226096803f06ee0d941aa825503da081c0448d3d0b6607440e587c321a60db41bb81e300ba1d4c3a8874f0bce068c0be8689032219ea12ac12d06da0ddc01f81e303a2345c02e87530ea21d3c3a6839b07ce0a0c31985ef0b6609543fc840b0bce05f434490e4881701743a9875121b9095601f81d11a2e439c33881cd04aa0f0c3478a3087e31a24309428387ce345c1cd805d0ea61d443a7874d0b52165c21182830fd2179c2f281a307520fc41c987f921ce19c40e683c705a2138c347870119fd0fc60fb840a85071d4c3a7828316810f9e68b805d0ea61d443a683f7059a179c2f281a307520f9c67287e905150f9e1ff842887371d4c3a68d3707360fdc16687a687371d4c02e87510bca0ea4677874d095e0e4c14687f90c6617bc87386711412359a1aac12d007e074468b805d0ea61d442d4859706ee0d94102842506aa1dbc0e587c321d2434c2f385e503460ea41f38a0b13ba0a0c1c98d3685071c0c2fe8b3c825b0db41bb803f008313440f1403f807e134401f801b08720a0c02e87530ea21d342d285970bce066c0cc8041096e12c432b86b680830d542d48597084a1d443a686b914f21ed4020403f80ba1d4c3a8803f0736122c21c837706ca081414187530e9a16a42cf83730ed6005409680a9054e0be41f782cd00d21dbc1f886f887371c5402e87530ea200fe01f839a8edf276451c471588720ddc1b282050506345c02e87530ea21d342d4859f0ed6005405485e505f20e7c1f782cd00d22a1438a876f03ee2cd23b5c183037e10e400e475b851e0ae237ccd6303b2318221cc0190b5200442d2875300ba1d4421c428380ba1d4c3a885a90b4a0a0c00c801108730ef42f2442999e6102e20582b904f21d6c14787951ad5102e245812d08150f9e0c88cf28507345c3a9874d0b52167c1bb8283003604ac00a80a905f20fbc166877300d2320c41f86f915ad0a0e02e87530ea20ddc1b2828307ce0d52141c5a90b2e109468b837706ca10a41058c831aba0a0c21c876b14b601a2096c05d0ea21d341b983650d7204b435a4a898ca616d2543cbc901e2281a518ca311acd13ee3a9874f09f52a161bb837306da0d9454283e312360f7c542cd1f07c23152214c5a90b2e0ddc1b2842904161dca541c4f308b92a06094806a94f3358c0eb8cd89417010c3a9874f14162d02535c129018d299e02485fd0085299628d83d694c323c403f4a5f949e28f406a88e693e31e944f84a5d83c6019252dc3db19061c0c41f84d10b76335252cc70f0fe5291e2008a43a2120f0a3cac05d0ea21d343ca4a39907e320a518cd5107be34ba513c7251ad1282650482558ea61d340e58255078d288e14387aa943b45741e14a1b816e45524a9c1a312a51c0e38183c28c6301743a9874d06ee0d941038205083e18c250cc13900fd285e02e87530e9a105c3184a1189a2081a507d11107891f7e3a9874f0fbd27f63a788030c1e27f458e4a0d88ea1fba4fec60f13f9274e87d87c887f3274c3a987510e9a0fe2505c60d16a9282634781cc93fb1b845a749f9879214824f8cb190ea61d344f88b2493eb35643928d5a93e3183458f49dd880a0ffc63a49d983f607dc63547738ea61d343b94889828a22224e9c0950ea61d443a68b530c1a2d6a3b9c9d30ee62b7a4e9c0950ea61d3457d860f15f90d6616b881c82c3058441787f10eda161c04c835901d1274609a8319018926fe18e81e69377135c26783a6936f196c28e846a936b204c1c949b3875217a23f1c0b30fc526b6124824705a209e486c49ab8d821a6a4d4c3ff078524be49787f8931307dc4c3c3ff08a526160c18983830a0744126892c8fc70b543f149818af2108a4bfc40503f6114a4b0c0b712c125f638884750e61244e13c891292f71eb433890e7080a07ec30081ca92f3458c0e649778a3a024a4bac48b12e7147448a4971851202bc11e48bb83a222ea4b7c7590f4204024b6c275030925ae18b821f06f525a638386ff0a8a24c24b3cc5318a20dea4b2cca319420dea4b1d16303952586143823892bf16842d5816502d20fbc033495d87c60f7c720495982ce16840b285a712af122406149558456192a4a9c24d0309254614087b8929f09e40c9494d83a2060a4a5c0b109360a3c0724949892e0e524a3c5b9128716dc82b4445888a1caa47cc1d110f106f60de826b030909b60de826d0309029e22680a680b7076402d484f8166213a1e0c3c10b7616e44a088f908a525060fb81fb1e96005c74247038e062032300c3c30c02185a303c0091b59114e22985f90c0e185c0e587cb108d24fe6cf82d51b8524f60048638927744943ac4939815a000a499c7070dfa0c54390493186361c82161c2c30db524be87381cc925b07343ecc7d904750f062dd85b9078224947bb43c1878216ec2db8f9d0c9e3e6c154c5c322ed0a96154835f054924a62f785c31255249e05982d515b924962f7865b21bd2486241846a923f138c24589148a1f140c28785ac922f3f1c0fa8ebc922b196c23643c18b720f02477c09f00c90f06477849b0b760f0400b801b1d0a22dc7b748ff8b6e3de2477c49b0b760f041ef88ff1ede23bc1ff80171d0a17e40fd87f691df16ec1ef83c11eee17244774913849a08e2488c01b1edd23be2f788ee921f0ffc8bc90d092170bac41a4909878e241e8c8845c920b) (q (ReplayFast.packedGroup 6 0xf1a38ac28110811c0e15f867a8df30d0c2bb81568d1f101433ec3c7233201fa33dc2270622010a336c1af0b9217aa321c16502ce41fa318c2ef021d18ae32f84688c3f15dc0a8461381ca0e5c304c7910ffd181626786038ae601222ebc5cb0e661ad22d6c6f70495169628c83d68b3f19741244597850a02bc2c6c727032515562f983d68a1f133c23084b289a316142c5858d0dc20cac4be42b5856a19a432143f9863e1c7a1f4c3e9009e016445943e99382014445043cb86f6175c2da437b8c3e192a1bcc64b0e3e175c2f7837792561c821b9c1d900b61de40e5436d8cfa0c6c2da85ef0e3d0d9632a917a86ab16742cd8591002e006c25b84b10cae0bdc17a85470a9a11aa17bc5430a9211aa17ac06b00ce08a405441338b3604cc24182e9818e030c163877a850717c41f683d4807f00fc4b54253807e1cda097c03f025d06d601f850e812b00fc174405d807e0de2024c03f0b59010e01f837a80830bd41ae82f6807f010401f864f0506010401f864f1ac216f468f403f808600fc02085f30e9e1d341b683650dfa1bfc28f82ec808700fc02085f300ba1f12020c03f012a16cc3a9874d00ba01043198631142e06d2020c09504a6194c3268041008601242fb878e85f3138c1fb83d884a70104021804904a617dc6b042538b2e010402182f906ee0d94385825306aa01043c242538082010c2cb870b04a50be63048d5c8083165c04a87530e9e0ddc1b683650082193432c82ef05f20fa46838d6105ae0dcc5e7860f16460d562df8355040d0dce1f48597012a010432c8d0705ae0dcc05b864d1ac20be41b6836505de1d4c3a883770dbe455c5e6860f07962c821f4c0950082193414142f9812a010432690e2808301048838d5c8083165c04a803f0ea60db41b287251ac60fa46b8865305de134416b82f90dbe17dc40180410f4a0f243018bb48083165c17c87251ac618141bb83650b2e1c946b1809507d235c432984d105ae0be42fb836d05de1694103875300822ba217cc597012a1c941f48d710ca6134416b836d06ca0bbc6b187530e9e0ddc17c43e98b2e1c948a342f9979e183c17c820716450dce04a859707d20fe432886570aaa0dcc6ae87251ac515565138d7086e70fa404a83f90cae165c32f84d105ae1c2c1b944d18aaa34221b9c36d06ca02541fc865f05de195c1f487530e9e0ddc1b98bcf0b3e134410382a116462dec30787428b3f0db41b2809507f2197c17783e90cae165c3a7837703c62bac0eb8a790e4a33521fcc3e9012a354c2cf83f887d302542cb804307d2193432b8d570e16354a1f4c04300920fa42fb8d5287d3010c04a85970ea21d341b9836d06ca194432f82ef0f0e341c6b083e905ae13445e982770cd22d92304c70b1ad1167e32687608aab1c9468743f993ea35521f3ca8714fd0e6e07989ee812b00fc02e8095051b17c42da42538b3e0a3204ac3e704a602546ae837706ca0e6c10383f90cf619942aa8d608bf322ec0e443e784a602546ae859706ee0db41b28d0705de0b5c4f883cb840e005c1054253812a35742cb836d06ca094c68382ef05ae0f2c1f3859f83f6005c63f43e787ee0f9a1f8c3f116450f9e04a859705ae01743a8874d039e1f0c3e686971ac61adc13c83e687e32c9436f8b1c8797357401f805d0e9e1d341bb8365040e0a345928b230dbe16d41e789fc84a70fdc04a8d5d0b2e00fc02e87510e9e1d342da83cf0796094c6b0859f09a232e414681cb0f861f341f88b4f16b21a5c347866d1ac62c8c87b8b0a8b3f0f2c0e8911c87e300fc3a8874d19720a343be85970ea21b7c3328b4c879718ac04ac05d012a16d2196c32d03c5025604a803f0be2441a04ec8890615025602e85b50b2e025404e86df0ed10276305803f0ea61d3c1bb8365013a0fc4103867b16aa0f2c2fc8b3687e30be40218597012a1a3c01f87530e9e0db41b287c105de2f3c3068bbd079617e45db42f98b2e010c39284d10c1102762cb80430e4a025434787530e9e0db41b281f70c1e07ec5e782ef013a1f0400b8c8a813b01743a8874f0e9a33ec35b823f07e10256305803f00ba1d4c3a8874f0e9a0ddc1b2859f0b6a025404e86b70f8209e410382f904a6184c33d83cf169e183c602467b9046282a309c5970e161b8467b81f7032a1edc873860503910be6305837706ca167c04e87c1040e1d4402e874d0d6e09e42cb85b5012a0db40f182f90ee6075c65b81f7032a282c37090ee813b165c2cf805d0b6a0254392809d0c1316ec66c409d8b2e0254392825321f90256305803f0e9a0ddc1b683650092010c04e85ff07960f345f88b03012a078c5088b508b530f2c2da459f8b3e16e43c385970e4a34aa2cfc75100ba1d3435b836506e6167c14f45a58fbe01222cfc01b03690be601f83cb079e0be22cbcd670b7234ba27dc1d903950d362b48337069912be19b872a850716e4141449d8a3a044221ccae5138603c45144429931a28ac07a8a24881701cc038870287cf02bc40d439b893a0d562688cd2813b299c04e42f98ea61d3c17c8af7160217f457f42f983a21d4c3a790e109f50a0e2db8d26825b13e487381cd0c121baa095c2db039d022624f875a807f1d4c3a6812d011204ac00c803f0ede0be4166403f825a00fc67785b919c109560578285047100fe01f81d103961f0c869805d21d5) (ReplayFast.packedGroup 6 0x192c2f0860b0c4e18945318a6f01be1dbc21e85650e3e1cac332883c8b0f085407882fd02d2058c45682ff097e05642b18587065a298c33385e314f919a63888a7e8ccf08540788163097e05a4456815905fa0bfc2b18587065a298c2f08a7b0fea2204435836b0b42199c39086630d99199e10a82ff01e205840b1816506d60dd43328a7f02a61c4433485ff14764714214432d805e03a217ec1630e961d2453d85df14f908560b2836b0b42059c10a8a070e420bf4064c6810cfe0322194c02d0432228407442fd82ca085450384bf140a0aec2668165140a1d242d0836b0e3e1c84327866302c626841948169114a05642d5837512521b34325886b140608743fa82fd05f627144ea83e70e0e16bc19643e78b320d8c377834f151508560b1816513420ca40b488a5097e16ac384830107ce281415d84cd0d921c043338215042608744e289cf140618944aa46678e121c0426682bb0e8e05942d3859902b216841b187f510d61b2c36686910cc6199c3a08a010bde1c1432d84888d9305940b181610b320d8c6b286c90e7a037c0b18165134215a43a38169114a056442f8a03043a10fc3fa87f310d61c34366485f82c605944d085690e8e05a445281590b560dd4325860b0e56221c445888d10221fd436682130e1a273c41b8627086a27fa364c74702ca05a4452816102c605642d586910d96217c43588850fea0854109821d138a273c50189550c4a182c36480de87cf1c2425f83e70e0205840b28169114a058c4d086e3186200bc01689f70bc626e2371c01102723232277c045005a30c21f3c7090b4e16641b8836307ce1d0439e86db0bde193c38243e782c605944d084bf0d4a03444ed41618b320d8c36e81610e7a0f9c35286a309de0b6c0b18a51178603745bb44ef8dba16841b5871f02c6059c27786df0dc603cc52f46e382c605944ca86e181a2275a277c16302ca1b821f3c1610b420dac36e871f02c605941f384ef0dc303ec07a86e3134d13be36e859906c61cf4348873f02d205943aa84ef0dc203cc44f843f086a27ac31189e289df13bc36f485582d2058c454821d14a51d560b1816514aa03cc4f6439b82c605941cd46e182d2058c454843f086a294c3118a4c8dbf058c0b2816711a603cc47344ef89de139c355c15907e10f9e36e859906c6058439e86910e7e16841b5871f05b60f9a332c0f10a7e29fa25fc16302ca059c47980f111b50fc63a482bb099a12fa1f3c60b02d2058c0ac816502ce294445e8bc913d2256c5e387470a7e0aec26686cb10ce21a40a284b9178a188c5dc8567086a20da0b0c5a106d61b7438f816902c605942d5816701be1d141f386df14a222f45e489e912b615a429f86e10cca085410e821904261aac5e28ab707e225542ef85e10c4e2f1c5d68bb9099a00bc21e807302c119960b289e90b420dac36e871f179214fc186816314a215a419b816712b605a445e874502b21d543fa886b10aa2f143328bc70bba2eb421e84cb0fe519962d0836b0dba1c7c5e4816712b6133433286cc90ab05643fa885502d212e445e475582c629442b4816712b605a445e874502b20adc15d8ab7178e177c5e2843f0bc60c2c5d68853099620da370c5a106d61b7438f816302ca037c1f386df13d22f241868a51066e05a445e87450b560dd4305864b178a183c10e843f07e2059c4ad8169117a058c528815906ea0d8c103820b00de03445bb8197156e00b415b809981321db43aa43e782c6059437286e107cd1b7e0b181650dbe0e6e1cd8a56952b173c32c917695270af41534a9185be0922547c56b09612a362a3813495171cf44948740815708a40554a8589b6122253cc0b703b5298620283c714ba2014010913500f919f620281fd0cf91b1e53081ce88b3116427a86c694cf0f5c22083d894bb10143d4457d8afa1cf252dc4930a3628e62d9846c9463092415e824a926717cc49947038672061c38181848c0b110432d82f70cb62454302846a945717c41ec486f88ba21bc3754a27835e17a2512c16902ca019a0e2c7330389285e2de8c84942305a40b1837506c6022c00b8206941b05a40b2836b06ea2972121c49b0485282e2de85b91abd282669285b71a3927f668585bd1a0127d669285bf197927c60b2816306d60d8c31849dd89320a1412149d98752068c2f549c38b8216e466849c1993225f62dc8ca492d7170466449098d9e1a22459c5cb0cae16d2450c5870ac522262b48337028d21061868710907f170464848238d9e17aa401c653048d1fa649d823c8fbf09940c241e9875602220f2c1e506d207a23e0c40110291ed615e81848973087421f830a896b12e42c984b48df315f40ab41558cbe05548cd824a82ab197c1a186f902aa15c4236448f816a123a3d3c1dd03be010a358c3450aea1ac43a047a58be2107c1ea422f8932116a052c1af0b92004c11780a508a217a23cac1af0b92004c0c1822f03ba17a43c8c45101511e3e03e84950ff20e4a3c2c7850f1e101420490148f1f408420090188f0f151438f47859d6a3ab41ff8eae8efb06bc16481848ef316441fa47738ade1bdc39e476f8e021c1c32787208ed713c44844769941a1c423b0c187058a060a0ddc1bb03091d6e26784b68ea7060c18b81848ea306bc0c1474f89e2117a3a6c5790e7d18de27886368e87146448a4737880a)))) (q (q (ReplayFast.packedGroup 6 0x58c078809902ca046c0ae80c90aae156c527825701bd065e0b180f102c205941b585a10e8a1d1c60980df0cce295a0aec16301e2059404c86df0982132c5278a4904ae037c09d85dd10aa058c529811b02d222a41ba83630bc6285401682b701361e0c25d87bf10a6069c18581890c16183c1038a2e8277058c0b488a902ca26542d585a1008e013c1fa8a4a8237058c0b488a9087e10f452985dd1491032604c816302ca03c44ca853502d222a436f8159106e1fbc2c7887f22260cc40648a530bbe177450a8a49056e0cb2064c09902c6059407889950a6a1b7c0b0836b0b56168406486630e420e6c0a985fd149620ac3e840f382c605944ca830d01e6011c3f640f38b5616841fa40c982c605944ca836b0b42059c4208a5701921c82078c09902ca0dac2d0816702761c8407880c90ea903c60b2809901e6046c2ae816301e2037c3a285a106d604ec39086630e3e1dbc2f986df057613340b48165113e27ac21f81590b5616843668869106e14c41f789e0827705a40b2809901e6227c08d89eb087e08740b180f101be1d1409d855d0dbe05840ac839b0e0214cc6b2815d0eaa0aec26687f3106e1c3c43486cc82bb05a40b2889f0dc630c4017802d13be178c4d8409d813a1caa08dc16302ca03c406f8745027605a404c80f3113e157436f81610b560dd40b3864b0c160474395839b0e02221c445888d0a663594408811b0eaa177c2ee84ef1361046e0b48165113e056415d84cd0d9a20dc38784350fea278c1098627138d03c609d816902ca0264079889f0aba05842d3837102c605642d5837501e227ac32585870c42188c30d811d138e278c045811b0736084c038843518fa32343a387331252322436d8c850eaa1b0c3628a5881e3059404c80f30dbe05740cb860b02d20594079889f087e08743a5855d0dbe056426680f102ca14cc08e89ee82bb026407981650b320d8c3a0873f0d2205743aa81a90a6627bc377811b0d5a1abc4f380dd13ad06a604c86df02d20594079889f087e1574355415d82ca03cc0ae86de832f1d540aec2a10dc1046e0b2836b0b4214cc29789ef13ca11dc39040f1906e214c185409982c6059404c8a5102362f1407883370666037c2c38b1c81e3059404c89e902c629442d5837502362f14325811d150e0c3429f860b02ce256c0788bc7099a0aec0ae8169117a05840ac819701be15a4395888b111a20dc3fa843504262ee43138b1c832f16ac1ba864b02d222f40b18a5102b2161c3118b1d1772084c2b384350fe504f62b484ae823b0dac2d0871f12521c8208dc1670132256c0788bc7099a0aec0ae816513d205a445e816314a205641b585a106ea087421f8197150e1c7c390813d023a0c14184811b16c62b9c1be802d238a2ada09ec16314a2059419b83e701bd047609e843f043a1fcc1ad811d097604e421b4197827a0c3429f843f043a133415d813b0fe503c60ae809902ce256c0b289e902d222f40b18a5102c2169c1b8815906d6168417e80f1056e0abc1598ab716ee2d8c2ef82a1178a037c21f8569032e1c8436d85e3150e1a445d6853f09960d320cbc16712b605944f4816314a2056433186830d022f04543853b098e1da20aec09902c629440b0816506d616ac2d083750e961d143a38c13178a037c54386ef0c9618841bb40f181320bfc17e80f102ce256c0b289e902d222f40b18a5102c205641b585a106ea0d6c398856309761e6410a84750f7e2eb410c8ab7005a05745e081970e422a1c2ee853f02a606a45e2816b087e17fc04d8ae7008e07aa10cc09905fe0bf4078821885ff058c5288165066e0cbc06f82a116ed0bf60b2809913d2058c528836b0b420c141868b630aca2a1a10cc16712b605a445e815906b608542f18bac842b1e64265832c832f198c33f8a870a7e1c42078c169117a086410e8ab70bbe2f1204cc16102d2058c0ac8165097e085407882ff115a02642c0858b0b0a131c26084cb099a29d453b8a6314fa065c12b80df05fa0c1c3fa8219043a28842f08a7a860f058c15b85e314410bf62d3837102c62234440872d0d221b6c331867f0cd1095e2d3859906e20d8c3518a8b0db5065e0b18165064a0cac52282a101bd02660b1821501e205a445682ff097e05640b28197144200b410c82b705fa037c04c8a7b0e9610fc1838325148a0a8453e837d056e0864016816302ca0dac1ba8047009a10a407481eb0f2e05ac3598256860f0adc194409982d2058c45681590b560dd432586230b0e29bc0458a35086a14e41938c0f01310bf625f82b702d2058c07888ad05fe05643a2832b0651065e0b1821501e205a445684bf02c205640b2836b0b420bf40cb8351055e0aec1598a4514fa28ec2ef8a7b087e0a8406f83070d221a9c53b85610e5a222c41b86650acb1a04390430782c6059407882a101be05a4456843f05fe169c0ac83070586199453f87010cc635cc388887d10fe051441b872909710a862d3859906c61a9454582c2832f0854078816302c205942b28327064a0cac51a8a4501be065c2c38a7b0d9229fc38686290e9216641b883630e7a0a8432e87048e931ccc2fbc5f71ac91c361ba8363040d1b261b585a10e3e199e1f387208b0f16ac1ba86250c95159610a80f105fa05a40b188ad02c205640b2836b0b5616841ba85870426087451a8a7b06f6) (ReplayFast.packedGroup 6 0x7162f781c4856715ac28742af843e0dea150c5f30b49095e32a9174846b19542eb4145867e051210cc34b0af908561a586f884270cfc3b942078a9e0fe20f5c65f049506a632f8248834f138c245846c832f0c7c2a5871e82c310240fe87aa82bf0d841b7829e82bb14ac2c8852882b3127c1ca4153802a0e720a2c6f7027715bc39f411d89e629e208dc5cb042d044e32b84ad08d903d620f8a2a81e70dd41b182050b9e082a078c14502bd03a6392869c81bf194c134824881931c2c45f409d815e1d8a04dc1bf030500b6016816302ca044c4e040998d9e179204bc6cf0bcd00be24b8a22805b05a40b1816502c2026404b80fb01ea226401789a3043a10fc064802d0c16026c06f832b0139026e016860b0192059404c809701f605a40b180f5113200bc4d1843f0e9605641b585a101e6170c25c8853106e14cc29789a7133a1c7c39086ef08ed00b62cc836301d216bc016809b069e1d0204dc02d0cc603a42d780c902ca026404b80fb02d2058c07a8899005e268c21f821d0e96059c465816102b20dac2d080df0ede0cac38f89a70a660c04388887f110217242e388370fea33f46a184c109960adc15782b8805b03a406481650132025c07d816902c603d444c802f134610fc10e874b02ce232c0b085a706e20dac2d08721005a269c06f853306020cac04d84cd0b8a1b6c4d240e98192059404c809701f605a40b180f5113200bc4d1843f043a1d2c0b388cb02c2169c1b8836b0b5616840748721134e14cc180802d01be1c041958d651ada17f430689991336026c26084cd133e269436d869f0b520fba04dc16302ce059446585a702b21d943f98885055e0aec3968993134a1a44161402d82ca026404b80fb02c603d407889910b420dac39089a7060214cc0648169113200bc4d1843f043a1d2c0b388cb02c216640ac85ab06ea0d8c3a0873f01e6195438287ef105e17cc23a876d0e2617f42ff899908520fcc0f1804702fa026c016898a81e3025c0b1809901f603d40b285a106d61c844d383010a6603240b48899005e268c21f821d0e96059c465859902b20d8c15980f10e821a4407987f10fe6204419282b513260a844d240f382ca058c0b388cb098213344cf8257134903c604c809701f6058c0b280f50b420dac39089a7005e268c0b087010bed03a606481650132025c07d816902c603d444c802f134610fc10e874b02ce232c0b081590cc603a44d3853306021c4443f8837098e1304266899d133e269434182571322037c15984d081d3198c06481650132025c07d816902c603d444c802f134610fc3a581671196056407486810d0a26944ce82bb099a14bc31f40e98b420dac38f80c902ca026404b80fb02d2058c07a8899005e268c10e874b02ce232c0b081590b560dd41b1899105f60acc07480df0ede0cac2f9835b0fea12ec446872b0c1e263c105806f086e011c1f981e71332014421440e98b420dac38f864f0dde16d2064c099012e03ec0b2816301ea16641b185570ab613b42758559133e037c4cd815302ca026404b80f501f6058c2ac899b0ab6037c1b585a10c5a032418082fb134e26441b687208193025c04c80fb01ea058c0b2855b01be15644cd862f131e0c9c30581671196155c4cf8257134a0aec0b48899005e268c21f821d02b243e2017c099012e03d407d816302ca16ac1ba864b005e156c2ac80df0c46266a017c099012e03ec07a80f10192058c0b285ab06ea192c08e89a7060214cc3a381691132059c46581610b4e0dc40ac88370b1e21fc19887110cc603cc4cb802f01d226942ef86db008a30c4399870081d3058c0b3816511960aec07440f381e2058c0b281691132059c46585dd0bc226944c582bb005a03a2078c16302ce059446584cb099a265c2ee89a48193025c0b1809901f603d40b285ab06ea192c08e89a706021d1c30581691132059c465816102b2160c21a843d1336265c08d86270bba037c4c789a50656084c15d8444812f02640b0816902c605640b2836b0b5616841ba86df01e22654454819701921d5415d80970b0610fc21a843d14a62934524864b0236189c1bc860b01be28bc1cd833504260c34222409781321b7c0648755099a0aec0cb816302ca03c44ca853502d222a40ac809701be156c2c7833101e60cb40ae8a49005a178450a40f381321b7c0648755099a05640b1816501e2265429a8197012e037c2ad883710a621a415d81691152294c36685b70921025e04c86df01921d540b1816501e2265429a859902b20d8c07980970e821a441f84097832e026436f80c90eaa13340b1816501e2265429a815901e6163c2968169115206a452681a70b0e28bc10980750276025a0d3c16301e2182c0cb80990dbe03243aa84cd02ca265429a815901e620dc42981a68353182c0cb80990dbe03243aa84cd02c6059407889950a6a0564079883710a6046c0d3ca5310aa0c2a0aec33101d1054e3a0873f0d5a1aa40a985f30b69054e2cc85ab084612b46a340f381e2058c04c8559149a046c2ab8a4f0dbe03243aa84cd057605a4454859906d616ac2d0836301e61d0439f86910d521b2c434821514920e644c085f3069e1c8438240f381e2058c529809902ca265429a816911520584305811d09720e6c429884b046a11d40a985fd01e6292a08dc5ab06ea188c32540c9832e)) (q (ReplayFast.packedGroup 6 0x22fe36782348e13105c05b845d09c628aa374d0011c2a002442943658d9e193416c84f50b8a02dc247830b1032207c12684f90fba22fc11e870904f20d94374498f80123702307c2d909ea02dc30744eb8c9a1c3c454824d0e1208ec27586ea93170e3440a46178c2e21624c0c28711c5256e1c6838512b525863ff83831291256e22d8ba30729216687490d3072621640c846458be619122a5c5f30a95253614788e28e530b5439449098b8a47021f8c49707e2116c40b881f21a61f7448489608d831a6c1d486c10bd5252e0df896c927b0a1411c823d12130934119914d03090fc624b83f115b917e61d8824d04761f543eb90d321ce17e40c843b1830a061c0d181d107620642473cf590d7a37423a3c44b11cd1b9e3a287470dcd241e27883ff084523ce2f588e7845a192a180c3010afb0e341c2857c86030c041c1858e91b709d435e8dfc91a716e47fd48cb8b72421a08dc5f1023522fe3268908917b16e47fb48bb903a06fc4a648ad84ea1fb2361c46f0d8522a632686cf0d0d22964298fda914316e480b46c3a24a09ec11d86c30dd5227e3b68ecc84870a24121488d8512126c3b948878be2192a093d113024d220e27a84f320f121fe2dc887e910316f42e08f6890ff16f4816487d89e60f1a37cc0090df121ae2ba873a90d3126c468486783da04aa42fc4eb0dd921660d189b290ab07d476c485385aa1f42427c5b91f4d212e0048dbe908316e47a9483d89360a243ac8a7922d2449407280fb12e120de2e085b90b7a3e92417c5bd1f5d20a60fd812a8c2f18f430b48138e4e44f2408d0d322791fde09c81fd14591da62f9892a8ebb126c3ae82850ed11fd62dc8fe28fe30f8472347ef8b7a3ec23f6c1af03091fa60048762820b04e4082435189e6241c1a847bd85aa1fa43558dcb0f7a3fea3f4c2d521761ef470547d1850a1fa23dfc2d90f7b13d4313c93d0eb229e413f91250c4d1ed60fd81ce8c0b0a14302479f85ae1fa2302c2d70c091e6627882d722c11e5e2de90a88f2b16f4771430d85ae1aa2178c3630b420dac178830c8f2713cc7f5478383ee19a239fc5750e7d07ce2f781f28ee704e43aac7550eb11dbe27a82d90edb04e431187588c07180c35a4769902e207c86987dd03261d964a989608eaf00343b14755a2d203923a6c5490a9a0bd23a4c5f307b11b8e3e486e28e5716742ca84490a4a0f4a394c49b07e225c2389c64d0e1d1be60fb87630f761f2437c47118be64702387c6cf0d150a2e13a828b0afd1b2e40c86cb103d0a2e0c281d103460a2a386c1f70df3072c45d81908def1b3c35a46ef8cba45da371c7db109d1b8627b83c4832f1b3c0c3868b032e1a2236fc5f30f891b3614781928a9f153c1fa462d8be618b2365d0e70fba213a361c7090d851b264d5868a8d8b17cc0f946c3849a1a32359c2d5050a436a357c2850ead1ab620286668d57458c86746a9a2c6459a352c2d104791a7e14288b08d0b07f403f46818916039233fc13905aa1b1a334c1d70395199e0fd84c8836b01240da848108c915962b2823c8ccb074442c46458a3e0f5a29cc7630a7118fe18f86fe8c5f075c314462d88ea144c28384908c5307ec4b14627820a037411e46238f420412310c2d5219d11d61ec847507ad0d061a082048c1f04e43cf460d850a44f2302c1f71a05180e35d83450e9917fe14480e88bfb13cc87f45f7880244322f1d0e90999178624587e68baf164c0ab45a985ae073a2d2c0dd0209163e40984be8b1711cc5414587801e00347184561827215822c2c3f70f25160e39987068a5b14b435f458188e608ba2bec4bf174608ba29fc09d05aa14fa2b3c7890325159608287a30fb5158e20481fd0991158624f80e48aaf10240fd81390d8d152e28f83d88a7f1f240e6453b88fa119229cc7c9118914d60fd853388121fda298cf3305aa404a296c7230c3114ae8b6894a8a5343d422d452385aa073217cc7ff103e0be215cc2870571143e24c918b097d13be1d5839289db0a243de44eb8fba21d2263c3db098d071e27981c689a320a438244cd89320e5a265c1f712c5131e0e88069811a01a2260c49921ea08ba25fc499072912ee8a982f88973125c1cb44af8252030a248c325009210341ea4319802a0c6223bc3d907aa15ac2a1852488eb1054192406b80ca220c0354459862e078a222c2c709aa1dea21bc16502d2019221ac11902050f2e18781ea86330c6418b83cb06d20c6418b80a900c910a6058842389324522207c1b303410fe614d81a087e71c2c37543f1a27e116a1f3c3ef05e90f2e035844d00c90c961f5832487370f645338602873315c40a8435580260d521bec34702ad0dee0b3816501810de6252804886ef191422485ec86db151438c43658e461ada1adc4f30a450d4627983c4845f02c4117434d8536091a17cd0cd05f20e5a1a5c2db219d09562a0854907ad09461288254866b103c1f583d486630e5c17c845e865f1464150860507b10cb627182b4865713cc89143298916095a193c2d5127644a2192c3ed00910c36292802c86170b6427a8a1a8613146415083ed12650c1e3bd8ccb060b13541d3430181620bfe24c88d0838f071c22e42fd83ee26b217dc22507950afe05a8458814b1e540524253805a094a15dc2bf0f690ade2f783648133171404c40978b8a025a15ac65f08d9) (q (ReplayFast.packedGroup 6 0x125c15c49d58ca609224e7c5b9213907fe2a0856f009106c60ff81b1034104160568104937b26f47828efb09e23be24ded19709ee13d47c649b9893612647c447938f263fcc78784f71fc11e4e3c984f509e23c323c9c7931e2926ce32f846a932709544c949b18cb20a6c2e986be935b07ac54981a8934f20144d2c7cd0d2d268e77e870b1e0126862e1863a933f043c4cec3430495265e32f82468c4b154409a44478ca6099c12387030491067e328846a83331b3c32685d3002e067c0cc86b7012e18941a4822504150abe0d785c90ea20abc0d0408580ce111c04282f4932b16c42d783d708d611b42a48993899e0e6a4c8c541099e15ac024487b90f61a2a489c3e107892236177833d022121c6094811090a307d40fd8fee8ebb13d43b646e9837e1f7a1dbc0b10dd20edc2f885f30eba15f4438860511951d7600482850032005448943b7876e264442886e90afa16f42dc838d0eba22324c8c8510dd20024142811d0162105c00c83d9002a244c424851f0b7a369a489c8db03ea340c16b85b91c21236e2dc8d9490a30edc374800f0012236c2be85bd0b722142473c5b91ccd236e142801511b607dc0ca87b721ce072c2de85b903a215fc70648db8b72382a45dc13700fd0ede374857d0dd2003c1dc86e9001e00241db418d831a07440d18180911b42142e5821721051ba637480b1111922960438116913f299c2a883f4911b165c4a9869e910704a403548718b724202374c6e9060302c4180472b8ffe207c19841b58cb606d2193c0b3064d0d4605a83508887110c395458b816a162a17fc0b705fd0bee22782fa8633006418c432f8be60cba184c65b06111d2e32b834c866b17c419a46e98b821ba405b80190b721abc0fa8e8c8c2b1d2c3a2861489230b4408b44758922145423a430589be0c1241ec6e9076f00542fe405d876e01723dfc2c704ed1ef603f84e30e530b44387c137022d1c260fa86ae892311d428484908dd317041dc46278a3e20d22fec5b91b7113ae2dc8eca877316e47c1431f83ea206a185c2d5024307d40904243844e0c7c0f3411d816e0c0412185bd0b72170405b811d00120e341c58351061600546ff430b934a41d208ec11d0036090c2dc84eb20e1047618580b7023a0ee441e862689d702dc0e3838706550ee608e8243136217f208ec30b048616e405b84eb023a214c7f1411d93461ba4367864d0b8a090c2e080b71226047438483b910a6374a1dcc1bf077217aa384c8531eb51ba605b872889d70c2c12185c1016e13ac37489a313223f4a374c9a31efd13ae05b8995110613ac83c430b8616006c307c5bd06cb16e4841430b848616f418589b113650c2e12185bd06160d944d0899286cb090c2de85b9133e4262185c5bd016e2292121c0b706021ba42de85c10616090c004838d002e0d944e2801b11b6183c6c84365803637e2121c6e900361ba438489c506ca02dc00b8243211e22347674243816e13d416c8243113d1c2637483650b7a006c05b883d21150d9605b83010b8a1ba438885bd0b720c2c3848009071a005c38783651c211c3e6cc860f1c291c262e286e90e22006c2dc80b7134e1efc84346e9816e0c0418585bd0b721704374870f00120e347068db9134a171c38489ad0eba239a387c6e90b7a1c3c43889b10c4d1ba618585bd0b7217143748009071a38341b287111c211ba62e2830b0b7202dc3748711069e17c43de472989ea13aa374c5c5061616f405b88a50e221ba427a899c8617004c185470f816e26c4387430b8616170400f8997071a005405b87291175265e185801510e302dc4d889bc90a32694841430b802617042dc85c50b7a02dc438838d132e06fc0c28711030609340e8830b137221424e3c44f12a92146800828510a1265e2e085b9002a3e0a438c5c5016e08c4438848b002a229432686cf0d761ad41a2829f057a06ec7c148718b8a007c43881bf0306265c4dcc6cf069e025c2f5844f0456221a4cbc0b7132e2292438c01f016e26e432686cf1ea602dc34f887111a126e64dc88a48edf02dc3b749c58b921da2473c769002a374a384c009001e08c4152870911ce09d47ac4709801208c4142870905aa1acc4e389291389271e0778455008205745bb84f509e64292384c5c70012003c07784550e12270423780150d66384c13a8417109217c4062818508ee0e9c1658cca8c4f02dc4e382d50c4e3fa4279876d00323a9a313c2d50b8e189c27a87692005189e05b86271355271e05b88528bfb41dc49c880d0bfa4212384c0b7050a0b54359823d0fb6454c38489c5802a384a4e0c0151b7d22ee7ee8f891bf60a1416a88ba937b214c7ee49b9802a36f24d9d0a3127220342fe90bc936302dc41e499790a6265a4d6c0b709ea0b642478243103e1f7411e8285135700546e8491390a63faa387c8531ffd047636785c5016e1fa408e81c70fb6122c23786bb12261c3a4d3c0131bed26967c1894b1bed268e36786550b8a02dc118811d038e122c23789bd0d761c3c39a82bd053d268627980b7002a268416a86269343214c6e7499f816e267c4299000933f13cc05b899d85b21f443138997802a373a275c36508de13aa46dc8db1f15265632684f3016e2654237870f049a1a7c7ef84eb85b213aa4cac0b7038d264e7f386b3056e427a4c8c28505aa214c00488bb1be9) (ReplayFast.packedGroup 6 0xfa6023836b06ea0d8c1f483d50be2082c1f2c1e718fa07641f28ad687d30dd41b1892f041617c41ea437b83da246c092800d019a014c1bd83e9125e1d8c3e481cd12df190c0ea8c66925f011c44d853c87d3011c05880ad1136190c29e8a3b107d0dee092800d008e014c2d385ab07ee24bc2f8841712ae07d444d89cb06f602c4056864307d220fc5268013077a25bc61143e99a66293464d437b80a603340928047001a17c420b889b1236000c3b187ff0f9207340ec8d3507ee053c2d385ab00260ef41f483ab06f6196461649cb8be2338c50b80030ffe053c4e58cf8942f02c40568ceb149a324a4abc91b00a6255c5448a169477293463c496f87560fa244dc36b06ea226a497c91b0b3216ac215892f03f607dc00d8c68925f32040fa801b19e1223e02c888e9237049402380cd00a6169c0b4816306d616ac1ba8019123607b404583f7083e005c00883bd125e07dc6148d390756226c1f4492f99c6306c1d583e907260744497491b801a295405880ad0c8620fc52685c1145d04960668053147604945128c33123625bc5278a558ec643b2527c16902c607b4045841f002e315c0fb8c4092370064626816902c6274c62789cd002e138c6208a4f03da022c1fb8011078e246c8844a4f989a073c3e187c9002243a486987631236065406d8394947705a40b28a07801e019c4a2c64318750496029837102d205941b5837506c62514001812513fb28944b74945819a014c3ff8945144a25bc3b187c9039e07ec62b85f107aa0fdc20b8c4d13fa053c51d49fd92de1d8c3e481cf03f6315c2f89167230631024b7c0b1015a31445268c36928b014c1b8816902ca0dac1ba8363024b257c03686430249102e44e8a4f113a05940b380cb081623ae02688d6913b05a40b181671156032c44b48758c8632f2066c05305a203340d4816302ca043c1348643140e336c16d8c9085e304e44b740cd805a16640b181650b42043c292405582c6059c02a8a410196251202ac16302ce035c06688ea809705a40b2805500962272029c36b06c60bbc0b18165021e27f4178836b06c60bbc0298a2518b631246318c3705ae02bc01688750fb644a43718c3a80a727f41b582f106c60bbc01684e314de349464c8d2d14aa014c1f98d1c94df02bc1b5836305de00b4271800d0b7a32ac16a876d0fa2321400b8cf493fb27f4178c2f102ca059c24280c294d30034005857f1979298e0338c4890eb138c3d187e9020a30540088c3280a702bc43988750f461f2c08181cd00a61d8a52cc2d50aad295616a82d71961294e2f785cf12552946134868c949f26640268a28949b146c4e64a4b99321db46384775816202b465040338eea00ca503c5c1140d050e0a181948e4f1c9c0c84a49880a21f21bdc9570b6908fe11f837a948717c44e5c5cb1879226e32181e08a7b05a40b18165113614f45218ad7009a272a521c07100ea29a2517c643199927ce13c82d103d510de517916681e710dc0798a2491830dac1b18519005a18c417643e982d205941f489f31182013457649f183ea1f8a4cdc95f00d91a9605b8a790ec6138c3ed86a5005922d61ff8a42915f17cc19046fb8df624aa178c9f10b320bc2451c5df0599226e0b48163114622d444d8059114e01dc457489b82d2058c0b2889b00ee226245ac16302ca0144039804f1319228e451804f1335228e0b48165116a0164451491b86e20dac1ba8363182a31341d5891a8d2f10140fd8696948b06bc2e481a08eeb1dd40ad4a3b8cb2317a51ac3db0c2123164628a2fa1aa238a511c65d055128860b18165021d27360b181650221266e0b18165139a01c44cd49d38b320dac2d0836313a52856869894c8c63058c0b2836b06c6127431849d385e6149c016495f86d60dd44af81e68397274c0e54a078b7e3492502c409072d1db6056876c92af16642d585c70b8610aa3aec0b10eb91a866228c3705aa1db233cc1f5032103ce0b28a0701e61e0450543c98c860bb2097d163017503ce503895f0d4203cc120816502ce190c061812f0792118c2da86790b86284234fc0af0d3d19e62e3801c8483169c0b285a102ce0dec0618275091103ce00b8a07048228144af86a101e6004c2d385ab23ae06bc0c285b50b4e05942d081670cda19e44ab4a05848203cc1ba83630416281c009895f0d42169c1b885ab00360ef42da88b30cda194436d42418036257c12086a18b4e16640b1836b0b560d8c1e685f3140909062d585a7140e004c1de837106c628544aa85cf035e19b42da818503421a8412082a2942b17242d585a700260ef45134a0786d60dd40f1412f8b4e16640b1836b0b560d8c016812f05d92816016812f05e5280e32c824694030cfc1794259835a09640c2499d8cbe0cf44ce467b830a19ec0c349ff89c6024a1e5c29b07961d2a4fbc56f05690fe62e983f88aeb1c6c3c383330e3d10ee3a0843b0aea0ad21a6c659069927be0be868c93db0b6c16b8ef285c30b842cf49eb8ca21a32312c5b10bd5017e02f862493d345fc03c49e7844e26fa4f2c49b08b5120611f89b3017e0452199c481033d051e19981468fb30b543ec852293c702d43b149e183ee06424efc2d50f921f6c291817582ea08ea49dc93b124d276e149825b048d275e242819f0ca211a4389856b10f612da2b3c187030609340d185668573)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc6328848508d11c0e16b9044859f0b3c270877a8d4b0cf40ab403d807a332a350c54908920122055c44d0155035627082cf0db5034606a80d1121a037448040d181a2034c55340d5943e237406a8a128d1b1a347c181d91c5d1a360eb81d51ccd12ae32b84ab08d919ee4288e9e8ceb0c3c19d804288bb02dc892914504f608ec22e86750dd5190e1ff81f722c118c6004800d1af513b627689708c5b1e4c0d289bc8b5b222c3d788888b07160c7b445ab8b8237522d3c289050a37422d0c4610d19104e20980488b3f069400387268b33075400589628b0716f47ae45558a0e0f5a081c7c90f46040a29ec0b7047513264668f5288eb11d472b82d51c4d11d616d82d71c41111e71683df1c6110e62e09048884b147415584811075108e476813923010f262b88577056903960ca916d01c90e6e20289a7078d08de1438195225a08da1c8c6550bde160a1bdc5bb1de90de62dc8f9886eb16e479f4371816e0304061824d08de1e6a1b5c0b7080218da1b1d14f03210cbe19a8507009100b60168446864b00b44c942ed805a0e6a150c02d132907fe01681fe848300b44c841e1805a19ea02ec02d00b906d60168474833b00b40da4169805a18b20b3c02d065d0596016832482c700b43d34125805a1c0a01fc02d007d02560168094809300b40244043805a010a079c02d0cae0f64533846d08360de2066c2ab0cba0bac13c89030e0d02ae03080aa80ef10044da40739b3a0054767406f80061ffc1c8406d8ec61f6c4b84059895a25ca029c003101a0f1c03b8a5480a302c40ed404f89e20f12025c655115d00b6016804b0b56168407983f48097012c68c816702ca030c2428a08809b197c2428a50809716842d5802d1056312422a8241141900b60b4816500a2298c029804d0c8a013c1b5837506c6011c02584e3005a0f240f0404b80a2014c026864519320164638813906e2058c1b1806d1a0201bc0028c1f0026337c14f828500962902037c05100b2014c026864519320b54525406d80a20164029804d0c8a0dec52582d10c8604942cf405980a20134037805900a5013e0288053009a191464c806f009e04e4638805980321e9450885550542344c1fb84e308463462026c04d019a01cc271805102d205944af806d18920dec64c8d15015a000c4068059078901ce026805102d205944af806d18920dec0668c99015a00b416887630f9201cc0e6412584d227d2027c05102d20594036804f18910336029804d02c605940ce404d92be013202cc3e31a39013602880cd189234040b4816302ca0dac1b18059009a326417682d50ee210e2026c0511a2a03346248059009e34040928d2514d234741f1804d01a2034c35286311a3104960288d0100a605940b380c10cc602bc12689590a3a00b4168892c80b30494028c051001e00340048059019a30ec60a895f013503360b4816513350166028800d02d20594503805311820144006800f144a090461d405186d60dd40668059008e01442128139009e078412080530c862302212c053019a19144be405180a60334322837106d60dd41b1805118ca00643d28a110542326c1fb877503de2592028c0ad00a603342f982a107aa0fdc0288c79003234cc00187ff07260eac0088c2280a3033402985f307aa04740288019082e31b4640865d081646ec634440b815a08fe35581f702b60b444104051819a047402985f307ae0a8402c80ad0b4e1664258823f0936126469f8c731a0a1e9469c815b21a60f9467184cb03ee014406e819487cb19544d8829b0b5908fe06680530be60f5c27180ad03b5016602980cd01e627f41b8836b06ea0d8c02c8c3300321e9450882a1189a0fdc0f7896680b319144fe855509c617044a286a0809f0144027404d82ca059c46b816902ce2474026889680a305a40b1816500a2266402688aa80a305a40b1816500b2014444c40cd92be282c2bf89c2819713dc3b640718932076a02ac4e30ed9014e02a8053144a3122029c055019a014c1bd823f12be274c68a807118e22734271840b02d2059c3218cbd03aa013c06583e51125102e0b481630006295440681ed078e0fdc04543e98936076a038c23f12be014c02a837b019a01c4027807383aa21d2027c16902c60594514898d009e229a038c16902ce01cc1f48071024a0734205889280e705a40b2816700ee01cc52a889d0196223c449423f80aa014c066806f047e0dee0058874847f18e487381cd024b076468e406f816202b468c8a4d193101560668053024a0dec03784c913a6257c00683e1084a14f402a823e8a7b05a40b183f712de273404584e303da4574489442582c6059c0e6891d1452102e3e480cb0ec508fe0b4816511862bd402689fa80ab274c1fb83c3101a2884001823f00a901be1bd805312be049400680cd0b3216ac037883f03da07d429e83f7084a226c1f0840b119f44841e1489b8036339a41fc95f001a295420584c98c8625aa205c16302ca0f8420543e982ca059c0e78a550d8e1f0c065913500fa0f9402888ea87cb05940b388cf009e24721bdc125001a011c066805306ea0d8c0b3891b06f6073c3e1913507d20fdc1f286c7099201f452a889b0196023c0588643107e29345178c2303aa004c102891887cb014c092891b06f60fa41f285f112ad0f961ba83630416011c1b5837507c9) (ReplayFast.packedGroup 6 0x3af482c8f291f8e245c056892e85e3059c271850712060bc476e86751e790bc612682f10dbe3c6c33a8eb085e30bc474f893b1cf10bc634f8f0f015e0bc2481c00100122a6c6e48e091b4a364c1328a911bb1141e0b380510002003c00485071b7e36a4132811d1bc1141e22f881721a61b7c481894d0a0e370a54ec05d074d2a6e00780091b6d2a3675581f51f691e9e6c681f51b85141e6e4811d1b3d0f462e68417026a0054183854b04aa1d2428387a6860f0b1c1834135882e173409a836704aa031418280150ef509562e68417137617c412a4135882e17342f88135137609560b382551252122209ac4170a9617c406280c7060a05a409a8a8d0aa20f4254cc71d03ce08ac31a427384e6010a38bc64f0e2e1a2246ec183030a074412688dc81cb04e40fa80e4952f125c3f34a939fa213c47e3486989b218aa239c473016221a21f2c3cb08c226c41f28a0095230a1c16a831e8867459c21988e28c6f02c431b426184c22a42240c1eb090206a2413c409104e1ed2216c40108592a1e14382d7086d2a0e05b88c2925f04e445748c3892e1caa36ac48b125d19d605682f085f711344e940a7858a19d2030c061014d06ce2d781b30daa179c2d988c305f619b2393c1f50e4d28d6032806703a228d253fc40503f6458253ec409029d29ee3ee9104894b1074024446588fa12942324a79951229de2de8f9c94eb0de47b9484f909e3dea537cf790b6e3dd242bc3e303b2215a534c28505123d62478c66911e2286233fc1fb0cfd1e2e3c5897094cb0b54082452d84f214b2514c79d228a1cba513c28514511d1e2f587470bc923ce47985e49427289c5098e98944f07d40fd8fca8f231e4406344d78a02012209dc6cf0dee1aec1a2813a8123191c04841ff89ae07fa0aec15d05e6010419c89968e43006407040978d9e171404b85eb089e0ef21a3c361068d15162a2872090f7121c43d493b816624ea357c0af0d5d214e05688528ee702b43b9458f8162163a287c0b10a1d0cae05a832a838f02d40e3432f8a260cba4cfc2e5133d25be2e48a268c0b02bc302456992de15b219bc569066d1bde32686f68c63003c3184a6384ea04920d8c5c9036115b62a1856c8d43135c350493d815e24f21f8c0b707e1159605985648fa302bc3e84a518d9e1934343831b0e25293e2e281990341293675f85bb1d09292e7e48a3b8b763d2a517d00b0b763d72514c2891f9d09062a98240806343a40188394944b16ec75f4031a1a6476c0718031032528861f184f12245054e0088152820702cc16a8103039d16b605982d514a904f62d6813c942707dc76044d589aa284a50fc5c11d81285e0fb8e809427133c0614a118b7a377a506c41f0a9517ee2fd8fa2941706940ea898c9413170472f482b9056201a503c5c1207527f64fe8fdd09323fc24fec49b093e3f524fdc4e3221d27e605b89e313bd27d619d803e8fb302cc3ec49d38a8615ac02449d18ba212b41d349cd8a220122293c733140112de2b584b70b36149a4e5c0b509e6297214ac29d052a010a3c8c79108d1098e12e82630085270e13484850189108e0fe842290bf217c4b843e981620fa2206c415081a012426c889a937f112c4aa49a58f6a07ec4d287c2934f0eac1ff89b4933709d406342a38546010c1158096933300143b14995825201924c9c51b14ca0f4c2d98415081a11ac2368889099e15340244991815e02b478f498d93c243548a54983850e064a0b0c49f051e058226ec44909ba0ef24bec497229125be2c9859b13f1243605686aa866f0cdc39645538b2a168c258422d8de2154a04cc6cf0b5e02642f5822d0385241e05889068e7f1aec35b833f0e7d0b8613082e0818304a406046f38e1624322d0c6510de616823a6c29b05551a962d8868a84b70d7c1b3825b05dd15de2ce874c884315dc352407ba33201ea209c421082525ae2a4804888b7125c22d422584d2200a0e2c5ef038a18ec112834092cf09944a2c659128a09944e44963848e258c124496584d22754123896385a209e421b495f8b7216f47064959937e201a4abc265049225160928246869b09a41a6492f89c617da2c4c589034124761348900923704e4728435187160e341a849199b7216dc6de49018b7a36f22fec00f120200242fe49018b7a2402489c2791489243609c8a5686870ce41a1810e868f19d41a3810e920322b448049039b26363408e8d86920300242dc8e0c91d709d424286510d160b3c06248dd8002235e16b892c919b16f46c048c38ba606b414a81a091831d440d78982915f0a3c07248ab8b7a42da453c4090ccd15b62b684410091225626e86da804f02c40ad4023804e008c01588948def171437b45558b96155244ec40107251a4e0a7869312e1226e32b846b08d214042528048857f04e424c82be913315dc2bd8a5a912f23d420488250725224e20283e10785223e14a829d02c5222e0e888c491130444352811490eb04a441a80190d4a0442428c451074d20fe1da83a68e7b18d439e80b890570da41b78276904304dc08847af8142019a3d3c9d101851e4622280c28bff04a404242f7829e127c3fd82810bfd03ce2f883d70cae0bdc0794633816207ba111c2230f21155639985ef0c65087e2f9855484171c7410f835d04151cf61a4873c8f3716ec71247938b7e406a3bac2871161)) (q (ReplayFast.packedGroup 6 0x2bae2f98ae382e62b8a574c499016a17cc00182f895bb170456e4ae78f921eec0fb87eb219d2b96511905495c72b3c8ad86cc95c316fc82b4add8b76418256dc5bb1cdd2b662dd8e4e8e4f06943934ad780162b562dd8e1c95a705cc0bb84a095a324a48584acf892e0be2566c5bb1bd52b2e2e88710861313441848007001e17cc2e3892b002a2b262df8dee861313440118309031200642e08a1313c61f24334816f20b92b1e2e08ac58b7e3b0a545c1f50cd11e0e81e81d70a723ae2382c5bf0b76420a37ec1d50a7105be4f187bb0f9227840b7914a8a7714e40b7872689a317041ebc5bb20790c263c185c706110e862dd8ed68613059c50341698a3217cc0b4830907ae164c268419d8b62146429d85f307b2299c1d08415033914ee251853a8a9f17cc53385b10b8a153c1fa87050dfa164419f8a8a8e83146404944d18e820d7419f84d09583170472c478395821b142f986df12561acc2df9028886b10d43c14ac38b764092560c5f312561b1456080230b7e42ba560c5f3125616fc83e40e5815a039255fc1fd07350c56026809301be0c543c349fb812627ec3b84abd83ee1aba55dc62b13f626ca557c00f155d0b0e36d82c30592091a4fdc48b13f52ae624d874e956f13c43d44ab58916394a559c0130bf9247e40a891f0f5124861448ab28a07140c4904ab3815e22c2557c0071b451b4605782890f3d161632b8aae88cb434c87487330bde064c0c8827903da095c2c2863a845b195c23286d104592ac655687e68e7f196439f824a8fd70b443f5438d871a01da557c4ad0276044a090c2d1024127660fb83ff0c2d22a613c89d88f9b242424280930de222a230bc7cd0c2d279605889e4882f1c9420b4aad89c62a9a555c5c11e112aa605c8ef480bb01742e080b8954f122c15a4aa5a1a6260a551d12512e12a8614388b10ec609343dd81850346260a54fc367100d0496132812487cb0a6c1f281ea812f004c0d78096953b0964549ca4513ea1d424ecd0e921a60e544ec81929523068c4b641a983523c9a4ebc26913ad297e0d787de835316e479d4125932e04940d441bb84d606ea23dd0d107fe11ea2a7c3d714ce153a4b5c44112d5285614282d7226d274e200916093271704807495185ae209a481c36106d20bba45cc30f05dd22be5498fc48d6b16e435a489b83ee4282437d14f0325210e32b846b064a394a39cc1fb14a91ad635a82d705aa3d0a35ad03105b63c7233bc29b0cb21d3454a8da31bda006c00b824b1bca363c16885568ce702dc339867710dd14362e886570d6a07fc72944a58cae226c286846a8823104425244778a3611dc1e9471f95ba44b44c146a582720a142b2431b8b621a9418d86868d47150c2a484668c6b18d416a82db203918d678c82d71e710c6e18d871e8c070c5c0f3456b8b660f62206c5d10cae10343014547826e1b1a292c227108511de20c899288870b2446c4435a1aa2782063c435018d105e0fb825486f70a3c21b40e5851e0392182c5c712550a8616d812b22020412141d0130e4a4032111c7dd12e1081624c85f6836b456c3e5843281db146c15040b98b723bf2039c5b91ec901761bd8f2a8047008c02e85cd082e17c40da89bb060a12ba011c4170be2017451584e3002a006c14183d108aa008c2e68019071e0e6423b8525074e15bc31d80b912a2191c0f68223068208141af833b007a110c076807300120fa4259c5b9218101ce05880731b56385c6e98139093622ba076c0b1096600242a3849b01da117c6cf8d87142a205a2a3cda91b360b6c09c8a5e896702c452a83e905b616e47a04443888612cc73b8f311e12368c24d83e9051e008445c44b385b603b452f849b02723b12221d06f1e663b1c7e8849b016a24ba02ec41700ba28aa1bbcf2f0b6e3caa02ec015004601741e88455088615ac29285410a8e105c2e6830680bb0f4422a84170b9a17c400c85150a12006c1ea805d07ea0e9c2d1844b096618d405c87390d4608141108376860f031c18380c290cf00340048d7681db13d4076444387a2115401184170b9a17c41d3844314560f542a183f4903316e485f40ed816a0b6c09180ed10321c8c87388670c751d7616d875c8a0f092c187824687a30f4400c80230a0e006c48185b9215a3b5c7f683192049254620b85f107aa150c00d80230b9a006423b8525074e15bc31d80b90c8e17741a086b8920717342f883d10a0e2a24462c5b90f2d1d9e2dc8ed68e9316e4812473da1a61b321bac5bd06e914c62dc902c8a47076429144d78a1a135a1e8c3d10a0f105c2f883d5082e173428383a71456143402e45078046105c2e685f1095a12a42518a2b13a6112c39e44a78a620b6c16b8f1687a3006c82980230be2006475e905b1f8e0c6480483d120b20a3c46281d71ee600b44a343d19d7a3f1c18c90090b9a30f218cc2d7015e048212ac28f04aa23b2178c28f0d9a09564a8869c826b0a3c3b9405f8b7216dc2dd8f788047105c2f8802307a90146028800b000a36c2028ce2d000e35fa011c4170b9a0f440b485930e922a741e88169094e0e7c24584170a9604d418c85cd002a0c1c12a80c300be046400c874909c6006c0b382f100a2141c00080231cee3cc478487671299008e0008903102e2064869827f020204e47628d8f1d32008c36649038002117a028c0510a0f) (q (ReplayFast.packedGroup 6 0x1e40e084910c8a0fac1f6854b07ee147c2f9848d028e3a147ae81f5005e3dec32a82b7069e10ac2bc893287af01e4248854b083201e40e084910a96147c0a384bb1edd051e1db8491091a01cc03cc4910a960fdc03c83d7028e283435585c105f216ec1a9c79b20b9051e2a583f7077e1b740c4848d0b82178c05b8499050a10a426086210c26157429781f5028e0d4c27f45e3951a402c26688250cd10f5e0e084910a3e152c2e083d70977105443a449189761f1217ecf2500463cb20f7cf1900463c7a0e0c5f303de0bf40e087eb0a96283428f86ab07ee02c42f18499050a1cac30987dd026e124411e45e39c563d9c0fb8f6509f6178c3e1454f816214e20e0c1ef0fd6123439481ef05fa1fac2a583f7091a0704006832f1eba07d431041c18fd61914246851f03de070405b8f5d0a9e22020e0c7790c160bf43f5854b07ee205424b81ef03811de617e87eb0c8a152c220838f0ef210aa3f5c1ef0f8b01e455442fd83de01e417e80191dee28343558f851ebe07dc3e244198d5610647b783b71ebd1f16346828511c11bd600a8dae85fb07bc17e848d0dea1ca671583b71c591bd60f782fd0a96147c246864507b61ca405b83f70a9e1f1437a811c8f8b00140068f6f002a36c2394ce831ebe3d740fa800d002a36bc04783731ec91bd60fa8a550e520eea17ec1ef00f217cc77b8ef50b7a0c1478041ef85fa12ec2a58645141a147c1fb86f50d5600442e087c503de02dc6ea8a0b20191f162df854f1cc11e6e0fb862083df002c0f746fd8932184a37ac4bb05fa152c20c8ac105fa12ec2a58419141a1aac2e09005207e02dc0fb85988d57147c2a582eb1149153e2f9854f1255131615b8f34821b1024086830885fb02c417e44bb8b7601e42e08f2a85fb0bf425d84c50a9612341fb8ad90be6242456a81f5005e2b6a310c28509321eaa262c0790f3612ee25d854b05fa0fdc0058815092e002c37e85f31212170476244bb80f2002c0ea86fd0ec61f248a58e7d125216fc73f448d8a3e152c2f984ba85fb062424680b70b8213140118a1305fa1aba262ce591d72002c384448d8be612342a5851f0b8212ec8028e4b0046002c0ea80b10996403225dc65d05d612ec2bc870689770aac1758877022d123603c85c11cee3c947118023001602c4796843d83aa18a21ddc1f509890de63b1830880f3115403c433787723dba198c0111b6504764828e8c80f3047403c80b30be60a1424c8a7b0e550c2e059830a865f3a140068e1884273dd40068e34838317cc4848f7b1f5624a4417411d80f2084c08e81c11edd047608e8078811b02cc04642fd802a01420e0c0230d663dda072ce8700463a3a046c2d50d5501e610980791eba084c0394079842601e47b980e500f2084c32e85f3011a126457387fd097504fe8a987fd092e0cc203cc079042619743e282fd04d229da03cc65d01ca01e41098011027e002437a848c827f02d432e85f30006278c5678ae70b72288c48490b881cb01e410980e500323d7a072c07901ca084c47b410183ee1fac52a40e5842617cc21e8019042619743104079827e084c03c8e831d163a1432e8a231d1e2b9c17e915304d216047484079827e084c36e80791ee63d7432e8337011b288c7bb4079827e0de41098073042617cc32e80e503ea20040008a9b05c204e45758f9b0612063c3d18a1900f20fdc04683d909c60cbc08080eb0776046402280650382078a400c2130ac61f165118f9a891b36ec494895e81cb17cc2468213071e288c4848fab13720392246c65d15d504fe10985f3091a3a0c32e813f1d0d1236109848d1ebe17cc18285828deb247417e462185fa09a425c448d8cba084c2f9848d042619742f9813f12ca12e62de8f86891b04fc7b7443d8cba288c09f8f848867197418443b3875209e40a143798866084c1bc8f631d1619745118aeb1f350de61bc8433042617cc1d98e8312123dac24b80e48767084c742865d0dba0cdc51182131eed0cde0fa80b508122b9c3fe818f0ec612e41cb839300fa01fc2468025087a0ecc4008885066e18640da884686f3084c1bc80b50c423a0c71581f50eae1f2427d8f648c43188436fc5b91d19188632e8513001a18845118e368c430bf42de8c468a2719744f183088867084c28984331ede171c36f8f5c8b3f3e1c2db8f828a27084c2f980b51ec6167c7c04433842610cc2f985128b3f171c3e24513860a22042e386de88673d7c7438e2f0cba1d5c184c7bb0f9210ca109c16704250b9e2e08ad08427084c17385f30612003c0038de900221882184c5c1064e24ec82b834f20b1084e0b3862105ce0c241098465801e001c0088de8842702b42e080111bd206942f9876302b6167c3dd81ed032609e44f090550b86107c07a84650c76402437a821304951076147849f10dd087e2f9821f07aa0f642898164843f10742088165043d2b462dd90528c43059c1738ae501661884007830b1d7918862f980b30ec61f2448483271276188456890b295cb0b9c18485c102ce3af4804865d15ca2bae0fa8ae70812063c50c4ae98b7a40a2571c08d00f9115e2e082f98b76402a063c0b508de115c06342e786120be400885f315d2003c0038ae3121237c214cc65d05320b9c12542f986122ba45758ae9001e17cc17c89090f963b140fa866920c10be624c85f305f1) (ReplayFast.packedGroup 6 0x249400186390b72203424a8ea11fea07ec31484050c42224c03e81d107b601a472348a9904222a4426c7590c7244948738fd105ae2132454c5b910423fec452c2d70d571d8c3e487db109918c62dc8e988b0b171c0f9440d8046103209dc5c5027515863298964838b1ccc0e241978c9a065a246c5c50b090e361c1838c812f006c04b4071816201c21a3c35f068d11f60568560845b11f4116416988aa05a2028c63100a10906230824084431aac24640a78442029a442c65913b503ee0b580fa838b172c0e2487d8012269a43bc8bd1f9921be7da88658b723eea3f7c7ef1ef9211e2df906c907716ec8314825815e01ca411c5bb1f91208600d882109911a5e202869713e62692410c01b0e2b16ec2e08fc88d2f03a438a86968f673a147bb8f7b03f60e6a3d5cf7d0f3716e47d4479391ca3a32354c01b0991178e2e08ec68a9b1704834452b80921414233854d11110cce282833281970b6c06543e78b2a0f9a178c0b50d5104f624d82f1027a14aa2d5c49b0d9a464c41645998b8a2762281d01f0b72401a0c9c3ff005d03ee07d85e30326140c2328977002215e62e08ac88a0701e42f1819301f625cc212801112ee0e8400c848b0f2616ac0d285c10a0607dc1ff836288cb069400385968327064c00780070af22b320c9c579032611940d2859688cb170456641938af203ec2e08193201220ec1348ae0832703ec23282f9034a0aac13c819321a6009a232c0fb1baa20ec1348ac8886b24a4806418b87fe07dc3d5417b8ec622c43d98599031605ea1e8cdef020316dc6f540fb80f2178c08083d108ca001c00784350af203ec6f345798022178a21ac0110ef10f462e0879b086a01741e880b310420be21e8c0790bc60f4430985bb0af120862d085bb083115e6492905c87a315e405990070b420f422bcc7630f7600446f381a513c215e2405c3ff15ce1ff488890d11003069c1e3430b87fe0c2c4f047eb81661f163b189de886b178c00c84348f37040417344358f361f142e08de5086a249481f4435834a10d481e47c58202281a3cdc01509a11de600c8de482031de408085ad00b91de608089f900b912ee2dd85c120b910e639986cf097505be2dd8438820305bc2f1800f0202001c0088dd482df017408087790b8205bc806410182021e6c003800f0cba01e402e85e30f8a03f451187ea8403080432385548fd700446f647c5800e003c0088de68f37178c00c8007001e00446f2410180ba1704511865d016a278c2dd87bb020241723c1c5bb20b918fe24c87c08bc703dc2f18ad301ed151e0fa82870f0503de07b84908983138c4104421825214744b9849d084220d20b6ca6b101620d207bc1f50d5e01e407b805d098218fc003800b001e062475590071baa392c0948015200a1004546816d09c6045408882d10a8d18fe26080f700ba1e6c155827905d6288c31f800b1c3e07dc3c1479b81ee017426082ab04f207d43c1c17711c118fe48588e90a2e21da2a2c5ef0caa1ccc31f85448ef316ec49487788983130422b47798b7e40b2394c5bf132513062608ac701ee219402e44c18cba03dc154805d084a0bac39485bb01be1302394c2ab04f20bac06f87290e9316ec2df90b68e5302c440942b18b8a0ac2295c52b0d991c9e75586ff8b723aca36ad18d14311aa6001880d10f9188620283c28c270ffc48f40f781ee12422d0c0930ee2037c13485a08bc3024c36a877081f72b244fd89291bd903de07d80f70ac7003c0038acc8a07249480643a18b7e1704826430ba19613ba07dc0ad01f60e8407b8727061510a680685b920550c2e1858dd506f316e46ed430b8cb60de2184c4e3022503ee059842881ef0c2c07d8079061203dc00790070802062454688f1201503de07d80f7074201e407d83090ac62494810430981f60e8432d85030612140c00783a100f2196c5758579924a412a07bc40101ed140e1d0819d8cb60672184c16d0612138c3fe85e108d903ee00a80fb001e40141d0807901de05540c481f50272249481c820f041240fc2028a3281f7005428140f783ea03dc07d45038b8202b43c14423880a108a219c65b0a050e862bc84330741178e0078a248b5b05dc0bc87d8886715e42198007001e363c2bc8433001e01e42f185ac8c17464c36640fd87fe03f457345e39d7613cc24c910f158a24a476045ad8af210cc00780151d710ac636786f705621ada0b6c40103ea05b22c5ca19231a13322bccad3086505b60e583c702da201486986788abb43ec18445458e6619542f783910a8a1bfa1ddc5b7211103f6888887c81f31d2480440f783ea03f489a807f01ee03e48b040fd8f86201407e916681f71ea41dd80fb14a9144e2e2882289ff122c45f44bb846a1adc24588a8886712ec21983a0897710cc25d81f50b5a2b0a25dc0ad097513062df90a881fb03f41e344bb8cba0de2219c4330923170451244338866144c2dd80b5000620345248759228a07d42d6900b2056162c494902c886701e405a89e30f9210cc5458709203d10a616a86a8883316fc82f43d78b7641221e8c5bf209901e60b38078833b02b41bc4079833a01e453a419d82ce0f5a0b4c6c50cb60f44565819d02d10f5e03c82e6838302bc38441478b8e1b1203cc4910a960fdc03c83d7028e283435581c11eba1e6c7bb41c1876e01ca0a3c3d7071e)))) (q (q (ReplayFast.packedGroup 6 0x1a40c8887f0b4e006c42d45a780d2219c21085a71cee1acc2c28ec08b4f002446d419180d21c342d381910a8e3c5c09c801b1baa00844088a8d13d223b20c8c5a70e1a06440af80690036289c1848a2700023c247e7813905aa1a022d3c70d0322057c03485fd0b4e204400485fd0f4e0a2c50845a78f2a17f400485a706111e562fe8009000237446cf8289027224fc340c9710aca1f5427191db0d022452386c19102be01a421089770e1a22ac3e782890612006c0ce430980021e520c8c15f00d2212c02884211151057e1df81910ba2195c00d815f061117fe7be80071be5114632b84ad08d211fc08983bf0252144429588c90bfe019c22889d0919312b42e883a6917f20740e88566917b1c9c0028e229157002400688cc833b06746e280051c8122a602e801b0c0e22a4427c84f001e00246d748a9915227c47bd80071be122a6007800913e236fa427cf5d000e3752303c8c90c0d064600a884f0322224e47580d690ff3aac0048d8c90cf219c70d80051b1d216e6c580091d31213e00a884e8dc34444370432f95ae0cba427c19100d2212e4258d89001e363a425c00700123a12423c0010c3b0a1c3ca4191802a06422a3d011001237820c8c547032218746ea88eb142118762a38069001223ac30e48119b8600247da47cf9baa001472541918322151c0348001050a1e5644585668f1316dc83647758eea37cc0068d848eeb00140048e648e4f368c0068d788e1b1c346f8800d1b051c3600280091cc50f464af83d08bab3984296c5b71cbd06460c8801500d214b400d8fd08a5b00242fe8dd2833b00243864191802a01a40c8819d1be217f46e8419d80d2002400d8fce83230a240ce85d50a5a171c0c8452d80d21c342964191832214b600d8dc4832301a41df85fd054a367c09982b30a5a1dc442d8dcf1b960e9c0c8470d801a17f46be45d580d2001400487270e1a01a400083bf05ae206c40e81fb1426074479685d50a591c9e03480090e4e17340348001077e0b5c40e81d10a5a006c784452d856614b2393c06900120014386c01b1c8105ce000828702e605e43c489828e133df400480151b811bd64258f7a8d3f006c00a86078c0e3d2a34bc01b0d2d165e27b82a08a8f01a42cb869f0a8e2b4c7ae45478a8e0c647be45478632151c837469f8b2e01a400780090dea003c18c879a833b04e416c819c8b2f165c00d80691e961a5e00a88c88b2f01a40078009156600546d6419d89ee1592034c19d024a01a2296c3a715010f8e3dd87c90e190c262fa8320831b036451640d781ae3afc2db8ec281af16e43ca406981ae0674034818d00d2067418480d70e4d0c265488596831b08340c6419187be1c2c5c3418d90fe3aaa06bc19d024a064425685d1031a196c03483e30a5a0c2406b43e3831a064402c8585132210a438480688323067409281910d3e01a41f180af10410f8e3b187bb0d2e18343e79010832306440c6806903fe02bc1f189770b7201d21f1c97707c507fe3b187bb12990646034828f0d3e06740c880af0a1906463b187bb102607fc36981908d3f16140c6c18d024a0672296c1fd080a1d8c40988450a5906460c890668a1b21fc30e4283a0d616dc83041918eea254c4c1418d8a1a0634034818903220a0c408811309c6035c34f900c9023195c25685d10ec6211443f900d080a07f429688128d3f16f4819420d8b2e068c0c2824d0d3d06460c6819d00d21434106842903fa2044548819090231eec88889ff0e6d1f3e2dc81ff051e40ba106c069031a143443f820c8e5341942db905c8da716e44554539830a279c0c3418d8da601a40ce8539031a0624546828a8da701a40ce8539031a187680785dd8b6e402a0c6c0af0ec61eec34f824d050a02bc0c645398b9a14e4034818902bd14e60ce80690a7221fc2c1c1f5051514e603480af0ec61eec2dc894d063243020c6c1f5031a14e20cec0690c3a03ec0ce85dd1d06109402e86d31d1e196c205419d80d218742c18425033a01722c1c0690da618742c1805900ba03ec05681390c7212543428f670e523dda342c4050d091ca602c805d015a03ec14287288b0701a430e86d30f9e03ec7ae85831eed1f3e03486d30c3a03ec3e78f6b0b063eaa3e7c28f104a1ca62dc88131f451b4e2c2861d88320c5430e426195ba213a026c65f0126013413087868d4716e485e42b3895221d4094801507460acc18342838ba2057c246420da0224034141828f080a07f412a881301b2083230ec5dd08ae17967b285b91eb9177628684910f25160e0fe86ae8a1b070403440d78e6e19f440280d710210d063948582823b2b1c08e41ff902610a20afc6570b6a12b400a811308d215040af87cf0826187436985e482bf044c32b84ad08d227441da81ff0a1a1afc2ee815f06820b321d3c6a307de112422083a68833017c38384191ee91c1e2de85c11f491ac635887068d1f07ec347483185760a9a1f1c0ad1e3901d60568f1680b720c41f184fb00ea016a410d02f0b72404234bd0670b7242e2300c2890ee50e6e4238f7c80d320840928068865b1a5c0fd848b065a0e6a034c01b00d2224c2dc8600912702bc7da4601803601a400d80af1f7501a63008821024a01a47da46018b7220840928fbb00d3006c454892500d23a647e48a131f961d8c0018629080a2114406860080d3) (ReplayFast.packedGroup 6 0x146c03d84a309520594444855105da16cc23580bf0a7101a650982a50412010403484a70432187c5928b0d0d322c6a069c0af0d6a01b2042c14700b101a61048a130d221fdc3e78f0901a60bf202cc069010a01ec0348059005a0dea02cc2c300d2005402c81ff074e0c6407443a79c06408c0fa80090d5d07fe161805900d207fa1bdc15d049316f42dc909881d316e480f4059858601ec00a85c703e601a4074812500b206a4056824906f6375c37c902086f702b414288e30f761fa43598e0081d301ec09280e882bb41242db904c81d301a4074904f0b72426a074c2c300f6171c0f9801500d20a3c47187b721ce03a40ae81f51bae407c810800909f611447268421035103a607490068587006c03482558fea3f12124d0070d66412a0ffd007063241420aec07b00d227c40fa80d30d5e06a400689730a3a39ac254887481d3412c069c847157901ee03d8793092201ee0ae807b058601ec0ae80e9074e092406981ff004609541da8efe84ab197c206840b1e0507fe069824902ba0e9c03c80e9004601ec32f8fad1f66044c28d840b1e09034e0ae807b058601ec0ae802304aa03a41d3824906f601e4348854d01a63bfc05681fe86f70e9c0ae807b04aa14ac28d811705a20dea295c0e902ba0e9c03c80231f5a09242288f0484930574074807b04aa09242068f7b0012270212ac155133a22640ab424980f6057401183a700f21a442a680e90e12034c01185fa81a70a3c0c4865f03fa1c9489e82550f6e122c27c82b50c56138c37682d1049202f4104893701a628da1d3c0e90d5107967be800d1c7903a62e0807b02ba051c20681e50a56008c0c48209058605542a6865f142603a4798840b20cd03a614788ed0f761ee41408763015a3ccc79680e90e4a036451b41e58b820792161c40d0b8e008c32f851b08ee006c4d982b5094612a444486a10e8e02fc24082c30db2091c17282a683cb01ec0ae8697081a051c1d3807b02ba008c2a6851b08ee006c15a820914263f2c7e88fcf094612a439281651f9207940eb8ade881b051c2e384ad022618ac098c501081a27444dd8130874f008c00d8a131fa20e9c784458585b61ce22a6c86b13ee1cea295cad30d2d1146056828f10250ed60fa83a680f701ec0118069056601a403d802302dd09460fd83a681cb170441d407b81ca01ec80685c11ecd01ee072807b08ae3a0a0b9c2db121901ee072801b02ba01ec0b98f6d1e9207f41288ef30a36044c7b5872504aa0d04245865108d909460fe80ad04a23dac1478813002a213a128c11309c60a820b9c0e508ad04c61da84d681cb006c0ae807b02e604c47d68f55071e0c64072413182623a043028e948263094418c869f026110f605782d900d909467be8f5b015e0a1400a8dc10012204a0b9c01b00f605cc50f854d0b820942211c2d90fa1094618c8fca82e7006c03d81730bc617043028e9882e71704128815d0846146c0898131002a001c34b81731be1108e12881310002005434b8aaf03fa1902128c01b02ba01ec2e08250874b02cc1d242519fa218343dc912504a241b43598f330a36024a209c8950bcd0e9e05682db14a90e9616a8738862b0b54036415d80d20acc034816e826302bc07bc2d70e7101ee0a3806900f6057400d806901ee3e447b08abd1e9d03de09880f71f723f9472280af08790ace7b881698b723e3a0aec5871cb6002c7b841319d3a03ec74440859d7616e4769407b8262006c03d816900b2017403480850226138c056876d02ba0b547b0407b80d205a4098801b010a108403d415d810a03dc7f2862f1fc5021674e80f71d1101ee098816900ba01a400d807b091624542718675023200542e383a705ea021441f407b815a1dcc03d8fe905123ee2098c16900d2006c00a813101f63dc4099c0091b6904c67a7800f1f8901ee07d8f911f2a07f44974069874a01ec034801500a101ee03d8131024a0aca098c01500f60c542e68133077e12b408984510c5611fc20989d10b0a0ed41d382f5017e04c40ae89c8856701ec0c88069002a0acc007800912010ace034807b002a0c5400d884b0b9a231c30381330cbe17fc0fa859700ba04a4159899f0f220ad44d6847f09c6144416884130a56214451a4315862a0e96092807a862b006c00a80691096181c18a811308a2138c02e83a5001e001c33e8dec874b19f4466431580d201ec00a801b1096181c32f831500ba1094094899f135a0b4415982b509c60e940078009119a36fc55f8dc0874b212c2ff8a7f11fa1eca159c3a505650c563038315001e001c6f884231bd90c5646684230de906462d0831482bf16dc7e4407b80f6057c0c8801500b201a400d81130b0a204443f84e303ea000442d800914c2403242dcddd1b4219f609c867c80f7057c0c8801500b212b403487710036044c271858500f6216c46480091d821acc73b407b800201ec2b288db00123cb40fe8a6091b7257c6d145659e1200246cf407b827201ec14282d50ac901ee09c88db001200847e5840500f61cda46dc67f1b9923367bb80091b7523266cb8d8b0d66361a455ca41070228fa3fbd0111e2e40347da828f0fed1f8e7628e7714261f8c74c48a983ea17e23e7ca27027228b23cac61f07322452386ce83001e3aaa0c8c015032119fe202867e8d033d2c0058e408b4f0f047ba419182be)) (q (ReplayFast.packedGroup 6 0xc96192846c881b146c15a848109160b4441386de881703dc50b8a54811b3d6c0468f04877b172436243b58812269202fc0991ee20ef432f805f0816004474280131e960ed4086851b154d102e7b883bd02ce3df42058f4b08b63dec44283a314dd102e4a08db1002e3a14204802100fa12540c787f9108a053c1cb86191ef6122c39189b080bf3dc41de840b1d0a005c7a58f7502ce3df40b98ef50a36024c02f440b8812199c77a851b056a122c41382d109010ef67ae80af02ce3df430282d71e96005c742894108120bc641386c701ba206a0cac48b104d044e28d8093083102662fd8a7501320ef4180849902263dc4483910f21a23df427987ff1dea456c1558279032a004c7a541138932004c7a5807902263dec32c810d05e10ef61de83011eba3d2c24c82850c0a062c7be80791ee10ef600980988767169c7be426384c6200a185c40910290bc60088e848527000c3ff8497129208661c188d0813302642fd41c78432071a07ec3bd11e5026604c83ff05260c2c02e80fd0bfa0bc46db80ad10f90c2e18583ff076636dc2a385fd0c650ece1ff887d075613bc45a87f907b60f848738671078e138c058834b844238ca185c64110fa0c046db429387fe3dcc24c8633099a443c48780510ff2138c27983db21ce3bd4110ca8111f220d207ec05d04420c2c6db8dad0526196407e430b877e01741ff887d09de02d43fc87fd1ea219c4573830b078e19743164221844236dc6d784ad1b59088600483ff10fa0bc40598f6282ff0ffc0a1c9b506fe233a04cc099028608841808db715363bec1d580ad081a3a2c00b8f5100f205cc7d041439ee23dcc77a849902863d2c03c834b02fe3df20a1cf73002e050a1a5c07906963df204cc0991ee208867c6867d1b69026604c82211ee636dc74584090b16161a110c38f02860b241108142859317f400e42218b1e36240e4c4090c65050e6d88e85081213b204cc099016229d204cc09914e904c62e28659072a050c3fc827921ce280c39f824b0a0e0b2416882e50392010c09481d111dd02662f182210816005c24c85bd0cfa37046d68dbd082e07dc3298dbf0b8a0d3c36781310e7e0ecc04c467d8012163a205c5e3044236c424c80171e96044c7bd8659081638b47ba88850252201c13488fe8c8302c40578f628bc7178c00b83011ec63d4403c86051f4118be6d78dc10c0a36b22c7c3ab0b1d180616b80d28bc7180403c85e28c033d747be86050bc7005c7a5458b83f60eac2c584ee8ba30b4406f458b912e1fe40e8849515c626522c3cdb71c663a2c1d5808f081207ec3c7458590c63dca2b3cdc11b1203dc6d7456589e608122a8c3ff078e2014869864313e60652149c3ff0f1a13cc7ac80fd0c861974149428f893e0a3c0c545479b5a241c24c818b10c23702276c4ed0c6514ae20481fb0b1513ee4ca808111d113b620481fb004213348c6807c89af10240fd85da895b0b54279864289531b5c47944a58d86123a251c49908bd123624c8826832b07dc0ca44778b6e3d4a23ac0b10995116e24f841688a3127c2ed412f815a04ba211cba308b505fe0bf812285273ecc16d8f0282630a4c098441589ae11fc252440d881226d2205c005047d0ed632f8ef515d63a121d3ce950e4a3a4a1d1c65f04d2270c43d877a873f237c7a9432b869e29da18acaa50f850c26403836f11050bf639b840503f61ef43da42ed816e187212ec2d7048d01a61428068848f0a1445f4219870e0caa0ffc7dd22b61d944c141ef8b7a17047c9418d801e0034714414780121c9a09ac95d0fe1016600c80588263097412341139eee105c7be40e995121062042c5b9206101ee2de85c11c7101a6057856703a2238202cc07b024a01a402c80851596008c24680d6810b021403480e91cee16e473d408580d2006c02c802302263ad474b80851d6e005443f8172822701a402c802302263b042dc8ee0822702b400d8113002a01a402c802301de1f8c46481310c0a3a9a098c2d912e21fa43ed411380d2006c02c81470d663aa2069c72509d901a6042805900d2195c25685d1022604c4234406981d2021402c8023003601a40698f131e8a3d1c3028f2081a7021400d806901a601640118135206a3efc81b82db121a00542a34135815a016401181350ec61eec0c684230c1a430a0c6c3a51ff904d609c82a501d2010400489ab050a04d416a861f1479034e7e79011063241ba034c38f00f601640118085003603a403482a50412034c0ff82ed05fa3c1c0f78219051e07d410a8b11031a204a17ec04105120bf40fa86b516190bf63688f1485db002400a85651b560c646d041ff8036021402c8023015a07fc3b187bb058625347de85851f810b0e056831483ff04e4069838f00f601640118085003603a403482a50412010400481ff002a378c40887a7051e0b6c58641ff854a03a40208289026b016416a8a3d02a20e6420a8a3907b1034e1c7807b00b2008c042801b01d201a415282090916128c254861f10d600541cf83a3026a086414480d30612159209ac13903fe05941e984e30586180409a876d05b63f02161c8ab051e0a2440842199e463c1c0f7828f03ea1c9458a41ff815a04e40ff800d0eae180409a87c91f7a20a47e041ff808211d44918a3c81d3016428d847701d2296c233841508fe25aa074c05908ee) (q (ReplayFast.packedGroup 6 0xf767bf897f1f050f661da801b0b3d0ed600d84d0865f006c19789c50b3d0e9e53584db018100ce0478032865f006c19743a39c5a016c7ba438d8be6147c322889f02290dfe28f854b022215ec44442c980160b221b6c00f001639921acc1d906b10d5e83090b910fa383a1a0c0131bb507ce2e781f28667173c377432f938a1c12196c00f000e379a195c4970e5d0bde2dc90ac85e313c409683c485a7139419142c9a2c60d5a150c4f107d109fe278807084a3017c7c2423f85de0c3c54f4159893e1b040ac4209882617a20dac8870bd1065609b84e3022d062e24d841682ff17cc32e919e82c3263c7be415586fe26a209dc5b90efe1c1a098c51b10850486088812907e904761c6876a821b0cac7cf40dd851211f2069c59b0b261482067c34f083102e6279910e813306d42ae87ff156102363ff84ee80bf17ec04c838f00be0efc1ff808d041e02e4067842500ba055406e81fb01a608243e940d38132017c04680b9019e03741ff842500ba196c40580d315661ab206ec5a10239034e7a58e8503f6155c50c82d1092a07ac3fc829b14fa3dea067c0b9011a0e3c02f83bf041e0ffc04c80cf03f6034c06e8209021a184c00681210d2204c4715842100ba1e543e9413183f61b741ff845501b604c448a8b3b0916209c45b847b05a60f742ad872d0fc213f2090c2a5161e29a47a481611ed5043605783d912e6108408640dd8132017c05c808d019e034c55980cf01ba034a086c48b1c560f8445b40d39eba036c48a848b0fce1fe44bd8f74819f3a0c057861310960cbc210805d0d66034a05cc08d00be026405c8abb019e04840868f4b0b7a12147ab410d8cbe1544556810c82432aec242811c819f0ffc06781fb024204ec009829b0bfa07ac0bf82d1104e0364363413b824204ec19689fb105d04ee0fd83ff1f6629f43fc849521ce19c450c82fd00b904860fd8abb07fe3df422885971ef601743a5829b03d60b4453f86c7017e1302067cabb019e1d2c14d85d30e7e1a0c08e40cf95760e3c1df820f07fe15341d38e93093e2fbc2308093023902e6046805f013204ec13f82c902fe033c05c81fb04fe0ffc09082d707162872090c3ff1eb60944090860d09c643ec3dd413b811a017c04c819501720ffc0c581fb1eba3df409d82d705e106567428e83031702bc559817e8263036c16a81951229036e271851d14fe0b5402e408d80be0264008818b0cbe023440580db002e181a06dc42500ba02b4309408d8316005c04680db001227ec48040db8316005c046865f07fe08fc4fd80ad00ba16f47ab8dbd054207dc1d588b50f620f8406d81311c710a867ab828f1f5d08fe43e823f1b5902367be8f4b03ee154404684e31ef6171415a89d909161f0c23d86e5039d062e00b82f706660374427818b0c0d037630980dd12ee0a82199cf5d1e96062e14286b3031625d402e42f784fe0b2443e862e859309fc4fd82a1815e220213fcf5d1efa18147a541738b720f8471a413b815e3d7206ec05d07fe02e4059891e817327ec1a0408d87fe07dc2a88aad0bb5017e02f816900be0264046816701ba197c1c780b9059204ec0fd817304fe0bdc24582b509c60a844eb837485ef209c16d83b484ff3c1457580131eb505ce32f851b00260ad4245810d104e23ec0c6413b871e275c08e40dd82ce02e409d8009000205cc20481fb04a227b441386c70aae037440d8ef284a33c1452c8f6c82e7362400980ce82770e3c28d82c902ce004c067840903f6048417b813b104e1b1c24580dd1ca610dc7ac413b801a0b4416b8115025238aa090c00103ca3db47ad81211069033e74a870d0c0a3a0205cc00902ce004400b8dc10c0e181422d884f1b7e22141d18418811b017c04c808d01720ccc32f80cf0be614643a1848b04a21b7a067c08d0132017c05c8333081a197c13f8173081207ec33383b50916127c15a862b1e060f941048ef10276258c11f89a306da02f40678934876b04340098ef082e739d40b980d286670ccc1da84ed00f21d0c24583d90616034a1dac9ed07b21ce4741801308150cce28d8167076a10240fd84490666394c2458827072e0b443fc8117092a22ea224cf6d015e11241858ab51f650ed60b38e831d2a1814069c0131d0102e6046805f013202e40694251904e0b4435881ea817310340b3827f0172094436f427f9e0a229c74a40d3811a017c04c80d309020f640b383b509c609fa1ecc0ad015e3bca13fc4ed13da159c3b186390e720eac3ed827f1d0639d440785a5135d0ed624081671ca6122c05c80ad07b1034e046809900be12042a3848102ce13b44f683b501a63a0a240c51b02ce1e6c1998e53091620941ecc5670756203a199c2f7099a02bc7b542f7895a127c3008e82822726cc3ad82b4811b026402f808d022602e405680170901044e28d82b51366133c0b3879b0666116c17b408d8132017c0898167011a3db477989ed121a005c7a4408d82ce023430282f7802e2102069c72510be138c06985b305ee0f62046c0170119112604e87db015e25c4144849f05a21c3c3aa411382260262208c48508310cce13084ab0832146c07683330d9e104402483d308921d1a17bc3f705ed034e236848b01a5151e7b58f03074a3a4a276cf6d1e0a0e9474a44ad895a0ed2266cf6b01ee3a4a256c2d700e5120632f823f1081) (ReplayFast.packedGroup 6 0x8409380ef01e603c482585e10e9103c6118840903f6281429a88270ff2125487387ad00fe01f447a86690c3205040e980f105ba135c372910f209d03c621f821d01e21f92093c11301e600cc010805d024e122c24f82b509c6419c09c840903f61a3c478909a824f03cc089805d024e04ac0bf419b88020b6c48d417fa09641a427b85f6825703cc089805d024e02b40958309000e004c709412b81e6044c02e81270066412c20087e70c1204aa0a2c5bb0f82425a093c40903f61b5450241138b8203cc010803300b2049c28d82b50226122c1e4811705a2209c3c1412781e600cc0a2849f1e62419c24f8127114d05160b38783081207ec50287f9092a439c50c86691e82135c7a14131853607ac15a81451361049e003812682570164107849f004210948e8879500ba10ec09c847d14e629b413c8695132e07ac53884430d06172437d89b281e7170401985bb00b240f2048c2970522066c0488042819b197c22840b993661d2c25580bf111100ce2e0803280ab126c058802714521d62019c2e700aa0ed401080cd1d7603cc7628499016202e47608a951d8e13c401981da8173126448380b91d8e1d3473b40f39d7600cc079827f1d8d03ce1e08ebe819b01541da8021019a04ac54a813101e504ae0668055076a04ac09880070042004c33b412b88f6072482540cd876a015409580cd026305fc20084990c6e004c2ff40cd8256001c00083b500aa008409885ef093205fc2008127152e25f43fd84e309e60a04066805c832b10040008194826300841da805502560004098805d05560bac13c817f0802065610281950df905fe009832c826314ac224412b876a0154079410d880218da079c0b109321f041eb405585ce28941da802100aa03cc521800705361964009824b1bda0b4424640f380420154521802100aa0a6c32c834d04960b4405887390e91015601080f300aa173c00985f1000e16fc5448dee80ab03cc0038127076a01540864127802637c2086c007092e004c6f684d71be503ce01080f30be2173c07440f3876a02c407981c920cd03ce24b830b0f0503762118948819302c455c406f8ae2055a02ac17f00430e442f2839100421b7c01083911d0900ce009884a804303cc1c8805f0b9e1394037803300aa000400985fd0bfe01446d880211ee20b5c20086931ef6246c02e812908260fd403581d1039a24b43e1824d226a201c03e835f06ce07b414a4055872200cc079801300aa05a420080af00db000c467808d07be36e202ac39109ca00cc0798f7d1ee2100416b80af01961d8c001863912f2233c02e87c9101a1ddc0e883db15020e8a019c06f01e60e4402f85f10066146c249841b00aa004c028812911110156079839100be17c403784e500da01542e7813a80ab017c2f882d700a901b6079839100be17c403780330a360c9427287ee806703cc1c8805f00de00cc06e806d019103765598ef481930b5400980dd0de900ce079839100be01bc019806d8cae1142019c4e501e60e44064801300663c0c3688f048067017c2e780b30ec60b543e487db10e601b411e823b04f20ab405d812b0dce0c0c0f681a1034602cc3b187c9025607e405d82110eb21e84368813914ca335c6df80ff09ce1cc41d58033024d01b60368fb281933df43688f7a80ab3df40648f7b0262210c02a8ef481931a4c21e83f709263bd2037c06f156601bc1c880f30192190418084cf1f190326079839100be17c403784e506023e84368810c80e3127c41c897080df0e4427280f31efa16147b9806f06d63dc2037c0f3072213940378f7d00be17c416b80131b62014419a82bf0446008477a8f7b02520d3c17a83f51ef20fb444180a90e323dd40f18311019101be65f8cbb1efa017c2408f710be2004c6d8849905ae1b4452a876305fe01c47bd81f903e21f6c29784e309d20d3c4d7823b14563de413e824f07ee11c43f983ad00dd088e11188c289cb03cc1c8805f12521062267c4010285133627882d70ebd03763c580dc86d712641b544c188021e321c8c0130ac60e42256c21511d10e461c8845688f702c431f4295852a103c02143918922106407983910bc210641c8865108f603cc0b781670a361144236848b01ca254425d448f8d9e19443438a510ae90e46079848f05ce100405b87a909e2039405b80030ffe2a5c20087a909c607240ba82d109760e4456e448f815e03cc20c848f0b7605d416b90ad138a4242247c003039216ec0ba82d7091e42ec84e811b0be22a0c860448f94a6425c3b485f31186174c85c448188022ada20ac415108511ee23d8456886b10d4809447b89022abc23d44818b5a11ee3f5805c88a3173c1464449a096159482a432f9c0e0eac82b430980061ffc3f3830b214103ce00983b5003636cc22483b500363d7c05780f3065e3e2c16b875912f244940e8823b049a1144094830888a30b5c057868d12f103ce1da832f003636cc7438ef701e611260048f6e81e73d7c0598f8b05ae03dc06586d10ede1db41288f7f1f123e0427180f2867b0cf411f4417895e1efc53540538eb2014c31144138ca212143c841758ec625e43ed8174864b1944192819e881b044444c88888817078c22c8a9e87eb0dbc41543e585ae075c4bc43d9891e031c091432f80360cbc1da83e507b1036e7c280db01250f965298e871f0a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e1403c83dc811f01b402984191252016e02d8f851f1615843028f5e80b715847af80b71f16330c662866303ea0c3416b8a8722ce3e243e4911122a6016c08d8f7e80b702dc2788799078a047c3a7840307f614dc25e83890645014e02d805300f200542fd81fd0196023c20284530199032e03c82b3080a272c02e80b10ec6056c31c87a90f9244d43bb867109c61a14310813710e2032a06dc387023d016e20c85610f56016c00a8319109d023e7b880150265016e20c856101621eac18685e480a71064494841900a6008c7cb85611ec2005405b808f0619014e01184190066014c02d805d137a036400a80e881b3037c112826906720bcc1b38313002a201a02dc05b002a023e427831902c1016e01180df044a09a416880f103ca084c27891670ebe1f242238a0e80a7008c20c8033011e01744de805300b602d406c4053816a037c1688052811f1064019856101e6016e00a808f0ec6000c31c87c9101a1ddc02d80cb078a13c47d488571c79023e05b85851b5e38ac7b28173011e036a079c4190ac200540588003101a153c0e88a8111060f6c1b08369078a0bbc43640d98b9a03643d540f18252030400a82c1100d03a642782d50d49036e0fa837281b313c40018ab7103e0fdc00a811f08de0c1c08c81290cea0172066cf75001236e2065c1730745016e6bd805b1b7101b6019806d14e902662f8807a80ef291c1c5807680f7170c544406d80da0084264406d883201b403d8099019a158406540cd8132033420084f1078e201487490d3113a0ea428981a30cf103362b08f6c813302dc20080cd0b7202647d440cd9efa07d43cc409988020472036c41900da01e4066806d00f21064327805f0bde02dc04c8f95050e260418f87bb0f720b448a98281065502660368021083207d4327805f0b961ccc36782b10d6e0fdc0e2407b8c9e0262036c41900f601b4159805f0b8617c454485e480f701ec02f40cd8ac23d82065cf6d085a3daa05cc5f1116502b67ac83c11ea50266154805e80ab170c09d403380b20084019805f1e9a3dbc02f805900aa3e2c03c8f7f01323d7c06d84b88133016402a8f8b0b4212e202ac0590b7a3e1c2b083191ebd00ce02c83370042015415b8032811b04e48c7876c8067008402a803300f7106408d82b28067015432b8401006613240fa85e50b961eac20c85b50b520ac43e1861b10b1015602c8337124a015426485e500db098454387aa80ab197c2e18033051a0aca019c4c90802197c04c402180661e4c019805514ea01b401980591ede008402c8191097101b603680550066008403d8f731ef6017c24f865f08a23dc42fb84e3082211aa03dc03300da0084056807b0cbe02e203dc07b00ba2acc20089390026023203dc0130cbe02e4200808d0f96098424f85f7116e138c1ed83e10bc2088403d408d8ffe02340a78dbe8173017c2288168815b00cc03680551f3e127c05c8efb156602b440783ab002636da05cc03300da01547cf849f01723e343f385f7116e1fe427183db07c2439c1a540b9804200cc02a805f0b9e17c453c406d806601b474280330dbd01b602a803300da02e47b980c380b23dba05cc06d0066006c1dc406d804200cc02f8a95053601540368f731efa07ac06682d11ee2100405c8ef51236032a05cc29b03d60b9402f83cb0536030a036c021006602e420080d900ba02b400985fd00d90366010803300be0a6c32c824b05ca141c061c1b1110a010a05cc05f148605a202ac0330042015405c8e850b7a0d3474840b98172017c058891100be0a6c32c80130496006c2fe82d10e723e1205cca95017212640618f7d148604347b840c3817211541c780c305361964283824b152a174c50082f30d6e26c410184d307f212c42b988a28187004c2fe80b10ec61f2414d865904960a6c2e981b1018502e648880b1152a0a6c32c80131406092c283801b0bfa0b447c5875d1dee295417281ed07f20b140d8804280ab00cc3c9803300aa02e41808f7a8173006c7c4405588aa02e4019802101b203a402a805d01e213047b840f181e203a202ac0f30bde0bac32e82ab04f203c47b8819500a903ce0788f7d085a3dc2078c0b101df15f414940e988aa036401980e91222004c2fe801b1efe0a847c540e980420ccc05c40d9817217c42e780e90041030e16882df05ca073c02181ed081d02e601980b900be006c74340b9802600cc02f801b1f023e247b785fd004200cc02f8f85016211cc39c85d11f0d013611284188067124401080330172013414d81eb01860b940d882630831030e0108033009a0a6c0f580b90796173c32f85270d6e1b3c20c404d804200cc0618425009a1062061c021006602e407980cd00ba07cc06c848b093e0ad427180c3001e03c206cc0d9001e001c07740f1a0de066c82740ef80262b3206cc139015a197c3b985bb04f207ac28382d105e6004c164897901fe0d840e8811900d62822061c76d0b760b6c86040b9804200cc06c874b0536004c098844503d603bc05c84610216030a077c02100660364098848b01e60a6c0f582d1104e004c2e088fd004200cc07980d90262122c14d81eb05a2209c077805d015a0512077c29b0ba6059c39f86cf0e9103662e0811301e6008401980ef0916127c15a84e320ce127c20481fb209e1a3c0e580d902ee2972077c1130066) (ReplayFast.packedGroup 6 0x15c017815d02020994084818703a206140d1898d12ce09fc0c9410183120014080810d1bdd04063748100832741bc2d5813c82030014080410d84ca06144b3810c804f1cf401340578a1a015c462802f0326015c05b81b104ba39ca0d8c00d0419064e2de8056831b00146f74057805e015c836900f20ae413482f84cd1cc1015e2ee852d005e16dc829904920c602dc27882d70ce6117449688090eb2015c0274069a39a2562017c02f02ce00bc092806882c312144cd4069805e2494034818d005e05840c7c0590c1d0636017805902c20556820805902e501a601781610a1a055403481f70e51055636981550491058632d8485012615fc4b6827513de1a2c37885d90b6900be098802e828740240fb80fd85162ba2017c0fd005e03e207ec131028603f401780190241050e0988142828f010c04a8145829223a20a1c0fd005e16e41809016824316e428685831d6503f609880fd005e006406240fd82620484017900b200a1b7407e9011051e10d48d040fd805e03f42864133a00e008c8064121826600bc09890070a1a15fc4b68275024104ce0178131018b0624546828b0a1900be01780c5028604cc00c85b9118a42ac76b857f050e222a0a1c2b7018a00bc0998019029e0a2c4624133805e006406280cba0a6062448b828b128d031601780c5002a006410685b90012257c2c18d94818b00bc00c80b7026603140654133856e032e0a3818e818b24a40a2407782c6060a017c0cb005e25b40df81a304ea15fc07e8121018a01dc09989830f7616e483d8df7016e1fa2099c0fd0b72421203bc02f12da03f4065857f04ea0484062892900ed048632785f3125617643458689090e087c12140c59252193c13a896d0346048406281330b72429c0aa9090818b193c13a896d0346048406290b102aa424a062c96d037e09d432781bd10f6050c3bd80c5037e06f48be8807018214e20a1c28b03ee226c0298f44824304844c187b90502050482a828f208d050614383f1092e11bc3644121a0ce413c4c49060819700bc4b681a30afe074413a864f01fa05042f98929125604842ec868b08de050c0b080ca828725b40d1857f03a2051c250814307e21d9a0a3c18914260a2a0a0c02f01fa25b40d1857f03a205040a38161894213aa0a3c1931d7103f64b681b9037e09d432781bd0b8a1c4c36780fd090e08d439986b714c62a3c1294141805e24a40a041438b723b920a0c02f12da06fc0dc81a30afe074413a81bd01fa050c2508140828712840a181331dd2055476a414382c23aea099c3f107060ae207ec5c50e261b3c243871700861cd437b855301f900be017818c81973ae482189f11e4900be01788c5028d00be01780b7028e08c406581b1036d032e2e185ef037a1ccc0a180cb0266029c2aa863b0c8e0fdc04a918704ae122c4c541b78b7a1a8a0d8c3f103fe25820a3c02f032a02dc0a38283050e0fc424b81ff0ffe207c42e8949072e117c34e869b098610c42ac852f0e8a19ac6918322828f170c0de82310caa1ccc06582d10266029c2aa8647012a461c35b85df1309051606b861d0505050e06587330b8617bc0de8133014e155431d864707ee025429491870651032e39986550bde25a42a28186814f06f419d80cb014e27d40c1402f805e051203bc147207d00be03b8143005d05561ff83e30ffa44440aa8392827702dc0ff88c2805f04ec46286d3005e0edc124402f83ee02dc1ff8987005e00441ab413b832a04ec05b85f309321cac8ad87dd1279066e2de8e6c82871714388819b0da607dc0a18249130e1e5a0a1c0b7049216641ff880502860e2c1e1419b8b8a1c4409d81959286414a09dc72903ee05741ff898706a501de03b812101ae065409d8374832b04ec1bb41218be6147c322854b14ce10ac2bd85910241064e81d82ed208505860c48a131d823af40c98ec480ef058403b418f81ae07d4034407786f6063406b8077080207d42db85bd20a600bc830416186f605840c6c17302ff0d9482041738b7a16dc81e416182c201de06b81730b7242a405b84cf070a01da0b9d06512fe417a0b0c5c501ae16f42db8401027607d482e8f2b0c2e0f8c3e18805031e0bf2085c1bd02c6042a0a6c517029a04420a7c1f710a905160a2814783ee01a20a2c3bb210105067688ed713123b6209dc0b305aa22a2099c35d04e2032a098c65d12ad04ae02c801c824f02bc12e411d816e0972089c019006504360db8265030e14940f3824506ba20c2085c1830372220a084c187030a07440d184a081ff016481c40f78b4612a2079c579123103c61b681e481d3051c45e40df831a1a0206cc4bb0bf5032e0de81e0815b023c7a840a5814a0082047c0170041023632890de80a70d440e340338f26014c0198a7480db16441f34053811e01b401080531e9a02340568f4f0be60c12056cf53015a0adc4bf8f54811f014c0108f5b00da3d34046808f1e9e008c7aa80b101963d2434f80f68197014c010806d1e9a008c7aa81fb01be1a7c1688a54811f3d6c65a84f1011e032c7a4801505ae181c3b1875912f22954001879f0fb621cc8a2880d0a7a1bac08f81090789032e06f822504d20b447a9875f1c5203c406c408f816a02dc7788f4901be089413482d101e238a43af8f52811b014c010839e80b70b6c046405380a61064036805b011e)) (q (ReplayFast.packedGroup 6 0x13422b804d00463d72026c133009a134403d814f05ce026407d84bb15ba062c07240998046026420c414f80f6290c1738023002203640fb8acd034a27843dd87b70ffa454c3d68615034a16ec2df80fb016212641b1840707fa12fc117845f01ca346c1d782d28193008c02e407b82de0b9c00885bb019209fc03d40c9800e37aa03dc0fb1075013609980230276013403d80231ee63dbc7bd8f710766008c7b884f1004603241f4850f0056050e0088db080f717c403d8a6e809b008c099813b1486008c09d8f6f1ee2008c7b98011004601347be8299028501360118db1093202c43a78817006209e4026414385c222141008042828324a47be41098be2042209dc05f1edd04ce0998023032228ba099c0230831049e6f986051bd9048616c84f5016e4514252411f8e6a1bda08ec26d02c601dc0c381b904e5046e20087ff101a20043f3410d89e2286a07ec1b9030608ac10440f986ea0dda065c10d0239031633185bd0ba902362d781b48113131479b40638be20232017c92520cd008e011812500c6032c0178011018900be03180cb0112004401781271d8d018e0658011024200bc011806301fa032c00880f880c7032c008802300c600bc07c40fd8176024c3c380fc82130cd420a40fd890a09d44f540f981ae0c6408640cb804623ac28680cb004623ac01780af023d032e01188eb041a00244af4089805e008c042831902390216242857f12da024c0b0865113de0c743c340698cae0c82031c2750a72058202bc96d0a19009e142913680470224042826500ae006401181091d79008e04280270112015c00c802f0046259c13281091d8e3b140c58ec080af02240428265004e00bc02b905b2076042475e896720b2116c031905480af02143748027010a02244b38265005e015c82290430316042481f80631d71015e0428967004e0214044802d04ca06f43ef8187100e068c1418057016211e4366841d0f760fdc8a983d309c6128a02bc08504ca061c3ef805700d1022604280890032032c13280f8811302143748085019600b43ef8967034616f483e832f011242ca07cc5bd005a042476d40cb804e021406585bd0032008c0168265005e04247778ee70316251477640cb81f2021401380cb0b7a00b4017908d04ca259c845818b2112018e2f8806281f316f404280cb002200b401787df12ce068c07c8e1503d2431207cc08504ca061c0e880cb002206f4403802d0a72015c2be812f06e9032e042802d04ca042406b4063802206f40c38807063a1e9420f85c300c62a62042c027010a03e4804802f20b60b5c06580af050a18144d78d0320aa1f5c0f685f101ea107c27c84e30dda1c8c4d040f9810a009c07c802301fa050c81340fd810a009c07c80190046053c01780fd04ea04241d882d71dbd03f600c811a81f303e40088085026603f4758413381f2004407c894b010a00bc08dc5bd1db60c6485a40fd83ea03f207cc08501f216e483d40f9805e23144b681a3027a16e470281e92155021601380f9010a25b40d183bf005e046c80980b1027a4044366818b0936456c80681330be21cac802411b92da068c13a802f016e042408d813d0276006405b828713061ee4892823d03fe21740ae85b302821c0a09dca1520dd046e05b81891d8e0b5c2fc8a13004617c408d8eb902763b120aec98302761ee43818aa2810b03e44b68085037e25b40d1802f027a048400c88a1104207a41bc4069844e079c1b38068827b09d40cb40f98a1a02dc07c802f023f091c16b811da0da16dc83140f98a1a02161db8027804e00b404280f9010a00bc013857f12da068c0e88275032e047417b82d7039a1f0c86985b9130642aa08ed05b20b20b5c18a81cc810b00bc013896d034609d40cb811d0a06047c04285b9019240ba08fc96d034600bc80980c92021047601780270afe04f413a81970d7a074408e811f02ba12cc05b8aa10b720024708415d816e15fc0e88275005e41bc143881d03fe0b44253881f02d9047605b813d004e06f40178275032e1af44b681a302ba273c08e8129100d0576828904f05ae1c7a09ec02704ea1af42bf896d037a089c034411f89e2198c16b80b70c22073440e87c90f8e0a1c888915304f60f1c3a7811f0dce10bc2af846f0a6e0e1c25e87131a520c8a08ec2d703521b8c36587a307b206a2013c027023a231412485bd005e09940c281a312ce20642dc80c92179047608e88c5004d0476013813d0b7a0474298413d804e00bc086c5bd10310406094888d106902ee13881df030d009e0ca815d0202009c0868265021209940c381d10fbe068c4b380d70032015c05d80c920d502ee2db817320c23cac24b88d501750436080811d0a1904060179063005e1e2202bc129037a1af4403402782022314080805704ca06140d18967005e009c086813d0b7a0324738413d8b7a39ca086c0270202015c132818703a206140d183e1021a0034132818703a206140d18967005e16f408490c5016216ac265813c821b13c40278611100a0b44869894f0489009e080819b0202015c13281850346259c00685bd004e428a080c19502021752064c60b019104060ae8057020204341328185030e07444b38109005e068c0c984f1036200641f4904283630fa4762419388ea064a086c2650212001408686e90ef1043637488668203) (q (ReplayFast.packedGroup 6 0x740088023022a04a40e881df05de0d7c00b8807049a09d443b81cd0f8e0236892827b038e02bc11d4045803a004409480450b361504174404581462a0400e808d013e011403f803b0a4201241d3826b012a05140b140a3803a023404f807f002200ec2a180ab0a4202ec3b08146811b011403f812900ce150c1f74045803a004401d81290b3a168c050806708820ba40228489018245f44b6407f803a04a4046851500fe0fac3d7407f80fe023600e8115025204440e28087810e152a03fc01d002e008c2848049074e09d4032c87700c316f40af40458252019400e826b02c605241a3808a803b00ec08a812900fe0184032806703be04042a1808d07de007428a878102ca0834075817d008a12ba046c5430b2a0fac290401d825201840338065022a01fc0ef81010a860fbc046801d041e0d7c1a18807068e2912046c12900c2019c08a807f00ca077c080851502ca00ec2b485c713760c1a030c07f00760454094808d089a01842bf81c50a86083413880d50146005405840d5811a01fc08a81c50a8611341f740a3811a01842bf844d00fe00ec08a8129039e09c405180130163083c1b080a8814702340308211003902360fe808d015216542d181e0811b045403f8a8103be04040fe803b025200540098781014600d401c8037041e035425781bd09121364120859301a6023435c833f0959023633080b1011a0f52058c3cf21be10aa03fc12900fe02c4033407f825201fc2c88543111101fe1ed821d03ba074408581290f02008c0098877032e005401d820d04d6058c04a8347106a23a431384e302a604dc10a83ef04aa112c1e282cd100a202440681e9226a45143e5807f0312284c2c0867a816308740ee810b022a004c06a81290f02008c0cb80150076018401a8645095e06ec12a81bd0912136404a84d5106a23a427182150d7227f42fb80b0843b042c4ca8211806e060a085c129021608442cd85a305ea222410bc51f07dd084608581e1807604a417488890a82122413a896d01820b2c40341c79f760fcc7e041bd8b221504444414f889617b2099c59b0a920ba2036c8af00d904366f38df31bd204346ea404580c21a84022412b83c240ea036cfc714363ed201dc115025200ec0b3851b026620d40888011067900ee094803b090611fc036814f025605240328011090a045409481a1037a058a0d0c3f5081504ae094803b090611fc036814f00ce004408a88e9093a04442b6808b067608fa036c03b082201b401182550256108401d848508fe120c02c81150252071427185110092028c033815308960684474837d038d06861688a34825704ac036c013084200ec242847f090604a403688890092118c10982110341084e4ca844d1501084601085cf022a04a40ef820f06be0d0c1018589100d06862fa919e807729ac25782c7025200ec4ca8a8100d61134088850507dd00ee53584af058e04a401d81a1002e0b3c0838791007a18920d0c03b14d612bc1638129042200840be81630f220d0c1a385b103410846095803b936e045453583170202141428884e303a212bc02c81290026004401a803b01d6019c02483db073a112c1078361068e078c011896d04aa0f1440687cb038e21e447441c780ce0f6c0cb83c5100a44d443b8137042a0b340f481c700fd083e177806e841b29ac54280c080d704a44ca80e3010201ac3bd83610bad071e2de8a12822b071c0ca81150e2a1322102c3ef03f908060fe81e283ff055c00882e883fb04a403382291501071e08a808e81cf16dc43b40e3806a265206ac12906860a7c16082bd018102c67ea88771fba12d44fe80b11f6e0bac32e82ab133e28c415340b1816208c414482a506e2039c06a81c701c62e648ed866f102e27920fcc97f0032065a0fac5bf08ed04560948265030a03040c382cb02c60b941a18244821f1b3c2e286bb068a1bda037c11500de043a0f8c5b91fad07a60f48fd3080a3f620f4c40908023f920f2c05f1e99078650d900481fb172407e41db8b461b6c33641c78936071a0e9c7530576010a0e7c12914d6030426d84890b22142444441cb83a21d4203dc0d7039201ea048c0910326035a0dbc1b7004102460e7865f004209640e585c9035e467c10481d30cda113c3f682af0306097c048895483a7236443486da8397072c0e7c195032d072e0168020839306d404241c7851220ca0e2c0bb0201026e35e809b049a074446b41b98e2a00ca04bc5d3042e08b404b41b5836a00840098892836f096414d874b152607aa0dac1b1036a3a940db87411d3906de0d881b51d4a24a4751805913f63a6a0dac1b10b7a3a620d8c02301f600ca0cdc2c7234501e60118078832f18c47504195846201ca0b0c0231ede03ec822414d801e0582085c129029a042a0c9c4850f9a123a0c5c1d71fad062647a8fd882db448431040998b823f0a039c0730b8201cc026816d002a00640c480b1013106260118ad31095026629d809882db0134039805905cd01ce02680230225013602685c10046013403983b882c300cc004833082bb008c1dc41338252146c2064073809a1704011813300e60132099c04d0b8204ca0a7c081014227340884133809a04cc0c880230b720c047cc4133804620dc026c04d0266008c17c80328267013404c80230ac2106204cc023149901ee2dd8032809b) (ReplayFast.packedGroup 6 0x8403680ab001202b64fd8fca8157194403fc0b1015901b6011846500bd00c6018802300c900c605e846500da16f42db801f019a0a14057808d0f3e056c064804912ea00c2036c46500be0a140578f79124a00243cf806c80e3020412a8071074207bc7b8407180e2017c2e0807f010e412a051c5bd0155027e0b380a8812706bc46e88a480db16f42e08fb08093008c1cd40218322009c0108071011e0124049806d00a2004456984908133007407840938092023c04985c1012a026407d882281331d6489280990b76418c14289ae813302a41f28fc8812b01cc7da4049811e024c04a84c9013201242dc8285135e24a47d440998066004414280510f3e0502028c01d00a1024e0498027011e02bc04ac0731e91024e0b580af00e6020e2e0808f1f6901c6013807080ff3dc407d905080e305bc15940218042009e494808480430174013802100e201fc03981970bc2095203fc033016601f2038c059004e008402e803300e201cc04c407180420164038807f050a3f0a03fc021050a01fa038c2d5016600840198059009a053403f80b300b21e7c051404d9f86027c75c4027802e064c013819100ba170402680d31e920b0c7ac404d80b2013416a805901063dfc7ca8095070a01c2041c28505aa02cc11e804980b21f543ed90e922221d8c0a687710126122c271839507020f12013c19100ba016402480e31ede3d747a58f7105aa0a140838f7b0106009c3ea81a321d21e74080410785aa3dd415b8f7d047a13dc3ed87d7025a1b82071c19100ba038c0698fb50a7e075c7e440e381f6194402c80e28123024475540e3890a123c07141018b86056207bc05909a1028e07d80a31d9d03ae341866d138e179a071c469096e067a070c44f0c95037e30f839908d900d601a81af0b9208244e381db12a903562d186da806b00d43be89c70cd9034e008860681a3007409a40c183e23f0a05ec1f510ed02c61ff87a9034e2052056cfcb0b723fd2055c06310ed018602c871500c207940428876806b06b42e480348153234c7e840a3838201ca050cabd00e5027e18f8072812b24ec039408d90a601ca045c017036d021e30280728107249c03940818046095203fc05903e101f62d687c480eb05dc40e406f86de0d9c0f3876080db007406f404b9f9201bc7e7807500da012c7e8407592ce292a037cfc900de3f440368061149600b443b406f9f9202d42f9813f0b763d2c37181311f6901b67da8a3b01ce1b8c8a981230916125c7e7864d02421f1c2918e41021e0472035c1fb080a18a40b684c700f901260578074808b01ec75f4043815a01647a6403f8356060a01ec94b033900ee0c68e60807317240d7896f09ba179a01bc0b7114900d63be85e6803b045401e8995042601bc01a801d0182020407188e9120602a401b835f008900de00e803d0182038c0948081022a01bc11f88e8803b00d4037803d04262a044ca8115010e150c024857111d2096c45c8361003a038c02280a8803b04a40378115010e00f410980351502150c024857111d222e41a18361003a096c187827705a214544ca82fb0076093404784af08de1a0c01b801900221c840e185eb011e170c03f85c100da04340d280d0806f0454037803b007a265401a8a81010e0bec1098543009215bc094857111d222e41a1801d04b60c3c13b84af0d061ae428a846f06c20b44271824d011e00cc4418015007200dc02185eb0b861704036812b1426190c03989d3046e3ba201ac59b0b26020c01a88e900d612bc243803f02ad01ae01a88e9007a01ac1d34035810601bc01e83a7132a007408a825b061e22e413b8361090e220c01a84ae810701bc01e83a7010e007408a808309f612bc12d830f090e09da043c06f022a20d418781008107138426f83a7017a00ec00e8115007a166c0378a81132a15a406983cd09f6020c18788b9082e0cfc18d89a101ed01be01e8213150201bc2a1821680d70b1c0354081807a084c540899514d603041d3854901c601240a580a906de1dea037c06f003a023c0dc8129022200f4040899480df04a4088803d132a02040d8404580221dea021c25500e6286c14284371da100fe1af835d003a00ec08a8277041900f600e91b9022a04a401e806f06220bbc1bf8129007a045400e808f03a201bc168831105de06c402183db04aa184427188890b2200fc1f74043807a0074094806f0622080201fc03d003a023c08a812900de0c4417781b105a207442ca888909c6147c12a861107b6080201ec129007a0444008811511d208fc285851f0076010c02280110b460284174806709121104137803f011500f60088129007a04cc0408066807b052c01d801d011e00440218107003204a401e81ff0092028424480670d0603840a7407f811e0794128805f02763d7c0a68abc807b00f404380430b46011600e820508b100f60a5803b003a04540218317002204a408085210102019c103816503421164243826f045612bc01e84e10435010e008801d0252201c1b7836703c50076094801d008a04440a4804302c609ac0cd80c08087011441a8129003a04440a48011022a08fc171803b150223bc2bf8133008609ac106404580fe0074011811509c6011428b857111d20b4404a8a810afe0f6c0c3824d002e095443b83c5011a202204ac0450ae223a4168851709c6)))) (q (q (ReplayFast.packedGroup 6 0x5fa007c1bf12da21da002c0af000900360048dca800b023c00289990055001e0068007007d00360c881250831001e006808f001e001c492850d015e024c065400f804e001e018800703d6265c0178007032a01940188007132e00941338042800f003c020800702d6020a007c04500620094003805900be012402681b5007e004c1de8751001e1e1401c8034809b0104003804c809301040038049009b005c4374049804a017c02289090b8a1c4432d8031000e01640da8785007e06bc5228751001e06640d9820b0f861f2403b81850866029c8749111069224c435f87010916138c50283c7204100fe020803e808b01040038045002621ba022c045008200c40038dc31bc6023c52287511baa005c0e885fd041604bc00e8da0808b0104003804510ca00941d58007011e1d4400b81d10b7240ac44b8eb2808b010400380451f6a02140474045800e1432020c00700e500c601280070082017c22b8031032a010401280438e2a017a020c125004600c401fc00710dd00c6018803f000e005c37f8090807f00c4012808f008200fc0d7829d00861d440e88897075225bc0e9864912a9010e0038428808322b404740398ca2009400387c30f9643a408d8393200e0eac6eb4031811600e2012c041004a00c402c80428083009402c80410116010e003900500b22282020c025011e06bc4b6803f811e06bc2e48035007e060415e82090082035432540398072023a020c20901c217aa01cc1af005a00d40c1403183d6265c017ca9d011d009602c8031004603dc7c185b90185004601183411f750036092808e800f0164003808f0022005c0128657002606bc3a880a500d206cc0c2888f00ee29145278203003a00bc0338119017e003423584e3007219d407c4039800e023c0088017004a06bc3a8888f149e035a017c9bf007100360068011000e023c00b81af004a1d444478a4500d206cc03b8203002617f402286570ba60d2435f848b03da07440c28119017e11ac2718041075225bc31e8533020600ba020c103112e00be00e8f2c804b001c0098025015e023c0d78185049a0274015c8b10f9209e40074025800e0034057802500530a2404785c9035e061412682390faa43a43ce8040804b001c2fe8df1000e023c00b802f075200a4012802b035e029433682cf112100be00385fd000e0034047875103a206bc00b8ec511ba225c017906e80230044003808f0b92004c0d7875100de06143a981d1049a180c38e896d11ba08ac07e8a450eea179c35389730fb203a2020c28902b10046003808f035e02bc3a881850ea6093438e89131161003e52286650ea10036003801300b200340208011001e001c05781671cb239a42fe88a4808300440078007015e08c402c8013002e059c021801d010a18d40208719009201342fe86aa809b3ae481e90451e4a1bcc820404981be05441cc80488087004c28083550aee119a008c00d0022016472c8059000e004400b8eb90086013400e8f24809b003c003805905aa19fc371903f0f4607cc08284f72089010e07f8011801a01644738043000e005c00885fd009a015402c807b1d95015600e8007001e016405785fd02b644d40358f35039614fa026c05920e63b241d2801d0351004600880438026001a008c0070bfa003400881f3003a003c057823100b218d4355401180b2239a007c08f000d003607b805900220ee4006818f00210036008800d001e001c0f980af00b2010c0c28183049a074402685af002e06d407586290a7e24844db8088809b003c003865b233d010e0d780068023003c0038059011e004404b90430086004c6f24043815e01640028759224a25c416a89771e49004602c8154801f001c057800f0126023a007c05911964112003c007001e004407b8079004601640198f8b010e094407a851b1dee02340a68f6e8023003c0038079050a008c05782310022010c2538d03083207dc03180d88087008c076851b0042010c20c80870efe17c425d404380f20392010c03301ea017a008c00f000e008c2e0805f0be20152007c00f000e027c36e8060801f003c0518006801f001c04f800f000e02bc05c8fc91c82289c1ac400f801e001c0b38043002201340108032809b065c2e0801d02ce02a405782311e12129c2ab8fcb02123f3c51380750da1010e003800f0086181c00e804d10ee018c02f87eb15550136303801d0b7a3d2c1938f088087059c010c08500c9003e02c800702ce02a416b80af08aa00840218fc3001e062c4bc4021800e00840b380a9015e007445280070042059c118804100b23c2c7eb80a905ae02147e1887700121c2c6e380110176065c38d813900b6295c27180df02a201262bd856a8043001c02c8e43004200347e1402180b2008416b80af12f207647eb402180b2059c7ef4007800e0084018c0590181001e01082850062001c2e0805902c202bc3cf400781f60a140118059029a001c6f28011015e0164381804c80630164011802102ba030a010c03100da00840118049006600440794049850a02bc03885c101f60122010c0230042017c07d8285015e1704093807100220084057807f01f6008c00785ad01323cca03fc0fb0a760284775407185ae01d43cf406d80ca095401880af0ca2008403f8255015a09544fd800f00be37342f08011039100c605780710062) (ReplayFast.packedGroup 5 0xc00e80f8800b001c52f9009015e001c004800720a6001400b8ebd10ae397400e80271e5100260098de8800b297c0d78057015e006c01280290b92004c00280931bce37c43888df2800b000c057801b004a00a40d78185049a1d440e885c9130a1f6400e84a71e621c440d44003835e061412687530ea202bc009806f03ce1c741b08a45054609e44588005018a00ea000c001002a008c7e48003010216dc43b8009001a3902004c0231f9216dc43b8009005a0252006c00700463f1c02381d9005a3ed405b800d0a7e25e478482d105ae0e347e8400d808e008c01e4009804601940038023003a3c2416a8fc7016e15fc0e8881d0096289c0128acb0279000e000801500060254011802b1f91000e000801500463f240018009033a008c2db800e8013001c0118fc7003a3c2416a80230b6e1b8c36588770f460d6c4168275018d000e00a80230002019400380231f8e02dc7e48009004a003408e8003032e12043e080111fa1000e003811d00463f1c05b80370ec6000c3558fd10dc6207c1688f090292045c271845f0023122c24b811f1f9d003600380231f8e02dc0038e4112ba3f1c51088cf1fa20ffc4948fca8013002400380231f8e02dc426400980463f2442481f91f95000600a80230b7a21dc2dc800104aa002400888d302623eec2bf800700463fb405b81d1003e065c00c8025001a001c7f6887d07563fd4077880f09fe3fe200fc023099e009442486291fe90046011857f03a2004416882d700423eea008c0071fda13c40e68611003e02d40688f108013008c2de88770b720024006c0231296372a000c015004616f443b85b9006200cc0008009001a00b404d80108067008c2de8877005a001c01185b91fda00dc7dd4031802a008c2de88770b72234c00387690be6193c0118fed0062171c012813112da09d47dd81bf0bb202dc6e5868b075611bc06e402184ce275200ac015011e132200fc7c92222454c06d804e802b001c53a801f00e600547b880791efa0b5c0898025027600842f884e3084e033c7bd401f80e60edc0b480158072005402980c8802b00e400f8033002a20f403980b70432203a00ac073016e00544ad8024806700cc00c8499004900e60198143003f01cc019801f01920b54279801913ba009200fc03900e602dc00f80510006203431c8033007e0c0400c8024807f3df47ba82d705e100e603980b7003e01440ad80390b8617bc20c864f060a00941808f75078210e4130403980be044c0124015802a014201ac00705cd00c61a78ff8805f007402e4025804a134419b402b805a039a012c023004a0302013c2d5118100960b981af12da)) (q (ReplayFast.packedGroup 2 0x5e40ba4005801a001c0008005001602dc0ba823302e21632006c007000a000400581d5016e05ea004c00501f60002003c073000b001438a8000800b023c001c16b000300540008003000e06bc4b688c500360c0401240038002005400181af12da1f7c28640038026001405b8231035e25b44c283d105aa) (q (ReplayFast.packedGroup 1 0x2dc03e802e800b001c000800b016e001416b88d702ee05d2002c001001217040028e64801700040038009000a170400582d71cc9002e0038001016e) (ReplayFast.packedGroup 0 0x1006a001400180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34301 : (runProg 6 (evenMask 217) (s34301,get4 s34301 0) p34301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h11 h21 h50 h66 h67 h74 h75 h85 h98 h116 h118
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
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
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s34301 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3652,Z7631,(R u1 Z5 1)⟩,⟨Z1184,Z5173,Z1184,Z1184⟩,⟨Z1990,Z5861,Z1990,Z1990⟩,⟨Z2750,Z6859,Z2750,Z2750⟩⟩,⟨⟨(R u67 Z331 67),Z3879,(R Z7787 u118 118),(R u67 Z331 67)⟩,⟨Z1371,Z5306,Z1371,Z1371⟩,⟨Z2168,Z6154,Z2168,Z2168⟩,⟨Z2985,Z7082,Z2985,Z2985⟩⟩,⟨⟨(R Z640 u5 5),Z4940,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u32 Z1523 32),Z5501,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2326,(R Z6494 u98 98),Z2326,Z2326⟩,⟨Z3154,Z7408,Z3154,Z3154⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5046,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1725,Z5667,Z1725,Z1725⟩,⟨(R u48 Z2457 48),Z6728,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3393,Z7532,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z152,Z3708,Z7708,Z152⟩,⟨(R u96 Z1232 96),Z5203,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2020,Z5996,Z2020,Z2020⟩,⟨Z2818,Z6935,Z2818,Z2818⟩⟩,⟨⟨Z383,Z4758,Z7813,Z383⟩,⟨Z1408,Z5353,Z1408,Z1408⟩,⟨Z2210,Z6322,Z2210,Z2210⟩,⟨Z3029,(R Z7102 u118 118),Z3029,Z3029⟩⟩,⟨⟨(R Z693 u10 10),Z4966,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1561 96),Z5539,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2342,(R Z6556 u98 98),Z2342,Z2342⟩,⟨(R Z3210 u118 118),Z7442,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z984 u81 81),Z5068,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1808,Z5704,Z1808,Z1808⟩,⟨(R u112 Z2480 112),Z6782,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3446,Z7551,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z186,Z3822,(R Z7738 u98 98),Z186⟩,⟨Z1284,Z5249,Z1284,Z1284⟩,⟨(R u112 Z2058 112),Z6050,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2865 u52 52),(R Z6961 u98 98),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4859,(R Z7848 u118 118),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1445 96),Z5377,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),(R Z6364 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3052,(R Z7133 u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u11 Z741 11),Z4991,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1603 96),Z5564,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),Z6596,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3262,(R Z7481 u118 118),Z3262,Z3262⟩⟩,⟨⟨(R u116 Z1034 116),Z5092,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1873,Z5733,Z1873,Z1873⟩,⟨(R u50 (R u49 Z2532 49) 50),Z6805,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3512,Z7587,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z289,Z3859,(R (R Z7761 u98 98) u118 118),Z289⟩,⟨(R u74 Z1339 74),Z5271,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2110,Z6096,Z2110,Z2110⟩,⟨Z2942,(R Z6998 u98 98),Z2942,Z2942⟩⟩,⟨⟨(R u11 (R Z534 u3 3) 11),Z4923,(R u11 (R Z534 u3 3) 11),(R u11 (R Z534 u3 3) 11)⟩,⟨Z1499,Z5453,Z1499,Z1499⟩,⟨(R u112 Z2287 112),(R Z6412 u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3109,(R Z7163 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5015,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),Z5597,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),(R Z6680 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3325,Z7514,Z3325,Z3325⟩⟩,⟨⟨(R Z1142 u85 85),Z5139,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1931,Z5807,Z1931,Z1931⟩,⟨(R u116 Z2673 116),Z6837,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3566,Z7605,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3666,(R Z7690 u98 98),(R u1 Z39 1)⟩,⟨(R Z1197 u85 85),Z5186,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1996,Z5870,Z1996,Z1996⟩,⟨Z2754,Z6867,Z2754,Z2754⟩⟩,⟨⟨(R u67 Z345 67),Z3884,Z7791,(R u67 Z345 67)⟩,⟨(R u11 Z1376 11),Z5319,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R Z2183 u98 98),Z6162,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2994 u114 114),Z7087,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z648,Z4944,Z648,Z648⟩,⟨(R u32 Z1533 32),Z5511,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2330,Z6520,Z2330,Z2330⟩,⟨Z3158,(R Z7413 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z936,Z5056,Z936,Z936⟩,⟨Z1730,Z5679,Z1730,Z1730⟩,⟨(R u48 Z2463 48),Z6734,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3399,Z7537,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z156,Z3739,Z7715,Z156⟩,⟨(R u96 Z1241 96),Z5213,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2027,Z6014,Z2027,Z2027⟩,⟨Z2828,Z6946,Z2828,Z2828⟩⟩,⟨⟨Z404,Z4773,(R Z7824 u118 118),Z404⟩,⟨(R Z1412 u75 75),Z5358,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2226,Z6336,Z2226,Z2226⟩,⟨Z3037,Z7106,Z3037,Z3037⟩⟩,⟨⟨(R u74 Z702 74),Z4970,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1575 32),Z5543,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2346,(R Z6561 u98 98),Z2346,Z2346⟩,⟨Z3228,(R Z7446 u98 98),Z3228,Z3228⟩⟩,⟨⟨(R Z1015 u52 52),Z5072,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1818,Z5710,Z1818,Z1818⟩,⟨(R u112 Z2484 112),Z6791,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3454,(R Z7560 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z258,Z3826,(R (R Z7743 u98 98) u118 118),Z258⟩,⟨(R (R Z1305 u73 73) u81 81),Z5258,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),(R Z6062 u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u116 Z2885 116),Z6969,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4903,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1452 96),Z5394,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),Z6370,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3075,Z7137,Z3075,Z3075⟩⟩,⟨⟨Z764,Z4995,Z764,Z764⟩,⟨(R u96 Z1607 96),Z5575,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),(R Z6612 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7490,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5105,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1899,Z5745,Z1899,Z1899⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6811,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3524,(R (R Z7592 u98 98) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3863,(R Z7765 u98 98),(R (R Z296 u66 66) u69 69)⟩,⟨(R u74 Z1343 74),Z5277,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6118,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2959,Z7008,Z2959,Z2959⟩⟩,⟨⟨(R Z591 u10 10),Z4927,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1508,Z5460,Z1508,Z1508⟩,⟨Z2307,Z6420,Z2307,Z2307⟩,⟨(R Z3128 u57 57),Z7168,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5019,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1649 96),Z5611,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),Z6692,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3331,Z7519,Z3331,Z3331⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5143,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1950,Z5816,Z1950,Z1950⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6841 u98 98),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3614,Z7610,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3675,(R Z7695 u98 98),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1203 32),Z5195,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,Z5938,Z2007,Z2007⟩,⟨Z2797,(R Z6877 u118 118),Z2797,Z2797⟩⟩,⟨⟨Z359,Z4735,(R Z7798 u118 118),Z359⟩,⟨Z1388,Z5340,Z1388,Z1388⟩,⟨(R u11 Z2198 11),Z6294,(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨Z2999,Z7092,Z2999,Z2999⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4948,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5526,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2334,Z6532,Z2334,Z2334⟩,⟨Z3181,(R Z7418 u118 118),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5060,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5686,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2472 112),Z6739,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3430,Z7542,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z161,Z3759,(R Z7726 u118 118),Z161⟩,⟨Z1254,Z5225,Z1254,Z1254⟩,⟨(R u48 Z2035 48),Z6026,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2834,Z6951,Z2834,Z2834⟩⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4802,Z7828,(R u11 (R u1 Z421 1) 11)⟩,⟨(R u32 Z1420 32),Z5365,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2237 u75 75),Z6346,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3044,Z7121,Z3044,Z3044⟩⟩,⟨⟨(R u74 Z714 74),Z4974,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1579 32),Z5548,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),Z6572,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3236,(R Z7451 u98 98),Z3236,Z3236⟩⟩,⟨⟨(R u116 Z1022 116),Z5077,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1843 u52 52),Z5715,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2512 113),(R Z6796 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,Z7565,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z263,Z3830,(R Z7747 u98 98),Z263⟩,⟨Z1316,Z5263,Z1316,Z1316⟩,⟨(R u112 Z2074 112),Z6074,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2927 113),Z6988,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u11 Z518 11),Z4907,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨Z1466,Z5414,Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R Z6382 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3081,Z7145,Z3081,Z3081⟩⟩,⟨⟨(R Z772 u75 75),Z5000,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1628 32),Z5580,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),Z6628,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7494,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1095,Z5111,Z1095,Z1095⟩,⟨(R Z1918 u97 97),Z5749,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2615 113),Z6816,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3531,(R Z7596 u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z308,Z3870,(R Z7771 u118 118),Z308⟩,⟨(R u74 Z1350 74),Z5289,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2139,(R Z6130 u98 98),Z2139,Z2139⟩,⟨(R u50 Z2963 50),Z7034,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨Z1515,Z5467,Z1515,Z1515⟩,⟨Z2312,Z6434,Z2312,Z2312⟩,⟨Z3139,Z7398,Z3139,Z3139⟩⟩,⟨⟨(R u50 Z898 50),Z5030,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1653 96),Z5653,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),Z6704,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3339,(R Z7523 u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u21 Z1151 21),Z5147,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1972 u98 98),Z5831,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2719 113),(R Z6846 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3618,Z7616,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3701,Z7701,(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1218 32),Z5199,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,Z5960,Z2016,Z2016⟩,⟨(R (R Z2813 u51 51) u53 53),Z6887,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z378,Z4751,(R Z7809 u118 118),Z378⟩,⟨Z1399,Z5346,Z1399,Z1399⟩,⟨(R u11 Z2204 11),(R Z6310 u98 98),(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3018,(R Z7097 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z671,Z4952,Z671,Z671⟩,⟨(R u96 Z1557 96),Z5534,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2338,(R Z6542 u98 98),Z2338,Z2338⟩,⟨(R Z3205 u118 118),Z7435,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u67 Z968 67),Z5064,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1796,Z5695,Z1796,Z1796⟩,⟨(R u112 Z2476 112),Z6745,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3437,(R Z7547 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3763,(R Z7733 u98 98),(R u67 Z174 67)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5237,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6044,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2838,Z6956,Z2838,Z2838⟩⟩,⟨⟨(R u74 Z497 74),Z4843,(R Z7844 u118 118),(R u74 Z497 74)⟩,⟨(R u32 Z1431 32),Z5373,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2241 u75 75),Z6360,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3048,(R Z7128 u98 98),Z3048,Z3048⟩⟩,⟨⟨(R u11 Z735 11),Z4979,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u96 Z1599 96),Z5560,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z6586,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3255,Z7460,Z3255,Z3255⟩⟩,⟨⟨(R u116 Z1028 116),Z5083,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1854 116),Z5727,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6801 u118 118),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3503,Z7580,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z267,Z3854,(R Z7752 u98 98),Z267⟩,⟨Z1335,Z5267,Z1335,Z1335⟩,⟨(R (R Z2104 u33 33) u57 57),Z6088,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u113 Z2934 113),(R Z6992 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u11 Z525 11),Z4913,(R u11 Z525 11),(R u11 Z525 11)⟩,⟨Z1485,Z5423,Z1485,Z1485⟩,⟨(R u112 Z2280 112),Z6396,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u116 Z3093 116),Z7154,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z777,Z5006,Z777,Z777⟩,⟨(R u32 Z1636 32),Z5584,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),Z6648,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3321,Z7499,Z3321,Z3321⟩⟩,⟨⟨(R u21 Z1105 21),Z5128,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5785,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u116 Z2663 116),Z6832,(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3559,Z7601,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3875,Z7775,(R (R Z321 u3 3) u5 5)⟩,⟨Z1360,Z5302,Z1360,Z1360⟩,⟨(R Z2161 u10 10),Z6142,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2976,Z7075,Z2976,Z2976⟩⟩,⟨⟨Z631,Z4935,Z631,Z631⟩,⟨Z1519,Z5480,Z1519,Z1519⟩,⟨Z2316,Z6442,Z2316,Z2316⟩,⟨Z3150,Z7403,Z3150,Z3150⟩⟩,⟨⟨(R u50 Z903 50),Z5035,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1657 96),Z5659,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),Z6716,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3378,(R Z7528 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u21 Z1162 21),Z5154,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1978,Z5836,Z1978,Z1978⟩,⟨(R u50 Z2746 50),Z6853,(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3645,(R Z7625 u118 118),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z3658,Z7632,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z1192,Z5183,Z1192,Z1192⟩,⟨Z1992,Z5862,Z1992,Z1992⟩,⟨(R u50 Z2751 50),Z6862,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨(R u67 Z332 67),Z3880,(R Z7788 u118 118),(R u67 Z332 67)⟩,⟨(R u11 Z1372 11),Z5309,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨(R u74 Z2169 74),Z6156,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2988,Z7084,Z2988,Z2988⟩⟩,⟨⟨(R Z643 u5 5),Z4941,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u32 Z1530 32),Z5502,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,(R Z6496 u98 98),Z2327,Z2327⟩,⟨Z3155,Z7409,Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5049,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u50 Z1726 50),Z5669,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u48 Z2458 48),Z6729,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3394,(R Z7534 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z153,Z3710,Z7711,Z153⟩,⟨(R u96 Z1235 96),Z5205,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2024,Z6002,Z2024,Z2024⟩,⟨Z2821,(R Z6936 u98 98),Z2821,Z2821⟩⟩,⟨⟨Z392,Z4760,Z7815,Z392⟩,⟨(R Z1409 u75 75),Z5355,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2217,Z6324,Z2217,Z2217⟩,⟨Z3031,Z7103,Z3031,Z3031⟩⟩,⟨⟨(R Z694 u10 10),Z4967,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1572,Z5540,Z1572,Z1572⟩,⟨Z2343,(R Z6557 u98 98),Z2343,Z2343⟩,⟨Z3211,Z7443,Z3211,Z3211⟩⟩,⟨⟨Z989,Z5069,Z989,Z989⟩,⟨(R u67 Z1809 67),Z5705,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2481 112),(R Z6783 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3447,(R Z7557 u118 118),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z187,Z3823,(R Z7739 u98 98),Z187⟩,⟨Z1287,Z5252,Z1287,Z1287⟩,⟨(R u112 Z2061 112),Z6052,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2866 u52 52),Z6962,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4868,Z7851,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1446 96),Z5379,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),Z6365,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3055,(R Z7134 u98 98),Z3055,Z3055⟩⟩,⟨⟨(R u11 Z742 11),Z4992,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u96 Z1604 96),Z5565,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),Z6598,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3264,(R Z7482 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z1036,Z5093,Z1036,Z1036⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5738,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6807,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3519,(R Z7588 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z293,Z3860,(R (R Z7762 u98 98) u118 118),Z293⟩,⟨Z1340,Z5272,Z1340,Z1340⟩,⟨Z2115,Z6098,Z2115,Z2115⟩,⟨Z2946,(R Z6999 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u11 (R Z536 u3 3) 11),Z4924,(R u11 (R Z536 u3 3) 11),(R u11 (R Z536 u3 3) 11)⟩,⟨Z1502,Z5454,Z1502,Z1502⟩,⟨Z2295,Z6414,Z2295,Z2295⟩,⟨Z3115,(R Z7164 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5016,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),Z5603,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),(R Z6684 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3326,Z7515,Z3326,Z3326⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5140,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1934,Z5809,Z1934,Z1934⟩,⟨(R u116 Z2674 116),Z6838,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3589,(R Z7607 u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3668,(R (R Z7692 u98 98) u118 118),(R u1 Z41 1)⟩,⟨(R Z1198 u85 85),Z5189,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2001,Z5871,Z2001,Z2001⟩,⟨Z2787,(R Z6874 u118 118),Z2787,Z2787⟩⟩,⟨⟨(R Z350 u69 69),Z3885,Z7794,(R Z350 u69 69)⟩,⟨(R u11 Z1377 11),Z5327,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨Z2189,Z6164,Z2189,Z2189⟩,⟨(R Z2996 u114 114),Z7088,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z654,Z4945,Z654,Z654⟩,⟨(R u32 Z1534 32),Z5519,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2331,Z6522,Z2331,Z2331⟩,⟨Z3163,Z7414,Z3163,Z3163⟩⟩,⟨⟨Z941,Z5057,Z941,Z941⟩,⟨(R u50 Z1731 50),Z5681,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u48 Z2466 48),Z6735,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3424,Z7538,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z157,Z3741,(R Z7723 u118 118),Z157⟩,⟨(R u96 Z1242 96),Z5217,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2028,Z6020,Z2028,Z2028⟩,⟨Z2829,Z6948,Z2829,Z2829⟩⟩,⟨⟨Z405,Z4775,(R Z7825 u118 118),Z405⟩,⟨Z1413,Z5360,Z1413,Z1413⟩,⟨Z2227,Z6338,Z2227,Z2227⟩,⟨Z3041,(R Z7118 u98 98),Z3041,Z3041⟩⟩,⟨⟨(R u74 Z703 74),Z4971,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1576 32),Z5544,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2347,(R Z6564 u98 98),Z2347,Z2347⟩,⟨Z3233,(R (R Z7448 u98 98) u118 118),Z3233,Z3233⟩⟩,⟨⟨Z1016,Z5074,Z1016,Z1016⟩,⟨Z1822,Z5711,Z1822,Z1822⟩,⟨(R u112 Z2485 112),Z6792,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3456,Z7562,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z260,Z3827,(R Z7744 u98 98),Z260⟩,⟨(R (R Z1306 u73 73) u81 81),Z5259,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),(R Z6064 u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2890 u118 118),(R Z6982 u98 98),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u11 Z513 11),Z4904,(R u11 Z513 11),(R u11 Z513 11)⟩,⟨(R u96 Z1456 96),Z5397,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),Z6371,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3077 u52 52),(R Z7140 u118 118),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z765,Z4996,Z765,Z765⟩,⟨(R u96 Z1608 96),Z5576,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),Z6616,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7491 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5106,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1900,Z5746,Z1900,Z1900⟩,⟨(R u113 Z2612 113),(R Z6813 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3525,(R Z7593 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3864,(R Z7766 u98 98),(R (R Z298 u66 66) u69 69)⟩,⟨(R u74 Z1347 74),Z5284,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6120,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u50 Z2960 50),Z7012,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R u74 Z606 74),Z4928,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1511,Z5462,Z1511,Z1511⟩,⟨Z2308,Z6422,Z2308,Z2308⟩,⟨(R (R Z3130 u53 53) u57 57),Z7169,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z883,Z5020,Z883,Z883⟩,⟨(R u96 Z1650 96),Z5612,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),Z6696,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3333,Z7520,Z3333,Z3333⟩⟩,⟨⟨(R Z1147 u118 118),Z5144,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1954,Z5824,Z1954,Z1954⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R Z6843 u98 98) u118 118),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3615,Z7611,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3677,(R Z7696 u98 98),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1209 32),Z5196,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2009,Z5951,Z2009,Z2009⟩,⟨Z2807,Z6879,Z2807,Z2807⟩⟩,⟨⟨Z360,Z4736,Z7801,Z360⟩,⟨Z1390,Z5342,Z1390,Z1390⟩,⟨Z2200,Z6298,Z2200,Z2200⟩,⟨Z3005,Z7093,Z3005,Z3005⟩⟩,⟨⟨(R Z668 u69 69),Z4949,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1548 96),Z5529,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2335,(R Z6534 u98 98),Z2335,Z2335⟩,⟨Z3182,Z7421,Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5061,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5692,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6741,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3433,Z7543,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3760,Z7727,(R Z164 u3 3)⟩,⟨Z1255,Z5227,Z1255,Z1255⟩,⟨(R u48 Z2038 48),Z6030,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2835,Z6952,Z2835,Z2835⟩⟩,⟨⟨(R u1 Z423 1),Z4803,Z7830,(R u1 Z423 1)⟩,⟨(R u32 Z1425 32),Z5366,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2238 u75 75),Z6348,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3045,(R Z7123 u118 118),Z3045,Z3045⟩⟩,⟨⟨(R u74 Z715 74),Z4976,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1580 32),Z5549,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6574,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3248,(R Z7452 u98 98),Z3248,Z3248⟩⟩,⟨⟨(R u116 Z1024 116),Z5078,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1844 u52 52),Z5720,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2515 113),Z6797,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,Z7566,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z264,Z3831,(R (R Z7749 u98 98) u118 118),Z264⟩,⟨(R Z1328 u10 10),Z5264,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2076 112),Z6076,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2928 113),Z6989,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u11 Z519 11),Z4910,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u21 Z1477 21),Z5416,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2274 112),(R Z6384 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u116 Z3086 116),(R Z7147 u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z773 u75 75),Z5001,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1632 32),Z5581,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),(R Z6636 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7496 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u21 Z1100 21),Z5114,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5751,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2616 113),Z6817,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3533,Z7597,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z309,Z3871,Z7772,Z309⟩,⟨Z1351,Z5291,Z1351,Z1351⟩,⟨Z2144,Z6134,Z2144,Z2144⟩,⟨(R u50 Z2964 50),Z7035,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z622,Z4932,Z622,Z622⟩,⟨(R Z1516 u85 85),Z5470,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2313,Z6436,Z2313,Z2313⟩,⟨Z3141,Z7400,Z3141,Z3141⟩⟩,⟨⟨(R u50 Z899 50),Z5031,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1654 96),Z5655,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),Z6710,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3341,(R Z7524 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u21 Z1159 21),Z5148,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z1974 u118 118),Z5832,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2724 113),(R Z6847 u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3619,Z7617,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3703,Z7702,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1219 32),Z5200,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2017,Z5978,Z2017,Z2017⟩,⟨Z2815,(R Z6891 u98 98),Z2815,Z2815⟩⟩,⟨⟨Z379,Z4754,(R Z7810 u118 118),Z379⟩,⟨Z1401,Z5347,Z1401,Z1401⟩,⟨(R u11 Z2205 11),Z6314,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7098,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z679,Z4956,Z679,Z679⟩,⟨(R u96 Z1558 96),Z5536,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2339,(R (R Z6549 u98 98) u118 118),Z2339,Z2339⟩,⟨(R Z3206 u118 118),Z7437,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u67 Z970 67),Z5065,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1797,Z5696,Z1797,Z1797⟩,⟨(R u112 Z2477 112),Z6746,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3439,Z7548,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3764,(R Z7734 u98 98),(R u67 Z175 67)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5242,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z6046,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2839,Z6957,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z498 74),Z4848,(R Z7845 u118 118),(R u74 Z498 74)⟩,⟨(R u32 Z1432 32),Z5374,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,(R Z6361 u98 98),Z2242,Z2242⟩,⟨Z3049,(R Z7129 u98 98),Z3049,Z3049⟩⟩,⟨⟨(R u11 Z736 11),Z4981,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u96 Z1600 96),Z5561,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z6588,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3258,(R Z7463 u118 118),Z3258,Z3258⟩⟩,⟨⟨Z1029,Z5085,Z1029,Z1029⟩,⟨(R u116 Z1864 116),Z5728,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6802,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3505,(R Z7583 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3855,(R Z7753 u98 98),(R Z270 u5 5)⟩,⟨(R u74 Z1336 74),Z5268,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6090,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R u113 Z2936 113),(R Z6993 u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u11 Z528 11),Z4916,(R u11 Z528 11),(R u11 Z528 11)⟩,⟨(R u21 Z1486 21),Z5427,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2281 112),Z6398,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3101,Z7155,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5007,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),Z5585,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),Z6652,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3322,Z7500,Z3322,Z3322⟩⟩,⟨⟨Z1121,Z5133,Z1121,Z1121⟩,⟨Z1924,Z5787,Z1924,Z1924⟩,⟨(R u116 Z2664 116),(R Z6834 u118 118),(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3560,Z7602,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3876,(R Z7777 u118 118),(R (R Z322 u3 3) u5 5)⟩,⟨Z1362,Z5303,Z1362,Z1362⟩,⟨(R Z2162 u10 10),Z6144,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2978,(R Z7077 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z634,Z4936,Z634,Z634⟩,⟨(R u32 Z1520 32),Z5484,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2317,Z6444,Z2317,Z2317⟩,⟨Z3151,Z7404,Z3151,Z3151⟩⟩,⟨⟨(R Z904 u17 17),Z5036,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1658 96),Z5661,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),Z6717,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3384,(R Z7529 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R u21 Z1164 21),Z5157,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1981,Z5837,Z1981,Z1981⟩,⟨(R u50 Z2747 50),Z6854,(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3647,(R Z7626 u118 118),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3663,(R Z7688 u98 98),(R u1 Z36 1)⟩,⟨(R Z1195 u85 85),Z5184,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1993,Z5864,Z1993,Z1993⟩,⟨(R u50 Z2752 50),(R Z6864 u118 118),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨(R u67 Z333 67),Z3881,(R Z7789 u118 118),(R u67 Z333 67)⟩,⟨(R u11 Z1374 11),Z5312,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R u74 Z2172 74),Z6158,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2991,(R Z7085 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R Z644 u5 5),Z4942,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u32 Z1531 32),Z5505,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,Z6498,Z2328,Z2328⟩,⟨Z3156,Z7410,Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5053,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u50 Z1728 50),Z5671,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u48 Z2461 48),Z6730,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3395,Z7535,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z154,Z3716,(R Z7713 u118 118),Z154⟩,⟨(R u96 Z1236 96),Z5211,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,Z6004,Z2025,Z2025⟩,⟨Z2822,(R Z6941 u118 118),Z2822,Z2822⟩⟩,⟨⟨Z401,Z4763,Z7817,Z401⟩,⟨(R Z1410 u75 75),Z5356,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2218,(R Z6330 u118 118),Z2218,Z2218⟩,⟨Z3032,Z7104,Z3032,Z3032⟩⟩,⟨⟨Z695,Z4968,Z695,Z695⟩,⟨(R u32 Z1573 32),Z5541,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2344,(R Z6558 u98 98),Z2344,Z2344⟩,⟨Z3222,(R Z7444 u98 98),Z3222,Z3222⟩⟩,⟨⟨Z992,Z5070,Z992,Z992⟩,⟨(R u67 Z1811 67),Z5706,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u112 Z2482 112),Z6786,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3451,(R Z7558 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3824,(R Z7740 u98 98),(R Z193 u66 66)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5253,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z6058,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u116 Z2872 116),Z6963,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4875,Z7852,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1450 96),Z5380,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),Z6367,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3056,(R Z7135 u98 98),Z3056,Z3056⟩⟩,⟨⟨(R u11 Z743 11),Z4993,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u96 Z1605 96),Z5573,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),Z6600,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7484,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u21 Z1044 21),Z5097,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5743,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6808 u98 98),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3521,(R Z7589 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3861,(R Z7763 u98 98),(R (R Z294 u66 66) u69 69)⟩,⟨(R u74 Z1341 74),Z5274,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2130 u97 97),Z6110,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u50 Z2957 50),(R Z7000 u98 98),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u11 (R Z538 u3 3) 11),Z4925,(R u11 (R Z538 u3 3) 11),(R u11 (R Z538 u3 3) 11)⟩,⟨Z1504,Z5455,Z1504,Z1504⟩,⟨Z2301,Z6416,Z2301,Z2301⟩,⟨Z3121,(R Z7165 u118 118),Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5017,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),Z5607,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),(R Z6686 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3327,(R Z7517 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5141,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1943,Z5813,Z1943,Z1943⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z6839 u98 98),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3594,Z7608,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3670,(R Z7693 u98 98),(R u1 Z42 1)⟩,⟨Z1199,Z5192,Z1199,Z1199⟩,⟨Z2004,Z5872,Z2004,Z2004⟩,⟨Z2795,(R Z6875 u118 118),Z2795,Z2795⟩⟩,⟨⟨Z353,Z3886,Z7795,Z353⟩,⟨(R u11 Z1379 11),Z5328,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2191,Z6166,Z2191,Z2191⟩,⟨(R Z2997 u114 114),(R Z7090 u118 118),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z660,Z4946,Z660,Z660⟩,⟨(R u32 Z1535 32),Z5521,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,Z6524,Z2332,Z2332⟩,⟨Z3175,Z7415,Z3175,Z3175⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5058,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u50 Z1732 50),Z5683,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u48 Z2467 48),Z6737,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3425,Z7539,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z158,Z3756,(R Z7724 u118 118),Z158⟩,⟨(R u96 Z1245 96),Z5223,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2029,Z6022,Z2029,Z2029⟩,⟨Z2830,(R Z6949 u98 98),Z2830,Z2830⟩⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4779,(R Z7826 u118 118),(R u11 (R u1 Z417 1) 11)⟩,⟨(R u32 Z1414 32),Z5362,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,Z6340,Z2229,Z2229⟩,⟨Z3042,Z7119,Z3042,Z3042⟩⟩,⟨⟨(R u74 Z704 74),Z4972,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1577 32),Z5545,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2348,(R Z6566 u98 98),Z2348,Z2348⟩,⟨Z3234,(R Z7449 u98 98),Z3234,Z3234⟩⟩,⟨⟨Z1017,Z5075,Z1017,Z1017⟩,⟨Z1825,Z5712,Z1825,Z1825⟩,⟨(R u112 Z2487 112),Z6793,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3460,Z7563,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z261,Z3828,(R Z7745 u98 98),Z261⟩,⟨Z1307,Z5260,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6066,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2921 113),Z6984,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u11 Z515 11),Z4905,(R u11 Z515 11),(R u11 Z515 11)⟩,⟨(R u96 Z1457 96),Z5403,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),Z6374,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3078 u52 52),Z7143,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z766,Z4997,Z766,Z766⟩,⟨Z1624,Z5578,Z1624,Z1624⟩,⟨(R u112 Z2387 112),Z6620,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7492,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5107,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1905,Z5747,Z1905,Z1905⟩,⟨(R u113 Z2613 113),Z6814,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3528,(R Z7594 u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3868,(R Z7767 u98 98),(R Z299 u66 66)⟩,⟨Z1348,Z5286,Z1348,Z1348⟩,⟨(R (R Z2135 u73 73) u97 97),Z6126,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u50 Z2961 50),Z7013,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R Z616 u75 75),Z4929,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R Z1513 u85 85),Z5464,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2310,Z6424,Z2310,Z2310⟩,⟨(R (R Z3131 u53 53) u57 57),Z7170,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z895,Z5021,Z895,Z895⟩,⟨(R u96 Z1651 96),Z5624,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),Z6698,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3335,Z7521,Z3335,Z3335⟩⟩,⟨⟨Z1148,Z5145,Z1148,Z1148⟩,⟨Z1959,Z5825,Z1959,Z1959⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6844 u98 98),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3616,(R Z7613 u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3680,Z7697,(R u67 (R u65 Z118 65) 67)⟩,⟨(R u32 Z1215 32),Z5197,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z5954,Z2014,Z2014⟩,⟨(R (R Z2809 u51 51) u53 53),Z6882,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z366,Z4741,Z7802,Z366⟩,⟨Z1395,Z5344,Z1395,Z1395⟩,⟨(R u11 Z2202 11),Z6300,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3006,Z7094,Z3006,Z3006⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4950,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z5531,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2336,(R Z6538 u98 98),Z2336,Z2336⟩,⟨Z3184,Z7422,Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5062,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5693,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R Z6743 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3434,Z7544,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3761,Z7728,(R u67 Z172 67)⟩,⟨(R Z1275 u17 17),Z5230,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u48 Z2039 48),Z6032,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2836,(R Z6954 u118 118),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z424 1),Z4805,Z7831,(R u1 Z424 1)⟩,⟨(R u32 Z1426 32),Z5367,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2239 u75 75),Z6349,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3046,Z7124,Z3046,Z3046⟩⟩,⟨⟨Z721,Z4977,Z721,Z721⟩,⟨(R u32 Z1581 32),Z5553,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),(R Z6582 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3250,Z7457,Z3250,Z3250⟩⟩,⟨⟨(R u116 Z1025 116),Z5080,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1850 116),Z5721,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6798,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3500,(R Z7578 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z265,Z3832,(R Z7750 u98 98),Z265⟩,⟨(R Z1330 u10 10),Z5265,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2083,(R Z6084 u118 118),Z2083,Z2083⟩,⟨(R u113 Z2930 113),Z6990,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u11 Z522 11),Z4911,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u21 Z1483 21),Z5417,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2275 112),Z6388,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u116 Z3087 116),Z7150,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z774,Z5002,Z774,Z774⟩,⟨(R u32 Z1633 32),Z5582,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2401,Z6640,Z2401,Z2401⟩,⟨Z3319,Z7497,Z3319,Z3319⟩⟩,⟨⟨(R u21 Z1101 21),Z5122,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5771,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2617 113),(R Z6829 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3555,Z7598,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z310,Z3872,Z7773,Z310⟩,⟨(R u74 Z1353 74),Z5293,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2158 u10 10),Z6136,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2965,Z7068,Z2965,Z2965⟩⟩,⟨⟨Z628,Z4933,Z628,Z628⟩,⟨(R Z1517 u85 85),Z5473,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2314,Z6438,Z2314,Z2314⟩,⟨Z3143,(R Z7401 u98 98),Z3143,Z3143⟩⟩,⟨⟨(R u50 Z901 50),Z5033,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1655 96),Z5657,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),Z6712,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3352,(R (R Z7526 u98 98) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u21 Z1160 21),Z5151,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5833,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R Z2731 u85 85) u118 118),Z6848,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3620,(R Z7623 u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u75 75),Z3704,Z7704,(R (R u67 Z139 67) u75 75)⟩,⟨(R u32 Z1221 32),Z5201,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z5980,Z2018,Z2018⟩,⟨Z2816,(R Z6896 u118 118),Z2816,Z2816⟩⟩,⟨⟨Z380,Z4756,(R Z7811 u118 118),Z380⟩,⟨Z1404,Z5349,Z1404,Z1404⟩,⟨(R u11 Z2208 11),Z6316,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7099,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z680,Z4957,Z680,Z680⟩,⟨(R u96 Z1559 96),Z5537,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2340,(R (R Z6550 u98 98) u118 118),Z2340,Z2340⟩,⟨Z3207,(R Z7439 u118 118),Z3207,Z3207⟩⟩,⟨⟨(R u67 Z972 67),Z5066,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R u67 Z1798 67),Z5697,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2478 112),Z6747,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3443,Z7549,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3820,(R (R Z7736 u98 98) u118 118),(R u67 Z176 67)⟩,⟨(R (R Z1280 u17 17) u57 57),Z5247,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6047,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,Z6958,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z501 74),Z4854,(R Z7846 u118 118),(R u74 Z501 74)⟩,⟨(R u96 Z1440 96),Z5375,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),(R Z6362 u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3050,(R Z7130 u98 98),Z3050,Z3050⟩⟩,⟨⟨(R u11 Z737 11),Z4983,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u96 Z1601 96),Z5562,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z6592,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3260,Z7472,Z3260,Z3260⟩⟩,⟨⟨(R u116 Z1030 116),Z5087,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1866 u98 98),Z5730,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6803,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3506,Z7584,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z287,Z3857,(R (R Z7759 u98 98) u118 118),Z287⟩,⟨Z1337,Z5269,Z1337,Z1337⟩,⟨(R (R Z2108 u33 33) u57 57),Z6092,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R u113 Z2937 113),(R Z6994 u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u11 Z531 11),Z4921,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨Z1489,Z5429,Z1489,Z1489⟩,⟨(R u112 Z2285 112),Z6408,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3105,Z7156,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5013,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),Z5586,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),(R Z6676 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3323,(R Z7512 u98 98),Z3323,Z3323⟩⟩,⟨⟨Z1133,Z5137,Z1133,Z1133⟩,⟨Z1929,Z5788,Z1929,Z1929⟩,⟨(R u116 Z2671 116),Z6835,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3561,Z7603,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3877,Z7779,(R (R Z323 u3 3) u5 5)⟩,⟨(R u11 Z1363 11),Z5304,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨Z2165,(R Z6150 u118 118),Z2165,Z2165⟩,⟨Z2979,Z7078,Z2979,Z2979⟩⟩,⟨⟨Z637,Z4938,Z637,Z637⟩,⟨(R u32 Z1521 32),Z5487,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2318,Z6446,Z2318,Z2318⟩,⟨Z3152,(R Z7406 u118 118),Z3152,Z3152⟩⟩,⟨⟨Z920,Z5042,Z920,Z920⟩,⟨Z1723,Z5665,Z1723,Z1723⟩,⟨(R u112 Z2437 112),Z6718,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3385,(R Z7530 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z1167,Z5164,Z1167,Z1167⟩,⟨Z1983,Z5849,Z1983,Z1983⟩,⟨Z2748,Z6855,Z2748,Z2748⟩,⟨Z3649,Z7628,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3665,(R Z7689 u98 98),(R u1 Z38 1)⟩,⟨(R Z1196 u85 85),Z5185,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1994,Z5865,Z1994,Z1994⟩,⟨(R u50 Z2753 50),Z6866,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨(R u67 Z344 67),Z3883,(R Z7790 u118 118),(R u67 Z344 67)⟩,⟨Z1375,Z5317,Z1375,Z1375⟩,⟨(R u74 Z2178 74),Z6160,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z2993 u114 114),Z7086,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z647,Z4943,Z647,Z647⟩,⟨(R u32 Z1532 32),Z5508,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,(R Z6516 u118 118),Z2329,Z2329⟩,⟨Z3157,Z7412,Z3157,Z3157⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5055,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u50 Z1729 50),Z5678,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u48 Z2462 48),Z6733,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3397,Z7536,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z155,Z3733,Z7714,Z155⟩,⟨(R u96 Z1238 96),Z5212,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2026,(R Z6012 u118 118),Z2026,Z2026⟩,⟨Z2823,Z6945,Z2823,Z2823⟩⟩,⟨⟨Z403,Z4769,(R Z7823 u118 118),Z403⟩,⟨(R Z1411 u75 75),Z5357,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2223,(R Z6332 u118 118),Z2223,Z2223⟩,⟨Z3035,Z7105,Z3035,Z3035⟩⟩,⟨⟨(R Z697 u10 10),Z4969,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1574 32),Z5542,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2345,(R Z6560 u98 98),Z2345,Z2345⟩,⟨Z3223,(R Z7445 u98 98),Z3223,Z3223⟩⟩,⟨⟨(R Z1014 u52 52),Z5071,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1812 u97 97),Z5707,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2483 112),Z6790,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3452,(R Z7559 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z247,Z3825,(R Z7741 u98 98),Z247⟩,⟨(R (R Z1304 u73 73) u81 81),Z5257,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),Z6059,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u116 Z2873 116),(R Z6966 u118 118),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4900,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1451 96),Z5390,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),Z6368,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3073 u52 52),(R Z7136 u98 98),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z748,Z4994,Z748,Z748⟩,⟨(R u96 Z1606 96),Z5574,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),Z6602,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7488,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5104,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5744,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6809,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3522,(R Z7590 u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3862,(R Z7764 u98 98),(R (R Z295 u66 66) u69 69)⟩,⟨Z1342,Z5275,Z1342,Z1342⟩,⟨(R (R Z2131 u73 73) u97 97),Z6114,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2958,(R Z7004 u118 118),Z2958,Z2958⟩⟩,⟨⟨Z565,Z4926,Z565,Z565⟩,⟨Z1505,Z5459,Z1505,Z1505⟩,⟨Z2305,Z6418,Z2305,Z2305⟩,⟨(R (R Z3127 u53 53) u57 57),Z7167,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5018,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),Z5610,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),(R Z6688 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3328,Z7518,Z3328,Z3328⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5142,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1946,Z5815,Z1946,Z1946⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6840 u98 98),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3613,Z7609,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3672,(R Z7694 u98 98),(R u1 Z45 1)⟩,⟨(R Z1200 u85 85),Z5193,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2006,Z5883,Z2006,Z2006⟩,⟨Z2796,(R Z6876 u118 118),Z2796,Z2796⟩⟩,⟨⟨Z354,Z4733,Z7796,Z354⟩,⟨(R u11 Z1380 11),Z5330,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u11 Z2193 11),Z6168,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R Z2998 u114 114),Z7091,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4947,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5524,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2333,Z6528,Z2333,Z2333⟩,⟨Z3176,Z7416,Z3176,Z3176⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5059,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1765,Z5684,Z1765,Z1765⟩,⟨(R u48 Z2471 48),(R Z6738 u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3427,(R Z7541 u118 118),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z159,Z3758,(R Z7725 u118 118),Z159⟩,⟨(R u96 Z1247 96),Z5224,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z6024,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2833,Z6950,Z2833,Z2833⟩⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4799,Z7827,(R u11 (R u1 Z420 1) 11)⟩,⟨(R u32 Z1419 32),Z5363,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,Z6344,Z2236,Z2236⟩,⟨Z3043,Z7120,Z3043,Z3043⟩⟩,⟨⟨Z706,Z4973,Z706,Z706⟩,⟨(R u32 Z1578 32),Z5546,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R Z6568 u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3235,(R Z7450 u98 98),Z3235,Z3235⟩⟩,⟨⟨(R u116 Z1019 116),Z5076,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1827,Z5714,Z1827,Z1827⟩,⟨(R u113 Z2511 113),Z6795,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,Z7564,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z262,Z3829,(R Z7746 u98 98),Z262⟩,⟨Z1314,Z5262,Z1314,Z1314⟩,⟨(R u112 Z2073 112),Z6070,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2924 113),(R Z6987 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u11 Z516 11),Z4906,(R u11 Z516 11),(R u11 Z516 11)⟩,⟨(R u96 Z1458 96),Z5405,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),Z6376,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u116 Z3080 116),Z7144,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z771 u75 75),Z4999,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1627 32),Z5579,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2388 112),Z6624,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7493,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5110,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1911,Z5748,Z1911,Z1911⟩,⟨(R u113 Z2614 113),Z6815,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3530,(R Z7595 u98 98),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z300,Z3869,(R Z7768 u98 98),Z300⟩,⟨(R u74 Z1349 74),Z5287,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2136,Z6128,Z2136,Z2136⟩,⟨Z2962,(R Z7029 u118 118),Z2962,Z2962⟩⟩,⟨⟨Z618,Z4930,Z618,Z618⟩,⟨(R Z1514 u85 85),Z5466,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2311,(R Z6432 u118 118),Z2311,Z2311⟩,⟨Z3133,Z7171,Z3133,Z3133⟩⟩,⟨⟨(R u50 Z896 50),Z5029,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1652 96),Z5649,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),Z6700,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3337,(R Z7522 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u21 Z1149 21),Z5146,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5827,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u113 Z2718 113),(R Z6845 u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3617,Z7614,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3699,(R Z7700 u118 118),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1216 32),Z5198,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2015,Z5956,Z2015,Z2015⟩,⟨(R (R Z2810 u51 51) u53 53),Z6883,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z377,Z4742,(R Z7808 u118 118),Z377⟩,⟨Z1397,Z5345,Z1397,Z1397⟩,⟨Z2203,Z6308,Z2203,Z2203⟩,⟨Z3009,Z7096,Z3009,Z3009⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4951,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),Z5533,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2337,(R Z6540 u98 98),Z2337,Z2337⟩,⟨Z3191,(R Z7434 u98 98),Z3191,Z3191⟩⟩,⟨⟨Z967,Z5063,Z967,Z967⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5694,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6744,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3436,Z7545,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3762,Z7732,(R u67 Z173 67)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5234,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z6042,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2837,Z6955,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z426 1),Z4817,(R Z7843 u118 118),(R u1 Z426 1)⟩,⟨(R u32 Z1430 32),Z5368,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2240 u75 75),Z6352,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3047,Z7127,Z3047,Z3047⟩⟩,⟨⟨Z724,Z4978,Z724,Z724⟩,⟨(R u32 Z1582 32),Z5557,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),(R Z6584 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3252,Z7459,Z3252,Z3252⟩⟩,⟨⟨Z1027,Z5082,Z1027,Z1027⟩,⟨(R u116 Z1852 116),Z5723,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6799,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3501,Z7579,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z266,Z3852,(R Z7751 u98 98),Z266⟩,⟨(R Z1333 u10 10),Z5266,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2084,Z6086,Z2084,Z2084⟩,⟨(R u113 Z2933 113),Z6991,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u11 Z524 11),Z4912,(R u11 Z524 11),(R u11 Z524 11)⟩,⟨(R u21 Z1484 21),Z5422,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2279 112),Z6393,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u116 Z3092 116),(R Z7153 u118 118),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z775 u75 75),Z5004,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1635 32),Z5583,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2402 48),Z6644,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3320,Z7498,Z3320,Z3320⟩⟩,⟨⟨(R u21 Z1102 21),Z5127,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5776,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u116 Z2660 116),Z6831,(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3557,(R Z7600 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z320,Z3874,Z7774,Z320⟩,⟨Z1355,Z5298,Z1355,Z1355⟩,⟨(R Z2159 u10 10),Z6140,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u50 Z2966 50),(R Z7072 u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z630,Z4934,Z630,Z630⟩,⟨(R Z1518 u85 85),Z5476,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2315,Z6440,Z2315,Z2315⟩,⟨Z3147,Z7402,Z3147,Z3147⟩⟩,⟨⟨(R u50 Z902 50),Z5034,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1656 96),Z5658,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),Z6713,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3375,(R Z7527 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u21 Z1161 21),Z5152,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1977,Z5834,Z1977,Z1977⟩,⟨(R u50 Z2745 50),(R Z6851 u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3644,(R Z7624 u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3706,(R Z7707 u118 118),Z141⟩,⟨(R u96 Z1229 96),Z5202,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2019,(R Z5990 u98 98),Z2019,Z2019⟩,⟨Z2817,Z6897,Z2817,Z2817⟩⟩,⟨⟨Z382,Z4757,Z7812,Z382⟩,⟨(R Z1407 u75 75),Z5351,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u11 Z2209 11),Z6320,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3028,Z7100,Z3028,Z3028⟩⟩,⟨⟨(R Z692 u10 10),Z4958,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1560 96),Z5538,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,(R (R Z6552 u98 98) u118 118),Z2341,Z2341⟩,⟨(R Z3208 u118 118),Z7440,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u67 Z979 67),Z5067,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u67 Z1800 67),Z5702,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2479 112),Z6780,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3445,Z7550,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3821,(R Z7737 u98 98),(R u67 Z177 67)⟩,⟨Z1281,Z5248,Z1281,Z1281⟩,⟨(R u48 Z2050 48),Z6048,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2862 u52 52),Z6960,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R u74 Z504 74),Z4857,(R Z7847 u118 118),(R u74 Z504 74)⟩,⟨(R u96 Z1444 96),Z5376,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),(R Z6363 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3051,(R (R Z7132 u98 98) u118 118),Z3051,Z3051⟩⟩,⟨⟨Z739,Z4985,Z739,Z739⟩,⟨(R u96 Z1602 96),Z5563,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),Z6594,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3261,(R Z7480 u118 118),Z3261,Z3261⟩⟩,⟨⟨(R u116 Z1031 116),Z5091,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1871,Z5731,Z1871,Z1871⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6804,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3510,Z7586,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z288,Z3858,(R (R Z7760 u98 98) u118 118),Z288⟩,⟨Z1338,Z5270,Z1338,Z1338⟩,⟨(R (R Z2109 u33 33) u57 57),Z6094,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R u113 Z2939 113),(R (R Z6996 u98 98) u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u11 (R Z533 u3 3) 11),Z4922,(R u11 (R Z533 u3 3) 11),(R u11 (R Z533 u3 3) 11)⟩,⟨Z1498,Z5430,Z1498,Z1498⟩,⟨(R u112 Z2286 112),(R Z6410 u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3108,Z7157,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5014,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),Z5588,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),(R Z6678 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3324,Z7513,Z3324,Z3324⟩⟩,⟨⟨Z1138,Z5138,Z1138,Z1138⟩,⟨Z1930,Z5801,Z1930,Z1930⟩,⟨(R u116 Z2672 116),Z6836,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3564,Z7604,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3878,Z7781,(R (R Z326 u3 3) u5 5)⟩,⟨(R u11 Z1368 11),Z5305,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u74 Z2166 74),(R Z6152 u118 118),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2984,Z7079,Z2984,Z2984⟩⟩,⟨⟨(R Z639 u5 5),Z4939,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u32 Z1522 32),Z5499,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2319,Z6448,Z2319,Z2319⟩,⟨Z3153,Z7407,Z3153,Z3153⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5044,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u50 Z1724 50),Z5666,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u48 Z2456 48),(R Z6721 u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3388,Z7531,Z3388,Z3388⟩⟩,⟨⟨Z1181,Z5167,Z1181,Z1181⟩,⟨Z1989,Z5859,Z1989,Z1989⟩,⟨Z2749,(R Z6858 u118 118),Z2749,Z2749⟩,⟨Z3651,Z7630,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34301 ok34301)
