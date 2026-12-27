import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s33569 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3424597) (lf 548869) (lf 548869)) (node (lf 1378131176279400482) (lf 8043591149838238384156) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16174948557) (lf 10805379084) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991998988336) (lf 213006) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 936845490254913672) (lf 3359103) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8120639543) (lf 9298086841542593069086) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 90170758856740) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315055288) (lf 13288128538) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 122056529404054) (lf 1144008871808360492) (lf 122056529404054) (lf 122056529404054)) (node (lf 8523341855) (lf 9372026949020989390894) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 14093533217) (lf 8523604059) (lf 8523604059)) (node (lf 2105593) (lf 9224480020227832070194) (lf 2105593) (lf 2105593))) (node (node (lf 828755251310133384) (lf 8043537100045640073232) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 8255283307) (lf 9076599799773481287688) (lf 8255283307) (lf 8255283307)) (lf 3227943))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716973740197) (lf 8043699236229295472668) (lf 101716973740197) (lf 101716973740197)) (node (lf 133055538446547) (lf 2105358) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846315731) (lf 945863679390810126) (lf 16846315731) (lf 16846315731))) (node (node (lf 1252047977422454807) (lf 918813493921341456) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622809) (lf 9371765736944066543656) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 141298385092646) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140411) (lf 7231925407792333471780) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1351717) (lf 981886979388424227) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 9298122883533751631926) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 17249026170) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 137452242026566) (lf 3514795) (lf 3514795))) (node (node (lf 11068316686594672459788) (lf 6715317487938654404632) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 972888033719779464) (lf 8855419057754612645974) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429788193594314407980) (lf 9224479997138087886856) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506479))) (node (node (node (lf 24740957921293) (lf 3244399) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772796967) (lf 6862963501421172195358) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 141297311350806) (lf 1745107) (lf 1745107)) (node (lf 1135043461781422292) (lf 8781388851895389683734) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 84628054252200188107210760) (lf 774704900767768604) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845889723) (lf 9372026945722454507560) (lf 16845889723) (lf 16845889723)) (node (lf 138003542139091) (lf 97867340251186) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227553884) (lf 97867675353126) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1324087979945549858) (lf 1117012562409111587) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1450145) (lf 9371873833230728282170) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 1157560360137310318) (lf 1810649) (lf 1810649)) (node (lf 3490065) (lf 1062964968028962898) (lf 3490065) (lf 3490065))) (node (node (lf 11142328850567662002190) (lf 9371864807339775852568) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 129757137707204) (lf 10805583886) (lf 129757137707204) (lf 129757137707204)) (node (lf 9298240007368016167116) (lf 882796790993436684) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391803))) (node (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 7600896314765679738910) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 2105370) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672183) (lf 129752439291926) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025421) (lf 1116979577059827742) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107357) (lf 8855256906177794457646) (lf 12685107357) (lf 12685107357)) (node (lf 8389369933) (lf 141300398358596) (lf 8389369933) (lf 8389369933)) (node (lf 140204578889967) (lf 7748515314347014651954) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57728185999399) (lf 6862873421732043227152) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026937276964864197) (lf 9371873840927309676616) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16242262244) (lf 882780298318921736) (lf 16242262244) (lf 16242262244)) (lf 3293467)) (node (node (lf 7583703085) (lf 8043492070646436053020) (lf 7583703085) (lf 7583703085)) (node (lf 1071978771065200838) (lf 88519813693448) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 13503521126143666798638) (lf 15838576652) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3260743)))) (node (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (node (lf 133602945179827) (lf 9371765730346996776988) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948497) (lf 10804740110) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731837136) (lf 11006148622) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14295670937) (lf 3473791) (lf 14295670937) (lf 14295670937)) (node (lf 3825541145) (lf 8855401012569777553438) (lf 3825541145) (lf 3825541145)) (node (lf 9076798001593970114710) (lf 1157522971909570598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827377979451) (lf 15972810778) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1318945) (lf 1080959575597105187) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 8043618184630142189620) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 852001) (lf 8523604047) (lf 8523604047)) (node (lf 3195139) (lf 129755526299716) (lf 3195139) (lf 3195139))) (node (node (lf 1433773) (lf 7896026197850478526480) (lf 1433773) (lf 1433773)) (node (lf 57729259970569) (lf 9298122896727891165262) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 9224254817156718952456) (lf 16846266603) (lf 16846266603)) (lf 3375401))) (node (node (node (lf 9740205152083657170948) (lf 3309923) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12685058227) (lf 8043744272225569259548) (lf 12685058227) (lf 12685058227)) (node (lf 12544200349672429731908) (lf 141303753916430) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16980533429) (lf 14093533198) (lf 16980533429) (lf 16980533429))) (node (node (lf 118208171548823) (lf 954842291477438480) (lf 118208171548823) (lf 118208171548823)) (node (lf 67624059232283) (lf 9150422822457658785832) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885001) (lf 1107976778603741222) (lf 16711885001) (lf 16711885001)) (node (lf 139105067032763) (lf 8781532974780047196196) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 99517413531813) (lf 1135019264605519907) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564861) (lf 9372026953419035902006) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 1108000967859552338) (lf 761945) (lf 761945)) (node (lf 3227913) (lf 135254024044626) (lf 3227913) (lf 3227913))) (node (node (lf 12684992677) (lf 6198817661073102192664) (lf 12684992677) (lf 12684992677)) (node (lf 59928820162629) (lf 9372062999808240975958) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 114700) (lf 132507057873069) (lf 132507057873069)) (lf 3309875))) (node (node (node (lf 42334217805837) (lf 3441009) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258007) (lf 7600842271570151194654) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832804037) (lf 1157560354231730198) (lf 14832804037) (lf 14832804037)) (node (lf 1135040162306883764) (lf 97866601611286) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 14563877015) (lf 981870486714081308) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 9371765739143089799212) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967399051474) (lf 1071954578654478386) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 14020102025498287898684) (lf 115459861659686) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 100067236446375) (lf 1144034160575987779) (lf 100067236446375) (lf 100067236446375)) (node (lf 565315) (lf 9371909862027747311674) (lf 565315) (lf 565315)) (node (lf 1777873) (lf 74768535617544) (lf 1777873) (lf 1777873)) (node (lf 3277079) (lf 1108016358136594536) (lf 3277079) (lf 3277079))) (node (node (lf 131403519221927) (lf 9372080980121890029592) (lf 131403519221927) (lf 131403519221927)) (node (lf 61029271330887) (lf 88519812939784) (lf 61029271330887) (lf 61029271330887)) (node (lf 9298226494919463764140) (lf 882803388063301644) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3440961))) (node (node (node (lf 26939175854089) (lf 3539321) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505322647) (lf 8855274911780210950174) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 141304022384666) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050661371822294) (lf 9076743922658138800150) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14832607389) (lf 1144001175226966046) (lf 14832607389) (lf 14832607389)) (node (lf 16980091061) (lf 8855274920576303972398) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 1157562556342026308) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099734106334) (lf 9076689894855773044786) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 89464347826477860678582308) (lf 6198808649475800924176) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125358554316997) (lf 9371927884122838220872) (lf 125358554316997) (lf 125358554316997)) (node (lf 1876165) (lf 90169080578056) (lf 1876165) (lf 1876165)) (lf 3490077)) (node (node (lf 11879702701) (lf 9371657643955939688476) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 141297310679052) (lf 5436465169) (lf 5436465169)) (node (lf 132507191861423) (lf 1062964968028782604) (lf 132507191861423) (lf 132507191861423)) (lf 3391821)))) (node (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 133053390684339) (lf 7822257242551085383708) (lf 133053390684339) (lf 133053390684339)) (node (lf 1522263958689046594) (lf 91268122460174) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1153054011597390000) (lf 1125990074983677966) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14228553884) (lf 711647908310794256) (lf 14228553884) (lf 14228553884)) (node (lf 12416639145) (lf 9371927861033094037534) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 1157533967026012198) (lf 5973385289) (lf 5973385289)) (node (lf 69827243630683) (lf 1126015363751493658) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 270353) (lf 837769590745808950) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 9297996782744185028662) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 17248911468) (lf 14967070927) (lf 14967070927)) (node (lf 3260675) (lf 8707809066472044118084) (lf 3260675) (lf 3260675))) (node (node (lf 1925293) (lf 7896107262643771342864) (lf 1925293) (lf 1925293)) (node (lf 110514274869385) (lf 9298140911126400680014) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056427) (lf 9127657480) (lf 2056427) (lf 2056427)) (lf 3375405))) (node (node (node (lf 110512261243017) (lf 3309929) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482931) (lf 9371927859933582409756) (lf 1482931) (lf 1482931)) (node (lf 119311307530437) (lf 1157516373765963798) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980582581) (lf 16509747214) (lf 16980582581) (lf 16980582581))) (node (node (lf 117658348617879) (lf 1080943082922598416) (lf 117658348617879) (lf 117658348617879)) (node (lf 67623924949019) (lf 9371846801737359360040) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398278171) (lf 1157532868319674418) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372081034555501134042) (lf 9076689887159191650340) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 98967590600869) (lf 1080977167783411747) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105535) (lf 8855337977568157040698) (lf 2105535) (lf 2105535)) (node (lf 729121) (lf 141303082745960) (lf 729121) (lf 729121)) (node (lf 3244301) (lf 16509747304) (lf 3244301) (lf 3244301))) (node (node (lf 130304812884133) (lf 8855148807692109463576) (lf 130304812884133) (lf 130304812884133)) (node (lf 59929625468941) (lf 9372026973210245202010) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507057823917) (lf 213004) (lf 132507057823917) (lf 132507057823917)) (lf 3424565))) (node (node (node (lf 25840603766799) (lf 3539313) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957927) (lf 8043591150937750011934) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587207) (lf 90168610816026) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827109511223) (lf 8781451902290172985366) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 32437673631771) (lf 819741998096760862) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 9371864818334892130348) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1157562555134066738) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 135251071254566) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1384489) (lf 1135043453861691427) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 9371927876426256826426) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 9126903816) (lf 1712289) (lf 1712289)) (lf 3408153)) (node (node (lf 131404458746023) (lf 6641539521041959993372) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322920488879407095878) (lf 747686057956655112) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 62129856929871) (lf 1071954575231434764) (lf 62129856929871) (lf 62129856929871)) (lf 3547567))) (node (node (node (lf 44533509398537) (lf 3277179) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925142) (lf 7600959365160463040542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631447) (lf 1157522971775352868) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144050111280234678) (lf 11140382746) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 34636696870935) (lf 927833887450095656) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341815) (lf 7896134300734210031662) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 1157540566243360838) (lf 16980353237) (lf 16980353237)) (node (lf 9445881518900173848766) (lf 130853829984306) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 92919941079177) (lf 6346391609265000529936) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762355195970) (lf 9372081006510169096264) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 66528037642281) (lf 7748380183268449107976) (lf 66528037642281) (lf 66528037642281)) (lf 3178789)) (node (node (lf 11879686313) (lf 6862963500321660567580) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 141298250317836) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374734) (lf 738672804676943886) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3490127)))) (node (node (node (node (lf 40134925950981) (lf 3473761) (lf 40134925950981) (lf 40134925950981)) (node (lf 33538661834789) (lf 9150422815860589019164) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089990970954121427) (lf 107762944606222) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1990835) (lf 1125991174495322126) (lf 1990835) (lf 1990835))) (node (node (lf 47830836387863) (lf 783705503086960656) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 9371729708147047514152) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 17248337958) (lf 8120901657) (lf 8120901657)) (node (lf 13946297033705294348346) (lf 8707610890496253411364) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1319057) (lf 1135007169977540662) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 8855364996966898057270) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 17248993398) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 13288407110) (lf 3350935) (lf 3350935))) (node (node (lf 128655344124076) (lf 9372062961325334003728) (lf 128655344124076) (lf 128655344124076)) (node (lf 119310502109321) (lf 9372062995410194464846) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930637) (lf 137448081276936) (lf 68727060930637) (lf 68727060930637)) (lf 3359023))) (node (node (node (lf 109962438312073) (lf 3178861) (lf 109962438312073) (lf 109962438312073)) (node (lf 12685058213) (lf 6715371534432717832222) (lf 12685058213) (lf 12685058213)) (node (lf 14832804051) (lf 10805755926) (lf 14832804051) (lf 14832804051)) (node (lf 16980418773) (lf 10066542614) (lf 16980418773) (lf 16980418773))) (node (node (lf 1253401) (lf 1143993478645571600) (lf 1253401) (lf 1253401)) (node (lf 138001394393267) (lf 8855364989270316662824) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694811) (lf 1157533967831318578) (lf 67626072694811) (lf 67626072694811)) (node (lf 9298289549712696230074) (lf 130852890460196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 125356406571173) (lf 981902372551442467) (lf 125356406571173) (lf 125356406571173)) (node (lf 2105533) (lf 7896134307331279798330) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 1157555961956515948) (lf 1827033) (lf 1827033)) (node (lf 3375377) (lf 137454792163436) (lf 3375377) (lf 3375377))) (node (node (lf 34637770711055) (lf 8043537104443686584344) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472298815684) (lf 9372063014101892137072) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104127590605) (lf 90166933094412) (lf 139104127590605) (lf 139104127590605)) (lf 3408183))) (node (node (node (lf 1215997190170869775) (lf 3277175) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 135802102669479) (lf 8043600158137004769310) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 108862456250394) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684415537855774774) (lf 7748524306153106620438) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1270046982769180699) (lf 981871586225446942) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107757) (lf 9372080991117006307372) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 13154656324) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186634747966) (lf 8781713119864653971494) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 57727112241189) (lf 5756068777307456864272) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953868503918561476612) (lf 9372080998813587701818) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 194620672196642) (lf 1107960283042791432) (lf 194620672196642) (lf 194620672196642)) (lf 3522841)) (node (node (lf 3288719401) (lf 7526983236581629083676) (lf 3288719401) (lf 3288719401)) (node (lf 1071978771065200838) (lf 1157533965012746248) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 62129856700463) (lf 1126007667169984524) (lf 62129856700463) (lf 62129856700463)) (lf 3342661))) (node (node (node (lf 114910844559497) (lf 3441021) (lf 114910844559497) (lf 114910844559497)) (node (lf 1515577) (lf 8855355976573503766558) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 11007172644) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872528070710259286072) (lf 1062947375842476058) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 52231030431771) (lf 918828887084204067) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309023) (lf 9150548926545760272430) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 1157555959406379078) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 9224317890641246437426) (lf 1056889) (lf 1056889))) (node (node (lf 101716168319113) (lf 7895918111459421437968) (lf 101716168319113) (lf 101716168319113)) (node (lf 117661570236615) (lf 9298239989218691383372) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621357445551554600) (lf 97865662087176) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3309861)) (node (node (lf 16174686377) (lf 8043564128240474112028) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 1318924) (lf 14027448521) (lf 14027448521)) (node (lf 1144045712696787118) (lf 10066509838) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3277139))))) (node (node (node (node (node (lf 141841429446660) (lf 3539285) (lf 141841429446660) (lf 141841429446660)) (node (lf 1378133375302656034) (lf 6863008536317934354460) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14027432081) (lf 17247830028) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991730552880) (lf 747687700647411726) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 936845490254913672) (lf 3383707) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 3825639465) (lf 9371873817837565493278) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571222) (lf 1157554857613033508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 14093533210) (lf 2056315) (lf 2056315))) (node (node (lf 999903581619609750) (lf 927837185984806947) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819325111) (lf 9372062977818008420398) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 14094180434) (lf 6376087583) (lf 6376087583)) (node (lf 2105585) (lf 108864805060676) (lf 2105585) (lf 2105585))) (node (node (lf 828759099802173576) (lf 9371702673355143708688) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 57729259987013) (lf 8043744299713359953998) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255299691) (lf 9224173752363426136072) (lf 8255299691) (lf 8255299691)) (lf 3260711))) (node (node (node (lf 9740061028098951421956) (lf 3195235) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12416622771) (lf 9371864809538799108124) (lf 12416622771) (lf 12416622771)) (node (lf 1744981) (lf 115459526115342) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 13288128526) (lf 16846315699) (lf 16846315699))) (node (node (lf 1252047979033067543) (lf 918813493921603600) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1531963) (lf 7379535391378320605224) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 1157554857747251238) (lf 14564368585) (lf 14564368585)) (node (lf 139105067229371) (lf 97867541135396) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10773096719422698307588) (lf 981894675969933347) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1056825) (lf 9371909859828724056118) (lf 1056825) (lf 1056825)) (node (lf 778333) (lf 141301337882706) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 14093713490) (lf 3547567) (lf 3547567))) (node (node (lf 11068532865974057410596) (lf 6862891440528599253016) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 972891882211819656) (lf 9298140915524447191126) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13429734148749316948012) (lf 90162369511436) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3162419))) (node (node (node (lf 42333143965709) (lf 3285391) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307680295) (lf 7527046288075924013086) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368581) (lf 1062938032812687382) (lf 14564368581) (lf 14564368581)) (node (lf 1135043461781422260) (lf 91269531746326) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 10330573028833030774792) (lf 837755297094647836) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16845856947) (lf 9298275998224501112872) (lf 16845856947) (lf 16845856947)) (node (lf 138003676356819) (lf 141299190399026) (lf 138003676356819) (lf 138003676356819)) (node (lf 14020102025499227553852) (lf 107763280150566) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1324087980348203042) (lf 1117012562409111619) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 2105521) (lf 8043735281518988918842) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 1126030759531855982) (lf 1810641) (lf 1810641)) (node (lf 3522833) (lf 1108000964973756498) (lf 3522833) (lf 3522833))) (node (node (lf 91277957943850287122137102) (lf 7896134288639582126104) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472298815684) (lf 141301337702433) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9298240007368016167084) (lf 11140382732) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3350935))) (node (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418967) (lf 7822257243650597011486) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 115459526115354) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775308983) (lf 130851950936086) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069837) (lf 1134993975837745182) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091067) (lf 9150404811357684154414) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 1157554859760517188) (lf 6241755165) (lf 6241755165)) (node (lf 140204578824383) (lf 108863597101106) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112241161) (lf 7895891089861657165840) (lf 57727112241161) (lf 57727112241161)) (node (lf 116561924391109) (lf 9371900862525073948744) (lf 116561924391109) (lf 116561924391109)) (node (lf 1941733) (lf 9127018504) (lf 1941733) (lf 1941733)) (lf 3326235)) (node (node (lf 3288670225) (lf 8855148809891132719132) (lf 3288670225) (lf 3288670225)) (node (lf 130856783569094) (lf 141296371826696) (lf 130856783569094) (lf 130856783569094)) (node (lf 13503584176538449985582) (lf 15972810764) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293511)))) (node (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 102266796671155) (lf 7379535384781250838556) (lf 102266796671155) (lf 102266796671155)) (node (lf 1728595) (lf 17247191054) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837104) (lf 945846087204503566) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12080873624) (lf 3506559) (lf 12080873624) (lf 12080873624)) (node (lf 8120639529) (lf 8855419026968287068190) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 882796797234806822) (lf 5973401685) (lf 5973401685)) (node (lf 68727732002907) (lf 16509747226) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 270367) (lf 1144009971319816227) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 9371864822732938641460) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 1319016) (lf 6375989279) (lf 6375989279)) (node (lf 3219847) (lf 130855037943876) (lf 3219847) (lf 3219847))) (node (node (lf 15772016813) (lf 9371765723749927010320) (lf 15772016813) (lf 15772016813)) (node (lf 99135754527527676485877768) (lf 9371909873022863589454) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941739) (lf 108860778528776) (lf 1941739) (lf 1941739)) (lf 3408169))) (node (node (node (lf 92919001391241) (lf 3342691) (lf 92919001391241) (lf 92919001391241)) (node (lf 12685058227) (lf 8855419025868775440412) (lf 12685058227) (lf 12685058227)) (node (lf 12544200349672429731908) (lf 141304022384654) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16309199029) (lf 851982) (lf 16309199029) (lf 16309199029))) (node (node (lf 118209782161559) (lf 963849490866397200) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576115739) (lf 9371783751342576058408) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564270233) (lf 1157560355305472038) (lf 14564270233) (lf 14564270233)) (node (lf 140204578857147) (lf 9224254832549881741348) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 125905692598437) (lf 1144026463994478659) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564857) (lf 9372062982216054931510) (lf 1564857) (lf 1564857)) (node (lf 761937) (lf 1157560358258262098) (lf 761937) (lf 761937)) (node (lf 3293449) (lf 137453047332946) (lf 3293449) (lf 3293449))) (node (node (lf 15906218149) (lf 6862900447727854010392) (lf 15906218149) (lf 15906218149)) (node (lf 44535388872717) (lf 9372081014206750490710) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 10066509836) (lf 139104127639757) (lf 139104127639757)) (lf 3326259))) (node (node (node (lf 9887797112474236461060) (lf 3457393) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 65424633159703) (lf 7895990176750040891422) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810645) (lf 1125988427595989014) (lf 1810645) (lf 1810645)) (node (lf 1135043460841767092) (lf 7748434234160559046678) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 12416393353) (lf 1080949679992365084) (lf 12416393353) (lf 12416393353)) (node (lf 4094124077) (lf 8043618180232095678508) (lf 4094124077) (lf 4094124077)) (node (lf 137453853442267) (lf 1157555958064201778) (lf 137453853442267) (lf 137453853442267)) (node (lf 16980599021) (lf 11140923430) (lf 16980599021) (lf 16980599021))) (node (node (lf 11678318759) (lf 1135039055815114787) (lf 11678318759) (lf 11678318759)) (node (lf 581699) (lf 8855419042361449857082) (lf 581699) (lf 581699)) (node (lf 2105561) (lf 738665108095467528) (lf 2105561) (lf 2105561)) (node (lf 3293463) (lf 1126035154961088616) (lf 3293463) (lf 3293463))) (node (node (lf 12819226791) (lf 6198817663272125448220) (lf 12819226791) (lf 12819226791)) (node (lf 52232104501263) (lf 141296371073032) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298240007367613317292) (lf 891810587452260364) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473729))) (node (node (node (lf 44531361898505) (lf 3187075) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 9150422816960100646942) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 747687700647411745) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050661371822262) (lf 747687700647411738) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120958896832669) (lf 774711499381112872) (lf 120958896832669) (lf 120958896832669)) (node (lf 12684992669) (lf 9371783754641110941742) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 13288874054) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099734106302) (lf 115460666966066) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 89464347826477860678565896) (lf 6862891436130552741904) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630279) (lf 9298239987019668127816) (lf 1630279) (lf 1630279)) (node (lf 1876133) (lf 9076536749378697986056) (lf 1876133) (lf 1876133)) (lf 3359007)) (node (node (lf 11879702697) (lf 6862945485923151052828) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 10804740108) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485263) (lf 1108000964973576204) (lf 140203773485263) (lf 140203773485263)) (lf 3490125)))) (node (node (node (node (lf 13745036271621) (lf 3375457) (lf 13745036271621) (lf 13745036271621)) (node (lf 133053390700723) (lf 7896044218846057807900) (lf 133053390700723) (lf 133053390700723)) (node (lf 1522266157712302146) (lf 141298384551950) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 2023667) (lf 11140382734) (lf 2023667) (lf 2023667))) (node (node (lf 116560313417880) (lf 711647910458277904) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416639129) (lf 9372026940224896368670) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 11140382753) (lf 8120901717) (lf 8120901717)) (node (lf 69827243630651) (lf 7231871364596804927524) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1319071) (lf 918834384642424867) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 9371846809433940754486) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 15972810785) (lf 17114587355) (lf 17114587355)) (node (lf 3293443) (lf 9224317900536851087428) (lf 3293443) (lf 3293443))) (node (node (lf 1532079) (lf 7600977371862391160848) (lf 1532079) (lf 1532079)) (node (lf 114912455614601) (lf 9371927887421373104206) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 129751499767816) (lf 1941613) (lf 1941613)) (lf 3391789))) (node (node (node (lf 92369178460297) (lf 3342697) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416622757) (lf 9372026939125384740892) (lf 12416622757) (lf 12416622757)) (node (lf 14564368595) (lf 801729254424723478) (lf 14564368595) (lf 14564368595)) (node (lf 16711983317) (lf 16778215438) (lf 16711983317) (lf 16711983317))) (node (node (lf 963870386419859607) (lf 1080943082922860560) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11584834534455804051482) (lf 8855355982071061905448) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 67626206978075) (lf 891810587452260385) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034555501134010) (lf 115459727441956) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1026919682631073957) (lf 1144027563506122787) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1548473) (lf 9298059835337991585850) (lf 1548473) (lf 1548473)) (node (lf 1056849) (lf 141303753916520) (lf 1056849) (lf 1056849)) (node (lf 3293453) (lf 16778215528) (lf 3293453) (lf 3293453))) (node (node (lf 1062952877965025444) (lf 6715371531134182948888) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12249124504285802504204) (lf 9298276025712291807322) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104396091597) (lf 747687700647411724) (lf 139104396091597) (lf 139104396091597)) (lf 3473717))) (node (node (node (lf 43432789811215) (lf 3162487) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107957911) (lf 6863008537417445982238) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641470535) (lf 91270269943834) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440148023) (lf 107762206408726) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50029859676187) (lf 837756396606275614) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 7896134299634698403884) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 891820489163980868) (lf 6241869909) (lf 6241869909)) (node (lf 2089087) (lf 137450094542886) (lf 2089087) (lf 2089087))) (node (node (lf 26940786663461) (lf 1135043453861691459) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734143692805) (lf 9150666026733141884986) (lf 46734143692805) (lf 46734143692805)) (node (lf 9445732885817342951584) (lf 945830694041518088) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424537)) (node (node (lf 1071961176731410598) (lf 6715326497336932417564) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100949364644900102929432590) (lf 882794046778015752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856929839) (lf 891820483057057804) (lf 62129856929839) (lf 62129856929839)) (lf 3178821))) (node (node (node (lf 82209907429036952849072140) (lf 3375485) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076626847213796245654) (lf 7896107270340352737310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 882795697723179044) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 891810587452260378) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915351) (lf 981877083783626787) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 8043708253324154880046) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 108862456528966) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 135251876560946) (lf 2105473) (lf 2105473))) (node (node (lf 97318121824393) (lf 6862900443329807499280) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468220762757849154) (lf 8855419052257054507084) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 62129453998121) (lf 747672311913824264) (lf 62129453998121) (lf 62129453998121)) (lf 3195173)) (node (node (lf 11879686289) (lf 8043555121041219354652) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 91270269943820) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262788374702) (lf 747680004065902606) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3162451)))) (node (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (node (lf 11363464596172608782372) (lf 9297996768450533867548) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 119861130461395) (lf 108862456250382) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846348531) (lf 891810587452260366) (lf 16846348531) (lf 16846348531))) (node (node (lf 47832447000599) (lf 783705504496336912) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 9371756729744811786280) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 945847192018108454) (lf 14564384981) (lf 14564384981)) (node (lf 13946306040904549089338) (lf 8781397866791225835556) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 303139) (lf 1144014369366499382) (lf 303139) (lf 303139)) (node (lf 516145) (lf 9150512902146787754038) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 16778215457) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 129755660517446) (lf 3416479) (lf 3416479))) (node (node (lf 1417261) (lf 9372080975723843518480) (lf 1417261) (lf 1417261)) (node (lf 972891882211819716) (lf 9372081009808703979598) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 68727060930605) (lf 9076743914961557405704) (lf 68727060930605) (lf 68727060930605)) (lf 3408175))) (node (node (node (lf 900812294652559497) (lf 3244397) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1548469) (lf 6862945487022662680606) (lf 1548469) (lf 1548469)) (node (lf 14832804051) (lf 17248206870) (lf 14832804051) (lf 14832804051)) (node (lf 16980418741) (lf 6125057705276382412822) (lf 16980418741) (lf 16980418741))) (node (node (lf 31337759301641) (lf 756688304778575896) (lf 31337759301641) (lf 31337759301641)) (node (lf 16845873339) (lf 9150512894450206359592) (lf 16845873339) (lf 16845873339)) (node (lf 12765696389844770185298) (lf 11946696754) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9372076526007534436538) (lf 135250937036836) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1368103) (lf 1135024762163740707) (lf 1368103) (lf 1368103)) (node (lf 1515697) (lf 8043708259921224646714) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 1157560360003092588) (lf 1827025) (lf 1827025)) (node (lf 3408145) (lf 135255903092846) (lf 3408145) (lf 3408145))) (node (node (lf 61026049777679) (lf 8855256894083166552088) (lf 61026049777679) (lf 61026049777679)) (node (lf 120960239378628) (lf 9372081028500401651824) (lf 120960239378628) (lf 120960239378628)) (node (lf 139104127590573) (lf 1071946878649925644) (lf 139104127590573) (lf 139104127590573)) (lf 3424567))) (node (node (node (lf 1216014782356914191) (lf 3309943) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 105015642841255) (lf 8855256897381701435422) (lf 105015642841255) (lf 105015642841255)) (node (lf 65426781003799) (lf 270362) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672243) (lf 9076689879462610255894) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1270064576834273307) (lf 981871586225709086) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8389107741) (lf 7379517380278345973806) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 13154394180) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634616894) (lf 9224434977634488516646) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 26940786663433) (lf 5829855753602429288464) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747322053) (lf 9371864833728054919240) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 6567716504954852261896) (lf 1925349) (lf 1925349)) (lf 3195163)) (node (node (lf 3288719377) (lf 7600770212876601507868) (lf 3288719377) (lf 3288719377)) (node (lf 122059751022790) (lf 10805641224) (lf 122059751022790) (lf 122059751022790)) (node (lf 69826438324303) (lf 13288128524) (lf 69826438324303) (lf 69826438324303)) (lf 3162439))) (node (node (node (lf 96767761850504) (lf 3473789) (lf 96767761850504) (lf 96767761850504)) (node (lf 3825655861) (lf 7896134291938117009438) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 11006910500) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955258445145505848) (lf 1071954575231434778) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614550798358) (lf 981879282806915107) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341879) (lf 9371909855430677545006) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 1107994370789785670) (lf 1826911) (lf 1826911)) (node (lf 1056881) (lf 1071954575231877170) (lf 1056881) (lf 1056881))) (node (node (lf 6789194545579406164104) (lf 8043492064049366286352) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13826064583) (lf 9372026965513663807564) (lf 13826064583) (lf 13826064583)) (node (lf 1621361843598065704) (lf 801715507442368520) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3326245)) (node (node (lf 16174686353) (lf 8855220867485170778140) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 2105356) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 90162369609742) (lf 1974385) (lf 1974385)) (lf 3293523))))) (node (node (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 1378133375436873762) (lf 7896026204447548293148) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16174948553) (lf 141303082745868) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279994892218925104) (lf 882795691481792526) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12147990681) (lf 3408255) (lf 12147990681) (lf 12147990681)) (node (lf 3825639449) (lf 8043735266125826129950) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 1125990077601628196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827377979499) (lf 851994) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 122058542678175) (lf 963865983540641827) (lf 122058542678175) (lf 122058542678175)) (node (lf 12819325103) (lf 9372080992216517935150) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 14093918290) (lf 8523604055) (lf 8523604055)) (node (lf 3162371) (lf 115461874925636) (lf 3162371) (lf 3162371))) (node (node (lf 828759099802157192) (lf 7379481334988652527632) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 40136939708425) (lf 8855401038958056620110) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630370142700273771) (lf 107761266884616) (lf 1630370142700273771) (lf 1630370142700273771)) (lf 3309863))) (node (node (node (lf 9740205143287027277828) (lf 3228003) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12416622771) (lf 8043708243428550230044) (lf 12416622771) (lf 12416622771)) (node (lf 48933972369477) (lf 141303216979982) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 108858631045134) (lf 16309182643) (lf 16309182643))) (node (node (lf 1252047979033116695) (lf 927820693310300176) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 33539064487963) (lf 8043618178033072422952) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885013) (lf 1071947978161569825) (lf 16711885013) (lf 16711885013)) (node (lf 139105067163867) (lf 9076599815166644076580) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 10773132748219717271556) (lf 981896874993221667) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1056817) (lf 9298140897932261146678) (lf 1056817) (lf 1056817)) (node (lf 778329) (lf 1157554860700041298) (lf 778329) (lf 778329)) (node (lf 3178761) (lf 129756465823826) (lf 3178761) (lf 3178761))) (node (node (lf 11068532865974057410572) (lf 7895909108658213191704) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 972891882211803272) (lf 9371927891819419615318) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13429788191944845393964) (lf 107756703039500) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3195187))) (node (node (node (lf 42334217707533) (lf 3375473) (lf 42334217707533) (lf 42334217707533)) (node (lf 30239992635415) (lf 8043555122140730982430) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777877) (lf 1157554856673509398) (lf 1777877) (lf 1777877)) (node (lf 1135043461781291188) (lf 7748380190965030502422) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 10268893321) (lf 918820090991108124) (lf 10268893321) (lf 10268893321)) (node (lf 1126004373065261234) (lf 9372062974519473537064) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1126021967399051474) (lf 1062947379399721010) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 14020102025499227422780) (lf 108862791794726) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 100617059377319) (lf 1135026961187029027) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 8043744288718243676218) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 1157562559160598638) (lf 2105565) (lf 2105565)) (node (lf 3162391) (lf 8781713144053909782610) (lf 3162391) (lf 3162391))) (node (node (lf 11879702695) (lf 8855401009271242670104) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 141303082745889) (lf 1695823) (lf 1695823)) (node (lf 8855504637150434525356) (lf 91266444738572) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375425))) (node (node (node (lf 26939175854093) (lf 3473785) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642742935) (lf 7896044219945569435678) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 141301337702426) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 135249997512726) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164998020239958042) (lf 1134993975838007326) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685058221) (lf 9297978763947629002798) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1157560357318737988) (lf 8389369885) (lf 8389369885)) (node (lf 140204310388959) (lf 891810589734125618) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 57727112224777) (lf 8043465042451602014224) (lf 57727112224777) (lf 57727112224777)) (node (lf 125358017413317) (lf 9371909869724328706120) (lf 125358017413317) (lf 125358017413317)) (node (lf 15906676933) (lf 6567779555349635563528) (lf 15906676933) (lf 15906676933)) (lf 3391773)) (node (node (lf 7583703081) (lf 9150296715071022415900) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 1157554855733985288) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 16509747212) (lf 140203907735759) (lf 140203907735759)) (lf 3342663)))) (node (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 1089973376620331187) (lf 7527109337371195686940) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 50033618231379) (lf 90170758299662) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818464107209818288) (lf 1071946878649925646) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14228357272) (lf 3539327) (lf 14228357272) (lf 14228357272)) (node (lf 8120639513) (lf 9150566932148176764958) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 1157532867514368038) (lf 8120901719) (lf 8120901719)) (node (lf 68727732002875) (lf 16778215450) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 270365) (lf 918833285130780707) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 9372026952319524274228) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 2105448) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 135253084520516) (lf 3227907) (lf 3227907))) (node (node (lf 1532077) (lf 8043618164838932889616) (lf 1532077) (lf 1532077)) (node (lf 114912455614661) (lf 8855419053356566134862) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846282987) (lf 891787499989942280) (lf 16846282987) (lf 16846282987)) (lf 3424553))) (node (node (node (lf 110511187435657) (lf 3178857) (lf 110511187435657) (lf 110511187435657)) (node (lf 12148170917) (lf 9150566931048665137180) (lf 12148170917) (lf 12148170917)) (node (lf 1531274456747122770) (lf 738672810918182934) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 16980582629) (lf 15838576654) (lf 16980582629) (lf 16980582629))) (node (node (lf 118209782210711) (lf 981863889644052496) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624193450035) (lf 7600959370658021179432) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711884953) (lf 1125991177113255974) (lf 16711884953) (lf 16711884953)) (node (lf 140204578660539) (lf 108862657576996) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125906229469349) (lf 963883575726948387) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564849) (lf 9372080996614564446262) (lf 1564849) (lf 1564849)) (node (lf 729169) (lf 1126015366369067090) (lf 729169) (lf 729169)) (node (lf 3326217) (lf 15838576744) (lf 3326217) (lf 3326217))) (node (node (lf 15906349229) (lf 7895918115857467949080) (lf 15906349229) (lf 15906349229)) (node (lf 51132458639373) (lf 9150666044325327929434) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639725) (lf 945838390622994444) (lf 139104127639725) (lf 139104127639725)) (lf 3375413))) (node (node (node (lf 9887797121270329483268) (lf 3482023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93694038668630720082395158) (lf 8043564129339985739806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1745093) (lf 1157562553255018518) (lf 1745093) (lf 1745093)) (node (lf 2023543) (lf 801723204023762966) (lf 2023543) (lf 2023543))) (node (node (lf 14563877001) (lf 756691603313459230) (lf 14563877001) (lf 14563877001)) (node (lf 4094124061) (lf 9371846803936382615596) (lf 4094124061) (lf 4094124061)) (node (lf 137453719216338) (lf 1107983375673507890) (lf 137453719216338) (lf 137453719216338)) (node (lf 16980598973) (lf 129753513033766) (lf 16980598973) (lf 16980598973))) (node (node (lf 12215189671) (lf 1144046255204073507) (lf 12215189671) (lf 12215189671)) (node (lf 680003) (lf 9150566947541339553850) (lf 680003) (lf 680003)) (node (lf 1777825) (lf 801715503818178568) (lf 1777825) (lf 1777825)) (lf 3326231)) (node (node (lf 16040452263) (lf 6346391615862070296604) (lf 16040452263) (lf 16040452263)) (node (lf 61028197523471) (lf 141296371187720) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 11945787404) (lf 1957999) (lf 1957999)) (lf 3506497))) (node (node (node (lf 26939175837705) (lf 3219847) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010591510958326464662) (lf 9297996769550045495326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631495) (lf 747687708901818404) (lf 122609976631495) (lf 122609976631495)) (node (lf 1117028513516011702) (lf 11006148634) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1302559) (lf 783718698635870248) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 7600959373956556062766) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 17248600134) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099733975230) (lf 11946229810) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318121824421) (lf 8043483056850111528976) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027664488512367419458) (lf 9372026963314640552008) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15369543845) (lf 7231871349203642138632) (lf 15369543845) (lf 15369543845)) (lf 3408159)) (node (node (lf 11879702673) (lf 8043537106642709839900) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 17247191052) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485231) (lf 1126015363751493644) (lf 140203773485231) (lf 140203773485231)) (lf 3359055)))) (node (node (node (node (lf 40133315338245) (lf 3408225) (lf 40133315338245) (lf 40133315338245)) (node (lf 1482805) (lf 8043618171436002656284) (lf 1482805) (lf 1482805)) (node (lf 1522266157846519874) (lf 97867339808782) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2056435) (lf 91266444738574) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 756683906732064784) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 9372080983420424912926) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 11141390374) (lf 5973385241) (lf 5973385241)) (node (lf 69827243499579) (lf 7305658340891777351716) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319069) (lf 981884780365135907) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 9371864823832450269238) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 15973228654) (lf 14967070879) (lf 14967070879)) (node (lf 3318163) (lf 1071964470836527172) (lf 3318163) (lf 3318163))) (node (node (lf 15772115119) (lf 9371864802941729341456) (lf 15772115119) (lf 15772115119)) (node (lf 119310502125705) (lf 9150666037728258162766) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722712141) (lf 130851011411976) (lf 62129722712141) (lf 62129722712141)) (lf 3506477))) (node (node (node (lf 109961364504713) (lf 3359083) (lf 109961364504713) (lf 109961364504713)) (node (lf 1515701) (lf 9372062967922403770396) (lf 1515701) (lf 1515701)) (node (lf 14564368595) (lf 1157522970835828758) (lf 14564368595) (lf 14564368595)) (node (lf 16711983285) (lf 1062964968028782606) (lf 16711983285) (lf 16711983285))) (node (node (lf 117659959230615) (lf 1116971880478695440) (lf 117659959230615) (lf 117659959230615)) (node (lf 11585104751533025091634) (lf 9371864816135868874792) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 52232909905947) (lf 891810593559330866) (lf 52232909905947) (lf 52232909905947)) (node (lf 9372081034555501002938) (lf 11006705700) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 125355869667493) (lf 1144027563506122819) (lf 125355869667493) (lf 125355869667493)) (node (lf 1548465) (lf 9371846811632964010042) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 137449758998632) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211535) (lf 130857722298476) (lf 3211535) (lf 3211535))) (node (node (lf 1433647) (lf 6862945483724127797272) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 9372081016405773746266) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 882795691481792524) (lf 139104396091565) (lf 139104396091565)) (lf 3506485))) (node (node (node (lf 43433863553039) (lf 3211639) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669491) (lf 7527091324072197799966) (lf 135802102669491) (lf 135802102669491)) (node (lf 65427317907539) (lf 141298384551962) (lf 65427317907539) (lf 65427317907539)) (node (lf 69826975031351) (lf 9076680872263355498518) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738724379) (lf 927828389891694622) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107765) (lf 8855419034664868462636) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 1157533969039278148) (lf 6241869901) (lf 6241869901)) (node (lf 69827243729007) (lf 9076743931454231822374) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 31338833174565) (lf 1144050653250650179) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953832472922519257092) (lf 9372026955618059157562) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 876611) (lf 1125974681820692488) (lf 876611) (lf 876611)) (lf 3473689)) (node (node (lf 1450033) (lf 6862900449926877265948) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 1157532865501102088) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 13153894412) (lf 69826572574799) (lf 69826572574799)) (lf 3195205))) (node (node (node (lf 82209907429036952849072136) (lf 3391869) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 8043681222930297585694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 891802896977936420) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295513) (lf 11945787418) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 34636696870927) (lf 1080956277062393896) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 8855364992568851546158) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 141300532576326) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 137450899849266) (lf 1056895) (lf 1056895))) (node (node (lf 101716168335497) (lf 7379409277394614468624) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211393167559) (lf 9150566957436944203852) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500509225) (lf 7231925392399170682888) (lf 66527500509225) (lf 66527500509225)) (lf 3227941)) (node (node (lf 16174686381) (lf 9297933718055750565916) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 97867339808780) (lf 7583965201) (lf 7583965201)) (node (lf 1080995317913600174) (lf 801723200399654926) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3195219)))) (node (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 1387141674337476658) (lf 9371783744745506291740) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 133055269994707) (lf 270350) (lf 133055269994707) (lf 133055269994707)) (node (lf 16577880275) (lf 11945787406) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 837748700024881168) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416524441) (lf 7896026211044618059816) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 1157540564095877158) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140467) (lf 9076545771971115532324) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 319523) (lf 918836583665713187) (lf 319523) (lf 319523)) (node (lf 499769) (lf 9371900852629469298742) (lf 499769) (lf 499769)) (node (lf 17114587343) (lf 16778535034) (lf 17114587343) (lf 17114587343)) (node (lf 3449251) (lf 130855172161606) (lf 3449251) (lf 3449251))) (node (node (lf 33538124849165) (lf 5829873772398985314328) (lf 33538124849165) (lf 33538124849165)) (node (lf 7969930299079227113608) (lf 9372026969911710318676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722466349) (lf 1071931485487693832) (lf 62129722466349) (lf 62129722466349)) (lf 3440943))) (node (node (node (lf 15944059559941) (lf 3342701) (lf 15944059559941) (lf 15944059559941)) (node (lf 1482917) (lf 7895963155152276619294) (lf 1482917) (lf 1482917)) (node (lf 14295916741) (lf 1157540563022135318) (lf 14295916741) (lf 14295916741)) (node (lf 16980287669) (lf 7305649325995941199894) (lf 16980287669) (lf 16980287669))) (node (node (lf 48929945346057) (lf 981868287690563608) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325107) (lf 9371909852132142661672) (lf 12819325107) (lf 12819325107)) (node (lf 12765570287955625000986) (lf 17248436274) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2072701) (lf 137449960325156) (lf 2072701) (lf 2072701))) (node (node (lf 10846928735012546469922) (lf 1144031961552699427) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1515681) (lf 8855364999165921312826) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 1126029660020228204) (lf 2105567) (lf 2105567)) (node (lf 3440913) (lf 137454926381166) (lf 3440913) (lf 3440913))) (node (node (lf 11142112670088899641358) (lf 9371765728147973521432) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 129756332400836) (lf 9372081032898448162936) (lf 129756332400836) (lf 129756332400836)) (node (lf 130307497500845) (lf 1107975676205760524) (lf 130307497500845) (lf 130307497500845)) (lf 3473719))) (node (node (node (lf 1216014783430656015) (lf 3342711) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 105015642841239) (lf 7379535385880762466334) (lf 105015642841239) (lf 105015642841239)) (node (lf 65427317907479) (lf 1318938) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775538359) (lf 115458787917846) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1270064576834289691) (lf 1080950779503992862) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107381) (lf 7600878309163263246382) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 17248583748) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186097745982) (lf 9224443984833743274022) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 57727649128487) (lf 6198790635077291409424) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907840344261) (lf 8855365006862502707272) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 82472499068936) (lf 1990885) (lf 1990885)) (lf 3244315)) (node (node (lf 7583703087) (lf 7822131141761518780444) (lf 7583703087) (lf 7583703087)) (node (lf 130855844044998) (lf 17248092168) (lf 130855844044998) (lf 130855844044998)) (node (lf 69826438094895) (lf 14093533196) (lf 69826438094895) (lf 69826438094895)) (lf 3211591))) (node (node (node (lf 114359947894920) (lf 3506557) (lf 114359947894920) (lf 114359947894920)) (node (lf 3825655849) (lf 8043708244528061857822) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 17248321572) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070709319761976) (lf 13153894426) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 86441664369572614550765582) (lf 1080958476085461027) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 8855419035764380090414) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 1157560357452955718) (lf 6376087639) (lf 6376087639)) (node (lf 2105599) (lf 1107983372787712050) (lf 2105599) (lf 2105599))) (node (node (lf 828759099802173604) (lf 9371657637358869921808) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14362935495) (lf 9298276018015710412876) (lf 14362935495) (lf 14362935495)) (node (lf 1925227) (lf 8707664918298619166728) (lf 1925227) (lf 1925227)) (lf 3162407)) (node (node (lf 1466419) (lf 9371729701549977747484) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 115459526115340) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946281) (lf 91262015455246) (lf 62129856946281) (lf 62129856946281)) (lf 3342675))))) (node (node (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 102816619602099) (lf 8043600157037493141532) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027399313) (lf 135250735710220) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107185) (lf 891802890870751246) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295474329) (lf 3441023) (lf 14295474329) (lf 14295474329)) (node (lf 8120639541) (lf 8043744273325080887326) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061472918) (lf 801732003941990438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827377979483) (lf 15838576666) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 999903581619609750) (lf 981880382318559267) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819325087) (lf 9371765743541136310324) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 17248698450) (lf 6376054815) (lf 6376054815)) (node (lf 3187075) (lf 13154189380) (lf 3187075) (lf 3187075))) (node (node (lf 12550791341) (lf 7527055287578597376016) (lf 12550791341) (lf 12550791341)) (node (lf 57729259986953) (lf 9150548944137946316878) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 7748515291257270468616) (lf 16040960235) (lf 16040960235)) (lf 3326247))) (node (node (node (lf 9740205152083120300036) (lf 3260771) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 103915996995749) (lf 8043735265026314502172) (lf 103915996995749) (lf 103915996995749)) (node (lf 51132995625029) (lf 135250735710222) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980533461) (lf 1107994367903711246) (lf 16980533461) (lf 16980533461))) (node (node (lf 100615985504407) (lf 927820693310562320) (lf 100615985504407) (lf 100615985504407)) (node (lf 67624059232307) (lf 8855274917277769089064) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368537) (lf 1157555957258895398) (lf 14564368537) (lf 14564368537)) (node (lf 139105067163835) (lf 107763145932836) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 10773132750418740527108) (lf 1080976068271767587) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 96718788214909369626001440) (lf 9371927874227233570870) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 1157555960211685458) (lf 778321) (lf 778321)) (node (lf 3211529) (lf 130855977467986) (lf 3211529) (lf 3211529))) (node (node (lf 11879686309) (lf 8043483061248158040088) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 9372026971011221946454) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 108856348885004) (lf 132507057873101) (lf 132507057873101)) (lf 3277107))) (node (node (node (lf 42333143932933) (lf 3408241) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424633258023) (lf 7379481342685233922078) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832804037) (lf 1071945232067444758) (lf 14832804037) (lf 14832804037)) (node (lf 1117025763797401780) (lf 7305712376390724501526) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 12416393367) (lf 981870486713819164) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 9372080988917983051816) (lf 1548349) (lf 1548349)) (node (lf 122060556427474) (lf 1157554858552557618) (lf 122060556427474) (lf 122060556427474)) (node (lf 114852675792889672121417788) (lf 9076689888258703278118) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100067236446375) (lf 1144034160575987747) (lf 100067236446375) (lf 100067236446375)) (node (lf 9445588753034933305504) (lf 9298122885732774887482) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 1157562559697469558) (lf 1810593) (lf 1810593)) (node (lf 3211543) (lf 9076870056433054236754) (lf 3211543) (lf 3211543))) (node (node (lf 16040468655) (lf 9372026936926361485336) (lf 16040468655) (lf 16040468655)) (node (lf 44535523106831) (lf 137449759055994) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368015970476) (lf 1107976775717404684) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408193))) (node (node (node (lf 44531361898509) (lf 3506553) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 8043618172535514284062) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 141303082745882) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 137449020801046) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020239958028) (lf 1144001175226703902) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685058205) (lf 8043618181331607306286) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 1126007669787672644) (lf 14832853205) (lf 14832853205)) (node (lf 140204310388927) (lf 8781541989675883348018) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 89462576903014139050622984) (lf 5829873768000938803216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 125358554284229) (lf 9298140907827865796680) (lf 125358554284229) (lf 125358554284229)) (node (lf 15906676901) (lf 7231862342004387381256) (lf 15906676901) (lf 15906676901)) (lf 3440925)) (node (node (lf 7583703057) (lf 9297870667660967264284) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 10804641804) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735727) (lf 16778215436) (lf 140203907735727) (lf 140203907735727)) (lf 3457353)))) (node (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 133053122248883) (lf 7600896313666168111132) (lf 133053122248883) (lf 133053122248883)) (node (lf 12470404365078758056002) (lf 91270269943822) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1153054011731607728) (lf 1107975676205760526) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14228553880) (lf 684626312694005776) (lf 14228553880) (lf 14228553880)) (node (lf 12416639157) (lf 9298140884738121613342) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 891803996489564198) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 1062964968028782618) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270361) (lf 981883680853491747) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 8043618185729653817398) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 15839010924) (lf 14967070935) (lf 14967070935)) (node (lf 3252619) (lf 137452107808836) (lf 3252619) (lf 3252619))) (node (node (lf 15772115117) (lf 7600959357463881646096) (lf 15772115117) (lf 15772115117)) (node (lf 119310502125765) (lf 9150566958536455831630) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958123) (lf 115457848393736) (lf 1958123) (lf 1958123)) (lf 3457321))) (node (node (node (lf 110512261177481) (lf 3211625) (lf 110512261177481) (lf 110512261177481)) (node (lf 12148170917) (lf 9298140883638609985564) (lf 12148170917) (lf 12148170917)) (node (lf 1531274456747122756) (lf 747686058896179222) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 16980582613) (lf 15972810766) (lf 16980582613) (lf 16980582613))) (node (node (lf 100066162573463) (lf 981863889644314640) (lf 100066162573463) (lf 100066162573463)) (node (lf 67624193450011) (lf 8043681228427855724584) (lf 67624193450011) (lf 67624193450011)) (node (lf 1794139) (lf 1157562554328760358) (lf 1794139) (lf 1794139)) (node (lf 138005018534075) (lf 8781541981979301953572) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 125906229502117) (lf 981897974504865827) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564833) (lf 8043681238323460374586) (lf 1564833) (lf 1564833)) (node (lf 1056857) (lf 1157562557281550418) (lf 1056857) (lf 1056857)) (node (lf 3178765) (lf 15972810856) (lf 3178765) (lf 3178765))) (node (node (lf 130304007577765) (lf 8043492068447412797464) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 9298239996915272777818) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 107756703137804) (lf 139104396091621) (lf 139104396091621)) (lf 3391797))) (node (node (node (lf 9887797121271134789636) (lf 3506545) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 93696104730989123407855654) (lf 6862999530218191224862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 90170758299674) (lf 1761367) (lf 1761367)) (node (lf 69827109511255) (lf 8707664925995200561174) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7969822190145161576584) (lf 783713199668355102) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107771) (lf 9150503889449974857772) (lf 8389107771) (lf 8389107771)) (node (lf 137453853434066) (lf 1157560356110778418) (lf 137453853434066) (lf 137453853434066)) (node (lf 16980484285) (lf 130853024677926) (lf 16980484285) (lf 16980484285))) (node (node (lf 12215238823) (lf 1144046255204073539) (lf 12215238823) (lf 12215238823)) (node (lf 1613893) (lf 9298140900131284402234) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 882780298318807048) (lf 2105553) (lf 2105553)) (lf 3375385)) (node (node (lf 16040583343) (lf 6420178592157042720796) (lf 16040583343) (lf 16040583343)) (node (lf 61029271330831) (lf 738678858701897736) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574827) (lf 945853783786012684) (lf 69826572574827) (lf 69826572574827)) (lf 3522881))) (node (node (node (lf 44531361882121) (lf 3244411) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 9371783745845017919518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068499) (lf 747687706754334756) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050661371592886) (lf 1125990074983677978) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 17044242358287) (lf 918826688061136936) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091037) (lf 9371846805035894243374) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 945864784204152902) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 129754318340146) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101716168335525) (lf 6198817656675055681552) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468216364308684866) (lf 9372062992111659581512) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 66528037642313) (lf 91268592222216) (lf 66528037642313) (lf 66528037642313)) (lf 3490079)) (node (node (lf 16174686383) (lf 9371702679952213475356) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 90170758299660) (lf 5436448785) (lf 5436448785)) (node (lf 140203773255855) (lf 135247849914380) (lf 140203773255855) (lf 140203773255855)) (lf 3457359)))) (node (node (node (node (lf 40133852209157) (lf 3440993) (lf 40133852209157) (lf 40133852209157)) (node (lf 31339638579237) (lf 8855274910680699322396) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953392339) (lf 141299189956622) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990867) (lf 1071947978161569806) (lf 1990867) (lf 1990867))) (node (node (lf 30238650343447) (lf 774698303698001936) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 9371720700947792756776) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 11141128230) (lf 5973286937) (lf 5973286937)) (node (lf 67627146502203) (lf 91270471270436) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1319065) (lf 1080963973643788342) (lf 1319065) (lf 1319065)) (node (lf 516157) (lf 7896134305132256542774) (lf 516157) (lf 516157)) (node (lf 14967038159) (lf 17248927854) (lf 14967038159) (lf 14967038159)) (node (lf 3326211) (lf 115462009143366) (lf 3326211) (lf 3326211))) (node (node (lf 1925307) (lf 9372026932528314974224) (lf 1925307) (lf 1925307)) (node (lf 114912455598217) (lf 9298239990318203011150) (lf 114912455598217) (lf 114912455598217)) (node (lf 59930564993069) (lf 135249057988616) (lf 59930564993069) (lf 59930564993069)) (lf 3522861))) (node (node (node (lf 109962438246537) (lf 3391851) (lf 109962438246537) (lf 109962438246537)) (node (lf 12685058213) (lf 9372080982320913285148) (lf 12685058213) (lf 12685058213)) (node (lf 121510330785989) (lf 1157533965952270358) (lf 121510330785989) (lf 121510330785989)) (node (lf 16711852213) (lf 1126015363751493646) (lf 16711852213) (lf 16711852213))) (node (node (lf 117659959279767) (lf 1143993478645309456) (lf 117659959279767) (lf 117659959279767)) (node (lf 12685107379) (lf 7896134297435675148328) (lf 12685107379) (lf 12685107379)) (node (lf 67626341195803) (lf 891810591411847218) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372081034554964132026) (lf 129753378816036) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125356406538405) (lf 1144030862041055299) (lf 125356406538405) (lf 125356406538405)) (node (lf 1548449) (lf 8043699252721969889338) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 141304022384744) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 135255768875116) (lf 3244303) (lf 3244303))) (node (node (lf 26941189316623) (lf 7895963151853741735960) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 9298276037806919712880) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 11006148620) (lf 132507057627309) (lf 132507057627309)) (lf 3359031))) (node (node (node (lf 43433863667727) (lf 3252619) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 7896026205547059920926) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 141299189956634) (lf 65426781003847) (lf 65426781003847)) (node (lf 1684412239320891446) (lf 108861718052886) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 50031738740763) (lf 963857187447529502) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 9372026947921477763116) (lf 4094009373) (lf 4094009373)) (node (lf 8389369947) (lf 13153894433) (lf 8389369947) (lf 8389369947)) (node (lf 69827243728991) (lf 1062940778773151782) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 22542605918217) (lf 1144052852273938499) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953868501719538221060) (lf 9372062984415078187066) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 876579) (lf 9126920200) (lf 876579) (lf 876579)) (lf 3490073)) (node (node (lf 3288719405) (lf 7379409283991684235292) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491847) (lf 891801246032773128) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826572574767) (lf 945863679390810124) (lf 69826572574767) (lf 69826572574767)) (lf 3293509))) (node (node (node (lf 82209907429036952849055752) (lf 3416479) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653868811560468630) (lf 8043699237328807100446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 11006148641) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440295481) (lf 97863514603546) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 52228882915343) (lf 1134999473396146216) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 9150512897748741242926) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 1157554859894734918) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 8707809056576439468082) (lf 1056893) (lf 1056893))) (node (node (lf 97318121808009) (lf 7526983229984559317008) (lf 97318121808009) (lf 97318121808009)) (node (lf 117661570236615) (lf 9150666036628746534988) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621361844068098088) (lf 7305712368694143107080) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3260709)) (node (node (lf 11879653521) (lf 6862972507520915324956) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 108862456250380) (lf 14027448525) (lf 14027448525)) (node (lf 1144046262788145326) (lf 891795194289242126) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3227987)))) (node (node (node (node (lf 40134926016521) (lf 3539297) (lf 40134926016521) (lf 40134926016521)) (node (lf 1387141674337476644) (lf 8043681221830785957916) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 133055538430163) (lf 1318926) (lf 133055538430163) (lf 133055538430163)) (node (lf 16577880243) (lf 13153894414) (lf 16577880243) (lf 16577880243))) (node (node (lf 1252030385236410391) (lf 900799095143686160) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16711622825) (lf 8043600163634562908200) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 91270270484518) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140459) (lf 9224119724561060380708) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 417827) (lf 918836583665786938) (lf 417827) (lf 417827)) (node (lf 499761) (lf 8855401025763917086774) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 16778272890) (lf 14966972575) (lf 14966972575)) (node (lf 3482023) (lf 135253218738246) (lf 3482023) (lf 3482023))) (node (node (lf 59926403915789) (lf 6198808653873847435288) (lf 59926403915789) (lf 59926403915789)) (node (lf 936859236700815496) (lf 9372081013107238862932) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792233005) (lf 9076861008551869251592) (lf 68726792233005) (lf 68726792233005)) (lf 3457327))) (node (node (node (lf 42332338626565) (lf 3211631) (lf 42332338626565) (lf 42332338626565)) (node (lf 1499191) (lf 8043537107742221467678) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 88520753217558) (lf 14295916741) (lf 14295916741)) (node (lf 15369674933) (lf 90170020102166) (lf 15369674933) (lf 15369674933))) (node (node (lf 10330573028833030774806) (lf 711654507528044572) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 138001528610995) (lf 9298239969427482083368) (lf 138001528610995) (lf 138001528610995)) (node (lf 12765696389844770185242) (lf 1157540564901183538) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 68727732019261) (lf 9076870031144286797860) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1324083581899038754) (lf 1080983764853276707) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 2105529) (lf 9298086856935755857978) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 1157562559026380908) (lf 1826977) (lf 1826977)) (node (lf 3457297) (lf 137455463252086) (lf 3457297) (lf 3457297))) (node (node (lf 11142328850567662002214) (lf 8043618169236979400728) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 129757137731789) (lf 10805583884) (lf 129757137731789) (lf 129757137731789)) (node (lf 139104127393965) (lf 1125990074983677964) (lf 139104127393965) (lf 139104127393965)) (lf 3522871))) (node (node (node (lf 1216014783430770703) (lf 3408249) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 100617327796375) (lf 7527109338470707314718) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 1056794) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672215) (lf 10067181590) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1286173) (lf 1080950779504255006) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 7896026214343152943150) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 107762944901188) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711701987074490430) (lf 107764085456946) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 31338833174537) (lf 6715299469142098378768) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 9150512912042392404040) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 801715503818293256) (lf 1990891) (lf 1990891)) (lf 3277083)) (node (node (lf 3288702993) (lf 7895918118056491204636) (lf 3288702993) (lf 3288702993)) (node (lf 130856783577295) (lf 1157540562082611208) (lf 130856783577295) (lf 130856783577295)) (node (lf 13503584177088541573166) (lf 851980) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3227975))) (node (node (node (lf 114361021759633) (lf 3539325) (lf 114361021759633) (lf 114361021759633)) (node (lf 3825655833) (lf 8855364983772758523934) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 945846092506480676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130777) (lf 945863679390810138) (lf 16712130777) (lf 16712130777))) (node (node (lf 104464343359638) (lf 1135001672419213347) (lf 104464343359638) (lf 104464343359638)) (node (lf 8523341871) (lf 9371927869829187059758) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 1157562556476244038) (lf 6376087631) (lf 6376087631)) (node (lf 2105597) (lf 9076861031641613434930) (lf 2105597) (lf 2105597))) (node (node (lf 792726454291169416) (lf 6862945479326081286160) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14362984647) (lf 9372062994310682837068) (lf 14362984647) (lf 14362984647)) (node (lf 7449976939) (lf 8781451894593591590920) (lf 7449976939) (lf 7449976939)) (lf 3211559)) (node (node (lf 32439284441139) (lf 6862999529118679597084) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 141301337702412) (lf 14027432137) (lf 14027432137)) (node (lf 62129722695761) (lf 97859890528270) (lf 62129722695761) (lf 62129722695761)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p33569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1419c84550c562c1c16a80c30ea21c6c43a86c909ca41960758a0888ab1bf43808b2b09320a343818b2907ea079c088856f0dfe2cb448d86f3163a137406187510ea61d5c38d871d0e421ffc39e881710ce10bc21680770a6a19e4006835508aa19643e9886b10a52c9e38186ff0b16158c2e085c30dfa2ca43808b2b0ade2c4c2b88aa10de6152c2a2853d06860cfc1a7835b0c82192c58e86130c2a04a42628185164e00bc1c8898b08fe04441fa90251645418e11e8642a0c303543478c68a0bf0d5482ec5590fa6416e4358820a0b30ce4198891705893de62ae8212975b15ac30c8f7896eb1c0c3808b750b322eb282bc4150ff3000c3fc88430e214156013877d0e4b21ac3924fa78efe050a3c3c7871f4e0dc2829c47506fd414638186ff0b161702827c6fd0a3a154a826c4ed01d5412e183810493eb412c16782cb13e9412e4f882d9143540f61ff903ca0930cc429e8104a08f04541708303068d411653884c6a08715b409b503d86b60e7281ac511207a40d2308c703080a1842820c35b09de0eea81fc7030c2140f627384e906d140ee2c785f2a0731f1c19345e18bfa178281ac3f9206a154a538c41b083a18842654a4794e201540298a4694e329c40288aeca03f407c19350378252061281ac38f07b540ce13682752063187c108502f8e46207a816c14504d940ae38e8860a04b134c812502990ee1e4a812c4fd2049409e08a84f701d54096245840d204714d42158815204321dc3ff481b8e42206c29a47eb903a1faa80fc7c51103220c440475b8eb61d1e4368746a0330c9c80c821aa03b21dc3d7501b843e0c9c80cc7af10ee1f1a80bc4a90d0140561818305029d1fde06e87f70ebb215c3ae50138b121722808c2bf04b6403e3118212a01b15b409c4bf197e22fbc1a3500b822e3fcc2a58346a013186c2b050078c2a40162c88560a0070b940f8834681ff044c07f500186b60e927ffc113022e26a27fec23302de04da7fdc22d04213fe62538ff29fef08b40454ff58c461582067c1170956033a7f9c117019d3fc6089830701fd1f7e02f8fed0fbd3fbe2c785608f031e047f6c8570e6d3fae37086708dbf16342b045098dea142436f4fe98dea1b7a7f3c6f709ca0c9c07387c71fcb21dc3b24fe38df6180c7f0c327109621343e54fdf90ee211a7eec56b0ac13f6e30f8560900b220c40247ed91061fb241cc86b10713e6e11e813897371dfc09f4b9790461562554c7830e93210c3a44aa78e061bfc37e8b9b0bae2e5a346c54f068a0d0c03f468b8dfe1bf4345868d0d261a5c5da4aa38e061c045548aa30ade2a9a62bc61d1f351a2e37f86fd18ae2d443458b5898af1a443428b4e922f1bfc37e89170b1a3ebc62b4fd99f920dba7ebc8110fc51c3638680029fab3e2c3be4fd39f061d727e8c0030e271c5438947198e321e1a7e6c7871f730dcc7d3c7190fc9315e48b858d02761bfc37e85450a7a315c30d86b11f36131a7cac34d1f79315e48b858d02761c0c37f86fd0a8a14f41a2833f066209bc7dc855d0be217cc35886b3078a06d425782a3020a3e9c7ca8c57182e131c7e68c351f9f03bc06e805f0eb61cd643687349f4f0cc47dc813b067e09bc66789170b1a1bfc37e855d0d660a8c38185f3036a3e647d3853d06620d1408289170b1a1bfc37e855d0d621c0c2f88545098e3f362a7853d07b63f2e23a80b69f8b064c3594f99823a3e640a14fb9922e163438186ff0dfa3f147dc4f95823a091c7ca8f8e9f931f8c40887849f8f0e041c1836519c93f1648b858d0a8a14f42638fc38c4215827dfc34d1f7d3f062a7853d07b53efe22b8fbd86e610547ddc7dd10da1fd27dcc6b71f6f064c2f949178dfe1bf42c889170c2a1ac27dac3591f671f4c38387058e0a000a7d8c00f024d3e3e08e8f8e8ef71c643bd4faf8c460b0c3594413869a104a7d6cf750fe53e8e38186ff1f453d9e0018f67024d245e2a2853d122e131a58cc5dd0bae2c627afc11d1ebd3eae40887fa904f156420988271f53210c3fc4fa38356170a3bfc5590efe21b44114fa1869a10541028f718ff620443d44f5f8376050a48bc59102761bfc37e833f0662188435982a3058615847cd826f197a3e847b88fa71f46346408e87030dfa3e7c102891712361e9468b85d71ebd3e9e1238f909f4704747cc8fa29f4b05640a04fa3823a345c2bf8d110282159c7bb4fa1823a3d4c68b8d19048e3e7c102857f0f4a344438585670efe3ddc0a04f9f823a091c7c2c5591f0a08127cec3c506fd3e6e38086fd067e0cc4334866b08ee09b27ccc77f0e161e941024f97831a04d27cac1431eae1e927c9c2010f4a1c2c3bf81409f2309146244f8f848e08127c6c8270ab13e2e43587708e5f21ac3974f89887e02427c3c7010dfe11043204f85904e1e9e42187a69f07215c3864f81887e0da27bfc65516053df632a8f7b8ca62e627bcc7010dfe08bc3214f7798fa05646864f7590d61f4a7b9c7010dfa11cc3344f718a9e14f423a8f6f87be0dfa7b6c2310c853dae0928f6980063d9e3b8886b0e093d962ac83731ec7208c7b0c86d0fb91c3e3878825904a15627afc70b0efe050a7aec66904c612027adc47508413d6642b88249eaf21b43bf4f558e061bf40e685f29ea70d2c6764f51823a050a7a7c11f0401103e1a6840e9e9b153c2a583750735) (ReplayFast.packedGroup 6 0x2ac632287d308aa262c4e484410e061c0437e854b0a7a0d0c19f8b070aba2d6c3ff8ce319ee34c41c18b6d16de2d942b886690cd62ac4240826b02f92d6e4c5864a960f1f4c32287010dfe190c3098b65160e2c8e32587fe960f338c67b83831a61272611e80890072054410a87e70ffe338c64183490236003c7b544558c8a1c0c38086fd0a9e152c1a1833f13920e745ad845516da2dbc5838865047a061455885711a192c1e2a5854f073a2c8c38086ff06860cfc5bd8185047a15ac0f286430882184c5b2445588aa0e245834b658a7a152c23f86fd16462d945deccf71a4a115c69d4b5b9392152c2a7839d0c8a1c0c38086fd06860cfc5ea8cd519c20e1c5b68b6f164615c46718ab116b62192591c7030dfe1bf45b8859916d91ffe38186ff0dfa1ffc5918bba970312e46334b0b875e2fea346c7010dfe1a3256cc55f0c812a8608d8f6a9447331c69d833f06622a824e4c6450a9e152c1d2898b1392288c5bd8ad9047a2e042cc8b0a95b31bfc37e8ad1170216642ce864b15b12e0638186ff0dfa2eec32587fe96f7153c2a583a50e061c0437e8b7b1a622ee45b68b7f8aea2b02568c56b026d288e1a1833106720cfc8058185030608f42b5813906fa02ac0c4814e939315141a28343067e0ce44e48185047a41aa4e4c54f0a960e9438086ff0dfa2b445bd8599177a2dc44e48ac70ade288a5bdc54f0a960e9438086fd1a62338c5f28389165a2dba5adc23d03092cb62b88ab096532ca42cc8bb91657194c5d34b298e021bfc37e8bbd0ca62eaa591c59d15b12c2e37f86fd0e062eec2a7834506860ce404181b313362b64022859d18091ffe38186fd0ffd2c1e1c28cf495a31c0c38086fd1772271c5608b6d0aea288e0108be2932b333c7c88caa8fff16642cf8ad68fa711343ff47af8f5e21dc42f468d8c323db2322c7d313161bf437f8b810e062dec2a2834506860ce40d98ad10d1a19123a1c7230e8519164ca864501d6288a55acf630ab127067ef87928fa7048438086fd16fe1c0c5bd87d30ade15c45ad8ab5160e26540888b13025204ac58587010dfa2dfc14386ff17020b543818b7b0ae22ad42b78b5b043e1ebc38d87511646004401889c10932030a591c54f0a960e9458ec44d06d12c562c78f54962715ac7cd4b078a9e0d141a1802f01052b2612389171a8d2a86651826f1413091c04347d38ad61bfc38087d320c526f641085588fa71bf437f8b81131634c4601812112561c045bf86150c2e34dc11e86bf161607942268423050e348c3798ce1001a0d6410f87d30f5e1c1c38d87f310be1044246867c9317158c82848658e061c0437f85630c86157c2e0484b8eca21dc3a845cb8e3e212a2e3c5cb0ab6171a3f3c54f068a0d0c325812900fe00da325c343067206ca322c59b0082301222acbd917aa0e0c5f143c3909a1f9a0f2c64b0aba1912043c6fd0e062ca43808b2b03ca2c4c2b780870dfe2cb42a785451a62166458a83c3089a079422a856906cd115637f86fd165a2c743818b2903ca2c4c043854f0a8a11542cc835119c51ffe2b4836883cb1bf43ff8b1503ca00442a783450686020c432898a8fff021c2a7854510921bf43818b290e022cac4de8aa10ae20a2c04386ff165a1bcc2a78545163a124c26e867d10be1c6c3ff842f069e0ee24dec1e500221c0437f854f0a960d0c19f83a5030a0d6c1ae823d0c9521261ad83b883cb021c37e870116561c0c59486ff165a153c2a58343067e07942b88aa110922f941d281850b3616642b68ac9162a04a41ad864a90931bf43818b290e022cac0f28571154200bc4c58849162a219637e870316521bfc5968599010e15141a28339180a010c8324849810e153c2a283be87e301dc39e871d0ea6030a0f2c0870dfa1c0c59486ff165a153c2a288490b322c5443281e507e20f0a432c6fd0e062ca437f8b2d0b362b24043870116560d0c19c828b050e2a845838861825206ca0f2cbe30dfa1c045958b1d09261bfc59686f30cfa219438f878f0e062ca44248599162a166c56480870a9e15141a1833903ca0f0c0d9835d024205ac3258129154121260438d308a5b3dd43ed445587862c520f2c1e503ce2a84017898a87e3021c37e870316521bfc596835b162a166469840878ac611542c986fd0e022cac3818b290dfe2cb4379854b0a7a41c41f885290a5a1234249849916462c744de80870112282432182db0c261b242418875018a1c6c83a88471316079c30243f188aa164c37e870116561c0c59486ff165a1bcc2a783450686212450484e505b641e4364832105160a3443a8aa1137a1c6c423860507e20fd4589898b0062020a424c70308aa164c37e870116562ca4379907b0cfa217c43088670e361c74390887510921d5c83f89bd021e030c0089075131642060f383f50c0941fe37f86fd165a1bcc0438085163a2c1c26e907d85aa1b2283dc28d050e26f40428b06a0f30b6c272867d0d92217c83bc87710e941d62a783450686020a839c7790faf20443eb50718b1641b222ac58b08aa41be2b1906d8c2e1582835c0eb011541a60c9814ea0cf1ec44318878964f053c0c982128eb31c8c3ac44558e06162c2c986ff0ac617041d38b270ac21bf43808b2b0e062ca42b78b130ae22a842a7854b074a00c44de8499051a00bc4c5811100221bfc59686f30a8a)) (q (ReplayFast.packedGroup 6 0x117601585fd1a2103962a785450b7902a637e89fd0dfe1bf45828aff20c22baa041c0d518d101be6508d33048e330a015c7030dfa15141a28339005603ac5194067872200d2016c5890d6d00ae100854f0a8a0eec1df85650b261bf4380870317720d0c1988339067e00ac04a802d2016271c1468499068a020c4cb86ff17760b6c272810d0de6152c29e8b6d0d9221d438d881510be19e43268483174e116c22e8bff17be01bc29a402d8dfe1bf43818bbb05b613943808bb90022019c5ce86af005a271c24c848c805b1abc37f86fd0e062eec16d84e5021a1c045dc86f30a9e15141a1833901122c3407287670ed21c7439087b110fa00b436481210b2606cc05446af8056025438186fd0a8a14f41a2833102062a4c06880d316aa2ec426584c70d5e2722033c02b012a1bfc37e870317760b6c272870117721bcc2a2853d068a0cc4249876502062a4c0698bb10996131c341840b0d8a21e438e80668ecb1bf438087031772124c37f8bbb05b61394086854f0a8a03943b3871d100210bc1a785bd87760802246c10d051a030c42580e4885b081c1624067900210b2015c6ff0dfa1c0c5dd82db09ca1bcc015871b10ea12342c986c700ce2b5c34186ff0dfa1c0c5dd85450a7a06342de40678dfe1bf43818bbb09ca0434015871b0eca20842a7834506860104033448d8a8a153c1df848c8b7b2d542658b2c891b1bf438186ff177600ac38d86450eca1394086854f068a0d0c410804300cd0a062b6836681530efc035c7ff0c89019e03f8996805b0a1c10f402b8dfa1c0c086870117721d4401589c709320a3405f402b8dfa1c0c5bf8b0d10be1c045dc86ff067e0cc40168089173a08c411e8201092600ac140808704e2184c43285690c8100ae19f820117d20d0c198833920161bf4380870317721bcc33e8679005619344cb82710082021c56b8b2b0366185c2de8f86805b1bf4381854f068a0d0c0168997018a020a016c6fd0e021c0c5dc802d174e123440a876d0dfe2eec272810d0de602a418c8281010e029c0628a930a0e14d407e806b00ce2f2a054c85f0dfa1c0c5bf8b0d0e022ee40168ba7091a02a43e386ff17760b6c08686f3064e19e43298087014e2a4c17e82f51602064c5aa40a98e061bf40f181df15822b5c0628706805b1bf43818b7f161a1f1c37f8bbb05b604343808bb90de6153c1a28343015202ac549808705020be419380c50106265c0f181df15821c1c56b402b805600b43854b7f8dfe1c0410a81e5040211344324b718e021bf4130861f0cd51e3e426878e8e2b043c38a4b2b8dfa1c043818bb90a9614f4624848316552db638086ff087a185c32047938e361e4c0d04b65864e03043e4875390c61d4a5b1c7c9064d2cb63478bb096471c0c37e903a959b163c2f843f1821e0fc239ec75310c61cf24e4c54f0a8a08047c3898b8ac61efe2b483b88e471c8c3df47b791061eda432c54f0a8a0eea3abc81d0ead211e0558ff290430b6c07347fb8b16170a3b5c721021e1d5c061473f8496021a38fc7030e021bfc2b186410abe170a385c7030dfa1c2c2b78b7e8e171c0c37e8b2d16d91c1e1a1833f206d192e1e488128c5714d426dc75310c6205a1f6c71f0e7d0f26441876a86db15941b442018c8a1c0c38086ff0dfa1bcc2a7854b0fa618ac0f28215047a08c4432870b0ac61fec6718bc5190634c41a4800f040233dc1cd838316c62dbc5b68b7109b6124c1f68571024a1dc438387db06da192c566436d83c20b64364887510f21c6c38e8815108e200429a8601085a0f24229836c84031fec38585630aba18ac37f870103ca08c4100841d1ee611d44e447fb8e16158c31586ff0e02262a38ac0c31096039a22ac7030dfe1bf454a85991525080638585630aba156c31586ff0e020794118823d10ca08543e984550dfa338c6928cc706922084334866b089e08fc10087a90e2a1fec20a84af0d622e0469f4821998e34ec4e480c516ca113c410823f0402196454dc7a510ab21b442a4821868a4124057470b8c561bfc38081e5046208f443282150fa6115438186fd0c82157c30986150b822c8c6718a231a76272469f8c83069203140078a9b16ca3d342f88d390b06156441088230e0e1c2c3b88855024a05440a6844f047e19625b2c345209202c2591c7030dfe18ac38086410abe17044c5c1e5047a2c8c322462b9316191468887ff0c562f8c3254b0785623e12432c11b023e31c2315c6450fa611544328d110ffe18ac3258ac782e22b4254dc54f068a0d0c03f8034952f1c0437e8b648e231c4400149c9988a331c19f833104e234ec124808690cb191438086ff0dfa1bcc1a1833f139207f45d6823110ca192c3ff817d1a62328c6418159158a2b1c54d8a9709c20b4414386c920ce08724e4c9c908821f4c22a86450e061bfc2a2834506722dec0438bd50aba157c309862b0b82288c58380c520d52c1e2a5853d09062c1c4ca4bd593922dec5f18bd517cb1c0437e866a97c71c0437f823d17b315ac3214bd58c8a262c5918a2296f71c0437e833f066209b4137861316cb11f433449c98fa6153c2a5839b13912ca608e8f929563031405a49c988821f4c22a86450e021bfc2a5853d067e0cc44c589c9156215ac5d68ad10c8605c4309826f08fe2d945118087160e34cc7e38cfc960f1c0c38086fd1651) (ReplayFast.packedGroup 6 0x2bac56b419780de18940cb856080df1d0443785910b162d7c2a2853d098a152c23f813b067e0cc4690868d165a09bc82c8b2115f22dac03785fd15fd2d7e67c8cfd19ea33fc5af86d5005521be5dd8bb902761d0448b8b2b0a7a1514264854b08fe1d0437e83450672412469080eb1a3221bc5b784570daa12346324bbba0b22ee630c85608e831c0c37e854f0a7a1d025a9cb5304092ede7b087a4976b2be41518f9897631c0437e866b0cd208fc2278b5a9757117c1b94ba986860cfc096817c974f153c2a5835f07352e8e30f8f5d0cd52e260778b88972b1bfc37e8fae96371c0437e8b1b1ef6021a58dc64f0caa2c6a5afccf90bfa33da5aec34b0e021bf47be8372955b1c0c5568b5f0aea15c45ae4b5f8e061c045ca857316bd216642188589717046c7d84871908621c25c4c4b9150d2ce638187010dfe1bf459c8b8517162e1c5c48ab70ae21a2469b4b4196822e2a5b7cb6f1a812e7e02a805712f12ab6381870115592dfe67f8b7f1a8d2e6e5cd8caa95932b246684ad38e061bfc5c28b890b362b4a5ceccf51a66115c6914b819702345a5a4c5450a7a13245a44b9b9922115c64e4b838ae234c25c0c3cd19d92dfe22b8d2e96df33e422b8d2696db047c102436f86960dba3b8c1270ab2416c3b84b2d9a0e12e46304b25965a30aa57ccaf915d61bfc0438af90d122c925b5c7030dfe00ac5d7868916952d6e1a58fcd1ea12d2637f86fd17122e2c3438b82968f0d2c7ec8f5090df1bfc37e886f15d62d243438b4696b3215c4204b579eae1f52586c5990c8901ae68c8d110daa01aa437c6ff0dfa2c345a2470f8d361c3c4374b55823e3e125a9cfb90f55050e0a1871380061c4c3c24b07823e2c1a590c331067e09bc37f8d45194e35046658d27023a091c22b808716421a243438fa0967f1a247cc4b2b86620cfc1378cf919fe33f46488b2b19712cf62ac80030e2620a2562cac5167e33f2562cb3d15892bc62eb8b9495bf1c0c37e8adf15e12d460da8fa696832c5c3288b86967f33c422d8c36967b115c22f8c3c9577097c05b4995957630c44ca824919112cc638587030e022c043448aa316a615d45984b018e061c0437f8b00958b34ac22c8c488e171c0437e802b0e162b142b98b6e965b0cc419f826f184a304c6148c1716571b545044abd8e021bf40158ba90ae22af257dc9930e061bf459e85d716812bde1a5837315eb000c3ee886d0e112aee4ca8247049630d255cc77f02812ab655c8abb0ade2ab2562c7010dfa1c2c56245e38daa178a519c7010dfa28ca576c7030e022bdc57a856f15d92b7e5c585d7170928ce5198afb0ca2193c56f4afb8dfa1c0451980870ca62bea41fc86d107d2c8e19f833104de01bc0434b119a561efc6724b0d97461a245d2482b90561562582cbad18f92c065db8abf0aea2daa57fcca31a76091c6634af98dfe021c587868716212bae34a868f04012ba65608b930d122e4256bc9930dfa2a9c3448b9295831bfc37e8b3b16821a1c59f4aab8dfa080457f868f15d527ee2ea8afc8107020c4c9c5dd0bb200aa041c7030152175457489fb0d2a020a4c3c9871326015c4bb4a95823a2e6a549c6d51a3129fe02980551499292638186fd150629fc2eb8a48931f291c4c7473781de017c0018f830e6d18e631386390ac128de0f9807e946b144c3784a3395c63dfc57c4a318196023a1d0c40903f602021cfc39f0a920e82511c2ef0da128761ff84e90aa5180e37d860293fb101c03f49ef85b61b1a4f4c56506c9272629b853b077d192e29a864b01f9271e2df836c81cf044402184e301cd266e08682d70082039a06cc0031fa603624ccc6170882107a4cbc28d0932136e29a84db017d260e30d86b28f0f1e1c0a0487586c60d9c2b283be805b1c74016484b8b16159c7d14821851605aa3b2c61d1ee51d062c783db0be11c7e1a28545067203aa38dc81d0e811bce0f383f500e517fe3098668840308043b285ff0ab6157438d45ff840221943b280e50dfe1bf401587010de6152c2a2853d069e1efc2268b9f0e3e190430a8613098a11fc5da8bab081a2ef45e18d230bfe40923ffc44d06cd1d96100854f0a8a1d9422683ba8ecb1d9438086ff0dfa0d142a785450a7a0d0c19c83310c82185c0c68189098e03ac03f8105091a2c144cd8a9500a2302a3d8c4e510421ec436447fb88ea02c23e3c39106c91efe2b48b6c8f6321f43b4c81d0ed11db630985608e37153c2a2871b0f7e15823b3c5690ac112362468a31143a035c4f4448d891a29bc0698b508ecb0d0c19c856b0ac606ca390c6171eb500b637f86fd00591c7637f86fd0a8a14f426584c70b121884359471b8e061bfc38e40e581ca1c6a38ec5630b851c6e2a785450b7a0efc10045bd8e061bfc2b187fa88ab3f8430240e5868a41242a7834300fe151419c80eb00561c0437e833f031a039422a81b316b6158c1dd8b6d02fa1abc686871b0b7a28d42b889ee8e3700ac38086fd133215c44c146af872200da2dec5450a7a131c1a290490dfa34342de848d17da302c0318bcc8b7b00ac38086fd16ae15c4555448d81aa034454844558a9e15145d681ab16f60efc32284551446184c5f244558a8a0ce41a280eb00561bfc37e859918c2115451b80d116b1039629e854f03122c8c1ef8343067e0dec0a580e5072206140d58d0d1a2e))) (q (q (ReplayFast.packedGroup 6 0x1bec30240c3821e030a05fc10f017d030608780c08d8b1bdc36246c98dee1b22360c6f70d811b1e37b86c68c031bec30047978fa21e5a3e1c81d0fe11dbe40e876e80071f0c00147ab8f861eaa3b1c7c30ec51d363e1874c8e5b1f0c396476190221d823a5c8110e951cce40887328e57204439547ef909a1fba3cfc84d0f3d201e43188069003218c40047bb90c61eea40bc877102d203643b880c8fd321dc3f447c190ee1f022c2c8830b09202e441880a8ebf210c3af482990ae20ea398c8570e61207e436882e8e4f21b4393481990d620b22c2c8350b09205e41b85848ab320a42ac4535903e14d240ac8190a69204e40b85348f9b205429a47cb902614d2193c7cd064d1c5e3e5832680071c5c00147098e12000a208c34d082110561a6841481f7042c07d4075822201d2101c11f0405050608e8140827b047409e413f823a04fa1b9c34b06e503f608580fc946b1bf451a4aa78e02405a511c6ff144528de08c8a3693fb04644fe46f382221bca524c6fb2101260e251903c9277045482649178226412a420c3ff208101f608c807c80f7046403d40818232020203fc11900fd03ae08a80ea8207044c081460f8e06183a306c7030c19182e381860a8c131c0c30446f18dfa1bc2340c7010d0104060898100820b044c08246ef8dfa1bba376c6fd0dd91bae37e86ea8dd31bf437446d18dfe1b421d0c1190741208e17590268f930c9c3e4878d90c61e323e7c3270a6a40bc3e747c58f8a0c9a3f1c3270fa21f3a3eec11d1f490f8e2ac8f5910810f761f1853b07b91e662bf8d108d0b151429e86848d171a2c6904741887e29c22f1c5830bc508161a582048d1b220c3cc43e19ec21dca1a2c6830e1e3262102c11d0f0d041e08f823f040901be676806f0e821c0437e834b0fc6208c30e8669089e041c2be891716e23262083c8230fc61c0437e861d0cd2113c335823f06961d040838b9513060a8c55383730fba21b43d28b6d1979041e41187e30c3a041c34687010dfa24ec334410790461f8c38086fd0c3a19a423b806f0e820d142a7853d06860cc45b88ca718620f840e98c13020e0f3452480ef18a9208e3f1806f0e021bfc37e854b0a7a2aac41185910c36260c358866b0cd20a8c257823f089e12041358c89193a2a8e08f8fa090471f8c555868d104624ee2278d210b061d041a58917954e2a8c65e48238fc6245c34687410dfa1c04337826b0a7a153c1f08aab0a8a1314553882305461a2c6978c4d08b22b0456f49178fc62aac03783390662245c6574823847e0d2c4118d2f19a2313408f845916a5208e11f834b0b062d541a586ff0dfa32fc61a84591f7a0dcc3ee886d1046156449d868712792aae38086fd0a9614f45d1486f879a3efa3f1c7e300de1d0437f86fd0a9e152c29e83d919321a3455b8aa71a42164431085610d621acc68c886f090e105c83480ab068a0ce4826808c90df151429e8a71174e343455587030e022ab4437814515be2bb43278af0956f34643f1854f0e8214f41ec806f19321a345538ac50dfa164437f8545098e1ac42ae86b70a9611fc5558ab708ae341a55bc7030e021bfc5c38adf170a05140c38ab715a6170c5c14ac58a9614f423f87030e02351c69b8b7f15562e1c56f8b850ae2051455b4ac1828a2ce255ec59117292aae58d87010dfa2d02437c7010dfa00ac5cc856f16c11f8e34187410a9e151429e83d90fc62a9c265868a8fc71f8c4374aa3823e3d923f1c06f0fc614f464c86830a9615143128aa30426097c2438684954718942a585450a7a132c210848704be41a23f1c7e31581245e1628aaa8fc71a343f1854b0a7a11fc1a28917158a097c82480b6922f151429e8683098a1bf468c8b2d0daa2e923f1c54b0a7a11fc0378343067e32846558b9b0daa2af45d6817c80df01bc387c9171a411a162658420832f160c36a870e80df33b409d819700de315c82c8aaa88bb15cc551406f8a9601bc2ae87010dfa065c334853d0cd6098c240844f047e1d043f18f530a9e0f64341811d0a8a132c20f8ba70d0a2e0461289931f4d065e22e81968fc7160c68b445d9ea6153c3a0853d07b21a0c037855d0a8a132c22e841f08422e9c2278aa70d0b157409d811d06e61f8c40887851a1a2ab40a88ba9028208fc107445d8e821514341853d09962cb4553854b0a7a11fc7a9854f0e820f6434186ff0dfa2d245c98b9116de2e743428ae880df2b5c03785911a4101be56b806f08ba260c6904ae98e061c0437e8b93171e2e342b885d71529260e37f86fd1305117622e905895af1174037813b18ae2b064378aab8a8a14f434184c50a9e1d041ec868b154f2e04610468b95822bac345486f8d060ce419882c488bb01bc30f85610b2234843a0806f0c3e15842c585910d1a33b429e854f07b2152c38086fd0c3e19a43358263090204ec37f8343067e190c3df8bad040e0e6c0be8d0d08ba1c2c2ea8b3088bb151429e84cb0e062ec4553845d0bae1a1c5c6468d8e82345a345c6ff0dfa2ba2037c06f032f245c6908545122e14f4265874102762cac1a59059023a1a2c2ac882310da1f743a0813b06620cfc13790590a8a245c29e84cb15f2153c1ec8b2b164a34645c08b5c80df245c03786250ac2065c109823f1a423d4c2be811d16a2151448b853d0996153c3a083d91a2e346436a8aab15f6) (ReplayFast.packedGroup 6 0xe0438086ff160215cc2b78ac2909705c409a4277801e09da072c84b00de153c29e8343067e05f40c28b1501c92c662a2853d082e131238ec719106516f62b18560805b00b42de871d1a412c0e11f8215041d1c762c4854f0a8a0eec38e402d8b7a348401685890e061bfc2b285c3030e020a57ec15118e12bbe2c3856095c70d343df8d068b7b16f4041858b03121c0c37f854f0a8a171c2e1835d077516f62b1868301061bfc37e85450a7a162c2de8561030e185c2628aef15d62b8a577c6ff0dfa2cbc5b4868916cd2b962c58a3295c72cd43438b3295c3046c0078a9295bb3dd41ab4adb9eaa1802564c0ef00bd2a661aa9073024d1c7604187030dfe1bf42e385c1030e1574359469b8f522db2345c8710d3502a60dd813e8107351468b87030dfe02a42c585610aca153c2a283bb0b8e351437e853d0672063407586b30e3a0f7c041868a952741741ab4a338ace15824cad0770f991c1e08f855881cb0e4443240a980de18643838b7b0c2618540548f691a8a039451987030a9e14f41ef8b188e0f3da47b5806f0e0e2654072470780de052c38186ff0aba157c2e185c11a8a1c043834a5b823a2092383c7071413153c29e8864815301bc6a2854f0a7a02a4432c3df06f502a6432806f0152052c1a1833f07223d724cac6150c2633a436a8ce48153184c38086fd01522c0c0158f6b00de0d0c19f899519ca282469949958e021bf40548b0300563dac0378343067e265430c8b23141315c42b78a9919122bba4cac619191a0cfc198826f141232c2054c3451a423da4054861f152502a60378b7b1ed201bc38187010dfe2654564844f08fa11d452d8ae315c22b942ea80a915ba0dd46958ada959301bc6a2854f0a7a3dba52dcf6900de11f4519ca93159232ba054cf6901520d3438185450a7a1b543438ccf023e131420a8a3315f926567b58f690c262652519cfab0b9d265637f854b0a7a26545728a5b0daa28cc67487bf0905296e4ca8d47199e2cfc65549bb9376026452d4d2b8ade34da4fdc7d706a9264e0078122815334ac36a8d2e81071c0c4c9808313f602a27b5c34f10cb157437f87030abe21942e045cf8b9e15627b4cd451a2d3d9623e866e8e0f21040f283910e0d3d8e3b98f5702813d7642581849eb31c4c0a04f558b9622227a9c17102953d363a980c28ed71dac1934ced9a1a33b41c18cdc9c7b14b41b74d458e061bf42c385f29a83161c2f84d3f85b6139469dc87d0d9134e62f786f09a630a543404d2780fe01f40fb80389a4b03ac173808e9a4713cc170c2e101d533fe27384ca99fb188c7fd4cf98622041267bcaf506dd33d60f6808099e319cc32b4ce39f561052670c1b515a5335622b837298830a3c1384c3f988230fc1a34cd18d8a41dc81c4ccb88b61042663c23f0299330e1238140997f092c0a04cb988461072653c3fb207d328e1248b6c98cb0b940f4834697ff085464e4bfd97fe2ff41a34c6398ca318c1a34ca1848e04f264ec2471e9d3246200903e99130e440c142b98c46089c15c4c8383ea1832638c215026d31a6123814102a22f32633c8590f052f365e6813698af03140474c558bf615e25d8c45b1761313622b837098930fec1bd4c45a03e1b7261ec22f041d30de2b6861103f207d409a46a78d4e192261ac4110702113c1be4c31889e0dca371c2910dc609c2615c7a70e2130a6310841f083a118c5f64c2587aa1ada60bcf690245304e35c86b3061e28d213bc35520e6048a139c277065609ca605c1b51ea130160b18140980710ec20f4bfb8ad23e025f6c4c10986154a5f4c43d08392f96310842097c70e041bd4bdf9f660d525eacfd706e52f3610a8f4e979700243864bc5842a07925e1c58d0ecd2ef62fe85789777108c2094bb1849602925d4c39106cd2e9e14687ce8d6f0e341bd46b58d6e157c35a4ad782ae2b5a5d2c3f706c92e8e0038fd0973b092c7a84b9b8ede0c9a3f7c7ef10292ad655a83709733031401c4b9587022e4e21183669723195c2ba8140971f08fc1094b8d87060dc25c3c38706e12b1e11e8ac6970b05c4098485790ae156211ccac702e208e40a5814d06160d1a5c1c37117033eec2084b7f81461d243884b6f80123f425b0cfd116bf1ea47a74b5d8846104215cc2b904212d4e148827096a318542c686bb0d721b8c3668346969308dc09c4b418d3a158259cc55d02712cae0b78270964b07240b6814a9643018c0264b1b842a080a57fc38106e12bee10a864695e30e141b84aed88ae116c71e4ae987f607e481f4adf82ca2b5e003812295a708fc0a74ac5889e3e72560c4111ee23d3a55bc381078a0dea556c1b50bf617d2555c063000a1c34398804c93df188c12f8212932f002c09147678c2a1d9a441cb9710aa195a43bc58d108521b6062808c90d7206c44548638ada0da242bcfab082121363848f6106e1210e30a8fdc907708fc41a48378c02172c40a48358cb2105436984af0d751dc608d8770810712bc041482f821e265a3d8c10d0f6120b60868fe6903b1bdc4f748118df241f23f8c29720051f46148902c86b30d241ac467d8df219f233dc6f90cf51b6e37a86da8dbb1bd436e46d98dea1b621abc34906ad0d561a483548cf31be433c46c38dee1b0a091c11b02450dc61a58370824f046c09341258236049203bc11100ed01ce08880728c0b)) (q (ReplayFast.packedGroup 6 0xcc41008cdd0f7e16940c7802d1a22220c0438343067e2dc430c8bad1a320614072814c8663047c08d8b05197908061008c7d010e0cc40048ac717b90cc61008c7d175a32f408f8349031e00b46888d0d00d600ac44185590fae2c2c1aa42018692063c686806b005600b468888830e021bfc08d800f040215643eb857506ae167c2118bc50ee10806007811b005a0d240c78d171a2234342fe806b0056220c54986ff0e0201ac21186410c2e18543858d20831f2c5404340e59a0e3e343d3806b047e021c38086ff0c82190c211821510ae3d3c22d82011979021e64c870f01ca32f40378c99067e0cc40c787651a3209bc1238086831f3084072818f0e061bf419c858f077217ca19cc06f184203940c78cbd1932153c29e833f0662345c1ef81bb06fe0ce423e826e877301bc65e8c99036a0ce411f8f990562318219cc5450d0614f426283391a32091c5da43398e021bf47b2418f997a1a0c64c87030dfa151429e833f066230ec1368245010e131457c82a316da1e947ab8f5f1a2e163c60585f2810f021c0168d110b0201bc08e87030dfe1bf43b28d190daa345c2c785f3036a3d447cc8f570d1224645cb40e580de3264035854f0a7a0cfc1988abd1a4203943b286251a3215842c78d1707be1b548298c3b04ea1cfa072c0e50772341c1a68545157a14f42628d210dfe1bf4198810518c22cb40c7871f091a1174344833888bb2d3c0688a2e87732af46908d07069a0a8c5968339957a3484037811d00d618642b08a970b1e34640cb8d16831f00b468887030dfe153c2a28a8b151e16641df8a7681cb151455e853d098a3484610802d1a2201ac38186ff0662040c61d80e518c22cb40778a8b151e166c0c78a4481cb151455e853d098a348437f86fd18c22cb40778a91151e1a24533406b8e061bf42ad855d00d617c42f983c5036a0ce468c83b9152e308461d80e51fda2b2463040e580d62c5464c811d0dfa1bfc2ad855d01ca1acc69083391a320ee43b28d07069a00b4688858110490ee62ad87030dfa01ac7e085f0867301ac58a806b0dfa156c38186ff0aba03943598d210c9a00b468885810be606d419f83311932047419c8cbd04de091c0438f511eae2e5c48c868912210ce664c806b0dfa156c381811d0dfe157407286b31a4200b468885810be606d419c8d07069a20ac38c8b8f1ea10ce637e855b00de0cc437f855d01ca1acc326833f1ef209d423a86848403097c61d40e58dfa156c3818fb700d715ac07283b900de117419c876504022af4035420180de0ce42a7853d01ca08041a1833f02fa11741ef837f0eca0ee42ae855b0dfe1bf42ff814f03261acc035cd17005a01ac690433981ca0cfc1008343030a00c40be833916e201bc2a7854b0a7a0cc41ef810506fe120c2f1c25f015d0ce6072833f04020d0c0c2806f08ba00c40be855d0ab61c0437f86fd0a9e152c2a2853d06720cc41ef84c7020a0dfc35882c50332051433580af0905117619c8343005a06ca1dcc02d0a9e15141ae83b8840315a468b845d1a1a17f466e83490ad631f408d820100de00b43cc854f0a7a20944de8b59103217840da88651a1a0e042bc814b1eee32622bac00f06a9080668b83c500de11742b5802d0e061bfc2a7854518fa15d410085d5157e0dec2f183b919ba2c2c5bc45e3872234340b28bdc8aeb15a422e8d17005a153c2a283b90aea175458645759a2e15ac63e8cdd001e0d242a78545005a0ee408d83c508ba1e6438187011a1a178c2cf8ab316ee15d482f45e399ba15ac63e806f005a345c3cc800f0692046c38086ff137a1dc47ba821503ca108c5f1835687c70f8c2f14b199f1a2c463d38f4e95d7165c1ac4ae386ae41cc4c94ad5884607923adc0ef01ba1d6c0524acf823a1dfc7af4ac394ca294c04d89aa94131a1c537495188821072041c62517d100ae037802b1a42020c1c08a08910715fc68b47e78c424012322c249110517fe19f83310eca11d413845a586922b8c66e440f877e1f1a1a2c1710071020e58a834480570e0401687030a9e151429e8683010600ac22e85810b4a1a1c32287e7081e0ee42658b72881f0d9c4a88ae30e0624fc7c68fa908460d3c3df85ff089e103c68345ff80561c0c38086fd1742193c2ff84131621254634185450a7a1efc26247e7805a1c0c380854f0a8a0efc5bb46458b4a11742cf808300561a1c34187030a8a14f419c833109962dac56a82c5031f063c5dc45a581061a0c38186ff0a8a14f42d286448e171c0c37f85450d0614f4322c4c5165a2eba2d2d06d0702163c072445d805a3442072ca0900dd020e2b78381005a1c0437f854f0a8a34440418ced19ba0ee41c48bdd06fa03945858b7c81cb00b468886830e021bfc2cd8599159e19143438b7516321f9c0f24083805a34442b783810a9e1514072859901060efc32240e5805a34442fe8d170b0215bc34183810e021bfc2a2853d12a62544561882b137a1eac41c87bf098a2ecc5758365074e16940cd80e502722eb410a8203197903961a1833f162a05f2041c02d1a22160434187010a8a14f43438ae30f7e341c26289411f1a3ea45dd8366805b1c0c37f854f0a8a020c01683811a1a162c5978d210ac617042e18187077603943858ac316621a2422e4b2f8b16020c37f86fd0c2a3f12591c00f06b12c060ac813e9587) (q (ReplayFast.packedGroup 6 0x37d62c486150d961ae26afc56d1f01351e06a82029a8b0e441be4d398846024269bc5210dd934ce2af855b0c820a6c3244b31860604e45988ad096b315fc4de45e1904a2d642f04827869a209a4cbc19f132d2c7e37085f0951307342fa49c58226045c58f8a89012e2712697c45b154534ae7e4836e9a433f5409147fb8226045c3fd4a99801e2a6268cc0bf0ea62d8a68bc2db0d89344630c820e9a1b01446064c2b98562db256ecadd0fb5341e211809299db0e241c18bd699d30a5c147814c831f139c287818e99cb12e420a4cdd806600e42038a3692c725e404b896299a300e4019849d080e154a667c3cd07060dba39ec1e707ea180a244c28d0932030439e8074890b122429c8484997b127423f4cb180a20bf407e4caf852207ac0a2818299570a3433c4c998a42040a646c3491e0502b631280ad042632267f88307020a11c464440ad8c4a0c340568105191314542104c7d8972104a638c4a309360df2632c4cd09961444236837e836314dc2a183de835f06c40d7834698c310447d6835698930c3c28c86670de130ee1bf85f50bee16343c34c29918a312430746118c22312481f4c2183de2a74462837a938f271c0f24bdd8e4a009a58ac265029d230622c84109163101c04048a587f618221a2c34511330a4c0a6410d821a2c5408f88a503563bba1a2c03313fa0d12086c8c11162071457181cb162a04340e685930c162f741a381891131302e7fe834697db0e941be418b8ab6062c0994bdd8352164c09a81310ada0ba41de88fc821b230445881cb038a2c54571816f028a04341a34bc59c3a2c1677883cd1dc5240e18a8521020922c64608b1515c6047c7a988a50352069c0d5890300f6052c0a7816f068e0c34132830f1342182c5e28bdd160a39e46af8e7b1bfe22c473b4bdd823e393c6fa8d5b1ca222c47264b05823e38745828d789163018c2fe88b0979b108c0474bc5823e3732481c1911149233e27586d0914b2c4c58a4899962a23040b782330261224644c88d5119e224244cc9031132015c452490380a2233c4814bbd83960d1a5ddc1ab0ace17125dcc56b0ed924c61c1835492171a2434a89449213242c5dc89090bba24c25dcc5d70baa240a4a6c5130d5a1bb2485c933129a17644854bb5895212941404bb386262dea5d7c6150d752eb628e8ba1861e1bb2549c5f1129717e40f7903e8dfb143c37e49298bfa168a493c51b19f1233e02a8053119d24764ca86c49227018401b490d82720a5c09a4179846605e409b48ff87120d5247cc49b090d043658a81a9021a2d22465c063004d2316202860e878305c444b410d962a15b42b38335023e06a44608a45029e05341e0860b025a064c1de807b1dde23fc163811f0219230608f811d1d8122862778552912f04d417281368f7f11f405a47938ace162c0d4833502720ba454943c182e205321dec3c10a860ef2086c793021a22c44658dcc8f27047c47c88c1112e010c6e6410d8df6046c2ce81e1118a2284489891d121a043402087930f7d23fe17788fd09ee0f0247ec8fd124e23e42cd892891fb23f42ce859911fd23f647e859f12952df63dd8b6296f7147469c4b79853a02ba5bbca970af52dd6211864688df11bc2104b738a22145c2104b71883a33fc2104b6b838a2da60fc814a8f93046c08e801b05121f240b34b678b1e17e25a8c3fb07b52cfe2048b3783f601fa37ec49d0df92cd62b18b338b16158232ecd310cba16f2598c29105bd02b618680ad0a36040a597c51502092cb6186851f07ba0f7c08183f9015a0df258ac11b023e3a8a586c58f039a2c34522830d02092c3628f85210bf10b7e0f882df068d232e465804111f92c2e1ba83da95f3046408b8af88bc7044c08b85e295f305c40194ae395c62ba457c4b0581de018c4484af9823e32ea574c115022e3fda571c11b18f12afe16184c8957b11647ca4ab9822a045c04649c38232044c08b89c312c6014c4d64ab38c4a1072035c34b00d52a761fd85e903de183a54bcfd710612a4e2e485c3080310043074a45839a053a2abc5570aaa00143844a418aca10fc1b48367083a107c1cc850f0df928e62028608943b146c08049b3814a0dcc3a687e4934b1b8433449a18be617e4574814a9233188c10846539eae3d841b88653028124460078ae29107188c1074865823a09147ac449f893e1a02298c5290a5e14c434482f719a11fc623b861d08391efe178827b20711e6681481a48f0f146418786670dd91dc617685bf0da11c760b1857b0e3a05023b2c49d095602d239fc47d06fd1c7e28d89168e1f18a417485610b1a1b42385c4e909de107a015c02b18c908e601582388e0700ac5a84701805630a237fc02b17d91bf60158a1c8d0b00ac81a45ff80561fc22d2c02b208d154e0158552868f00ac1a3454f88ba2a3a2a5c0d314351516007835720e6049229ec151026d131618086dc881f1d2404f43b9972e207c5de434393be025c4d2433f93a602644d0433991021b72198ca2114ee034459b4201939a291406a8a40831f105c26340e58c364012043c11d157101be0b1813e80d7047422f824b0f0d00b651c8a9d013226ca015c06f00d600b42a785450402337420785a5031e345c686806b005600b46888883010e2f7419880e5197a3e344de87a710322ef40a88165029a31f411f8bcc81cb) (ReplayFast.packedGroup 6 0xb3408486f505ee201a31ac1130382034408c897b135e11840848115135618d418c827f051a0a1452c8a8d14a23dbc54583f50cc21234619864d0cc62a1c28286db1116206c3188f6c9867153419e86808cc3153419e86610d0118d60e080d10226118408a863505e60bc417b8a4d14b212340a2886b158617b46198c458a7e0cf419786ed04de188c35c4c338dc23472561c53f065e2b0a435c145067a0cdc2a383410da21a7c4354ac38de21bbc30d84b6910f15441a085e70c1918d60e080d10232044c4bd86351007079c443463583820344089863514a226bc08c897b021226ac1668b630ea60c9c51687690fc6200c43f88db15c62b0c31e8a8509be2d1231ac109038203444d582cd16c61d4c4d7863501852d1606180e7085e004c5ef4ac383820b34068846102263db4517c6c5151d28b600e80c29357044c37d88879ede2a2a31ac113038203442a883410c6a1bec81f8a8a8c6b070408980d1135e04644bd801d14ea08541668109022a15442a383270ed2039c198863510922a1231ac115022e341a0e0c115022e18d451781c110c318c43178092900f006c0f1876a8383151c19b81150c6a28bc368811313c20bd44d78551068228b481f8a2b100e1a7c0e082cb05920a944f98a0110c227b42b88cc1045e06ca430c337068221820e0c115023225b41fa81e709320a3437c811313c214fc084832f0fc61f1419388690d1a1c6c33e8cab0ade15c43268a1f13da1bc44d581c100a2014c4fc8b7b144907062e68113022a27840848b9b0382281c44389f89357045408c896d022627842a685510a16141c07b8a25145201d41ba80110745221e19e8341028a21ae421817c900f045431a8a2f0a8e0cdc402c6d10cf718542c886ba8c6b044c08a89e105ea26bc1678635145a1af41468499100a1ad437b8115023225b429f81090aa20d04197903f1456079c1fa87e3064e21a43ab88070cf63f8c32685cd0de1201e43f84610d8604541a08551207e28ac2b78a1f023225b41fa8499051a1bdc08989e10212166419888070a6a202607980be900f04542a8854709ba212451348058dee045408c896d02262784230853f021215441a0832f1a7a2014376848d0a1a201c81f8a2b03ce17f46224807822a1bdc08c896d0212201c51581e70fc621a433e4807822604544f0850d0aa20d0430685cd0dba221c815867c900b193437b8115023225b40848551068240fc7be8a2a8c6b0b3c37b86bd022604544f082f5023225b44d784610a9a0cf40848551068218d435a848d1a7a40fc3408d35145619342fe81e70db2221444690770fc61b1414284dd14021afe31b8a268cb7046408b80348c6b1af429f832f0c6a1bc4376858d0c2a1ae231ac6bd022604544f089af08c2045c32d86610cbe281c0598097189612de2c886b888c314fc0898115065e045c341886b0dda1bbc7bc865b0cc2197c0598461096e0ac44d786bf01a228a4503809d0c691afe089811701662964543809b0c6b30cc106858f0c6912de08981170a8e0cdc34186d10232042408a85510682299c4c68b4f142a26fc5a28b0f0dee139416d848f0a0e09fc17c903f1696079c1fa87ce88c31a0c29f832f0dda19343778547066e1b440898109022e12cc25c84b71f06268c2a586f70d7e034c4d58ac314ca123c409880708c11afe37b8113022e02cc08c8109022a27544b58a031426025c13f82f9091e11846218809100a1afc3ac87c50f9601c40604f83822604547c24f7990d6151c19b86830da2044c08a8f791f063e1606b80d50d1e279a7c1c6830a7e0cbc376864d0dde046408a8a191f0626ac069896b07ea0fa450b85e5141d3e0e4d18499051a151c19b86830da2152c37b84b709663dfe0848f7e9f030464089897303ce29a250cc113022a29ac0698a188a97044c08a854a93570464089897307ea0fa453485e514c1268e0898115022e268c06989aa9eff206c43386789ef31a0c29f832f10d61bb43268547066e1b4408c8113021215441a08117207e3e047bf8a67131a2d3c4df8b4d16961bdc16d828d0932079c7bc87590fc603c405f4f7f8232044c08482a9055e26bc0688a8d151e25ec7bf8a8a9f0304640848115022e28545178a2d12da269c51582a9055e3dfe37b828d09323df60f38f7b8fc63de643486789ee728b40688a8c9edb03442728a8e935f044c08a8117135e03444d3486b8a8e0cdc34186d10232044c08a8551068212347b48f65131a3db443581e71eed21ae08a8a150a8e0cdc34186d1169e139416d811314ce143418086f5021215441a0886b0fc622347f4864d1ee63dde81f8b4a9ee7042408b89bf023226342a6833d07ea1f3c24c8681169921ae0898a670a1a0c0408b89bf0232263437a854d067a042413f828d050a2c3c5a68b091ede2d2c1fa86810c6e19343318b431fd22d14245886a9edf15441a0903e9edb151c19b86830da2044c08a848d1ed23d9429f8551068217343068b4b0baa0f7c59d4f6b80ea0fb438b4b9b812e09fc5cd80fc9ed3044c08a86950d12153a7b2c113022a1a1c2a5c54b14d93d7629f855107bd18d631a85609eab0a3c13a4e7b9cee1f941b74e79856e08425f6ce5117d92ad61a583831569111e2c785f48887110c22385529cef04740014e5186fa0fe41bf4e4f81de027a2dec6130b7937fe30d85890d75))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc4ed85ef139e0bcc2e68117133a13f44ef865f13ca0a34292811912ce3dbc4f183f503ce1bec2a681090aa23f8c193856f0eae275c1ba83a30022030a078c119022615441a080f112e617b47b781c1134604f450c84990212044c08a80f113aa136422e8497091a140440d884f10fa222c29a828d023225cc469846115c60cdc2a38a690c96004c7e8873d0c6a173429786dd0da20c5c362854a8e7b173c39e46358226046407889730382268c08a89d5027a2864146849908ba13640848497091a140429a864b002629a440d88d308c22b8c19b85470c6a1b445d7857d167918d62a586b51a7e17f46a144978382268c09e8a1909320a3422e8113022a03c44ea84d90a7e042419786351036219c24b86f10c9a19e224bc11301e2125c53085cd08ba07044d1813d1432126408a89d509b2042431a85350eb21f2c3f6828d023225cc2a68551145a192c52e801107460dac1e844978b9a11740e089a3027a286424c8113022a03c44ea84d9021218d429a87591036213c146811912e6234c571854d0a7e0cf42a88341065e125c2f585ef14d23e043018a2d0ae2297451d864b0022004c0c283a503063f442b6814f0f52158411f866516da1bb43118cba8c971d640614635838204f450c811301e2118427e84b509fe2994530849714d218d42f588051a3a1b84325480582260dd452e856f1a15192e2a6853f08fe188435c8639083d18d629f832f07b31bc429f855107b211cc68144978aa20d042f2860c827b117408980f10382045431a8497027a13f42808a650cbe123222ec11301e215441a086fb08b9125e08980f1022a27540e089a30a9a0cf424a848f092e298c5328a5d0cbe12347b78f810c961a0431b86630c5e293c529854b05aa0a1417d882c8c97044c08c8973022a27542a885470086212452f4635822604644b98551068217b61fa845c827b0704089811501e2275426c810910361f3429a887d1fca40843ac813c88bb40fc534413d8382044c08a80f113aa13644d18461022604644b9811513aa234c5718d1714da18bc3188a63149e0a141698a2d168903c609e8547066e201407881150382034c7b78a17027a118435a8d3d1a8617f469a40f1823204540e080d312d63dbc50b83f5022604f424686f501e2140c4d1846102120cdc2a385cd0dba222c29786d10a96135c40d849908ba2862297c58d175d117644290771116042408a84d70d8a206c16a849513fe18dc508413d822a07040698551068204f481f8a16827b03c408a81c101a6268c230854d067a044c08b813d0a5e117450c86610cbe280c059809718961b84340445d8b9a046408a80d312d627dc02883f503ce1bec461850313462b8c084849908ba206c3e585350f42213c1e487430386180c65880750ae2025c0a080130e25117608a83370a8e135c50d845d0da114be0e080d3022a14fc197852e827b03c40e080d30a7e0454197813d0a5f1bc4377864d0a5e28642f684d71436117634f845c8bdb07044d18499051a046408a80d312d60fd437d85031efd14be197811501a6268c19e8113066e0d0408b86610cbe280c05980971886311c2fe8c3e827b046408a80d312d60fd437d8503134604242e685ed0bde283c029845d027a2864330865f1406284c04b848f0c9504f624c813c88bb045426b84d3143618e4508413d823204544b583f503ce1bec2a681090aa2206c3e58535109e1fb43a1860307a601d42b7836b00220e8c50540f1823204540e080d312d6230c4d1846115c6044c18d830101ea03c417e82f9091a27dc50188870cc2285c50c83f50912006c0098fd113d61e144358145027a2b0c65685ed0dc231120e0c1c10aa20d0422e8f76898b1434262445d822e07044df852f169a12641468635022a285408c898d0226299c08483370a8e079c1fa880908ba1b4430a891d01f20b4c5848a8d8c76401248ec117137e04644c6811314ce03d407882fd05f212245738b0f0022006c6578aa481f303e41fa81e70f9e0c9c071871b0eae1bcc07780be81f3079c07c480983ce126414682db101203e607c80f31a3120be3ab80be90130b6c27283f503ce126414687cf01e220ba297c6350382045c4df8115023226340898a6708c22024297827f050a2c3c5848f6f0cc22d2c24683f50a1a045c4df8115142a044c53381090c6e18c45a1845d09be125448e4635838215441a086fb1eed14be0e08a2f101214bc08c898d08c23dbc31a83f5169528be0898a67022a0c0417c848d0cc22c3a404c115038228540898a6705a60b6c584863108b918d608b89bf022a28540898a6702120c9c81c875720ee18d45a184df092a20243e748038eae125c51646358c5e117427286c48a5f04644c681e71ede2d2a0e0c4610232044c08489af03820344166897b0c6a14bc294849509322a145468807104226ac40187e29357044c142863714a12086089887f0c5e28ba32fc54d067a197c34048078226045417882f714b21984246463582260704068811912f60b344d78109022a18d451f801b03c60a244d5848d17822a2c37d83f5100e0bc452c8661151a15c41f8828903c6006c0898115066e0d040208201018606cc3aa81210f1e2082403c289100d2f0608c811312f604242a883410c1a17944438a7d149a0fa453f82f317823daa4d5c9af0512046408980d112f6) (ReplayFast.packedGroup 6 0x44c4f082f5022e269c08c896d18ba04240718689091a039c51280530a162e6c2988a070cc21c3a073c6830a7e0cbc089811518ba153c03b8a150d12123437686ef01e217ac2de40e3822a01dc50a82cf0dee030c08989e105ea045c4d38c5d01e2164c08486c710fa21fc3f1827f051a0a14503870f14021984246850d1036125435f40c3822a01dc50a811313c20bd408b89a7023225b462e80f10b26153408485330a560fbc1fa83e9066221ac51285b70b4e16cc2a789f501861b1c43f87e304fe0a34503865d0e1d030e62e853f0226045419786830d1212342f286ee80ef31740788593022603e44d780d101ce070c0718319055e201c387849900ee153c7b6881d10f21d4c0618c5d01f20344089811912f626bc07381c301c60bcc52682f1079e296203bcc5d01f226bc06880e70386038c089811505ee12341798a4d05e2296408c897b059a03c42c9832310d60fd403b82010b7e16ec53b804309c60b4c42787eb07650b4e08c811312f60fd429f832f0bda1734169407787ea01040d287950e3601dc1e7c011003632bc51f43238a7e0cbc2d785e705a71bbc07286f0838704640898c5d01f203444bd80f10df61bdc4358a8f0b6629dc0218bbe81cf04640898c5d01f203444bd80f10a7e045419781df03b6079c1008a4d10d616a42da80e70bce1bbc37881c18c361ae2073c1190226317407c80d112f6079c43580f1022a077c10085b714ee16d47b6854f059a164c0e0881d10fa1da407340e38226317407c80d1059a26bc084811501c614a4247849509322a1c542870f0cbe26ac24687e3104218bc7b440e38226317407c80d1135e03c42c9811501c609fc146828514b21c3c5288661091a18c42a78f6d1ed2207443988810386141454386631865070e36d864d1865038e08c811318ba03e4068897b059a26bc2a68109022a154438b87e320720c9c2e5887f1fca1d5c4018a750386038c16987cf09c6137c19880c313fe2a12169cc5d01f20344089811912f60b3407885930aa20d0429182d30c0221ac30783230a9e1b1c0e085e50bce29fc53e43238232044c62e80f901a225ec07881150b6a266c10042d38226317407c80d10a7e15442e683cf07be29f2071c10901f20b3481c81c30fc621fc38b85cb07da04640898c5d01a225ec07885930a7e045419780e300e6148c020804304020cc42df85b70a9e21ac36385ed0d0607042e686ee838704640898c5d01f203444bd82cd01e2164c08a83ef07ea0cc443585b7040201043cc40f998ba03c419e81190226042408a855106820cbc08b8a67137e263416983230c6e1c3c37c84990ac637d448e848d0602143407c8b4b0c1e17342c384e516762a7457385bd0ac2076c02886190e2e2e6c3cf86c5038604ec13744e5821231740898a670232263408b89bf0c6e1c3c37c849906460b4c08a80f10ac637d448e848d060203e45a5850d0b260fa402980e303be2b2c2da854f09ca206c69d40e38e2e1f3c1f680e300e518de62e8a2f06460b4c08c898d022e26fc0898a6701e2164c08481150ac637d448e848d0dea18dc5a581e701f21f8c294849510fe2d0c364862f169d18de0788563107d0c8e1698119131a045c4df811314ce3174078859302120454191827f051a0a14362870f16121984246850d0c6218dc2a78b4309ca125436487b110fa0104021881b15960cc41fa85b7169527fe008900085a73174078831d063e0b5c07082d305b62b2c5848b4f0b6a2d2c4ff8119131a0fd408b89bf07e2125424c8b430c6e1c3a4ffcacb161204644c68117137e0cf41a08011003640dc55249958d920fbc4ca445583ce0fd422a49d1822a04644b68a1518ba03c40ef81e713e616d4435491d8a7e0cbc37786ed0c262bba430c5b31ec91fa61f780430f9a1fa41d946c198ba27440788df50b26044c08a8117105a12344308113022a275418085030a9a0cf42a58f6509ae247436049d181e237d462e85930a9a0cf4089811501aa035c416848d0d2a140417b888713ce0b3c361891d90e62204445c6db0c9a1a02443c117022a2182442c113022a31740788df5105a12344f082f5135e04241548f69056218c450082852072407410e486b8226045451580d115152126089811513da034451f483f986620de2a883410c262bbc307482d8a7e0cbc404c6ef0dda20162c385bc8e1f31743878b4c8a9f317408981150a9d1fb61a0832f03a6066239ec1ab03311c3e08981151ee51b1662e8113022a2c3c52980d3140516e62c485b916811a3e35c86b50c362dea33dc5ef1585192e22780b08c6b187423984208bdb079c30045df83ce0fd441b453189322e9a297c6d50cb1149630c8231042113f6108863d083d125e2f78f5c88c307340a543d9907e177a0e0c1c10d1e1a2454841c19412299a078c0f118b904f67a6881281e304f408a81c101e2035c08c811301aa259c7b789e307ea079c37d8117133a118408483d913ce135c16786c510fa206c24a848f093227744ef89e50c6e197c4e8848d050a14c21ecc3370a8e1b4430a8a8d0a8e0cdc368867b022a151c19b86d1022e1a7c31c8092827b070407880d7022a044c06a853f065e13f428084b509fe277c24689db07b204540e080f101aa035c0898547027a0b3c16489e713a2117631d870e827b03c40e080d701aa044c08a8501091a)) (q (ReplayFast.packedGroup 6 0x247424683010a0601dc24c86f90b2604240f381df03b601c450b89f113ee1f2c40d85b50f6e21f42a5881100e901b6089811518ba03c42b18df5123a123403489d50a0604644b5807713460a3424c86f90b26042407b80f9142e01b418f81df13e216dc2da8a0d132a152a036c1150212268c08c896b0226275428180f9142e0c0403683ef01e6218450640f983ce0fd403640f798ba03c46fa8069096612c44cc8d2c80eb04540348c5d01a6230c08c896b00ee268c1468ae3067a0d040088013030632bc7e8813b0d8a1ea404b8203049901b603685350e8601d2079c119022a25ac2c981090a560fbc50685b70b6627d42a587e310fe1b1a073c5b704020b5c020871481c715c452440c3803a0fcc09e407780d2317403b80d30226035453584d901e2164c08a85510682158c6fa891d110e12342a585011eca0b6c36488731102030c18d8f810dba173430740c380ee317403480d501a6044c53588870a960b6c26c80f10b261b244398881022a158c6fa891d091a3d94280854d067a030c18c888a818701dc62e806901aa034c0898a6b110e152c16d84d901e2164c364887f022a158c6fa891d091a1bd408487e301860bec36240c38a9a162c32e407780d231743608076817f11f41be40778226045450c80d713c901a662e80f10a9a0cf408c811500ee28544b680bf03be079c4f9886b0b6201a438788370d0101a60788077017e317408a8a15023225b40f3886b00d227442a781df13e616dc51084e107de16c42d481e313da076c4fc8321064a044c4f08117134e164c084832f0932030c0608095012e03cc503881b0fa221f440882af1401030e03b80bf13a2153c08a811912da077c4f980f118ba28540f3886b0b6e288427083ef063e0c9408989e10b2604243a8875320ee204c363850b01ce2892036c0ef01ee18ac0604069822a04644b6806d00d22f9a05fc113022a01dc4f08117134e285462e80e301f203bc0e1831d05922804318870f093202fc078811500ee038c07c811313c204644b6805113f2014c5128497142a070c1648a010c621c3c62e82cb13e616d4435848d066203dc06182f50b261d3c3aa88810b960f3c30285711091070e089811518ba01dc07180f913c204644b6805113f2014c5128497091a1bd40778a1505ea045c4d3810905a60ecc38781c316c61d4c06084950c5e289a1d9c499051a2d92169c331022a01dc08989e1023225b407c805113f2317407b80e3142a0bd408b89a7119203c4571833d02120d04008801b003a004c4f68fd1110e1c3c37c828d0f8a2d8c440902b05a616241e783b309190f3e08a8341065e1b6c36e86510b9a281c0a281d28663045408c807712da044c4f080f918ba03bc50a82f5022e269c46480f115c6042434182a90ac6247424686f50d2622143878499051a2d8c3a98327018103e6061811500ee285462e811313c20bd408b89a7023225b446480f115c6042407c86830552158c48e848d0dea1a4c442870f051a1c5c1f68075064f004c59e40f9822a01dc50a8117134e04644b688c915c603e400d801313da3f443bc832705960b244f98123140204a46064327822e045403b89a701c604644b680f9003627b400e88870e1e0a3437c8a150226278457188c900263f4400882f501e20cf40848341064e1f145b1876f110240ac169858906620ece34e8a3303090cc60788589022a01dc50a811313c20bd408b89a718ba0cf4084832f091a37fc35d850d0c4603f45cd809504e2281a169c117022a01dc4d388870e1e0a3424c8831142a044c4f082f5119231740788ae30ac6247433e848d0a1a1b742e7857881f3038c061811500ee285408989e105ea04644b680f1021201d438d80f905a61c3c0e186311bea28045e382c9064d0b4e08a811900ee25b406180750e36038c50a811313c20bd408b89a701e20cf4084832f0df20a342448327012a025c16582c9140e27cc50082710b5a16ec157c2090ac103e608a811900ee25b406180750e72220438d8a150226278417a8117134e317432680f90e1e122404b809901e6281c51486db0cce123207cc0e3022a01dc50a811313c20bd408481c3055e0c9c16480f8855f045403b8a1518ba03c408986fb0dea2f1c435848d0b121a742d785608387045c08a8077134e0a1407cc6311401038e061811500ee3174089811912da153c07184e109ba0cc451380f903861ad415783b305a601d21d9c117022a269c08c896d11922b8c00e8013143e2f7c191c35b19cd0b4e07c811500ee28542a782cf01e2164c39d90770d850abe089811500ee278408c896d0a7e15440298a2507be01dc08a811313c204644b68053144a01444fc8c5d0386123407c80c3142a03c42c985cd0bd2131456d886a83870454089807713c204644b681c3144a0abc028867b13f10abe03b8115038628942a780e309ba289c0898c5d09c20cc42918a15059e1bdc06189e105ea045c4d3811912da04245cd8a070cc21c3c1468717064e0fb43b7807501fa004400e8099143e28a41ba89828387045403b854f01c61374513811318ba13841988523142a0b3c37b80c313c20bd408b89a7023225b408480531736281c330870f051a1c5c1f68075003a210450f40f98a9e044c08a8077142a3174078853f065e1a0c34488090919038e08a8077142a153c16786f70186) (q (ReplayFast.packedGroup 6 0x83a2dac25f041d16c61a4811b1056003c001443588ca10d420e45af8fb60dc22d6c0b9005116a671e83568b4f0b0c169452d86ae14b41b8454f858608422a5c4e70aa5151633983208a6b2d5c1ab453388aa20aa298ce330b0238b2295c15907061512294ce370b0238d2293c23f0da619c2291c38502ae1512282c5ef0ce113fe22c84fd856212e455144f1899201a2272cff3019e12841bb44e381163fe404844e18ffa31f226ec11f163113662bf85e089af047c32244d5869a215a267c34917bd13360718198898b047c82b43b982221f22178c57f077107062b381c080eb0bc403a40f783be03da25dc11f00050d160b88344896715ac59844b186922f2a24bc11b1745123603487028913185c5f4407183ba01c222ac34b1ced10be0028b2087df163480443ed8b161cf21e7c34b17550ece1fa85ec866315a43ff41818c4a10820bfc181067605fa193c58f15110c962c68b1e8647186c7f543218c36269218fc1cd16cd0c263128ffa80db0c240364315862a34da18ec31519310c6e1a58c8c86330c244a6431789ea1dc2179c62504250b6e2b6836485a7189410842af89f2288a100c6530af5070e6268457170107060d58138834b00241c48356827b05340a7816f02da2ef2087c3fd00fd042617684f10da103e61c1857481e70f340dd8b5a81e3133c29b84cc81cf07240a740e3818a2ac438f80ae81ab09ac0a740c38c3e098c10740c18c32191a03bc10f050a40e203ac2c904f61c5a038c5d90c0501b635685130ddd01a629f8113022a0cbc078859318ba01a403680d501ae01c4246807700ea148c29384ff13b603044f382cf0d8e21ec2e580c30dde1bc42c481c08187045408c811312ce17342f285ed13c50306089811518ba01c4246806900da035c06a80f10232259c41685890d3a16e42b089d90b7608040228bf880ef1a0c41640758226045462e8071091a01dc034806d01aa045c06b899d093204644b386f901e2164c29f8109065e030418b82f3139e038c03a89e70d8e21f440d83ef07ea0fa44ec89e313b6169c2f3868f0ddd01d607880770df23174034806d01aa035c0898117022a267424c80c1062e01c424682f113a60bcc4e780e301e61e5c18d811912ce164c29f8109065e01d440a85cb0186276407b80e7040103de02281a4818701d42c98113022a16cc2d585bf0186278a071c113022a135c26a84d313ce27644ee85ab0c71030e08a81190226259c0718601139617340a287ec8183044c08a8c5d00e2123403b806900da035408b80d7133a126408c89670df203c42c9853f065e030442880c304020b2c0ef80f30a56135c26a89e713b216cc4f186010b9a16e437740f390fe164c0898109022a14d4363807513cd030e08a81190226259c08480c30a6a0fbc1fa89d90b6e278a061c113022a03ca060c07718ba01a403680d50226045c08a80d7133a0a3408c89670df203c408480c304020304079c4d709aa279c2df89d88183317408a811300d201b406b810900ee1be406a811912ce045c4ce828d01860804038848d093203c42c9853f065e03044f380e78b5a16d42dd89e30bbe17345a086ee81870b2c0ef87e2818301dc62e806900da03540898117022a035c4ce828d093204644b386f901e2164c08482cf0d8e1f8c43e81e703be206c4f1820107de16dc4ec407180ee3174034806d01aa044c08b811501ae267414684990232259c37c80f10b26042434a850105ee01c44f384d7059e1b1c43e887f10361f8c1f783f503be27644f185b7040101c603682f700d2140434a807718ba03540898117022a035c4ce828d0232259c37c80f10b261534084855100e2135426989d913ba16cc2df89e30402079c16584550fc615bc44689d70dba1b6c1ad85d50c9e0e6c4ed837513bd01c60788c5d00d201b406a80d700ea0bdc280869500ee044c08b8115133a0a3424c86f9021201c44eb87cb0a6a220440587590dba1b6c326864f13be030420584ba8183044c08b8115133a22fc08c896715c6153429f847f09060dd404a89db0182176c1934075822a0464089896707de0fd44ec85b313c501c603682f700d2140434a807718ba03540898117022a035c4ce828d093204644b386f90a9a14fc19e8109065e00741f987cb0a6a22043ac86db01821934328864f012a274c4ef848304e2189427e406d80ee1be40348c5d01e204640898109022a268c24c828d0ac637d403680d309b225cc48e848d0a02030c0348113022a317407885631bea01b4069891d091a140408c897309b201dc4d184990df2164c08487e900d2317403680d30226045407885631bea24742468501023225cc26c807713460a3424c86f90b26297c03880e7022604644b9810914d20fd409e40718226297c52e88d3023225cc24c8ae30a9a1544008801b00263f445ef8075074a217c1ad9021085e298a036c0f11bea317403489a315c6046408a896b118601b400e8013141601c426a84d3096628345ef8323142101c60348c5d022604544ea8ae3023225ac4d1806d0026230c7e8801d003603c42b18df5123a1234180850300ee0a3424c86f90b260424038807510ce21a440d87e307de0fd45068a170b6e16cc4fa407590620a3424c86f915c6042433e85790b9e177a038c115023225ac62e8069134601b400d89eb0226275407885631bea) (ReplayFast.packedGroup 6 0x2a2e6028b5703492a2608f87090e8e108c07789130f2b08540ff8794950b0e240b288ca8f2b1e540474a7f82b227b2489c11f0e221e9c3a4842301de244a2e5c6e1023e1c443d3855d0ab621f45b684af047e172c3584a7d823e20823c5c6e1063d087e25c84c483b312e4372416b86922934004800f048a28a43c287a91ea205045b68f4f03b20a94141816b0f16407410f4a4d848a116408f8711098a293443f4a77842a02e4047491390fa0364489820293c3047c4f04a758692283c78f4a6d9fe61504075497b823e25ea535c0df042a0242533c23f09f929962be856094c70ac463e87fd0f561c545b64a6181de09143e74a5f8d96404a0e1c383038529763f087e50f4e296638c8c688ccf115c3334a53801e318233ec2150cf9294607781bb0f91293e22c83490492283c1a98a290dca1afc3d487e1194629363a480d7014929261c18add105128ee3248641042a19cc7a786579536195a333c66708221fd43fe8f570f5628ec64e4a3f870605641024a3b842a07fc4d7466788ae199c7c74a2f8b163a62516c1f90c1928ae22b841094533f5c7d586bf06a62302513c57f1db928961a4800d000526563098fee90e3184c34cc7a710e2080c4ca8698944709246974a218492116c4eb4a1f89723c8250dcebd0b063ae250cc11d023639aa040c1f70101285e28c86e893bb0d244ee4a15842a05445944a13852209ba508c039006a07dc0be4a0f88b6092408f8711098a1d243d380a501ae328a506c24908b613f2505cc210b852826124845b158114be2c1852e8e271c4c7af4a0793aa302a3f1c2471ebd1eb63f187ac940706ac5894a019db6160c76c49ff8b1616f24fcc34916dd27de07780dc92e73ce42c18f3490ff047c4b944b1823e0d242588711098a1d743d3887e93eb160c74644f1865e151c19b82c509e127ce3eb81a493e3399c2c18e6293db3d8c091467b8cf6048a4f5c57f1e79279e2c68fc293cb09141248ed493c70ac465149d781de275c38849e189720ac443ec0ef10fa1c424eec00d1fa1276e3398afa93af1d24052452f9f1a2164297486b8afe21aa4eac1a91691274e22d866719450f0657c83c093a30ac45b649cf8c36187c77a480b801a202a4e5c6230dbd26fe311900487830f047a981711096053409b81e9061633a41a349af8a7a0502015cce9005526ae2c888428eff047c3bf824509ba2bf40a049a78c922696320829b093d268e08e8b3c933b164476949958d7a26524cdccf10c8d265610a86488c07108c3014143848a050a11cc84b1ea607a411c496b823605644b549938ad638fa4c6c51f07bd181612b86048aeb0d241d7819f0ae9260e40f857892f709145b04973848a30aa4b6c38108460d5a4b5c71301511f3e3e78b6c929b11e44a5c3d706fd24c62b18e2c923b158c7664913842a037c206809301720282464c5631ddd0f8e2c183e2917f09441a3488b8f0a0502443c63b0d65202e1a4880a910b0d247da487f81ba02745b6487d8ebe037243dc39506f91fde3fb841290e71ff43ec887290f31f5c7d58873986a0d5a3f7c2451ebd0f463f783d090d70d2459e4869833e2aaa081c307020517be2ae855b0bdd219e0ac8c1690c30d2c59e462d83ea329a2e5c62d0b95215e42b856d0aca3ada42bcf090ace3a9a428c57f1d9d17be2f78ff1063a1aea427cb6b0c1521262b48f06907f15ac2b18eb6906f15ac75a482d813a0372414c3830d7d209679685671d6920861a58af50d7d20762b18f2c8ee30d2c3b8481b801e00346db47338e661de23cbc0ef0f2d20561e28c3090270ebc0cf804e902305646908b0090170ebc7da46c3823e0d2c36148098d7e3eec460480783ee043a401c03313fa00e23ffc3af099d1fe60fa903e8fdb07347a947eb8dc207344d047e9875e24c23f1c80b097d1f7e0e680d48fa31cd402d47cf81ba1d843d447cb8f52080a3e4c7df06dd1ec622f824913651e661a583cd03761cda3cbc45f01491e5605c809e8eef1e147a847758afe2cf23b8d05d12611da60ab87599ec604923abc151122510ce21984188eab1604583475386963f4239dc1590e751d460a7829102951d3e5548bb08e870d2c001473d82a2330a39dc24502811ce612c814e8e3f08540924717848e0812372c4590dca1afa2d1c14b029e0a440c245758ab220944de87d710523e2c2ba85a30ae715cc4c9467b8cf6168a38ac23f14891c3e135814c8e070bb436846e59f7610522cac5950af11b0656f86c10ae91b761c2836e8db705640b28d708d93156c370894b06491b1e22c83728d8b0e041b146c38ff2230207cc3831f163dd440c899301f21b062ce85788d7f11641b846b58a2233fa356c0c51562249c057469d88ea0df234ac29909423fca06dc0df01b51a4e12881488d1f1cac3bc467d82a2049233dc8290ee919a611183468b9715742e546679ee21042330c303068d197e0a78b53029519761c980348ca715742318c710839191606280c7015605340a781eb030918de22f8e0e8c5f095c5bc814c8c57156c0e8814f061e17e2302c1750299180e3ec83568bdf145408045ed8aba156c29c86e50ce2197433445eb8afe38b22f4c117022a022a2f3c00f0bcb049458887768bc315742ad82ef0b4a1aca2efc3db0a22145c0c045db8ef61eac2df45cb8dc219aa2dfc12502a2331c7a745b984c2)))) (q (q (ReplayFast.packedGroup 6 0x249449f85d900e218042b785990b3a25044a288fb0c6201cc0c6891881fb03f4527893e81f7034416682b280e7150c1f284030812249449f86010b261664381894480c3043408e832d03aa0cd407d890700c222b40fd81f303ee23cc0d0827d11b203fc53b89030602147c4a385f705fe3294039427d920e047408582fd00e701cc0df41a3855e231a0d0c061115a07ec49f80fb120e03f62e685d70bb2251c49783fd0a3a0f7a039c93f0df623ec08d879b0d1a40a403988c705ae1f140d182830516166c48789410c622512039c8fb023603ac27b84f9128a23f416c81a280c303ec483833503aa047403088f303e207e447d893f00e6236402882fd037a1e8438d86f30082011446390271249018619680fd01fe054407d89070236047446c805100c2052c701406181f6241c08e81d511b2014417e81bd0d1a03f40a88111034e23ec5068c111be6018448a809704fa22f453c87c480c323ec07d8907023a075446c805105fa06f434680fd02a20444030810d18220684103890f05a20b2e14187c4834323ec07d890711b20bf449082cb034103f60a880fb120e0754086811b023a0c041e48e03034e23ec03988d9182203f21e4c0fb120e014403988d88603097c0a340fd85fa025407e878914f222f2039c0fb120e0cb408680ad120604144a384fb0a3e146c1e9892f127201cc46340fd812a044408e805105fa06f43c487a10d1a22f43b787c501fa09f42838915015624e207dc32d021a07140e381ef03da07ac0f4893f11f61bec1f4810511b203ec4a386f10dde187c161892105ea0b2c1098263034103ee19683e9038e07a40f688ad03d623cc0f7893f0df6041446c88fb038a043408d811d0602064c49082cb0342025407d80c3123204c40f1ce9d1d3e1b5474d40fb8602078c45e81d501f5068645688f30222043408d811d0342243c1168a191c0603bc71d41a183aa046c08f8283203103ee444850d06020444086811b008206843c89029079240e407d827d01a22454103892094f30b4416b890f111302144634789821a046c08f811d00360a240f1816705a20b2c3c4890f12421edc10387c3849a24521f4c1ed115a07ac0f481c50a6e23ec19a810d0236047407588c7008236cc116813087a714dc19a80ea80e70fa40ea811b023a015417f85dd037e1e843cf871b0f86222403983d30a12010422b88fb034e382a53bc32d020929d606280b08a4314e408e8521161a146c4a389391da2298e326864f0caa25046988914917f043415e82b715c62dac45f8a44949f102403f4a15857a0b0c3764a0d838a052a259c4b30421267630b841e92f71854324864109520a6c3404931870e33da450c36706d21bf420f486b82a21792434c36706ca126c450484f897221f2389c11d0e25202611e8ad08fff113c1c08a528fd30e140ab82048f33046c43442398ad608e23cac11d0f3117b600687e88bc30cd42f044c5869a13121dcc34b1cf5078e0f183b8868b0cec1a2415f8c3a16e2038c3e700e1056e0af815b203502860518a771e9d027e08f809f08b205ac050838310522ad440487e50afa293c5128bb91bc902862f68e2b0692027c08f816b08b203bc38486c30e8e108c05080b90b9708f4047416b813e05ac1c1881b14f905ae0b5800d001e36e20b5c16b013e116408f83491d6a38ac3a989d70d861de43d4891303fe16fa0b5c09f02d63b2a04fc09f001200343ca85cb158e35423f5c57f1bc51e5604f800d1b860d2412285cb0f2a37843aa89ab1bcd1e5612286e38356159c364c139142a04d22f6c00d1bbd172e40d809e843f071c1a3409f843e027a2b9c1f90c21087e2e5809503fa047c1a4821f0ae61b2425d8a0f10e6401c2b187eb0bda1dd479d46c98b960d2410f8573012a07f4803856312621e542f6c591039a29140a586e3134115ce2b989e1141e3cfa2b9ce31141a38ca10fc5cb012a047c1a783490bda087c2c890090bde1b2407784bb0e0a21cc7c587eb0b261dd439c884f13560ef46f18eb9075e1ffc0cf857314f11fae08f8fd10f521c147c5883f151216fa364c5cb043e1b242c987391c5e047c43547398b221faa10fc5cb023e0d2410f89e113fe379c79c87ff0eea0e0479e837d096307342c78a450f0e268210fce330d92307c15884b90b960d2410f84b1089e355c1be8795039a298c52287390296108c133817300620d1c11d808e8f2b047c3ba8e2e8d9327fc71645ed8b96047c1a485ed0b22402471580ef09761c143848fd110e63e2c3a387a9084620dc48987950b7d17b61a48f3313c238aa2e5c5cb069229d4507897b1da1172e1a48a7509761ff44f0811f12f63b4c4ce861b200a172c1518a8d0c36102c37086bb0d6612bc2758415098e113c29d83d70bda1b222e5c349023e172c546cecf167a15fc48e45cb869227842e58ed292f70d2425d897b151221ca53aca751c56384c08f89ab1c121cec3c289dd1b5129d653a82b11c6529d61a4887f1c251e2e30a85632009027e53a83491c462784790861b013e047c3c58f1d0eea2cd478d478b8b22186c0e6878b0dc22a342f982a307f62dac43e903f095e1ac636586b0813f0d2471189e101de047c3848f570e8e3c647628f21048a21940a1887f0b22027c6028151036a0a8c05c8d8b19ba0662546c5910c36073437086b30d9626820a1c11f0285) (ReplayFast.packedGroup 6 0x434099822d021903ee67e810c81eb046c08e81e2810b088c1054077803601dc0868ae3010a03ec2c8819901ea17fc08d811d02963a5a08fc10d023604744488e0d1c06242413086f081fb046c08f40fb821a021459780fb00ee2b8c08d80f105a60a3c07e819905ca0d1c0f981f502ce047e28885130bee047a0b3c10d01e218945b881670f0e17ca07ec0f1023604742c5858f032203f426586ef0a8613ac27481b1034205a444881f7166e052c47e8a2e8343132c2a1807f0c1a059a07ec10d0c4a046c29d85110a26143c20e863d01fa01fc306811e81fb144c288853b02d222440fb8b37029603f20b4c11b023a38347018b691211059e08d84cb0dde06c408fc89112123832042c077021a046c08e80fb04b63a5a03bc10d01f602141868076810b043407a8221044e0fb4571811d068e069c0cc855b0b22163c09a88cf03f205b407e86ef099613a40d8808481fb04744e485110a26021207ac2d3123203c203bc10d01f60fb407a8077033103ee17982130c4603c203bc32d021a0474187825b00ee33f4265853b0a2201fc44885f91c2e320c48440778a6e150c03b85f907b618442f940f5865a0ca41f6810d023a157c2c8858f0322084c467830f04b603ec265854309d206c407a40fb823a14ec4e4851101eb1834042c8fd12123b6203bc11d0a8606c403f8c831122242470b407582da2832038c2c905950186312820e8037043403a807101f601d4086822d00e2042c0308ae3021a0af41a3807500e2006c0c38221027204342ae820e80e301d400d8061021a2b8c1858167068e0884148807101fa2482038c06100360c2c571810d00ea059c1a3829512821be412980f511b2088414988bd121e01c408f82c905ea01dc04287c10565059e11381338326062459c82108217082c08640fb856e089c105408591b2042c00d830b00ea01c4030810d15c60d1c13c82210522243c042894501f603f60c3856b026503ee46c892101a2075446340f5861603fa042c11b023e0b5480c407580ea046c704407580ea006c030810d15c6046c07a81cd010a09441308347056e248407d820905d212dc375894712163af207dc10d00c201d457180f5010a09441a3801b028a23cc130825f039a01c4487828301fe043415b8921058e046c08f88d902160bd407e90390f8203ec15a88c70d060bbc375890b128d03f662880ef1859021607a807500e2006c030810d15c6046c08f891501fa236417c81a1056e061c1a388fb04f202143de87b90f1e40740b3890f05a2086a0b3c27905f2046c08e829905360a5c45e894111e6025c37c816702d21e240088571115a0e8449f41a181ea03f446c801b039a01d40308921021a2b8c08d82130416187c31186eb128e06841a382e705d2231c48580d11cdd03f603a8061021a2b8c07e820b034208a41a341a18446043207ec10d00ea245400d81cd00c22b8c08d82b71fe2249c67c8903068e24e429d851f128e02d4307892f0caa0a8449f866f0baa3afa07ac0750036018457181d30b9a03d446c81a1122a03f41a3892719f2240c49c851f128e24bc17d865504fa1424391888c81fb006c07e8927127103f6086822901f9068603a801b00c2074c00d810d01fe33e4131852081fb006c086811b023a39e430f8cf912063a7429c8a63128d03d603a8061021a2b8c08d811d143203bc07a8e3b01fa094c1a382b71242034446382e70223186410840fd821a286408d811d18de31ac03a807100360184571891501fa0adc0c3834711f609e404287b70f8a0b44112890e81fb245408d811d18de31ac0868ae3023e2484105900f01a23a7c46382a905ce0d1c13c8b7d049901d600d810d0236047419482bd06220c2c0e583131242236450c894701a2231c80781d512163a7a038c071115a077c47d8189003501c600d81a1127e07840c488fa8037241c00d81dd03b624fc0d088ac8037241c07e8061021a2b8c08d811d00e222b40df88d900a206f43ce878d0f7601d415b82bd068e09e4042891505220a4c47988bd0036059a042c279021a047c08e824d049e027404b864d127222f415089410ca2251c28c8a1480eb241c08e80fd00e222b40df88d900a206f43cd87c10d1a0434088806115c6047c49080fb118e02140ea89450dee0b3c3e2827900ea0d1a042c2eb05ce06642af821080eb047c48380fd037e236408e8071115a01440de879b0f82248407d88c70f3e1a3408883290346245449081d5128a1bdc16780750f8a243c13f80851179075627c80ea8347248448380fd00e222b40df88d900a20434030807302360474187825b128e380c6fe8e1907da03440d1890a837f241c07e8071115a044403081d5023a240c4a3828b037e17342eb85dd127e24bc1fd898c8517240c4a386f512422b8c08f879d0f361a343dd87c104fa0a2c18680ff068e029c16388bd0f8a0ad4146828512162504318890e8517043430c821284fb043408f811d065609e407f809504a61f0a0eac0fd00c20434571811f023a0adc15e8ff1068e041404a827904a6147c48a892f049a01543de879f037903f617f82fd128e240c46c407181fa241c08e8071037d06860308a4e81fb018407e890680e7043457186230b220b0c35d81990d72084410982ed051e0c3c1a34071920e0184086868d108a043c03f89fd125e0f9420184091246)) (q (ReplayFast.packedGroup 6 0x13c23cec119022e00cc01a879b82a20e04102478d8226045c3c647918c361d4a3c4c45908be34a23bac53f0aa20f6c089877513862c5c04b8a7a896f1e2425b8cd28f1f09141258ccc8f1b098c0574789896e337c1c38bd28eeb33ac1e68d148ee30dbc00187e48edf161c51947538b1228ca3a1c0b1082e023239bc34d1a051c8e1a58cea8e3717643bc401b80363d6210fc01b043d1c5e00d89308e23006c512452f803614ba386c01b13b914ce00d85328e13006c40547058036275a381c01b0ee91bee00d88668aeb006c2ba46f780362182379c01b0ee11bbe00d8f668dd7006c3a146d180362082346c01b0ea519be00d884c8cd3006c55a466180362cf232ac01b104d194600d8b5889b3006c26c42f180360bc226ac01b09a90f8e00d83e2832f006c0cb45cf8036173a327c01b16fd18e600d87088c6f006c382463180361c32307c01b0e21183600d882a8c03006c7c645f7803626f22acc01b0ab1177600d8b968bb3006c7e840038036000a2eac01b0e6d170e00d8af681b3006c06c45b9879a0dca2cdc01b13f115c600d887c8a5b0e1426745218036303c6178c53190e326c5108ca88a1305940b18c6c8a0f006c55544f98036213a279c23d0bd112ce08c81130965133e00d84ce897f006c44244b799da2f841c28cf28967291c259898500ae25d2259c1190226263a21cc61f041d102614f83fb83e2060a1f4c61918790f4e0b7814c8793145c24142ff976a1a02060c44d0ad2030217ec3870af62a5c1b841f383d6053c1888346807715b40bb81f300750bee1c1852c85f3410c16f813885eb12bc4cc42d98a26060216bc26103d50b56340849f094a10720f5c14d03d6053a167c1c9029607e461d424d919e093436842cd8be60f5c37642cb8de228d428c8180858f1284253841c856b187c2dc412b825204ac32442b3861a02d408042af840e3102154c3f707760ef427a85c285373a0450f8f16851b1f3440684be826b159c09a428b8c2e1922141c56d026901663c0805884fb069c13cc1770269095630c822f0965094e1868a12849f0bac1a381f1049d07ce0f98134849f07cc019424d8872267208dc293023508861478660843f0d347e8421b8d9616246fa86b30a26139c26341e390aa3d5c7b08457048e2e4462641e184aa088c10741df83a22c520edc0c519b9074e045808f09e603aa0d1c4570e2d046e2508846821b139c28985528217351c20940fb839e087a07ace7d010b3c1425c8f0e80e70b0c67e401b803603d408682c301f6021200dc01b021a03d431182c315c601cc0e581c5068e0944109401b821a03d4311801b095e0b0c25b82e91cf101ce086801b095e03d42c882c300e606640f8814a81eb042c0d1814f021a068c08d801b01ea06f417982bd056e01840858ae3038a19a20d1c11b01ea068c73641bf8b1e2dac2f941a3821a046c00d80f5037a189425784210f0e042c130825f00da068c0e98e3f1c1203bc47381bf0d0e3ae4471858f0c71074e08d80f51d7906fe36a8eba837b39b475e84b91d65068e085810d0346096c12f80fe8347043408581a30a362b8c0de81cb038a03fc05a814d053a0d1c15b8229041506f60a7810a8347041467c8b150201059e596851f19f2053a08ecaed08b23ac2085c08501eb059c199810b01ea03ac08682210036047403b80610526022a085c10d0442042c0b7818d026106867668ec3075e370a0b3c10d15c608bc2b58167056e0af41a381a70271059e086822f022103d6086801b095e047403b8625180501de7648ed3097239c2036c625083d006e0868077056e006c49d806d01ea0b0c086822d19fe024208fc5670b8501b6036808481671fc423b826301860224059406d81ea043403b82bd020a047c0868077003601b418c8147839a09840a7411f80ee064c03b811f0b1e22fc2f9411f81ea043403b82c3057a0adc00d8ae3029e0944265814b068e06c40fc81f7023d03f62a084ca81eb043403b82c3057a0adc00d8ae3023614dc28885130a2a143c0d181bd01fa018407a8c65063e2aec0d08251068e07140b3814712122cfc4488e070c6e37c20a3ce411d7e117c75740f580ee006c28885130a2a143c0d181bd0a76043416182bd056e0a8c5718a19028e06fc1a381c701e906fe03b801b0a22144c28a81a3037a043450c80fd00c208fc151811b023a094c12a82951c763a74701875b01de239c32788e0828f046c08e81bf1c062cdc44840fd821a01dc103822300ee006c28885130a2a143c0d181bd021a0b0c15e82b705462b8c1a380fd028e071c0e280f51431051e08d811d028e06fc0fd88911c0506fe08d811d0bee242474d40fd8a2a07ac0fb81f901f906f6086822d021a0af415b8ae3023a01840c6813105220d1c0f581f703f222442fb890902da385a0d1c01b021a01dc16180f08343187c130867082cf046c46b892d127a24142ee80571c1903d608d811d1c063a6c08681b503a607bc0f681a11c76059c0d1893301ea187c13186708347046c08e8e9b079a014c74a88b70e7e03d20b3c8e702ce23520d0c0ef1f9e239c0b3c5d511b904ce1798f5505a5021608d811d1d2d01de03b81330236047474b810d00ee072c0e28ae302ce0d1c128808482cf059c114810c82cf04340b381698c4639e20b3c10d05a603c400d410b821a0884128810a8267) (q (ReplayFast.packedGroup 6 0xcdc1a0832f002600fc3bb87c317fa116c2788c06807f012401f835b157100fe08c8113022a011c4b3803f13b1011e08c8113008e00f44bb4013826a004c57487bd009215b400a854d0a7e079a009c135002601242b68121002a153429f877703cf1f0c2788482802704841ce8015067a0464089832f022e25e44d6801317921ddc57c8bf504da2fcc1228a56826b01241ce80150a9a14fc19e811902260cdc1a0832f022e2134005800718022f243e180670cb62ff424087a10702116435f87db0fc220643a4884f12f202944d6827f026a15e42bd83f503ce12641f8484f909a002c10dc39d04362f9a426c049073a00542a6853f067a046419b8341065e045c5f88005179e1f0c0338c7f09021e8422c87bd073a30340778c4e8f7b0464089811512f200f44ef471f8706133a024c5470aa20eec02445e98afe15622f1c625088208c432444f38b021562024ccd9009200345fc421b81de2faa0b5c4590b85012662e804917f20e7460f80ef02d6178c58987bd1a1e067c63c416b89e6066c30a839d0692045419b8341022e06cc63c86ef042a024c2208d03043605ac1618cba8bc7158c52f44c98ef61c7a024cbf919b217a42f1853f0a8e132c0068349073a213462e8c1f01de213c06c862508420124227870515d208fc63c820f042a1322426c00d0692213462e8855983e213e681839d09f23472426c53f0a8e132c0368423001a12fa423c4590c7d1fee22d863e8f7b046408981151486273402189708f7703bc46943b9870a0ee23bbcae917dd17a615184b700d1178e29f83370a8e0cbc16284cb00d1177e2b18aee8993002c377439d802a30e209ac1510065041e00187d881a30e04140401f802a153429f80e5003d00860d58134803f1f9c241401d8c460b0c109401985860bca00bc5d90eed005600a8bdb073a0e0432d4015820e178c00a801d19290056008839d020e178c19e81190682045c00b801500321ef44ae401d98ba00441ce8113022e13243fd80af047e007c06885df0042007445d801a8bbf046408a811712d200744cf40d1820e178c19e83410305008626487fb003e044c08b8107015e08fc00885e3067a04641a080210f7a25ba010c1070a7e04642a380d301a205043c285d9113a2afc457401f873a041c29f8119022604542a38117003e00844ac895b01a603444b28abf12c113261ce81070a7e046408981150a8e045c3dd85e9003e00844ac895b01a603444b28961058613242ef8ae918e9177e1ce8107070a177a2f4c011020e178c19e83410bd21ef6574817a8bd31eec083853f0232044c08a85470bd20e740838113022e00744d48ae918ea343442247bb873a055c1a081070bc60cf4008812102f614fc08c8113022a151c3dd801d0bd325a44b780d101a625fc2f489808f77041c29f8113022a151c08b899f1352034406989b5137217a616184ca873b0d0408385e3067a17a40088ae902f60e7408c87bb0f7a2fdc64787a118ea018c0ab8895108d1ef608385e915d2178c19e8113066e0d0419781170ff602bc11f87bd17fa2fcc5f7834d02ae001c00d4847804e209e39286368f7b1eec2f48063000a044c08b8107015e08fc058844f0ff61ef457485e3104e1fa464d834d0c1e18fc7d484af0f1a211a3f4c1570fd1209e08b8113020e02c422787fb18fe18fc25784b900d20b0c64247e9a0aa05023dec5e90f76041c57485e30226045c6298beb109a313c0318157015e009c11f872b11151eee0838ae90bd20e742f18113022e306c5f38c0f181a1fec0028157184602bc10f823f11151e3616180688bd30e743c681070bc6046408981170bd2323c5eb80af047e00cc391815100351e7625c863e8bd3045c0898107015e1fec29f8547098e17a4034478d8f1a1e745e4800b179d1e865fb800b18e91e7608385e3067a04641a0811702fa00ca3c6cae9020d177e57487c318e50e7608981170f42041c2f1879d073a2ba463680070bbe192e227880a8bbf0e7408385e30f76326c2208ab2873b044c08b864b073912ce2118ab2873b1e7400887bb06d6041c2a6855106e208143f281570e323d4425985df0f1a0e743e188268f1b0464089899100a229ca2efc1070fd2308a259c79d0f1a0dac083854d0a7e11fc3f4854d06d614fc3c6847f06e21f9438c8f51036a1e7400881070aa21f0c1ce85df09651e763c6836b0f7a044c08b864b10161e745e4800d0f862f4a3cec1070bc61e745f9800d0f86322a3ddc78d06d6153429f8113022e102c3dd478d8f1a041a426c00517d5211e08385e318a6326c6728cac908b0d2c415813e820f041c65d45e9840e17a2415cf570c7114264158509193d20ae0ab816319011fa657487c3181a1fa460c463f869a18fa413cae918fd20867b085dc901b003c092463f8f6e1052083c1070c7e1fec675480b869619ba3a1c5d916bd041e083863f0226045408b8742896f14fc2a384ca820f18fc40587fb0a9a04642a88117073600d431f87fb101612dc197833703fa01a41628be5089e0a8c1b887e10f4e044c08b8107015d202e31f87c3822a045c21f808c8f0310fc3f8405d80ba1e0409f47c1800e055c55044f181ca13c23dec54d0a7e044c08b87bb88fe02c23dcc0050bb11ede00187fc8f4308fc057463f83fa045408b808d0bd218fc80384f08f3f15a480344f18a7e) (ReplayFast.packedGroup 6 0x139c04b49098c4a0d02483c621068124162b4843d06cd23f606280ae91f70d9c479c55d083907ce55880c5056a07cc2408cbd06cd1fa600387e8885f0f5c217432f9a8a0cbc1bd48e78e4e008a471c3fd19e9238611880c291bb085468848d98462344246bc22d206123562b5823d0882266430b864901220bbc49d48d3801200346a848bf87a608b445f8211041e138c03a85a4918f003c27848bf845a16d245ec1d113420c3c0a744438706110a45dc38318990fc612583f0916f09d40b680688fa30cb412d818287a709441e9430580c61f4431c42d781da113c05b42b58c3e078415a826105ae084c182814e916311cc456c42111431074448c37f1ca214442738c71012d22362c1855884430b74110488b869a18e2050c7490f4e02820bdc303027204dc148817a911315b41e047b78f6e1042068c42301a10f3e1e78bb719451ad630c85690c92044435a8090910f0ff404b4209840e0824609425d84ba0af4105488593aa04dc09c81f100d11c06380813e90fb07dc03d487b848e3012434c23d1626184c18b864890cf0dec1bf838f08f6025a427c29d03051a3e347802680cf0d941b383f704fd00ee1ad80c500ce00ec201807e9047208c27b884f027121862a080c90d2921560fb807e909f0b9c07547a1818a1e82426c37d14ea02c406483a48f8709ac06a8cf9016d1ef63b28bec86232c541328311015d1e861598a748f1f031401c8033080e0e6a3c6c44f19720d5a3c4c3af033e2a623bbc46910f51dd60ac880c8e6f11d40244733838a01a2391c7231cca11d478f472388e611dc72b46959a4a02322d7c695011903e61c4816501f216ba380c055004d01262ae8049084107ce062855d03e616d237fc55d0ab6081c44340b3815a02ca37ec25f029d1b160f688b0881f103c30746b585c60752355c1f9052201a2216c2dd060610b2351c6e10b1a17ca290c49d06ea1482345c2bf0d760c3c109468587220dea337c51107bd196e18986ec8027004c1f445ff858201a22a9c61712a1124e0fc88c488ff124c23f45518ab62b622a6c4ef07fe025a2a5c3ff0d02184c4c5864888df1874237430585ba0c1403445479876053a29fc14b029a410c141802b861600aa0f9cce904be08a40f980ae8a430fe41d145098696208462644f1801200346a544b78d161802241c4170c91120628d80af090911fe1438678888720841b7442f87aa025a159c2b302091066062808b05d6074a202c51109ce10c404b811317490fd628a851b03010fc67a88aa901490f662c18ace873b17f41ec85dc868f05cc0ba8068865f145c1b283f7065d0d0e20e86b508410d0621e8336867f0ccc14b81d2867b126c23f4337866e1072192c3f9080a0c9212ac213041e405416e80688027004c12a433780262282015c013005503ee00980fa865f004c434410d80260432110c01304410be600982f883e7004c0f9424f8026093a16fc013140d08e6009823884ff004c221413d802604f20d7c013035d09b60098cd08437004c37e41e7802629020bdc01305bd04660098700822f004c37f411380261a1204ec013209d026600985fe812f004c2a9406980260d1a024c01306fe1444728841d0ca6152a023cb9309a900fe1ac8f750bed00f6399842e803f15a43b6401582a2008a009cc5d003e1c8c29f85470026132c01f854d002a121c197833700d20b140c08098805b15941b3401380921f0c0168423003e33ac01f839d0f12007c39180130c1e3ea42088d02805b007c391803f0a9a005429f848700260e7419e8551065e00f403482a3005a025c2af86230d5609c41ed80470f1202742ec87750f0a17e40e681b50a421e3c7a84097807e153400a853f003e121c01e802d200a025c2a38551009215941df8723007e0e743c4801300921b143374097803e33aa023c39d003e00fc0098cfb196a33bc62c8c1b1226274a016c6210831007e19b8047065e00f403482c50b22045c024811900ce0a8c00a803f067a09c41a0802d0ada025c0c1814f148a15843f3801f06fe06d40c38a9d0d46079c1e2811f0272085404e81130406331466485fd1981044e009839d067a0cdc1a0832f0f4a1ea439a85d900be0d340778c62813b00fc009839d182a309c6048c23069a283a04bc0490ada3e5a01ec03d0091011e574802d822e012408c8067007e00542a6853f067a0d040238483022605ec016809d012e0e72089c53f002a153401f80470906045c024811900ce15441a0837f0b4607341ef402d8a7e00542a68483022e012408c8067067a0d04197827502f600b404ec50917c22f3c0ac8bd0805b0e7408981170059025e04b809d01363ffa04bc39d0226045c4db80971479079e1ce8113022e079c4dd89c483cf0e740898117138a027404d89b0807f01243e1803e822b067c56f403f822a00fc29f8547098e1e3209ac8210d8d045625b80490f86317439b806901330a8c0098854807f01242b4803e808f1f0c024403f80921f0c278403d8a7e151c3e184c6802704d4009803f00920e7400a854d0a7e0cf408c8113022a0cbc08b87c315d2011c13884830079011e57480490f8615b4278403d808e079c04c833f007a257a0f3c119022a281401e8988808f0e7408c8113022a045c04e8343007a258a01fc21b002704d40098049089a0a02009c049026a15b4090839d067a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126e2878998805b127424d802d06920d3418d84631e092aa6269828c954b185c2ef4aa39e5211b478f4a9d89aa2e54284446988d2025a54dc1ab201910de31084370982107a210c621012e045c2388420953318741a04a1187222ea40448a108e37001c38d4a9787220cc2473cd830b0235f204dc63f0136239a547c151197d2a363328ba089cb0244272808c9513108c0504a7d845a10e2109c21305ba083a53dc06f155a297a53cca930cb61bb42fa832d192129de1258cbf18ce1962539c00d0c85298e531800b000a359a531cdb5000e353a52fc1630af1139614c84e4901b055c406416d82da05bc0344a57852e0a740494a4f8d7e2e5446046ff8dfe0bca15fc2bf05e60b4c18786fe949b1cdc23a90530fce0d0a4f5cea31cda3acc04f8e3e92e725cc2c089ea948f0d347824a439d0e3984777809f1e4929062ae8b7285cb0adc1724a3d8366066250ac55d174228541094a3b8ab617cc22382078a3a1bb20fac55b040e27840cc81f50be50b961728198821f02ac087803482ef069c0bb473384aa096c399814b146b27341b9c55d0ab60adc1b9473384aa094412d855d0e660844519c1c514630adc034439d8daa0e72399c25504a2096c1148732830f15747a9822d170a061c1084a2f8aba05643ee8b031019041e1a48106905f28bc5cc47b58fae3eac61a854c8eb30e240078c0513da1d643c282d10e560874014882f0f691326003855d0e3a15ec11f88330992083a517c37b100e0bba512c3490bee18347c58719101a28860a08a1f842a08fc03043e192ee0f845c342fd82ca0bf203cc0c503a500e601a803900f205f250cc44f19721532509c5631bc1283e06282ef007207dc0be832b0209062610a8189170928367a981710065041e083854c84df09bc19d8802940f0a8c0cc4a0583aa0792150c2a103c927f622785528a67157420f8563042214cc16a49f982b2092c3ac41ed844a05a2019c039006607b44fe46b584621ad2323c4570c8e3eac67249e18f0e2782166c55b00d20b3c0e4814b0d560b324f0cbad06fd277e07783f093bb03bc22c80a493b310d43c749d788e601224e9c0ed11f91c6e38d8ad68cc7097c12a42d58c4a107403081e5052a198c16a440385220a5c030407d880601f201ec3af033e00f44cb49cd868e052a4e2c55d05260a6410749c38ad641b2465c38911950dce0cc8099042107865b5903e80af0af40f08068802f0d2c00b80a50e92183a00bc34b08aa1f941b98057002d26f6130825583d6157412a8ce9041d14160a7850506fd26ee226808e82d305a4441825100d126e61c7846306f913660a6814f02a206d426c49b7869a1c0a413c827005126d6003800b1a99040650e81010a3e0dfa44cc29d11310e762bf839c93633bac4d6c4b91de9136626c8ab705e126a60a787510b460cb4138499f843e0d342ac48a5914a0dea435c23f10d526762b58ea693232c047ab888a931f25dc24b8778931b072c034498b8ada022411980cf06cd26260b180a88b5f16bc0484643875e133a252c6430c921294698498588fa1cfc53a80c50a3e0aca4c0c38702c6207c1004769800e1da24bfc5171615131e2ce80f6880f144420384c709d229c24bcc21102f610e211ac235146125de0b280070249208e2b688228ee30d2c3b8471786961c5a410c34b1041244e1a58912916f0a4445b452d801214b2182c005060921a62b58868823b025408e44f9869a13e24bac34b149925c61a689e08b8f171c80647b986961ee2197c391065d1f4619587d08d17188c34546b5889a1ad2354c34b0bd10be62b682f88bc30ccc2f0454d801e0d5a157c303055d06fe0e281be818308c4060453385c61aa2203c4a30a99056e0ab815a85bf0d2c299408180ea0b7a017c407005e02024b7cc210295171e141856d06da0b6c31e85c70b92161c249496988b219a21acc35905b51ede1a687b692cf05444cb4965880e01f24b1c19f15ad25860c2817f0522053a4afc5170a3217e24aec3cd1e6909b613680348be3145c28c85f085530aa42e2446788ce025a136c097094201fc03e81f704d9256e73482471c951c1e1a6821f0e0d256608b8be4806f0ff401b49178a2a245a4a8c20918260c0c137493d849228ea494c4e90a1e025a263c4e90a22131a410c3cd0b0620841b9471f801a1c7a253c57f1251121e1cc8281094e00d20afc15f04c224f207ec50f01fa121a133c43b08350966133825900d116be2d7841c844b0894115806885c308c408884411332024c27682e091bb17f41c08a3911ea0bc2467c61d08411bd61b4836507f209fa0bbc1770261153e11f88dc86b3162c010849317750ce6311854e85df031401a404f8e5e3dd4027835901be34e20eac2ef03a90a8625682a10d010bde37a82f7067201c2354c6a9119d251e312825f127a083a4a2c3b7076a025a4a0c1590eb1243e0dd84d88d6318542c486b0880b1cfc23e861d0fe21cdc7ad8405121d04d61a68134927f018449ec92305e524e621e899c8c8f0d2c2ac4409847a2c4c40484090c8d24ce1c1880a92470b7480a81eb124524c61148168925f108420f892d88da10dc04b49258ada08b40bd820e924733a403449218c2e2462241c6170d52120a48cc569068124562ad855f0c8d244e2f483cd17a91e361c1878d17190f261be83c906f5243e6388bec9217) (ReplayFast.packedGroup 6 0x16c2b4836486b702f41be431b88620e3c1b1411382260c6c1ad802d077618221adc37f1ca219bc13f431b937230941ad831b06f90d6e1c8835b0a4212221adc9b9184a0dfc18dc46d08e624b4275809682270d34793805b022600b42b2837f04370f5c37a4113984a0d3479187f90c2207840fc81fb05061abc75986db00f9034e1a68d8f1d663b240ab807d913a225202dc21b069a0e5c1a58f17063635141a683971b1e3c8c03e889d00b60d341cb83d10635016e03e821b072e2274455831b07620d6c454848b06ba0e041a68ddd1b1e38a41a58f17074e0d240008151004e1ca43988fed0096137c1bf83c50226016c457850301a612f4407880108510f967918d8f113a0f4617f8894877715a421e8366872f0c6c1a583971c463a0410d83bb07a20d741ad8ab31dc609fc4838a99095e13a42658f211e3e14e428a82b107ca395c53a83a287cb03bc12487ce87a3086c18d83bf887e23ea1ddc21b0636150c29d87408437086c18d439786360e5c10dc3b107fe086a1d8c33106350e5e18d837f04fe10fc274851120890de6829847506fa0d6c203841a86370d241bc83f706350de61bc834906370e5c1a68f0506360eea1bcc349072e0d2c78183ff06f10e5e01683bc863713a4277841a862b1594484427f887e106a02ec06302c6017210dc33104fe0d2c10d834d12723c5a13fc33106b60d7424e8ba906ea09fc236847509ca025a13fc33106b60d745d48381017a0abc1a6827f072e363c791848305ff05940b18eb30a7e3b2213fc33106ea0d6c1ae83a7055e00b41a683bf13923c8c27a827f08f229e42af89a684ff078461b834d00023acc7928f231d9237742aa819f0bf617f44088f27036a111a0b7c8e50d0e23a20a2c43f08b902f613f8151005a0d2422782ff06363c246ea846308ea11cc7298f0d017a02e414e8ff30936028c3a287491f161e0c4cb8cbf1d4e05c476140bd862a215413f82ff063611b42318315012e0d242398f0d08ea394c6ea802d077a387c1578f0f028a0dd424d816f0dae02f401a8d84817b13441a48cd719b60d34031888f1146227c05e83eb0f9a10ec810842b115105be17f834904fe0c6c2398f0d08ea394c6ea8e1f005a3c240a88001089e29dc32c8ec310b6214c3958f8b132e3a9c0b8816f1b0a3c1c0f0849f00c622cc45a856f004d051618a82ff069209fc18d84731e1a0abc787802d1e12051450b8f0b145a1b544a785fd1e0d0516227802d055e0bfc13f831b08da11cc1a484751ca6051436985731599051618d83491e1a054453b8ec30ae6126c2a3865b028a246a18ac2ff069209fc18d84731e1a11d47298dd5005a0ef470f82af1e1e3c2466b8cdb07ca0ff46c2887d00c6223c45180bd07620f9c2e683d5114e0f4436b850b11720c5444943d186960f421f3c3491e1a0abc7878a1707cd0ff618d83930b560ff432e45ab86f60c6a272c4f709c9154627684e489d715a430b89a709d624e222ec391082e2ea41b188750aba1c2a17fc92104ff0d24523844d069a3c8c13f802d06963c5c2d5857308f20d2452383911b1e0e341ba849d07023ca415782ff10ce025c72e85f1123e245422e855085ff0d24523834d1e4a14dc2d9886309ea29e42a88d3305fd11e61a68f29005a3c9415784791e5516ce1a68ddd1b1e05440008eb3132e1dcc393889d004d16ae1a48331148d11e67938a170bfa1b544a7427f8692291c1a5834d1e2e2a5c1a68f230692291c0a88d8f06620d245238569069a0d2c78b8479055e0e041c6827f072e0da4241c61309ea19043248673042a15ec419877b12ee21a47594467837638a21b3c38d06cd105e1c6836307ee1ada1cbc47908cd036e06d809086270e5c04b42d59c8e386c0778e72855f0abc1a585ab0692248478142af855e16ac239834905aa3c1c424843d0ece1a7c4bd890485ab0abc2d5847308ea14643698349089e0b543788bc31e1a394c24d8e1f0cb2216c3a584d301490b5615785ab08e611d4369844f061e0c4c0a79007069215a44ce8f0d1ca63b0c0ac8a76855f16ac30a89190b560abc16a86a513310b5615785ab13320d242ad831b08e63c3423a8e530c2a113c20b893d0bc63b7a157c3490b560c6c2398f0d08ea394c30a844f1e0e266420b85b30d660a8c241899d055e0b540f28edf0ce6092432b8ca2855f0d247868e5300020854157892313f23b0a241c4170c2a269424145b38b56266420b86cd127618542b0863b012115560008555033e056433d45ab8b220d243b38a4689f718842608c0289a703bc73e402d869200b42b19071148d126e1a48a47047e092c1248ec3127e3b7a1f3c8b90daa3c2a016c331069a126c01688c3076a0edc04b846d08f6397423c834b154615941c888411e46363c48f83e70c82079430c82151dd609247a787a31f1625dc11e8eb287cf126c01688c3076a0edc04b846d069a3c8c23c834b154624a428b85190d623cac23d8e5d0722363c48f89430cea21046828d0109f60d242d985ab0be23c9c36a8935129224dc4a784d307ce408a4a1c34d1286255434386d512a63c9c2d98d40923f0d3479183810ce62a9c698829f029a3b24125871c9187159458e489d869a37746c780631c51126e1a5834d09363c5a021c91f113a010c461449b86920d2c7818565005a126c21f894506d1143e1da839713d1)) (q (ReplayFast.packedGroup 6 0xf3478c4127848e0914732411380022a52081c51d0dd102f637c82191ef501f628b846907b5016e0008ae080a70acc0584043842a013a017c3871a5601ba016c51d151900ae04a80ef01fe29ba00cc0f5065e0a6a000c00106920d2c0298f03005e016c03e80431e1e00647618103005a02f4239846d08ea3c240a5814d08c23c3437481cb1e1609c436a833312560934015404386920d2c0298f0304ce00ba00cc04300320d24029807d1dbe3e641588e7c80fb0d241a580531e0600bc0898ec300fa034a089c02f0c4a00041a4834b00a63c0c02d80d302be24fc01682af017a3c343c3825104b63c24787814b08c228cc0e28f0b042201a436a82e9125600ae2cf895680030d241a580531e0600bc0008ec302261894069815f127e0abc05e8f0d0f0e094412d8f0f029611845198f0b04221b54015890082270d24029834b1e060004761802f020600b405e847308ea052c0a681cb04e20ccc6748295055e093422081e4821305340e5827082070d240298102813b185c45640018692014c73e834900a600640218f510f061e9c0008edf16da0d2c781807d005e0ac40fa8f0e8003010c1a4805300323d443be8f8b005e000404e85a7042a049c1168ea6813b0d24029802f00fa18941a58f0306860dfa03ec0430692014c1a58f03005e113c23984751e1a394c1f88e7d01de387a00cc3490696014c781802f003211cc23a8f0d0496394a00cc23f06920d2c0298f03005e01f4786824b048e394c76f8fcb156600640c083f519fd01f611f834900a600bc30e867100fa027472982451dbe2acc00c81810a2633fa04ec02f06920d2c0298f03080a1fc439f86351ca20e54288890a80fb0d241a5805306fa3c0a02ec1ab0b8d014e490802f80a6017404e8493005e01f204ec34d06960d6c78b407d869a0d2c78b8349148e017405e8d45113a0d3402d834b1e2e0d24523805d017a3c8c6a28d8f02a2014c7938001116602742b2858b06b21714759835b03360e043478ade80bb014c1a48a47069a010c02d805d1b1e04242b2858b06b23acc791816511da01f42e281e9113a01ec44a407d869a01746c7805b0692291c0848f2300a60d647598165074201f2084c34d00ba363c029834d1e4e04241a48a4700863c8c30582ff03de23b2084c349148e0d34791809d043501760298349148e0d341a58f1700b61a146a281090d5e06c428b888680a70d24523834d06963c5c02d836100a60f141a68e290086363c1af81131d9201746ee411382de0d341a58f1700860734089889d113505be1a68d8f0692291c0b782ff06bd05be029804311da238c03e40538b1e0d341a58f170692291c3428d8f1c52010c1bd837f184a00b415780bd06be2a4c17f851911da23c4362865b112a1cfc029831d1199044e05e802f06f902de23e80b680a30ac4101404380860d740b74043822601440da814b00860d3413f411380b605bc089802d03f5044e02d816f05b62a5c08942db887e07ec1b18391063610fc236847506c60da41c683750aba24bc2a88096822705bc089805100860d3404e8f231b1e086e17f88f483f710fc4798368813b0d3479185fd1e49014610d81b5029e02f41be837f1ca205bc1c78051008617341a681fa80a3010c2e68b2d005e06c404e82db0bae22e402888e885b7044c459805111bd086e021834d043609fe2338ec8843705bc02d80bd1a8a357c0bf41fb8cde09fc714411382de010c2e6805b05d6044c05e849305b607ec6a2817e83f7010c175834b1d8a06ec711411382de016c0898363043605bc02d811313d2010c2e688a4822705bc02185cd00b60d940898391118a07ec21f816f069a0f92089c05b008617340b7811306c90bae0da82eb017a052a175c2eb06310d961b68a38863306d40a541138696044c0b742eb82de010c2e6834d0696124c1be83bf1e2d05be02181b5069205bc05e814b1d8606ec70f416f8692040e1a68f0506963c0c4568349069a185c78240d38c4a22b2021c34901a6387c1a480d31e16163c1a58f03069a3c140da816f1dbe010c17580bd08da11cc23a814b1e1a09cc72981031d86091c26988d085d70d242c7834b1e060d34782804920d9010e1a4834d1e0a0d2c78181991cfa010c1588f0f04cf0abc0fac0490fcd010e1a48dd5069a3c141a58f0300b607d47288a3700860bac49d826701d507d61a48e7d069a3c141a58f0308ea394c50e87ba82df163c1a4834b1e060d3478286250ac205bc17982d3033204bc172804913ae00b415781f5036505be1a4834b1e06163c1a68f050c4a15844eb834905863c3c15b858f1cfa0d34782834b1e0618945268e5301de02b42b08319095e0604016846d049a28540b7431986923c341518e7d01de0d3478288db063217e41a1844f09361d6a069c0d306bb0d2c1a68f1700b62fea10dc34b02270d3421f8f1682130e3c638836281a70d740848d4506fa044c2b2856d07020d3479285b3036a052c069411386ba06d4089805b069a086c79340d392ca034a084c05b02120d862b487c6821306d41ae8113069a04241ba84471e4d042605e814b055e00b41af805b069a3c947648d8f02c623d447785990b3a23dc47581090ad20d821afc34d1e450d7602d831b06ba0e341c883650aba0d7c39b841d083e11b404b84ed0b5d086e10d844686cb10fc02d836886bb) (ReplayFast.packedGroup 6 0x313205dc61914c901be0008d631cda001c73881571d16016c1a58e7480b71ad400bce7100de005c02d8e7d1d0a02ec0618e7503ee3a041c18b13101205440a08205010e1e143be844f05c23f5c40c8e8d06de15ec2bc86730ba20c8474441f7930a38e4000856b04362ee2061c01300b502ee7428117047e29f473a82451c72031455887bf089e3a041c18b830846172a02dce7d1cda016c7408117017639d400780c3034a08547428159147e07a422c842318ae38e2061c0bb1cea003c11f82451c720314558844f1d0a0bec5c684230fb6023c7c582150ee902ee08b823111b2030c11f8e3908b228fc742405b9cfa016c73a8117001e261471c888b1eae1cec742405b9cfa003c46c823f000217643c287dd1d09005e7458e7100de02ec00b805b1ce9075e00082470e86176410a87850e7a2b4202dc247022e08f458988090832054471c8cbf08b61e143c18fab16ba028200bce6d00b639f40078e8b1ce202ec73a8247022e01bc7408457034a085407b8e39002e380207bc0f7018a2f320d2c0010e8503de22b8a2b17061fd41c08f570e7a2e6202dc0011cfa39b40078e8b1ce202ec73a8247022e01bc74281590bca08544328e39018a023c211844b088a03dc07c83810726016c2a68a53012e1f54227894b1eae207c7448ca10ba615e207cc2ef01f22e6207bc0f70ffe2ac20c5c2ef173203dc07cc1f7052205f207bcab111fa11ec50740bb831603dc73e8e7101763a1207bc06f084608c407b88d88177056407c80ba82b71de44cb40bb801e18640a0808713da1e141a687d71d122c8c2ef80ba81f3045c11f8d11042a1dd429587790f6a3a0207bc525011e032c18180c504e902ee2cb8e8680df01bc0ad80bb1cfa358c73886131d0a03dc74080f90ad60ab207cc163071200240d285a90faa1c9c7ab87011c0103de6b18e8502c6184c5dc857d010e08fc12282871c7101be73e8e6d1ce2358c0ab815b017619340048e8502fe0e2403785e51516301453f80870e3a1fa410c878508fe1f5c42f83552052165c07b406f8002358c73e8e850712184c0ab81170c9a102c62d823f048a090c1208e39050e3a041cf806f084603e4227840d155e03c4191878b1d120bc4743406f8712055c29181a500de294c48887d508a2075c40f80bd0af50a1e23e87bf17da12b433640878002021a0adce75017639f40098e750c9a358c0048e71022e39b446c823f1d0a0e245458a7f12821c7421282d1050e19e43d7821c817739f46b18e711d160d6c73a8e71048e358c05d8e6d0ad6056c7428a8b055b108c204415b817639b42b5824718b6317c30a8e8d05d63a1c2c08001048e13745aa85dd05920ab47ab815b19850d6e73e80bb031500fe00083af007d02ee000800902ae02ec1a5c82b198502ee0008157022e00241a58e3908b6092c65f8a770ed227b43c28f5705a21d2c7d585dd1762028c66584150a1a02ec213821d0d221eb21a5c0951cea055c30c834b0afa3a141c4834d1d12177c2b08e870992160433b86751d1a1d641618b8e869b27d42bf878b1d0d0d2e00081570bba17dc7ab8f8b0282153c4064349835a0662137ca75018a2ac4186826e863b145453a4117822e154c74142fd870a153207cc0f905fa158c74342fd85fa276c1f043138002137208bc3131d06045c4908e7c822f113c08b8e811d0a3a0c334857d13850c6e0058db086270c4c73e89211d050c4e7368e85022e3a041c1800f0c950ae61c08330855f16040108e868317004c73641179d06045c73e817b891211cc23684630ad210f42758367012d045e741834f022e05ec0c5837d00920f045f685410a72128c538418b82f6045c7428e83089e11d42398e391d16062c73a80010492185c2b589c3078215f46b188d309ae156426e83890ce61f5c10a8b7506ad062e239818a84730ae4034418b87a6270c1178239055e062c0a5417b9d0605ec2a94061845a018217fc0010e250b862c081ab1d0d0a5630b88a10e4105ee7418e71022e05ec73a8e8308ea38e408b80010ad6270c10dc57d0efd05ee2398e8b08ea0a5208bc21b1cea3a0c2a9844f08ea11cc7458e6d1c723a140bd800f0c2e15842b181171d0d01be0d28b5700dd086e7418e6d06263a1449f80d308da118c73682ff0ac63a1c1708d63063615fc2c08e8904363a3218dc5751b610bfe000862511623a2c49f823f01a6113c2b090051d1a14bc17f42e18022046c17043139d063a1473883191c720c4c1338e8a86331894526431382b2189400789f9049632fc10a8a2514fe1e142be87d70ac2158c2998e8708462baa17fc58f1d110bae0d586c885c700043bf417b800215f412484dd09ae0854339844112290186030817b05a50abe117856b0c320fa425287d104be22dc1718210852b193413fc22d06120184181827506660a4c0e942678c3a22c208bc64d1c72099c211827f1d02045c73e84bf075e36c208bce390002108c30787030cc23ea47448581199630947468e8318e2188408b892e84ff108c22f86c310163a0c1c1843d1cf9099e0008e8b1c7209241338e8108be0284307426780023a2c71c824904ce39f438186611d1216045e18e8c84cf00043078db10c860e041be844f014109361c18a72843713ec0fdc097085e0e4c1bd41f587320c4a0f7c923041d07a60a083830a6906c67158f2f02df))) (q (q (ReplayFast.packedGroup 6 0x3d84370858d028204fc11f81b5064620542fc41dd8ad2113411886a70a4902f600382fa80530564003838712ee00a452f857b0932077405e44c99ec20f4201ec01d0b4e08fc01e444387761f2a064c47d088639444a680c905662132262cfa907d112fe7ba83e0897b0eec3c2444388fa26145f640018002110a25dc0010e3512de0008826873b00041ce44ad80022a82251c001121d127600084d8893700044c7449780022232245c0010bd1103e000840e860b00041824489800212da1ecc00107b1120e00084f288ff00042b841438002050a23dc0010a5d11e6000887e88d300044b5446780021c1222ec001134511160008798887b0004381443b80021bea215c0010ea910a600086ee884f000425d441f80021942178c00105e10f8e00083e2880f000452d41978002065a202c0010b9d0ff6000849687ef000431c43f5800218da1f5c0010c610fa6000860e87cf000430643e5800218021f0c0010bed0f6e000855887a300042ee43bb80021762001c00100050ec60008506875300042ea40d9800203621d0c00116a90e7e0008f9e85f70bec00e439988ee0c8a1cbc9d70fcd0e560008660871b0e0407cc0f907190de61bc82da871b23f4558851b141d07b600081ec86eb058c04343678aca2bba1b2c23f00390d8e00087c086c3158c30c8b3286bf18642ef42ef818a349c177435d8eca0e921adc2a3069b066c0cc429588ea0a5200dc00102b2006a17dc23f0c460b0c108821512810ab61c082ac85cf09cc15fc7e705860afc09942ad82a22e6210dc001003504462278ab080df092c043403d842a1da200bc111043600f403780171d1a27d42c08e891d0e159c0d581cd051b0fb42168138843700f4037812b8afa210a08bc565043502ee12a8ff4807b00f4736806f0afa005c08b8569003e3a2c0958e8d13ea16047448e870bbe18646d88e75001602ec11f821b1d02115c34684c50f521a5c5b6421b839a0cbc4f081c3829606fc4b040bb817604ae037857d0ece00f205dc06f055a005a01ec0bb0079044600b82fb043502ee00b806f0afa0bec2de8e891d0e07342c089a10dc23a3201ece8b025639b473e803d1d02044408b8457047e3a1405d8d63001e005c0a8829102e60a3473a81c30bce108c10a808f018a38e41738b8c851b045c00b825f0a4a08c471c85a51a722922088c01705f6044205dc11708ae003c0378c5b18be0e140238a530fb61f8421284271eea3ea442c8355082a196425786d30d221404746828d0d620ea4743403d80023a2c095823f1cda39f4007811700de15f400b82fb1d1238040e684610ea2054401e8d63017639d42f28215063638e4138845b0652193c1a5c0b903a50c6e06284190116023c69181988177005c17d8e8908c2073403780bb04b628d201ec2fb1d12005c6d8846102a207347368011007a168c74381bf059e1e2c01685de85f70d3403742e781421f82095c0011cda39f40078117002e053c0958d6305ce39d43568e3908b609243db8a890c1d0b9e00b806f04aa02ea095c01703d639b4742812b022e00441c4818519d2226414f80af1c72116c5298423140a295a057c0af124e02d2156c9f5043504ae0a6801680df000400b812b00de222415640b78e7e11f405b851f0f850b861c38508854308f4589844d138d04ae73e800100de0a840958e811d0a005c2b583c11ac60e14469811712d219a43068e39089e1cb4157c70f04d602d40a885ac8257000400b82a100de15ac1e088d30c26045c2ac88790846202411e8b130122075409542a1800201bc2b580170782358c4698e85071217dc7ba8357084608f4112c091011e0754150421b948a3a220fbc457153907b6003866083b740440f6418b937a3f6a088c4611d11016e000814b029a06d411f83e3158a14ba023c45715e100ee1128110802f005c02d81f700760a0c10d403b800207dc08b80170076016c0c58e750ada39c40ed81510efe15642ee8e391fae3d5c4c28e81028208fc558844f15fe011a141c23d066200c44dd41db800207dc02d8017050600ec0c58e750ada39c43bf81db1c7107de00b805b03ee00ea156cd631b620014330421b802e016c2b6803b0afa40241578e8c83ef15b4309844d0811062e30f892511ad01be0008e6d0636198202dce711cda3a140ac805b002e045c0378e7506622a5c07b83811d0238e422c8245040903de2b480c5089a0da4436808f05ce409a037c0f71c7239c47368e8502b2016c00b811706622a5c46c83811d0208fc03740f7802e062c02d40c380022192037c4590409016e73680171ac6001c01d85690c2600042b0857d0cc100ee00b8e71022e3a2c02d806f0ada03dc73a80c31d022ea4211803b1c72332c50487f5042a3d5c54790428077016c00b806f022e39c474580f71cea030c740856d0f8e00ec5d440f7802601be02d8e8b002e39c408b8e6d03ee39d40378e391d0a1cec3c28a9706623f5c7408381189901be7458e7103ee39d408b805b002e3a140378e8103c603dc3d28bfe83ef39b400b8e8b1ce23a140ac81f71c72092c0438569017507de00b805b0317031422681838462023a037c3910315016e745805b00dd030e2b68a5d01850346116825d1109016e00b856d1ce2358c02d8e75048e1b24742887b0f061e9c64e8215208607c40c1829d1375030e2b6866701a2) (ReplayFast.packedGroup 6 0x3e40be818f064a10820fdce630e763cba0face570e763c620c7cf1d08d23c620becf1f055a3c62075c4fb0b221884062843502fa1a542108903191214ec35d818f05650106075804103cf002c6e6404180520104075862107ee0eec776805f0852056421d81e71de6157c76f40eb805204ec27d893101d606dc007800b1baa007416185a7087e2424559886d0dfe0b9c3708c48836f0f0c014417d827629d40be80f908e207d20bec36b027629d447e89d9089e03e411f879a808300a4020800f001606dc0be81451b9105f62c88621027602b4161801d02fa11ac0998329065a0c2c18781990d6606cc2dd83411ba906de4908dd2823310fc08c4041805201040db81fa83731b7c32981b883f7164431083f707763d5c3bc84fb1dda05642348b01024612b40da819b042a066415d81d3058e3bc40dcc62103f61b7a0dbc5910052188409d80ad0b4e0b0c00e8215051e08fc235817d02660ca4196830b0d160c3c0cc84c10d66066c0d984550b7628444a083bb05fe1de45c58f1482fb275c7ed40d982fa200a020c02907863b940ac8cb719661644310868307ee0eec29a84ad1eae1de47738b010282048c6e581b5037206dc13d819b033a1f140cc8881054632242a38e4705aa092c06c8ee90db2010437086a3167e25f22a3c2150b220c6a1e1c5a7003a0b0c2c883f71eae0f0a25ac6211eb611d4062846b09860aca22ac455139511ae23a8a7488ab194c0fdc04908da07ea1f9c6ff05a50c86005800f1b49077631181dd0ecd0bde0058da884870e342d6404d8016003c6ea4029809a00a210bc00b1bb50136007800b0f3e3752014c0291c5201340148f2302b2085c79482fb1dd6030c2c883f70776017c24c8240842f3c8c0ac83f705f63d5c6618eea8053013417b8e2b06420bec70e89751bf2056460e8455043e0fdc16f8845095a20cc3bc87850e4e15f40da8215042e1f7412180290636355a190c15908ae0c8470e8247034628fc1c083311c3d0c8622b862308aa1ff442e8591058620ec00e42f7809a0fcc34683f706d60bdc326805f087625d42c88241093205440ac81571cbe364400f846b064219fc3c7446b88d61e3a120c3f70e4e20c43c287791e5e344c73181590fba2c040928241048606d401482150636365221dceed1de2056424c405f87ee1cd41e681bb0f2a11a417f85c300be0b5c72f42f78d1a1de4341878b08520bdc7988f3702b2265c6f242f787ee078c68482f688531de47778eed02b210964cb8dcc85af08fc16b42f78d1a216c3d4878508ae13cc25a82f687e71a343c286230b220b0c00e8211078708fc10a8f51036a03821a6c3890b2a23fa026c34d1c520d343c5804d0786377421d8f2287873d042348bc31e890d363c5834d1b52087c3bc8e2d0b2e38aa1a6c78b009a0d341e18bc31bc50d3610f877907862f0c1a643c388d210f4796434d9e6a165c79742ad82b2330a026c04d0f1637541dd87791e12265c0ac8f06819306d41ad404d855a01343c58ddd07761e146f0834d1b9a027c6d5843d1bc6377c0ac80c9198637921a6c5471bbd010e02183f481c30d34214404d81c2013410ec78b1e4901361fa872f07761de40cf8963075e190c4cb804d1b1e0e043ab4155833e0ebc13b40e187ea1cbc07081550f1608720aac3f50e5e05541fa872507761e2c52185911e5a1e143bc857b0eea2c046c9838b842a06d418d42f7848e1f8c6618f8f193a19640a982f6843b38b40aac19f0e12204c214842314d5038607087090a8e3cb407087090a8e188c2eb40e18a8e07f41fa872f07761de421285d9033e258c1d786431026265c214804d01c205541f9821d07160f0c3d945d98c463cb42c985d78b1220742b042ad9e2e0eec3bc8ddb082e3b8c04f8e57055a1e2c78d42ad92c6265c32182ad1b15175612284668ba7003449945cf801a0e522e5c00500c60e1c0b185c797ba0fd22d9c38500121dc22d7c5c5070231521a5c24505fd008e1a580228b5b0f340dd8b470f9208fc4e945ab9c0a00346d1457b82c6232a2a2c0051b7910362a2857a81b7108c20680da8b4b091c0d2459f833e10a22cecfd71f5615d22ccc3bb0ef1128e1e684a28b2f05644cb457594562e546264573842a0d8a2b8c00f02ae1b741c287008adf117c28c4043808610a22afc383040311541fb88330401151e0ac800f0a8d15662bf83e68aab32fc077874e8877067c21d45518846131626284128a9f15fc2ba4547843e12b43c28215028208fc441453f87120bc229acee508d2386a299ce1b0a4635da219c463086514be11f821a8a57091c17f4523800e055c290c4bd0151146e0ac80c28a33092c2334515869a048a20bc2c30a49046620b811881e7115c079451184d61ab406a450d866a07c416281988a1706140a44207839a077c2d18b6b037e081c193411789ca045c522450791320612269c4d30939140e1dd86a88a03108c2b4887089eb09241d043bf8702113c1df43ff8ad20cc422680f706d20ffc43083a289e7115c31f44ef8c422932276c00b072913ae15d89cc816f09ac05b44e987761ea2130c261003907be311825f03de27ba272c58f08c229140e6857313c217ca166c25b04a2073423083730599137e11f83a0859f10bc16744dd90d6291226cc0990331135e2b28a9889a708fc18944d1883a18cc19044999eae)) (q (ReplayFast.packedGroup 6 0xac147826705ea101473242f5802e101417a8e62880b11d4728869d20a619bc1c0841b084e180a17ace6705620bd40cb428f852a394a015c267005638cc7178e310b060ac427a402b84ce02741dd80ef012a04042278a170752119c1e2823f04920dec0a6814f1e763cfc24981cb03260ac4015840514d100de78689e31e1d008e2b880370abe118c2a5826700463ae47518ebb0a563a5a011c2670e6e008c7618ecf1b863b2c2a7828f1d99118e00b857104ce157c04a89fd0a7100de31088ad08da118c526826709f6025c01b81b388821a5201bc8991fe60e4c1bd81b3006d15c640d8dd500163a9a2afce13004638222a5ce3f0046390a29cc4670a723b441248ec08753119c67083a88a730b5475c8ebb1c7e06ec4ef418784ce01863128061030e0c2229ac319057d0f7e29c8534865339441ef8bec836705cc2c881b30396064c5d983470d9a1aca0d9d0050b22053c1388c4906520b0435981990b7606ca02cc05917390e8615883a08a8f021c57e831288d7234c6b680051b8109be082846a84a711d42358ab104a609ba29ec53d001e00246b2453d9d42001c6ba4321864216aa29cc009001a353229acd75000a3722299c2e30a470914024808707ca0c4c22781510e92085405181310172337228fc51f1b1200346aa451f800a00246ec43458a3e35840068d48821305c41a281091ea5147e00480051b5d0e7e00b82b1073d12d6755800d1b7d1296749800b1b8110d6006800f1b6510061338308845f05440434133845e1644099428f8b121884365828f080102263108f5b098611d4029841d0ace12d4063808907f50a3e14784a48803188421a43fb826e0fec09c411f8b1606ac1ac8021023e07e420043098c4a018411683090e6e083c18182750666271411681d28a3712fc1ab44dd80a612ac01080310749134630b856b1fdd130629e8cbe897b279c310847309a10dde16a801706ee113c2ea85191d490dde02489e6828b0d0c0a2430b8c4a005c233844f11590b6e12582fe859f113c23d423993e60f6a104c61d13ae3fba0b4c25104b605a403482e9041108be2b38060844f01d40348227056e0b4a0c3c187117d08ae4b9839483b7076c27d82ce83f72c9411c41c98c4a2c9c13381fa82cf01a40e489cc8267169c00e82c3045e08ac099832d061628f20a2cab312da0dda082c1670a3e077c082408d8ada05144dc8ffd087e0b6c7f98823011912665228b2b08c112462cd83da88e3092423343df8a720f7a22ad05308ea394413d83df0a3e0de41e3443b89ba1182146c567035607341468a44886f252c02944359eb63f2c48189170d6506e627d81b88867034c49f844f085308fc2334409849201242278466878f394442643c3801a15ea01fc00d007d015e15b80568733187c4bc433f853a0cfa1b9c00d15090d9619483728683072c5194169a02205a219bc61708650a0e1418808864b231c53142fd801223fa17dc3f912fd0b560908022859b184c779404f801a013a14fc29f0a950a3e1478950858f164c46e41f384be07ca159c56b081109ee4a5837d08c2081c0188052848329144f0831e84030eec24b41fb8b1e0b342b041b79e6e15fc79d40bd80f236aa021c45708b23952020c19f075e010a014c3c7079612445544023802e00a401181b7008238ac1208e1f070e001c0ab80bd03f608043c08e3084831884075c385000e000c40587d9089e32e417e404180460bdc0758023008103ae0148023036e03ac6ab41f58c4215942878437066e10c421041b7804600a40db8e23052a001c020c04103f506de0db800b001e008c01481f5023236920fac00b1b4d06de0118d57004600a40db81f5004600a425a81fb9bf238ac28d8e1c83eb13ec3108e1b1c4a05640618df7018a10d4210853b00a611dc71382470bca0854220808e82fb056402fc4bd197d010617d8e2a8047008c020803d8016001c6a84023808200a4011803d07ee3d5c0be8157028208fc0618cc30e4e000c3f285710a46188402f8591087e090420e844f09322e1c798417d87ee3d5c1598d911b2a056439d87dd1986357411f83991b2d017e72981fb07323c3201ec023008200a401e83f71eae055c661805f02fa1cec0c7c7230aa505f61338f3080bf07d40be84410fe100f631083f71eae36446c5873b149a3572011c04100be0fdc7ab8003106600a427d80410c4209ec0ab803d031e16440118a4d13ce275c1638653085e2f8c53d42c79c9a32fc77e40238b22148c0ab83bb0ef20fdc7ab87271df6126c5808adf042a06d40cd8199004637420c7c15707761de41fb8f570e4e063c772858d09362c0456f8215036a066c0cc8dcb00470aec031802284f700a402083f71eae188413d82c705aa35dc6bd8159149a279c0a08d5b0496275c6c042d58c4204ec17d8d8d149a0afe1cb82be858f35fc17d8d9c84f711a417f83651af509061dd824080bf0fdc02f827b1eae055c0a0823f003a3bb421d89811de50ace29184691b2109ee6c882fb1af107ee6c285231e15063e2998ee6808300a43108041001e002c48c8dd4808300a402083f71eae063c075805f03f609ec24c81591cbe0ab64fe85d484f70fdc7ab827b0ade1cec798427b9cbe0ab4732418f87ee3d5c27d818f03ea06e40fd84690fde397a0dcc6210371063e1fb8f5709f6188409d84b5086a) (q (ReplayFast.packedGroup 6 0x188402c80370276008c04a80ef026612f44f3876f05ce0afc78685ef1e6e3bcc0938de5077a0ebc52a4133812a016401b813b00460e5c0998f0d1de63cec09382ff001a3792148c4bd09de3992142c483075e27ea137ce670b023982030c42b002d01660308058844f379c2c08de083f7008c12583e706261c6410a84c1072a148c469417b8b023c2202cc64d006e04ec011830900b200dc011817b1de23bb477a81bb02260e740a880211ddd05ee01b805903f6091c011822702f60f9c6f18253801a109a113c2470fc63d5c0bd83d083f73b7c78584051e1d05ee371897280b300dc326813b0046016418c813280b305ec02c84ef1c9101660bd8059006e091c0c782ff09de398a0c7c00d09de36aa0bdc059006e092c0bd8ef11ebe1e143868dcc82f705ec01b417d8fd637820bdc0170c4240142048621200a00240068d51004614cc6f1857f1425016601b813b00463b7c78587e30e320164729808900cb156478440599e161f8c3c187a70f0a1d2c0dd824719ae336c09d8ca31e9e0b2400b8dd5069603bc1558059000a393c1f88065091e0a143b54037806e063c0be817b0046099c0e4c28d09c905f60bd80370046188425e858d0ea613bc76888bd02fa12620bdc03702a6063c01182671e1a3cec0bd802304ce3cfc2c183db052a04242cd8d9682fb0f4c0fd4037806e01862688022806f19340118061006d05ee1e9893f04b6089a01bc295006d016e194837e806f054c01b8ecf1c863b04769858309ea0ac400b40378046185c326810902f6113c01b8e631ca6399c72f8d5d0712016c0a882f115ca398201bc017006e3b7c7788ef51af2166c24b417b86fe2fb4728866f066d00de077864d049211c405288d30e8e1e9401b41539356008a0a2c1630a41020e2278082804705ec01140d39af20ff424b404d942e0b643744023804601340a28e0904a6034c0e48e97063238fc12585710615034e18c8e3f0a6a034c00b4145804601340a2832102a60c640e48e131bf238ac0be81b984ce38c20a9c1450046157c0dc804c828b0134011826f028a054c007862504ce3b4479883f507763e2c3c28a2f1fdd076e001809c828b09bc011804d03b60a440078319002e0ab47658e5f000614643ec844f02890ab618c800f055a0b6c0ac8a250b02017c1af8e6085b718942d8857d0b0224742b042ad9cce3b4c0be8f3285230c647298ec3049614ac185426f804601340e481db8a6a06e64e586530c4a076c593404d80460c640118017009a3ae470481b904a7099c75d41b99c7e034c74b824b0ae20bfa069c5710865013600b8023009a034c0dc8e2f0642387c718855f08e638cc0a28583097d06e60a9800f00061f640dc814508e63cec76884691e610516312814483730b540c7c2671da1054e1338f0c81a701340698e2f1c3e157c0158e3281a7013401180d3001e0afc0a9818f1c8627c451281591cbd063e1dd8785092e3b3c12587dd1e5d054e79e8e6705b63b4a069cf0b1ca63b0c16a81531e1d0136011836b02be034c0268e310e463c340078432809b008c0698625164e312411f844f009a38bc23d80491c65013601180d30c4a2c9c624823f089e013400784671cc611ec0248e66809b3c2c23d8f0f00931f9c16183f28047008c024804d08ea252c029847506fa3944255826704a60e92026c023009a01247518edf001e39247518ec1020a0824779410587761e1412587dd1dd90126011804d04ce3bcc70e8017009213bc22a40499c923a8c76f800f009219342c78a45039a278455289a08093279c024844f0e2a119a026c04d0642005c082855f1c2638cc158829508f237e2082c023002e01347048321020a13bc0c74105804601347048321020a063e71982b1052104164f3865313ae29140e6875104e218ac27d842e809b01340c78e3f04ce3aec2778ebd002e0ac40828e970ae20d6a082c4ef1d7a005c15890530ae204147e5823f08d9063e026836b002e09bc0dc82b1055a0a540c7435b89d23e3a0c7ce4307761ea47c7818e855b008c00b81b905621a0c026826f0523163c52281cd08c2099c11f829102a22db43d18f8b0246066c0cc901508aa09c20dcc04d04de008c0dc82ad09de152a0dcca45039a118411f81510b1e0a3c1fe81b9055b0a5473341b989de06e46ae428f8ef21ea4091835b16d909be00780071ca636144c2905304de094a04ec58107cd01360118017009a027474b828f1d7a15c41cf428f8046013400b809d1d2e08242b88376813b3a9c04e8ebd056215c41dd828f0f523aec5b684730c3a08fc282409d93ce01244eb844f1d76092423381b911a501360118017013a0ab4026839e855b106c156409d8046005c04e8267056201341dd84630d3514ae0058dd4813b008c20d826708c6119c227809c88c708fc1248a451da1106e00780071e1e06e46c241138376160c0894405848e0f62147c2b1051d0e7e15884788057160c2d840238056008c202802b0046106c7098e331c5e160c133839f1c61106e2b8802b0046106c2318ecf04ce3cec249c247002e0ac4236c3bb0d35118e2c1842707cd106e7698f3d04ce14ac79f434b9e160d2c76144059d823bd47788e1d0376099c77983e302a60f148298e4882a7092c1ec407182a601c217ac24507b10a3e2748ca2805715c4011802b1dea0804778402b802e) (ReplayFast.packedGroup 6 0x1f401f80650132006c04580bd021904462f58e2e817b091c03e86c9035202f42d2821f042a1e144d740bd80fa027c006823d017904361238c7718f615c475a8e0905fe086c1ad81b9102e05840ae82ab054a40e200dc00f05aa006c79f8f310972056410d863f047e044200dc247001e016416a801b1e65026600c803f0116026413d8de48133091c2a380858ae21172032c07d013e04ec6d58e65001a01940eb854a80cb0164733403f8032022c011803f01ca021478782b11c3e26145308e52807f0064045807d00463c34123803f1d4e026403280851e1e0ac427e85830b02288c2278f0b1e1204cc729406580ca3c3207cc1290331019612382eb04fe21dc03240998032022c7868247200e0e84787403f848e0b5478782b11f1e1e947ab87dd1e0d0066045801901323a5c01f90071da616045018ecc8133022c00c807d0132027c07c80b70591006601f808b00320434011807d013e390c090857d200e042476980770b023b340f28423018a08d20f2c2b1013e390c3da87f70f5203b45b6823f11f904362be808b0eda15f4007807d0242022c803810d021e25cc0f285db10e6108c30280c510da0c4434a824f03aa13dc2e441e5a00e04842be810f12e60854803810f0ac2089418d84190c4e282a086c00f013e15f44f88e67148a11840e6843b056208fc0a8821509fa0a3c3b080db10f10066090808b00fa3b0c70f8019016e03947298f0f0ae225c200cc08b00fa401c090802306d6006478782b1021900fe045807d03ca027c12980f9130a022c0f2825300fa027c07c82c91b863a5c5018ecd007e108c11e8c568593008c1e08ebb200e06f475e82b1032e043c75c42bf81b61052129c5b103cb022c03e8ec30782008c1b5900700323c3c158810d132a27fc7858f091e0e137c24e410d9e1e3b0c7868a231ca6065c0878f0a81f3390c1e08e3e81333b0c1e08ea6811701f4045809901f2043404f883f132615ac0dcc13b1b6e0e34539410d80fa022c04c899d01f304842b880f9013e0b542b1826f0776043440e81898b023cca086c7850ef2156c3ba838b160103e616a8f0f0b02094a04cc08b08ba15ac2b8408b80fa062404c82c91d86027c7218dc302421ddc48e85811da603e41c083930f12085404540998ab601f415f810d059e027c16c80b70c0a1ddc0ef868102ce0cd45638461039a043c05581b9033218441768099091a00d444881e485b31fb471f42cf8fda3a9a15fc55b00fa043415f809f001e291423081cd087608fc0a88215051e21e4211831b0ac6089439c826e857f04342ad807d1baa291423081cd00160afa086c07d00460b3c04f82d90ac625cc3bb8605018a20bc1888393011608ec03481c51399022e062855d0ab60c6c0e9808b011e064c05786cd0bc2043435c42d99cc615fc2b18a42859f3c2c2bf82538ac63c220c4c25303120b262b58e968313156c011818908c207340b881751d4e36dc4f580b703be1ddc0878681068e02ac0dc81991d6e0bb404c8ad5007d06265638eb500fa062401189eb1d7215c405b83db10f2108c41f822509a506267838ea71e16215c7a9818909a50b065228461039a0afe11f8151052b087c1474225842a0892129c121043b15c41ca407d80fa0cbc2b4807d80463bac782821d04a601f476482951d6637740068023132a075c7944295804601f4764800f05aa3cac02c89951e5101f601183c11d66003c2c78a4508c2073411f8151051e179403e87d7042a0e040188bcd0a99094e0118eeb1e0a0a547648253057e3acc2b38f251bba38a400683af099e0e041be882f089e175472e42bf80460b5479585810ac63c92129c0231dd63c141f382531bb90a560118eeb043a008c78282950fda3aca14ac00f0ab603a65228461039a08fc0a883bb051d01f60118e2906f60df41e283d5089e0ea472e860503be01f40b3844b01d221b210ec0231e4e3c1414a85830afe087479542ad83962c5214ac02305230f6c3868ddc850b1c446e7427f8f56296213dc00d08b9099e22d83a8846b21b411a869503aa13dc06c86070b8108264f2895b1c89043e30281df02ce0cd41208a450412043c13d420984820bec13d40ab858207342754035948a118419380ab100e0bec01a41fb889e031421b41b98b1a06e20edc33f100506e60e681df139a0aec1a4418f82a20a3a0c3cd9502a7160c6cc41199d763ad4751887b1ad1042676785831da5040e5008581144d01960328f0a8113285c081837e80b73bbc6e68eed0a9e3a8a01bc0050775008e01b8187004500de01b81b9006e3874011805b06f215b46fc824902320224709810905c504ce1be894b1ca2137202dc03700b60a546fc405b806e3874011824902a6016c7098109006e07ec70f41098dc614c202dc03702a638cc70e8249012a19340118109039238bc167805a811b00140ed4037924200da044c02306f2023202cc2b106b500de133805906d600dc39180891e1a399479f818f02663cea0c7cf0d00460df44a58e510702379426e800d050a3cda099c58307b61c346f24037806e04ec01180950266099c13f4133806e0224099805904123c347798f3f1bca00341cf8016826700dc09d80230802022402c803704ce3cec77982f51e7d022602c81330522016409980370276008c1cb8f0d1cca3cec0c780890776122c79b4133802e))))) (q (q (q (ReplayFast.packedGroup 6 0x12b43fe8215052902c61be80b117d90a56227849f15aa1042120cef1087a3bba11dcef1136e3bba0d9c45b08e1045608a8ead0f3e008c2c88eb300320c940d981cd148a118411f821f0f522db4151819903e2168a0d9c3251d721e2c21e8eb682ab09046b441158f3e06cc08a8ddb003237746ea83250b2235443c58de11bbe059429f8de3039a291411f829480a714dc2278052822b06cc11d801902aa045404a80410f16290a0aac155022b36141fe87790f163c2408a8f0682ab0b9c6ab878b1c5a055471542e780160b9c03183fd07d60fdc00187790f521cc439383731e4621cc2df821505eb108c048808f01be02e4025835100490b9e0058d5d0f16364c6c8854f1b2a2c340e6843b078e168c10a8645066a074a11dc23b1e060b9c78b423b9e0608ec7114155871205940aa423b84760bae0058d8b07ee1c9c1b98f188477395c11d86151e3a401478c856305d50bb61d7844483871b840e681c285cf027c00b423b839a16440ef89cd04760c6a0d9c9210366008c6ed41b385ce008c7118f030046002c00b8f1f05da395c27d8621166a3c6c0cf83af0762362c06281b285db27f423842e78046039478182ed05ce3c72176cf1913fe0bae2a78f1a85cf1b840e6831f0d4629045a840418016010216dc58706ce17cc01685f485b3166456f42a5801e0a92167cf270afe3c92164c5b50cfa0c02152c0071b0d09ee22b883484ef105406d841284e3096c034426d9e56160c7934267935a13cc779425387ca1e9c1588b6d0a4e12220c5c383070a364205dc5910c460b0c2b080bb0316093e609863b0421090e00184e083f325bc0fc8c28816312ac05841fb856e0d220f9c3010c5e0d02099c1331d5102f675c80bd103602f40fd81f30ee102f67538921017908d622f891283cb0efc2e140bd817a3ae2099c00d1b7503ce1c284b6817b3acc0f280bd026603cc0fd881b02d5079675981331d4602f40f2857f0f163ada0f9c3831d69079640d87068267286c05e834f043902f675c8ea71d6602f409981e5003a07ec11f801701e611644d980ef1c1103ce00e823f03e603cc1318e3e81e7382474b80f31d7507ce16189ef1c7d079605e8ea2826704cc759415d8b3a216a099c13303f606f455e413382660dac017413382660ad475141339c7e3a8c1b581bd03ca07cc0ae813281af09243cb40bd9d6602f406b824301ca116411a424383f6286c09a4241800a36da05ecea701ae02f42c8801e846b38244898856817b38fc0fd836b07ba286c00b81bd01e202f4288823505622cec0c98af31d2e06ec70442359d3e090c70840bd802e07ec75e82b11676064c06a8d6901f2368c6d980bd1b71089613580d50e1e07d60f58507015d035e0fa8eb31d7607ec55e87b1079e035c00b41fb879a38220facea71d6638fc0f98db7000a03dc6b441f39d76115c0d28e0883cb21bc70441b994360e52036c06d11f206020d2c3cd0b8505d6331890882e311dc467415d84be0ad406281f31562120419e41338a8a35aa082c43f06d902661e68cd4805f3ab40178ea318f631dc75a815d1d4e0e0c08285cd01323acc09986831b6e1c7c2e98a7307560eb42298451102e1f32099ceb307063af40b88ebb037a1b9409941719176115c3f08fa902c3339400b40999d6a026475341058706041475c4099903602620aec6b51d450436218895881c71ff42ba402f9d5a00bc7518eb501c63acc0868ea70706142475d89690267238471f410d9d66043475d810f8b1e007a086c2b90a11038e75a89211d4e0e0c334844f1566108c2b8851a81330e0c04c402f9d2e00bc0718eac820b382440d80b281c73ae47048eb501c635a41e68135048638fa071c0bd1c1102ce1e68770805f3a5c7568ea31d6a3ae475980171c120f340dd802f1ad202cc753838301c616b471f40b39c120f340dd802f1ad2041471f80b31d760f8c75e84a303ea3ada082c1bb079a2b247f6840681f300141ca40e3879a294205ec3cd037600ba05bc387101502661fa880b1eea113c2598356811702fc23e826b0f7901f615c800702ca12dc05c89ba80cb158c2e2405b800e05941c48adf05fa009c2bc84c713820eca00cc019002d00fe1c880231a8a0dec28b83c90a9212842a0826c806b0564089401b8016379a00cca9700fa006476f801b006a3b046e687110ffa27fc7778a7307020df42278ce51dea0b544d58ea2806b006c00c8edf016e39246e6800d006a3a8c0b88a0d1c3a053405c80ef047e103a01ac0191dbe3734006801b00061c3441e877913fe3bbc0cf83af132e3bb4253815108c23bc200dc0191dbe3734006801b1d4600d4760845d13563bd42c08a031ddd00d600c801b158e3a8a00dc01900fa3b7c6e6800d1de6008c00d8ec105aa3bd44d8845d0b063bc4082863f03f6392200dc12100323b7c03e8dcd001a3bcc70e801b0afa00d477a85831de2090408783c504ce392201ac1211b9a401c3c588c900b6067c1d78ef1148a118445e815102ea05cc13b82710c220e0401a837c8037006476f85cf1b9900660458019007e006c032898500fa027c6d58e3f001a11742be8bb880cb16c42be876c8037022c00c803f013215f403e80650036038c08680bd1d7a15c402c40e380ca3aec6f2800d025208fc13e80c513aa038c0e98803015e03e2094c21b15fa0692086c0190d06) (ReplayFast.packedGroup 6 0x7340d6831b05ba0662055ceeb07d21d7c00187fd0d1a1de42c38461039a054405584ac82a703a403080e506d62f1476f877107063bb2074c2b901d2035403080e5008e000c3ec815b0c2e054c79783831432202a0adcf0b034a113c1fb87470b160e542c18f0f02b6005c72980d70b7a3c320adcbe509861e82074c061031e03a406a815b00c1079622c84571cc9056e4ff85b102b61e2c136415b80061f940ad821f1e75056e00187e5199e026479840e981aa0184072858b0b7a000c3f28f051e16026478640d581aa3bbc06a80610d1a1de43548ef108c2054421240d581aa018407280e9031e056c0a98f3482b7063c34686a90082378a074cf09031e109c2ac8f0a81ab018406a868d1dde0184354815b1de1035603080d5031e0aba06ac06101ca011c0c7868d072a03a400187e5002e027c0f280c501aa06dc04c821f91763cba0f2ca430d52398a0d9cf3514e6378a074cf090d523c2a072c0e901ca38720cfc00301c5039607281b3154a06cc074806108c20544346877902463bbc0cf8dcc83670394074806106d62f140f2877081cb06cc0728017008e161c0748eeb08c205440e6821f00060fa425687790ffa1d7c055c2150246066c0cc82a3015626c413b41b381ca03a40adc46102a23bac7778dcd043e056a072c0e900c206cc2b28eeb1de206941ca8457052a039477941b381d208ec77540e9924203a471480e900c20dac15280170366291411f842b178638ca152c0e900c20dac7178503036738b42b281b307fe37e20d9c6c3172a1b42074c061031e018407481b31e4d03a603082a50aca011c00180e30b16005c07b801f01d23992160c4611e4a259c6ee42a5854a0ae60c78060855f0b3c1ca42a58f3e08aa0c7ca4508c2163c0c742959de2160c77a40e38fca038a147cf010b023bfa135c3871e5d099e0d28f3c8483117c0d242258602378a103cda10b02367a075c6971945022e5098de51bc60fbc6f34047811626d400b804701163872023c08b00c2081c02386171af203ac76f40478dd61f947758d791dbe08940238ef11de61f7c72488291dd9081e490836b1dd635e41038b050b1e2f0c00f8266844b35e40878ede840f1c5c776418b870e0a520a9c9fd0349043e1e686dc811700f400b80610116043c10082b107d21e9c5b6823f148a38ba087c2b10d1a1bac1f487a90fca1ff43af8b6d047e29140878d9502a63c9c2a98921089e2bc4785415392e20374731410f8d1a125a045c08b1c66022c030810f124218846ab80eb1c3d043e3cf8d571c52387c04f838507ee202c6fc8727089e115c1578e3081170184045818b02a6043c79e41538d1a081c79e81531e1d081e37587e506620e0479e8f2b0b1e007c6268f3e831702cc1c083311b320e14787408b8316022c49084fb0aa6110434a811b148a0894785408b80c21a340c5879f0b22022c103422585ae3652103cf270dd63c2c04f87e51b2a398c02382251e75062e03080b30d1a06cc0c586a90f163c220d9c2b90165063e0e68151047e1a3414740e988b206cc058c1a51e75018605880611d5902c60308ea3003202c401180611d6638240aa801712e2109c1dd83e9031e38fa058c06101623af2030c06101d23b8a06ac0d504d602ba0fcc75f0f4e0a92087c553154a12c2074c0b100c23c846ed800b021e163c074410f9e3a160c069c4ed1bb501961f5875d0972090c06d863e80c301940308e1c80cb02c4030806501a63bb40878019136a05941c481151b99043e00c8d7881a700640698edf021e3bc2032c0b11dea01860588061003201940cb801903f238bc5228207002e09ac04f8df883f3387c0878e2e832f008c71440658b9a008c0fc8e291c66355c715858307b60f9c1f287d70ef62b7c0cd81971c3e090417e8e2d074e162c03241978b0615a42268017056212e434c81970c2638c2152cfa901b909062c0807c831f1ff43d4875f01bb0ac425c8ce501ba2db20a9c00f0b1e022e0e68a4508c208fc0c740618032018401180b101163c8c7828d8f1e560a940b281531e4e163c0e68a45047e0ff414741538046160c1ed872b06e63772045c01900c202c40a9808b0482003c16b858f05810b5e0078f2f0712059408a8de2852b059408a4241803236542c781cd08c2168c196850c81173c3c00c8d85000e0a5404582411ca50a5600c8f0b040f073410389a882a70a540a9802b1bce003c1fa872506e63cca0a9c00f02a60e5214acd85000e080478740dd85ae037203ec16507120f6c1f383e10fae1dec40c86c080c3006401180b100c23c8c6c7807d1e4a0bec2b282e71e4d01f601182951bb9018603080b100320b6417d801905b2001c1ca800707fa1de43d485bf042a15f4184856505ce01f479743099e6a007c08b43018b06379a17dc00707fa1de43d485bf042a0e542c1807d1e650b6616c8d931b2a27fc08b42d99b26366400b82b10972065c4ff8d96852b001c0cf82d880c302c4030829505f6043c6f142fb800e0d3c0cf82d910923cbc173c995022d0a56003843c848325c400b4061803201846ca810f821e045a030c0191b32364424e823f00c1070e2178866822b018c2e340b1822a3b8c08a879f00463bac00c878b0162070c00c853d048102c63c580190a7a16441208b0d039a11843a885a3135226840a881f103321a840588ea30006)) (q (ReplayFast.packedGroup 6 0x34a024c00f0c4a097c31782c906820bca021c0470002010c0118f1d1e42160c01180d28087010c13080231e3d010e326802ba0220b2c0244001805638a4023802b0002010c0a38f28808700ac021800f00c202ec13686f681770004015804704c23ca2000c02b008e000405d82531cb902ee030845f0056010c007880b07063c8a000c061008600ac05d826d1e4e0f340008f228177011c01580610c9a010c0078106813b117c04e4061808e00ac03082b51e5101860ad864d0056010c02380611e2e07342c78a450ea2377412d89e10e1a06fc3bc806903f60b02030c00f03cd00ae070802b008e02ec71980e31bf20ad4718804704a6044403040e381c200ac05d8e330086003c00b84b9108d02ee01580470176098471840bb8c9a02ea070c047005603846fc825f01c503860158043001e011c71182b51c62116c00e8e3301c207342c78461148a1d4400b815104b6278467281bf0fe601a47c582b70a290386719845b1c5e11ec01dc23f11b1007615a8623003a0b0c074859102a500ae0fb803b01da010c02380bb1e7e0384732825300563cea070cf3f06d6025422c848510423cec586801701e22e2205dc04701d2038201dc0ed0086003c02380bb01d205a40a382531cca051c0e68f1f029e005c12d89e109f206fc151803a82d303a40a38f3e81db1934021800f008e05bc1b5816901d2094c24280ec82d305bc3268043001e038400b84570f3a099a070c043001e011c3118591003a0b0c1088169042a071407040ed81da005a04ec09d008d05be021800f008e02ec0e68253002e05bc72b80e90b1e0734326820082df116c569846682a7093c4df40bb808602ec02340e584be1ab437e40bb801e02ec1ca836112e5038e30c8b26815707bc790409d81560072021c09d1e0a027470f81f7008501863238016808702742b88061013a010c07a84f31e1902de78588211e1d010e02380e9008e0b0c4f78043034a3c2a04ec061013a002c6ee800b1b5200f4023802d008e0ad405b856501c6002c0a940e3808e188c05b85650016379416180e313de005c3a68dab171e277205bc03d008e00b402382b5007a002c023873302fa039204ec061016e0274023802d03ce011c15a8e29020f0b0c4f78e5d1e4e0904794409d816e041c02380e906be000c795809d1e49041e05b80611c52011c15a81e7058627bc0838e5c82d7097c0b54107820e117c7a38f431b360e1c059416b86820a6405740b7808e02dc0b5802d948a118415a81cd0b1e03a412d8347056e0b940cc8211035a26845d0802d0a760784193416b80c2011c15a879f045615940cf81dc816f011c15a806106d6011c05b8253090a005c0b5825301d21bac3fe87e51b2e06c45c38ce51e9505ae12980e901da38ac6ab8e331bf20e1c0ec40ed88ae073458684f30b8612e41e28e67064e03bc59f823a816f018405b816b1c62011c6cb836b020e113c0d88abb01da062c6f78f4902de0c120c5c18b1bc906c622c8e6482d701840b581111c560b846ab416b88ae041a05bc047058627bc05b836b1cca11640b586d1016206c41c38d58816f115c0838d57016e38aa083c1a5101609ac6ca406180c2041c10b423b973e292a083c1070ae2018201fc32f0cc600fa083c061008e0ad4083803f007901860308e2300c208ec70f8117808e0ad408b825981d2011a11dc06102b6087e088839482b7105c0234061843e3c5c0ad8047028e087c0ad8061008e08ec129c25f148908ee14d8f1f0ff6395a10fc15b00c2011c0a381cd0b1e08062308a4504b627842f986ab056e06640d684e483ef0ad402341ef8b063c720f3c26d0729077679d82011e7d056e030822b06c2011a083c0470dfa097c33181c5015e0534197850681d340442c681cd0586118426c833880c301840238f0503de394c1308f0d003a116c055c429002d01860ee8047808e3a8c0238e090156018407440ab815615c2030c0ab0ae202ac0838061008e056c31084271d6a063e3ec87e50f19056e0238ea6820f018402380ab0ae23a9c3c584270fca02f475987391d6a22ec75d40ab9242011c055810700c202f42308017037a05cc0c7815b017a06f40c78a45047e163c0e681e704b206b40cc82a30f9e03bc71f41e7817a073452282db0b1e197c18181990b6e1f4a0c7c0bd148a163c0e684b1117a26840c786ed0a76147481f8326831f19940b382531d7903a603080470d1a1ea40748ebc82cf3af42c08eb6820f018402380ab1d7a36dc6b487b90f5203a60308047017a291400b823f13a102ae0238061178602f2023c04705ee02aa023c04703ce02aa023c0ab0ae2248405585710156002c6ee804701d202ac00580611bce041c6f28a450fbe005c11f84ff1b55041e22b8a4514ce005a023c0e90156011c030800b1bba041c0058de71bc60f342c181350a2236aa083c00b020e15946ee81539bce378c6f2858303ed041e4b983db1fae37746f180991bc903a6055879f0ae103960fb8de4815703a4055858b20dd02ae03080ab01ca14c437b40e580c2039405580e91c3e38ac1c181530846041a0a9c621083a113c49940e981563874030818f015603a4088899f1c51044671985831c5d03a60558e290f1604444cf40d590b20a8c13d40ab8156035455281528157054c07480d500c2011c055801682b7077c30281670b0e) (q (ReplayFast.packedGroup 6 0xae7e480a8803700ac00e801b00c100d67718bc50269006e037801b0b060e540058da9006a377a00dce3303763ccc00d899080df3cf4037857d1bc6002c0608f2e80df0e540058de280c33c9c7958e2902260564791402b803a15a419886b5132a0e040158f231dd63ca40ac824700c239740358f17152e065c6c780671bb90186198838101ee38a46c787e900c63772015c6b50ad226541988381003a00ac0ac806100de0794102812701923bca037c01d089a1ad42b489950056018405e815901a62a5c7718f1f1cae1cec22d8a7700de1e143488ce281a7007422686b50ad226540158061017a04ec139815902fe3fbc06980f1002e12e454f40d3824e0b34064c24b1c9102f677a8f3f1cce049c39d845b01421e0a030c1590b1e02f407b8060817b0cc41c08569132a1ad477a8f3f1c66068c7908a971b32019c6f3402b9e661ad47768569132a3cc412380bd1e32115c01540bd9c560cc41c08a971b22377c0ab806680c3005c03080bc8183005c05ec4b902b20eec1f580030c7e12b43bc87850eba1ff410a8123160231f406480da81773cfc2c08f3681633c6c2c08f20815b0eec78d84831e4100fe2b285af13d100be017844d16260cc440487d3047a0a8418b803e814b0a0c021409d867e0fea021cb131012010c0f8884e81130724000408583fa0822041c5cd058d01b601183c880cf001408a4061807a055202bc4350949013630f8056808708f44dd403f89520a7a016c711031d0076704801d1d6600040168e96805f1594021402d805e3ab4016803f082e00643cf8eb91ad201340a28eb4805b00fc030802d009a00fc0dc402d807e2a5c75c8d691d6a00b44c4406191b208fc35a8061096a0f64099406185fe3ae2026cea7003213c201fc03f17863ad47538417003235a40b18389001204546db403f807e15c40268ea3003235a40308ebb13fe184c4ca8167106e0dd411f8245050e38fa030c4931d7901361af8167072900fe2b48fef0c32163c00f8a971d7a046401f8784805b00b43c24047984a219c0e183d7071e019a021c3b708920da201fcfab005a35142278160805f007475980011d2e000401f836b005e185405e858d00863aec0238ea71d6a091c0f188bb0f4a1fd43f080d51f1d011e1238615017a16342b48eb503c61e943fa8f8f0546057413d4043817a163400f8046807f000401f836b008600ba024c3db1fae0dc41a984d4807f00fc023cea70ae23ad46db80030fb202f42f688051d6d00fe000836b005e00fc021cebd1d76115c123802a807f15a44ca80bc805311647eb874b1f561b1c35f89dd082200a420a402d82aa0eea015c4fd002d007649080231d5a3a9c00e86210055007600e81670002021474b401d9d4e007430e80bd15de164c509800d0006063c412401d9d7600740168ebd0ae2124a016c02d1d4500ae75a8571005500b6000802303fa00ba015c003031d007674b8001803a011c00082b5005500060008023005a02f4756402d808e051c026401d803a0004759802d0002008c756402d800202f40fb8047009a0004759801d808e0ad42058047003a03a4000802d1c1e102c00e8e051bf600fc6f8845b1c2233943fe87111b4500fe1298046805b000475d840b003a0004023802d0002005c01f81bd003a116c07784150fea1d1c38a80a480570004704800100563aca016c2531c7d00ae00e802b005a011a015c047000200740158e3f04be039c0a6814f030a0a74057402b803a011c016803f005602542428001023a00740238017037a03c40778a8701fe0cac196825b009100fe12c801c8057045c00ec0011c12000405e804300023acc0008eb9008e00fc00080e50056007404481bd01e2005c75d81011c7e03bc3fd8a910daa12d2021c0011d5900fe0008eb3008e00fc12f86fd03ea053201fc0010056011c00e81bd064a38fc3fd8eba8057000405e8047005600fc756402b800202f4756802b00c2011c1be838f008634c40604061808e010c128849f0181010e12a814f029a07ac2b08185032a0a5c106402b8c32011a000c0470002057c00080610086011c036802b009a087a015c0e9005501b60218320809b03a4026406192420002024c1d10a15010e0238043028e011c0008043009201364a38625004607342c7806101fa01345594061804606044af806c809b0d0c0304049808e03a4021c0470002057c0238001009a010c4a38e628087011c0008043009a02b40158083001e027455d844f0b721f6c7c58048813b27c437b4083808e0004021804d015a00ac312808302ea097c2da8abb05e6084c227816b03e60af42dc83470fb60c947c582c8810727c47298083099216e2026c047056a000401183dd013a010c02380ad002e02ec007802b0162113c5598181095e0134077847f05460b4c31e8f3f1e760f345418689150102ee4908f0c813b010c02380010c4a0274007845f0006069405bc18f1e5d0276021845f013a02dc0008047013a013401180bb07ba010c056801701de0c544ae8f351e721b54541409d8086000404e89210ae102ee000804308be011c00b80bb046a378a05dc00b0b3e287c233406189ce132c289831e8087011c000804300c2189401181cd0b1e158405d8ddb05d6052c12a817306ca09c205dc4030d2501860238001008603a431280231e423c0c1b38f1b0b02) (ReplayFast.packedGroup 6 0x1c1b18a1f043500d625c80168067159c03481af04f100ae0b887f108ee0c7467f401591aa0052014c009077100562b58015005600a400d80e5006608b415e8139026e082c0d58151047e00c40434033803600ac782802b00363b7c5018029003600ac018802b002a00a400d80f507b600cc32a8fab018a108c20a80530d2900ce00d80bc802b00ac014801b002a08b404e855d0ace084410782bd056e08fc0e9829300d2069c0988031045d00560158029003600542b380331e26361c6eb808d1e2100ce00a85670052006c0158edf006203d41f383db00660e5432a87631f56085428f8345082a0ac406d401593aa00a400d802b006a3b847108f131b0e375c73f8063000a0ac41fb84430e4e08540e981370172005201ac035003600ac0148a03006100d600d8085003600ac01480f50052006c1f383db072a151c01986550ec63eac1a2821503fe0afa019c3e7072a1eac28f8051068900c60bd8f0e805700a409d806d045a013c0bb803300621574108820f057a01340158274806301b4018804f045a00cc01489d501ca04e409b80d103a60af40d581510172082c11f8087006a0294294806b04dd01b6018802900da159c037829080db280c0148031009e006403980a500da27540608245014609ba052cded0b0237a2039c031009e0f9c142803113aa0b8c03980a3818a08f40e940739cb201cc6d6404f940600c4014804f00df3c942c08f2a809f00c4027406d9df2160477b40359d2216047474031803600d4037822d014605dc01980310aba084415e8a30806308b4019839913aa04dc06881d3019a00c403640a3845a02742ae8211041e0adc0e982930236010c05383c6813b08b44ea803701a2010a037c56b006a00644ea803700de022e11e804280df280c01a801911a600dc1ca89d5003200a400d8973012601bc05d81d700f101be39f80bf04d20fe41ae4035806a08b4014806f0aba159c108820f057a0adc11f81d3138a01a40d381770262010c65781510d56098c51d8973010d01be01a822d0052275409c8137006e069c0d5815100d2034415e820b047e01bc058808680df050404387851eae09bc514888a80930ac41dd80650f522c6a021c08b03a500de119833f026d00d62b580350052275401b80e5047a04dc09c81d302a206ac062806f0092010c771406f8a6209bc037828f0aaa005a03cceef0b023bd2037c245013e03046d8404987b6267c0068a29009236ac22780a4806f275401a8029047a04dc09c81d302a206ac05c88d3015a267c01b80f311cd00de0eb80f3040d00d62b5803480670ccc06581d2805700ac062855b025a04bc01984cd085a066201ac037005227540728179047a04dc09c8151035601bc03c897301ee0b8c01a40378ad600da049c0fb0b1e0b1403481a7033101be2c780fb0dce01bc31685f280d70034035408b94da138a014c56b0fce00a2016c00d005901ce00682de805301cc014408587be0e52014c56b0052006401bc13b006d00a6042802914063b8c7768eef049a3732042c02900363b7a035c0ef081d013e1ca800d0012354a01bc809047a0272014c029009e006c01b806b024e1b8c0fe801911a60e5443b81d7036d01ae2c88bb8806f07f400c8e531e0e36141228c050f0a00dc6ea404f805207f4341801b003201ac46983bb07ea1e144188f75009e377c6a88da910f626240b18491069a022a027c06b11a60fd47ba872507761e1402781d71e62365c1e18e3080d7387c7838dd51b0a018c0b180050b8e086c1c08247017e3c32027c8d30c361e4405f8287070208fc0738355180a0ebc6c9402b88322c4a014c0291e2e00a4027802b002e027c72b404f827600ac30a8a0301fa108c78d87091bb500ae00d8f02805320240a88a030052006c0498f0500563c941c1813b01463c9c027808502821e143eb85ed1b5a01ac6f540939012054450186150052006c09d80fd08463c147918ddd0126003402781e9048e3ca2051c41f1eea17b46ee40939e4a0e0c1788f26809f186c069402b9e4600a62c8861514062c4c404823d03360544064802b012600a430a8e611cca397c02780f0805320240a8801b0d06394c122814119ae336c0148e1e809f15fc20f85fd103220e406a402b8c2a08f40648a030056013c0748f30809f006c786402b8276185407e842310120544589819b047a280c071804f0706034c01580ed1bc23cd400683570146146a07ec23d18ae0aca076c38302a20bc4717402b870600ac0d9404f9e5a377c1d7800d009e0fd2071c23d0ad6038c00d8e1f13aa006c03c80ec81ef36ac6fc8e63001a1482078c0d31cc503b66ea85cb1b0903a61c18de514e63cda057c0c5015e1332073cf2d14e6377a072c9d504fa05e403440e380363c1a070c0050005028e05185a8805700ac66740a38ba2260c3ea4093848a05043c287830e963eac3d384590146230420a8b6d0172108c25782a30126075435c40d58b4215dc35e867317b1034e1c186e101a608fc191866b089e19cc5bb8b8c81a70504102877d089e206420640c98ad6091c333845704fe108c42e899a8183003409440bd85c6394a054c3c50bf6111a052cab1061a29d2021c3e705c609fc72d402980521e1200dc01b05aa0074141813b00360b54021801c80df03ec2fc401b9242006a030c1891e59006e09d80a50035)))) (q (q (ReplayFast.packedGroup 6 0x77c0188333005a225a012c00f00c60e141fb80030a5a019c3b887270fb20eac1d683cb004a0d5c24a828909b500ce1118333018e074a018cb2503be01a412b81df02da0532016c567014100ae14c829d026d009e2be8215046608dc22180fb140d0026013812b0011009e00080271d9a029474b800917863b0c7098087001d009e04c800992e6003c008857d001202c4013802d000201d40e68751011222f425880690fbe02041be8e51046e15b41d280cf18e2023a013c0090162009c03c800f002a059c0ab80070186086c137823f048e020c05d4027801e00540b38157000e18640284009805600b4004803112e6003c00880010ada02044ea8ffd03be022a004c531069e25cc015800f005a00041de81cd161a01d4008807b0012089c1d7806300660f144c3400992e600ac0078385005a0734004822700c600cc1e2831f00721f6c01e8151004e3cb43958831015100f62308972807300040e6800f00121c943978f75004e0d5c0a882f5029208cc1168237061e024a019c5b3001d00b676985811d9900ae298800f003600c400a816702ae001c014c3850052171c02a8844801f01bc01680ab001e16047698015003a006c01e8030801f01bc01680ab1d9a005400e80390056006c018800f1e4a028c030400f805a02ac7668015003a01bc00d8031001e00e479c802b006a211c279826f11c202ea015c02d00de01e4055806f00563b4c0168032807b0104113402b80de00b405585811d9a364c00a801d007a00c4007801700b20ac41cf80bb088609bc015821500ca3c9201ec02d0156160400d8ecc807300b403780b1007200646cc85811b2500e6037802d016202ac01c85811d9a00f400d8030807b00b405585811d9a00540118f25003a003c00b852504620a8c032403980de00b40558ed300673ce400d8053006201046f3402d805a02cc019804f002e00740378d99007a01fc6bc8059100a365a016c0390c2e01fc01f8dcd0072029c7768921005a3b7a01fc03f00da01fc0198097009e005c2be82b10776110c3d482151f1e2db411f8071083202ba01cc0a7007e01b403f8033012e005c01c8e291c3a25d41f481f91bf100e6053803f00da01fc0198097009e005c0558039015a01c64028070815b01642b78e4880e33bcc1cf8e648073006c00c8097002e01c421182431dd63c1421387d90071029e01f806d00fe00640198097009e005c7718059100a3c7a04bc01b0ae100e621180c5015a00740078357070200e41774071818a1a542a0854307360bba036c03f0066013c00b85cd003a164c0378de70b0a01b41af8ef480db002c68d8d1f07761e144028f3f0b4a0d6c66182ab00e100fe055806f1da600cc00e804f015615f400b8dc3001600fc03f80191d823b1415883e90886085418d806500da2014768407f80660d7c027403f815600cc0278193038e073c01f80ad00fe082c81980c501b101fe056822901f500fe019801d0156370c0058017009e164c76082b1088608540568065123a03ec76484410d9e0a2a019c0ab00de00542b381090166029c00a80b303820b742b381ab121a00cc15e8019060e01bc21682a304f200840a88215015615f47628ecb002e370c7098ec10406110c3d287a9001a1d1c40f87611d8600fc47e850f076e390c03f89f701ae121c25780771da211bc04b40b39ade02ae0378001015606ac2b3884b051a02ca055c57d000201bc4b981cd1ea6118445e8a450ea205b411f81a903320a8c21682b705f2239c0188b6d11a613a2027c06f016a0a5400081090166044400e80170172160c6f1800b016e27c4062804f04da090c2118182809f01bc00e8001021202e405a82950b06006c78580230c4a02ac0278f2e816f160c00d8f0b00de000c05e826d0046189405b80aa817b13e415185248173379c0058f3d022211a479940b5800201bc08480b5003615c4059858300de005c02c839f00923cec4f8802b04d902d6000806f0212044479e81bb016607f400c80ab003615c417f81a5028608fc2278ab113e102a61b780a90af102ce0c3806f825601ba053c3ed039e0392039c2bb0bfd01be0538073000201ba053c0730f16029a056c33b0196076a053c0a700023a5c0568bc31d8502b60208dc2814f000476640a590a23b32051c625009d02860b681af16910276310810d0839026600a8072810711f405f8381096e02e405a407d854e0864101407385aa007202bc12100023b0402b89ff1d9e0484039801900fa05fc6b78ecd06623b2c0b28082810f0bb46e1407d80e6006476180871d9a15fc03e8d6e811b008c76440879dae38546b982ed1b8901ce76780730f163b14766857f0dee002c6e140858166384a039cec500e6015c0848ed307ce0f6c3b187ab1fae3eac042856509ae3b24527801701ba390a042cecb07b63f5c7618ccf1c2501ce081805700e624841ed83e51f563b24769801700ee0ac42808c7c80e7040c2d88ec280df21443c58ecc80af0484000805710a23b343c5810880af015c0908001003207b46b740578242000402b8ec707b61a340058dc680af048400080571d8a3b3c1ed8fd71c260f3404c85b906de0efc764406d9c863b24124806c80af04840008057072901b6220845f014101ae00d80150439014e00a801c80a3086c58184ac809f003c0ac818f0ef61c645108124809b) (ReplayFast.packedGroup 5 0x1d41108073148a110c14a40078036007409080011c86007c090800100363b04761805700de003c00380030fb20fdc39383bb10621ea43bc85cd0242000400d80090b263b4c03e805b1d95007e00781210002001c00d8ec107761ea400d80090afa1e2c490801f1da63b2476880eb0ff5006e00d800f00a6055c16a8007003a008401280291cce395c0118e5d002e012410d803b1c9100a60078053000e055c061857d002e166c02f821b09760fa43c2819b0ebe04fc0da8199054600bc014882d0c7d00be0178ee300463baa017c053001e0d8c10a800702ae086c11f804d08723ca2014c017001e014c0ab82d5000e00d44d68f3f139e0142012c021001e014c0ab82d5000e00747818e530046375470f8f0501ea086c2ab806301350086007805302ae001c00e80211ca6030c00b8e1f1dbe15bc028861f1e190086007838500a6055c00380290a5a171c25d80451b510056764801505aa3aca00ec033006200bc010800f004a055c008801d002a0c9401f8779024a010456b82d10e4e00e2020c00f002200740108015064a0fda01cc00f007e004400e8015064a1de441885cd0012164c01c824700061f64020805b100a3c32020c81d132a3cc201cc01d0072003a01fc00f0022007400a8325077500e66e68edf1dda0f0c70e40338042003c01281570022007400a8325043500c6010800f004a055c008801d002a0c9429780250042003c2b9802f003a00242be825d041e082c2ae82b7006603ec034818d0c0e0aa42fa402f8042009416a8225001e055c008801d002a0c94004859309760eec00183f5033a1de441887d90e4a04442908f0b00b63cba012c0530043008401780251d2d00be5018008804b01bc0108ed3003a3b0c00b800f002211ac0168ec1084e00941fe83e90ffa3b143d4875f01ba0232016c02100de04241af8008804b00840078011003a11ac04a8dc31926325c0128e12804300245018000803b00242b28031076e0ed400e802d003600840178ec88043006c00e80390012159400780211b863b14002819f1da20fbc7678ecb070e0212017c001006e01d4040807303960fb2016c42108ca027200ec01b003a00bc004401d801e00c40108dc3074e384c031800507ea1cbc025801d01be3e240488ec900ee154200ec21500420074765849b001d008600080090aca00b4010403d839a0fb2010c039001200c41da800f0022008408f8a9b0c7a0ba4140816d074609943b24039801200c41db85650afa011c037801b021200042b0811f0c522a6a018c0090aca0da4037801b084600e40008e970062003c0038ec900ee131201cc05d001100c60828008805b)) (q (ReplayFast.packedGroup 3 0x3a5a002c6b500323b146e1800b0009003e00183e6801300246b7400d80060a0c5018dc303423b0c765800d0de5002607c8dc2800f000c2d840058dee000e001801b0059000e003801f00363a5c760800f003600246e181ab0006001401381c08007003c00e801b1c86370c00283f71ec23b3c084801700063b0c04f801500463b140878e128007002400d8109002e003c2b38dc3000a00741fa872f00061ff41dd87a900222a6c1ac821513160e9c1db89070d2a384c764842300c6042c025401f801200040d5856700ea003c09c890d004208840398a45044a0014151801e804301d401e83ed0f26263200fc2150002) (q (ReplayFast.packedGroup 2 0x3d4c10a813d047e001c6e680e11af1002600080050aba002401b89d50782010a004c001000a15741568080800300040024003800601aa003c0030625001600380051d85001e0038e970026001c74b800900320034762400980063b2c6b78239000e3a5c2b58423047a023c01583fa800b000c00480050506) (ReplayFast.packedGroup 1 0x300020014004856b162606442b04005800208b40028075046e08cc03481cb001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33569 : (runProg 6 (evenMask 217) (s33569,get4 s33569 0) p33569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h69 h74 h85 h115 h116 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s33569 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5122,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2070 112),(R (R Z6078 u70 70) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2864,(R (R (R (R Z7074 u37 37) u71 71) u77 77) u101 101),Z2864,Z2864⟩⟩,⟨⟨(R Z404 u71 71),Z3880,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1420 32),Z5290,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2237,(R Z6378 u116 116),Z2237,Z2237⟩,⟨(R Z3103 u116 116),(R (R (R Z7453 u37 37) u77 77) u101 101),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4367,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1582 32),Z5583,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R (R Z6601 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7732,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1039 u116 116),Z4794,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨(R u49 Z2686 49),Z6837,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3501⟩⟩,⟨⟨⟨Z161,Z3765,Z161,Z161⟩,⟨Z1335,Z5160,Z1335,Z1335⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R (R Z6140 u37 37) u71 71) u101 101),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2936 113),(R Z7130 u71 71),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4013,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5362,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),(R Z6428 u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3135,Z7512,Z3135,Z3135⟩⟩,⟨⟨Z883,Z4533,Z883,Z883⟩,⟨(R u32 Z1636 32),Z5696,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),(R (R Z6628 u37 37) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3337,(R (R Z7775 u37 37) u101 101),Z3337,Z3337⟩⟩,⟨⟨(R Z1116 u21 21),Z4909,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1868 u116 116),Z5853,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2756 u50 50),Z6883,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3542⟩⟩,⟨⟨⟨Z261,Z3821,Z261,Z261⟩,⟨Z1362,Z5211,Z1362,Z1362⟩,⟨(R u122 (R u74 Z2172 74) 122),(R Z6272 u116 116),(R u122 (R u74 Z2172 74) 122),(R u122 (R u74 Z2172 74) 122)⟩,⟨(R u122 Z2993 122),Z7316,(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨Z590,Z4129,Z590,Z590⟩,⟨(R u85 Z1507 85),Z5414,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2327,(R Z6510 u116 116),Z2327,Z2327⟩,⟨(R Z3179 u58 58),(R (R Z7580 u37 37) u101 101),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4697,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1655 96),Z5731,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),Z6696,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3397,(R Z7818 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R Z1172 u21 21),Z5028,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z5883 u71 71),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2781,(R Z6961 u70 70),Z2781,Z2781⟩,Z3591⟩⟩,⟨⟨⟨Z353,Z3860,Z353,Z353⟩,⟨Z1401,Z5260,Z1401,Z1401⟩,⟨Z2212,(R (R (R Z6320 u37 37) u77 77) u101 101),Z2212,Z2212⟩,⟨Z3032,(R (R Z7372 u37 37) u101 101),Z3032,Z3032⟩⟩,⟨⟨Z679,Z4241,Z679,Z679⟩,⟨(R u96 Z1548 96),Z5528,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2362 48),(R Z6548 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3248,Z7690,Z3248,Z3248⟩⟩,⟨⟨Z998,Z4740,Z998,Z998⟩,⟨(R Z1759 u97 97),Z5767,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z6783 u77 77),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3447⟩,⟨⟨(R u32 Z1216 32),Z5068,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2028 u71 71),(R Z6006 u116 116),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R Z2810 u51 51),(R (R (R Z7011 u37 37) u70 70) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1284,Z5137,Z1284,Z1284⟩,⟨(R u112 Z2076 112),(R (R Z6110 u71 71) u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2887 u116 116),(R (R (R Z7087 u37 37) u71 71) u101 101),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3884,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1430 32),Z5299,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2241,Z6408,Z2241,Z2241⟩,⟨Z3109,(R (R (R Z7464 u37 37) u77 77) u101 101),Z3109,Z3109⟩⟩,⟨⟨Z777,Z4405,Z777,Z777⟩,⟨(R u96 Z1602 96),Z5603,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z6605 u37 37) u101 101) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3319,(R (R Z7743 u37 37) u101 101),Z3319,Z3319⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4843,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1834,Z5826,Z1834,Z1834⟩,⟨(R u113 Z2712 113),Z6847,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3508⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3773,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u74 Z1339 74),Z5178,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R Z2157 u58 58),(R Z6164 u71 71),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u122 Z2979 122),(R (R (R Z7145 u37 37) u71 71) u101 101),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z545,Z4023,Z545,Z545⟩,⟨Z1476,Z5370,Z1476,Z1476⟩,⟨(R u112 Z2285 112),Z6442,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3141,Z7527,Z3141,Z3141⟩⟩,⟨⟨Z920,Z4613,Z920,Z920⟩,⟨(R u96 Z1643 96),Z5704,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),Z6646,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3353,(R (R Z7801 u37 37) u101 101),Z3353,Z3353⟩⟩,⟨⟨(R u85 Z1126 85),Z4921,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1936,Z5861,Z1936,Z1936⟩,⟨Z2764,(R (R (R (R Z6893 u37 37) u70 70) u71 71) u101 101),Z2764,Z2764⟩,Z3560⟩⟩,⟨⟨⟨Z267,Z3828,Z267,Z267⟩,⟨Z1376,Z5227,Z1376,Z1376⟩,⟨(R u74 Z2180 74),Z6288,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u122 Z2997 122),(R (R Z7345 u37 37) u101 101),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u74 Z595 74),Z4171,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1520 32),Z5453,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2344 u77 77),Z6518,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3184 u58 58),(R (R Z7605 u37 37) u101 101),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4707,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5742,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2481 112),(R (R Z6716 u70 70) u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3427,(R Z7838 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z1181,Z5056,Z1181,Z1181⟩,⟨Z1994,(R Z5954 u70 70),Z1994,Z1994⟩,⟨Z2785,(R Z6982 u70 70),Z2785,Z2785⟩,Z3616⟩⟩,⟨⟨⟨Z359,Z3864,Z359,Z359⟩,⟨Z1405,Z5264,Z1405,Z1405⟩,⟨Z2224,(R Z6348 u77 77),Z2224,Z2224⟩,⟨(R Z3046 u115 115),Z7381,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u74 Z716 74),Z4251,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1558 96),Z5538,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),Z6568,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3258,Z7703,Z3258,Z3258⟩⟩,⟨⟨Z1011,Z4752,Z1011,Z1011⟩,⟨(R (R Z1763 u66 66) u97 97),Z5782,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R (R Z6798 u37 37) u101 101),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3456⟩,⟨⟨(R u96 Z1229 96),Z5072,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),(R Z6040 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2823,(R Z7017 u70 70),Z2823,Z2823⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R (R Z1305 u73 73) u81 81),Z5141,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6119 u71 71),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2892 u116 116),(R Z7094 u71 71),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3981,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5306,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z6416,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3119,(R Z7473 u77 77),Z3119,Z3119⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4471,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5661,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),(R (R Z6612 u37 37) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3323,Z7749,Z3323,Z3323⟩⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z4862,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨Z1848,Z5830,Z1848,Z1848⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R (R Z6857 u37 37) u101 101) u116 116),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3527⟩⟩,⟨⟨⟨Z187,Z3799,Z187,Z187⟩,⟨(R u122 (R u74 Z1343 74) 122),Z5186,(R u122 (R u74 Z1343 74) 122),(R u122 (R u74 Z1343 74) 122)⟩,⟨Z2164,Z6244,Z2164,Z2164⟩,⟨(R u122 Z2985 122),(R (R (R Z7150 u37 37) u71 71) u101 101),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4033,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1485,Z5381,Z1485,Z1485⟩,⟨Z2302,Z6496,Z2302,Z2302⟩,⟨Z3152,Z7537,Z3152,Z3152⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4633,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1647 96),Z5713,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2467 48),(R Z6656 u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3375,(R (R (R Z7806 u37 37) u101 101) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z1139,Z4933,Z1139,Z1139⟩,⟨Z1944,Z5865,Z1944,Z1944⟩,⟨Z2773,(R (R (R (R Z6938 u37 37) u70 70) u77 77) u101 101),Z2773,Z2773⟩,Z3566⟩⟩,⟨⟨⟨Z308,Z3832,Z308,Z308⟩,⟨Z1388,Z5242,Z1388,Z1388⟩,⟨Z2191,(R Z6295 u77 77),Z2191,Z2191⟩,⟨Z3006,Z7349,Z3006,Z3006⟩⟩,⟨⟨Z621,Z4207,Z621,Z621⟩,⟨(R u32 Z1530 32),Z5480,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2348,Z6532,Z2348,Z2348⟩,⟨Z3208,(R (R Z7610 u37 37) u101 101),Z3208,Z3208⟩⟩,⟨⟨Z989,Z4721,Z989,Z989⟩,⟨Z1723,Z5746,Z1723,Z1723⟩,⟨(R u112 Z2485 112),(R (R (R Z6723 u37 37) u70 70) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3433⟩,⟨⟨Z1192,Z5060,Z1192,Z1192⟩,⟨(R Z1998 u37 37),Z5978,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2790,(R Z6988 u70 70),Z2790,Z2790⟩,Z3620⟩⟩,⟨⟨⟨Z372,Z3870,Z372,Z372⟩,⟨Z1409,Z5269,Z1409,Z1409⟩,⟨Z2228,Z6360,Z2228,Z2228⟩,⟨(R Z3051 u115 115),(R (R (R Z7415 u37 37) u77 77) u101 101),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z736,Z4283,Z736,Z736⟩,⟨(R u32 Z1573 32),Z5560,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),Z6576,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3262,(R (R Z7708 u37 37) u101 101),Z3262,Z3262⟩⟩,⟨⟨Z1018,Z4769,Z1018,Z1018⟩,⟨(R (R Z1789 u3 3) u51 51),Z5788,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2646,Z6811,Z2646,Z2646⟩,Z3488⟩,⟨⟨(R u96 Z1238 96),Z5091,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),(R Z6048 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2834 u115 115),(R Z7054 u71 71),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨Z157,Z3761,Z157,Z157⟩,⟨Z1312,Z5145,Z1312,Z1312⟩,⟨(R Z2130 u97 97),(R Z6130 u71 71),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u122 (R u113 Z2928 113) 122),(R Z7106 u71 71),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨Z519,Z3993,Z519,Z519⟩,⟨(R u96 Z1451 96),Z5339,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),(R (R Z6420 u37 37) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3130 u57 57),Z7496,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4507,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),Z5683,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),(R (R Z6624 u37 37) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3328,(R (R (R Z7770 u37 37) u101 101) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z4902,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1859,Z5836,Z1859,Z1859⟩,⟨Z2748,(R (R Z6862 u37 37) u101 101),Z2748,Z2748⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3810,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u122 Z1351 122),Z5196,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u122 Z2168 122),(R (R Z6262 u37 37) u101 101),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z2989 122),(R (R (R Z7299 u37 37) u77 77) u101 101),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z565,Z4047,Z565,Z565⟩,⟨Z1499,Z5393,Z1499,Z1499⟩,⟨Z2314,Z6500,Z2314,Z2314⟩,⟨Z3156,(R (R Z7542 u37 37) u101 101),Z3156,Z3156⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4673,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1651 96),Z5726,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),Z6676,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3392,(R (R Z7811 u37 37) u101 101),Z3392,Z3392⟩⟩,⟨⟨Z1165,Z4947,Z1165,Z1165⟩,⟨(R Z1971 u101 101),Z5870,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2777,(R (R Z6953 u70 70) u116 116),Z2777,Z2777⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3855,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1395,Z5253,Z1395,Z1395⟩,⟨Z2204,(R Z6314 u77 77),Z2204,Z2204⟩,⟨(R (R Z3025 u51 51) u57 57),Z7363,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4233,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5508,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),(R (R Z6538 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3233,Z7623,Z3233,Z3233⟩⟩,⟨⟨Z993,Z4733,Z993,Z993⟩,⟨(R Z1737 u50 50),Z5752,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6746 u71 71),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3439⟩,⟨⟨(R u32 Z1206 32),Z5064,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2024 u101 101),Z5996,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2797,(R Z7000 u70 70),Z2797,Z2797⟩,Z3641⟩⟩,⟨⟨⟨Z398,Z3876,Z398,Z398⟩,⟨Z1413,Z5281,Z1413,Z1413⟩,⟨Z2232,(R (R Z6370 u37 37) u101 101),Z2232,Z2232⟩,⟨(R Z3075 u58 58),(R Z7439 u77 77),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z740,Z4333,Z740,Z740⟩,⟨(R u32 Z1578 32),Z5574,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2390 112),Z6588,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7717,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1029,Z4778,Z1029,Z1029⟩,⟨(R (R Z1813 u67 67) u97 97),Z5812,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6831 u37 37) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3495⟩,⟨⟨(R u96 Z1245 96),Z5110,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),(R (R (R Z6070 u37 37) u70 70) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2839 u115 115),(R (R (R Z7060 u37 37) u71 71) u101 101),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3715,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5127,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2071 112),(R (R Z6080 u70 70) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2865,(R Z7082 u71 71),Z2865,Z2865⟩⟩,⟨⟨(R Z405 u70 70),Z3881,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1424 32),Z5291,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2238,Z6384,Z2238,Z2238⟩,⟨Z3105,(R (R (R Z7461 u37 37) u77 77) u101 101),Z3105,Z3105⟩⟩,⟨⟨(R Z773 u77 77),Z4389,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1599 96),Z5585,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R (R Z6602 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7733 u37 37) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1040 u116 116),Z4798,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1821,Z5823,Z1821,Z1821⟩,⟨(R u49 Z2692 49),Z6838,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3503⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3767,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u74 Z1336 74),Z5164,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2136,(R Z6142 u71 71),Z2136,Z2136⟩,⟨(R u113 Z2937 113),(R (R (R Z7137 u37 37) u71 71) u101 101),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4015,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1466,Z5363,Z1466,Z1466⟩,⟨(R u112 Z2279 112),Z6432,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3138,(R (R Z7514 u37 37) u101 101),Z3138,Z3138⟩⟩,⟨⟨(R Z906 u50 50),Z4569,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u32 Z1638 32),Z5697,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2456 48),(R Z6632 u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3339,(R (R (R Z7797 u37 37) u101 101) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z1117 u21 21),Z4910,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z1869 u116 116),Z5855,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2757 u50 50),(R (R Z6887 u70 70) u71 71),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3553⟩⟩,⟨⟨⟨Z262,Z3823,Z262,Z262⟩,⟨Z1371,Z5213,Z1371,Z1371⟩,⟨(R u122 Z2176 122),Z6274,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z2994 122),(R (R Z7324 u37 37) u101 101),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R Z591 u10 10),Z4147,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u85 Z1510 85),Z5415,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2333,(R Z6512 u116 116),Z2333,Z2333⟩,⟨(R Z3180 u58 58),(R (R Z7589 u37 37) u101 101),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4699,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1656 96),Z5733,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),Z6698,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3399,(R Z7821 u116 116),Z3399,Z3399⟩⟩,⟨⟨Z1173,Z5030,Z1173,Z1173⟩,⟨(R Z1976 u70 70),Z5926,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2782,(R (R (R Z6963 u37 37) u70 70) u101 101),Z2782,Z2782⟩,Z3613⟩⟩,⟨⟨⟨Z354,Z3861,Z354,Z354⟩,⟨Z1402,Z5261,Z1402,Z1402⟩,⟨Z2217,(R Z6322 u77 77),Z2217,Z2217⟩,⟨Z3035,(R (R Z7373 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨Z680,Z4245,Z680,Z680⟩,⟨(R u96 Z1549 96),Z5529,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),Z6552,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3252,(R (R Z7697 u37 37) u101 101),Z3252,Z3252⟩⟩,⟨⟨Z999,Z4745,Z999,Z999⟩,⟨(R (R Z1760 u66 66) u97 97),Z5773,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R (R (R Z6785 u37 37) u77 77) u101 101),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3449⟩,⟨⟨(R u32 Z1218 32),Z5069,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2029 u71 71) u101 101),(R Z6008 u116 116),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨(R Z2813 u51 51),(R (R (R Z7012 u37 37) u70 70) u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5138,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2083,(R (R Z6112 u71 71) u77 77),Z2083,Z2083⟩,⟨(R Z2888 u116 116),(R Z7088 u71 71),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3885,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1431 32),Z5303,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),Z6410,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3113,(R (R (R Z7466 u37 37) u77 77) u101 101),Z3113,Z3113⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4417,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5624,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z6606 u37 37) u101 101) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3320,(R (R Z7744 u37 37) u101 101),Z3320,Z3320⟩⟩,⟨⟨(R u85 Z1072 85),Z4848,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1843,Z5827,Z1843,Z1843⟩,⟨(R u113 (R u85 Z2714 85) 113),(R (R Z6848 u37 37) u101 101),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3509⟩⟩,⟨⟨⟨Z184,Z3774,Z184,Z184⟩,⟨(R u122 Z1340 122),Z5183,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R Z2158 u10 10),(R Z6168 u71 71),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u122 Z2982 122),(R (R (R (R Z7146 u37 37) u71 71) u101 101) u116 116),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z548,Z4027,Z548,Z548⟩,⟨Z1478,Z5372,Z1478,Z1478⟩,⟨(R u112 Z2286 112),Z6444,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3144,Z7530,Z3144,Z3144⟩⟩,⟨⟨Z922,Z4619,Z922,Z922⟩,⟨(R u96 Z1644 96),Z5706,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2462 48),Z6648,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3357,(R (R Z7802 u37 37) u101 101),Z3357,Z3357⟩⟩,⟨⟨(R u85 Z1128 85),Z4926,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1937,Z5862,Z1937,Z1937⟩,⟨Z2768,(R (R (R Z6924 u37 37) u70 70) u101 101),Z2768,Z2768⟩,Z3561⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3829,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1380,Z5229,Z1380,Z1380⟩,⟨(R u122 (R u74 Z2181 74) 122),Z6290,(R u122 (R u74 Z2181 74) 122),(R u122 (R u74 Z2181 74) 122)⟩,⟨(R u122 Z2998 122),Z7346,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u74 Z605 74),Z4173,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1521 32),Z5459,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6520,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u122 Z3189 122),(R (R (R Z7606 u37 37) u101 101) u116 116),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4713,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5743,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2482 112),(R Z6717 u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3428,(R Z7842 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u85 Z1185 85),Z5057,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1995,(R Z5956 u70 70),Z1995,Z1995⟩,⟨Z2786,(R Z6983 u70 70),Z2786,Z2786⟩,Z3617⟩⟩,⟨⟨⟨Z360,Z3866,Z360,Z360⟩,⟨Z1406,Z5265,Z1406,Z1406⟩,⟨Z2225,Z6349,Z2225,Z2225⟩,⟨(R Z3047 u115 115),(R Z7398 u77 77),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4255,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1559 96),Z5541,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),(R (R Z6570 u37 37) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3259,(R (R Z7705 u37 37) u101 101),Z3259,Z3259⟩⟩,⟨⟨Z1015,Z4757,Z1015,Z1015⟩,⟨Z1765,Z5784,Z1765,Z1765⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6804,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3460⟩,⟨⟨(R u96 Z1232 96),Z5077,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),(R (R Z6042 u70 70) u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2827,(R Z7020 u70 70),Z2827,Z2827⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨Z152,Z3758,Z152,Z152⟩,⟨(R (R Z1306 u73 73) u81 81),Z5142,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6120 u71 71),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R (R (R Z7099 u37 37) u71 71) u101 101),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3983,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1445 96),Z5309,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),(R (R Z6417 u37 37) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3120,Z7491,Z3120,Z3120⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4477,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5671,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),(R (R Z6613 u37 37) u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3325,Z7753,Z3325,Z3325⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4868,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1851,Z5831,Z1851,Z1851⟩,⟨Z2734,(R (R Z6858 u37 37) u101 101),Z2734,Z2734⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3800,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u74 Z1347 74),Z5189,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u122 Z2165 122),Z6250,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u122 Z2986 122),(R (R (R Z7151 u37 37) u71 71) u101 101),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R Z561 u73 73),Z4035,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R Z1487 u21 21),Z5386,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2305,Z6497,Z2305,Z2305⟩,⟨Z3153,(R (R Z7539 u37 37) u101 101),Z3153,Z3153⟩⟩,⟨⟨(R Z931 u81 81),Z4645,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1648 96),Z5715,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2468 48),(R Z6668 u116 116),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3378,(R (R (R Z7807 u37 37) u101 101) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z1147 u70 70),Z4940,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1948 u37 37),Z5866,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2774,(R Z6946 u70 70),Z2774,Z2774⟩,Z3568⟩⟩,⟨⟨⟨Z309,Z3850,Z309,Z309⟩,⟨Z1389,Z5247,Z1389,Z1389⟩,⟨Z2200,(R Z6298 u77 77),Z2200,Z2200⟩,⟨Z3009,(R (R Z7354 u37 37) u101 101),Z3009,Z3009⟩⟩,⟨⟨Z622,Z4211,Z622,Z622⟩,⟨(R u32 Z1531 32),Z5482,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),Z6534,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3211,(R (R Z7611 u37 37) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z990,Z4723,Z990,Z990⟩,⟨Z1727,Z5747,Z1727,Z1727⟩,⟨(R u112 Z2487 112),(R Z6724 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3434⟩,⟨⟨(R Z1199 u71 71),Z5061,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2002,Z5990,Z2002,Z2002⟩,⟨Z2791,(R Z6992 u70 70),Z2791,Z2791⟩,Z3632⟩⟩,⟨⟨⟨Z377,Z3873,Z377,Z377⟩,⟨Z1410,Z5271,Z1410,Z1410⟩,⟨Z2229,Z6362,Z2229,Z2229⟩,⟨Z3052,(R Z7435 u77 77),Z3052,Z3052⟩⟩,⟨⟨Z737,Z4293,Z737,Z737⟩,⟨(R u32 Z1574 32),Z5561,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),(R Z6578 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,(R (R Z7710 u37 37) u101 101),Z3264,Z3264⟩⟩,⟨⟨Z1021,Z4773,Z1021,Z1021⟩,⟨(R (R Z1791 u3 3) u51 51),Z5807,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2647,(R Z6812 u116 116),Z2647,Z2647⟩,Z3489⟩,⟨⟨(R u96 Z1241 96),Z5097,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),(R Z6050 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2835 u115 115),(R Z7055 u71 71),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨Z158,Z3762,Z158,Z158⟩,⟨(R Z1328 u10 10),Z5146,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6134 u71 71),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),(R Z7119 u71 71),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z522,Z3995,Z522,Z522⟩,⟨(R u96 Z1452 96),Z5351,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z6422,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3131 u57 57),Z7497,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4511,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1629 32),Z5684,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),(R (R Z6625 u37 37) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3331,(R (R Z7771 u37 37) u101 101),Z3331,Z3331⟩⟩,⟨⟨Z1095,Z4903,Z1095,Z1095⟩,⟨(R Z1865 u116 116),Z5837,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2749,Z6867,Z2749,Z2749⟩,Z3538⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3813,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u122 (R u74 Z1352 74) 122),Z5197,(R u122 (R u74 Z1352 74) 122),(R u122 (R u74 Z1352 74) 122)⟩,⟨(R u74 Z2169 74),(R (R Z6264 u37 37) u101 101),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u122 Z2990 122),Z7307,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z573,Z4059,Z573,Z573⟩,⟨(R u85 Z1501 85),Z5394,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2316 u37 37),(R (R Z6502 u37 37) u101 101),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3157,(R (R Z7544 u37 37) u101 101),Z3157,Z3157⟩⟩,⟨⟨Z936,Z4685,Z936,Z936⟩,⟨(R u96 Z1652 96),Z5727,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),Z6684,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3393,(R (R Z7813 u37 37) u101 101),Z3393,Z3393⟩⟩,⟨⟨Z1167,Z4998,Z1167,Z1167⟩,⟨(R (R Z1972 u70 70) u101 101),Z5871,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2778,(R Z6955 u70 70),Z2778,Z2778⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3856,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1397,Z5254,Z1397,Z1397⟩,⟨Z2205,(R (R (R Z6317 u37 37) u77 77) u101 101),Z2205,Z2205⟩,⟨Z3026,Z7368,Z3026,Z3026⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4235,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5522,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),(R (R Z6539 u37 37) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3234,Z7626,Z3234,Z3234⟩⟩,⟨⟨Z995,Z4734,Z995,Z995⟩,⟨Z1749,Z5760,Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z6768,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3443⟩,⟨⟨(R u32 Z1209 32),Z5065,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R Z5998 u37 37) u101 101),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2801,(R (R (R Z7001 u37 37) u70 70) u101 101),Z2801,Z2801⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3877,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u32 Z1414 32),Z5286,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2233,(R (R Z6371 u37 37) u101 101),Z2233,Z2233⟩,⟨Z3077,(R Z7440 u77 77),Z3077,Z3077⟩⟩,⟨⟨Z747,Z4349,Z747,Z747⟩,⟨(R u32 Z1579 32),Z5576,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2401,Z6594,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7719 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1036,Z4779,Z1036,Z1036⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5813,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6833 u116 116),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3496⟩,⟨⟨(R u96 Z1247 96),Z5111,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),(R (R (R Z6072 u37 37) u70 70) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,(R (R Z7068 u71 71) u77 77),Z2840,Z2840⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5132,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2073 112),(R Z6084 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2866,(R Z7085 u71 71),Z2866,Z2866⟩⟩,⟨⟨(R u74 Z497 74),Z3882,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1425 32),Z5293,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2239,Z6398,Z2239,Z2239⟩,⟨Z3107,(R (R (R (R Z7462 u37 37) u77 77) u101 101) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4397,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1600 96),Z5586,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),(R (R Z6603 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3317,(R (R Z7741 u37 37) u101 101),Z3317,Z3317⟩⟩,⟨⟨(R Z1041 u116 116),Z4816,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1822,Z5824,Z1822,Z1822⟩,⟨(R (R Z2705 u21 21) u37 37),(R (R Z6840 u37 37) u101 101),(R (R Z2705 u21 21) u37 37),(R (R Z2705 u21 21) u37 37)⟩,Z3505⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3769,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u122 Z1337 122),Z5167,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨Z2138,(R Z6156 u71 71),Z2138,Z2138⟩,⟨(R u113 Z2939 113),(R (R Z7139 u71 71) u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4017,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1472,Z5368,Z1472,Z1472⟩,⟨(R u112 Z2280 112),Z6433,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3139,Z7520,Z3139,Z3139⟩⟩,⟨⟨(R Z907 u50 50),Z4601,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u32 Z1640 32),Z5700,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2457 48),Z6636,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3351,(R (R Z7798 u37 37) u101 101),Z3351,Z3351⟩⟩,⟨⟨(R Z1119 u21 21),Z4915,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1870 u116 116),Z5856,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2759 u50 50),(R (R Z6891 u70 70) u71 71),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3555⟩⟩,⟨⟨⟨Z263,Z3826,Z263,Z263⟩,⟨Z1374,Z5217,Z1374,Z1374⟩,⟨(R u122 (R u74 Z2178 74) 122),Z6276,(R u122 (R u74 Z2178 74) 122),(R u122 (R u74 Z2178 74) 122)⟩,⟨(R u122 Z2995 122),Z7325,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u74 Z593 74),Z4153,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1515 u77 77),Z5416,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R Z2342 u101 101),Z6514,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3181 u58 58),(R (R Z7597 u37 37) u101 101),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z967,Z4701,Z967,Z967⟩,⟨(R u96 Z1657 96),Z5738,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),Z6700,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3422,Z7823,Z3422,Z3422⟩⟩,⟨⟨(R u85 Z1175 85),Z5043,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1977,Z5934,Z1977,Z1977⟩,⟨Z2783,(R (R Z6965 u70 70) u116 116),Z2783,Z2783⟩,Z3614⟩⟩,⟨⟨⟨Z356,Z3862,Z356,Z356⟩,⟨Z1403,Z5262,Z1403,Z1403⟩,⟨Z2219,(R Z6324 u77 77),Z2219,Z2219⟩,⟨Z3038,(R (R Z7375 u37 37) u101 101),Z3038,Z3038⟩⟩,⟨⟨(R Z694 u10 10),Z4247,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1556 96),Z5530,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),Z6564,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3254,(R Z7699 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z1005,Z4746,Z1005,Z1005⟩,⟨(R (R Z1761 u66 66) u97 97),Z5778,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2554 113),Z6795,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3452⟩,⟨⟨(R u32 Z1219 32),Z5070,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2030,Z6012,Z2030,Z2030⟩,⟨Z2821,(R (R (R Z7014 u37 37) u70 70) u101 101),Z2821,Z2821⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1302 u81 81),Z5139,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2084,(R Z6114 u71 71),Z2084,Z2084⟩,⟨Z2890,(R Z7091 u71 71),Z2890,Z2890⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3886,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5304,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z6412,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3114,(R (R (R Z7467 u37 37) u77 77) u101 101),Z3114,Z3114⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4433,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5649,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6608 u37 37) u101 101) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3321,(R (R Z7746 u37 37) u101 101),Z3321,Z3321⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4854,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1845,Z5828,Z1845,Z1845⟩,⟨(R u113 Z2718 113),(R Z6850 u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3510⟩⟩,⟨⟨⟨Z185,Z3793,Z185,Z185⟩,⟨(R u74 Z1341 74),Z5184,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2159 u10 10) u58 58),Z6239,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R u122 Z2983 122),(R (R (R Z7147 u37 37) u71 71) u101 101),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z557,Z4029,Z557,Z557⟩,⟨Z1479,Z5374,Z1479,Z1479⟩,⟨(R u112 Z2287 112),Z6446,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3147,(R (R Z7531 u37 37) u101 101),Z3147,Z3147⟩⟩,⟨⟨Z924,Z4625,Z924,Z924⟩,⟨(R u96 Z1645 96),Z5707,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2465 48),Z6650,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3359,(R (R (R Z7803 u37 37) u101 101) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u85 Z1130 85),Z4931,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1942,Z5863,Z1942,Z1942⟩,⟨Z2769,(R Z6925 u70 70),Z2769,Z2769⟩,Z3563⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3830,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1381,Z5230,Z1381,Z1381⟩,⟨(R u122 (R u74 Z2182 74) 122),Z6292,(R u122 (R u74 Z2182 74) 122),(R u122 (R u74 Z2182 74) 122)⟩,⟨Z2999,(R Z7347 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z606 74),Z4191,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1522 32),Z5472,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6526,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u122 Z3191 122),(R (R Z7607 u37 37) u101 101),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4717,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5744,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2483 112),(R Z6720 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3430⟩,⟨⟨(R u85 Z1187 85),Z5058,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1996,(R Z5972 u77 77),Z1996,Z1996⟩,⟨Z2787,(R (R (R Z6984 u37 37) u70 70) u101 101),Z2787,Z2787⟩,Z3618⟩⟩,⟨⟨⟨Z365,Z3868,Z365,Z365⟩,⟨Z1407,Z5266,Z1407,Z1407⟩,⟨Z2226,Z6350,Z2226,Z2226⟩,⟨(R Z3049 u115 115),(R (R (R Z7403 u37 37) u77 77) u101 101),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z724,Z4259,Z724,Z724⟩,⟨(R u96 Z1560 96),Z5543,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R (R Z6572 u37 37) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3260,(R (R (R Z7706 u37 37) u101 101) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z1016,Z4763,Z1016,Z1016⟩,⟨(R Z1786 u51 51),Z5785,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u113 Z2558 113),Z6808,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3462⟩,⟨⟨(R u96 Z1235 96),Z5083,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),(R (R Z6044 u70 70) u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2828,(R Z7021 u70 70),Z2828,Z2828⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨Z154,Z3759,Z154,Z154⟩,⟨Z1307,Z5143,Z1307,Z1307⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6126 u71 71),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u122 (R u113 Z2924 113) 122),(R (R Z7101 u71 71) u116 116),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z512,Z3987,Z512,Z512⟩,⟨(R u96 Z1446 96),Z5312,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),(R (R Z6418 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3121,Z7492,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4493,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5679,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2431 112),(R (R Z6614 u37 37) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3326,(R Z7755 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u85 Z1083 85),Z4875,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1853,Z5832,Z1853,Z1853⟩,⟨Z2737,(R (R Z6859 u37 37) u101 101),Z2737,Z2737⟩,Z3533⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3801,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u122 (R u74 Z1349 74) 122),Z5191,(R u122 (R u74 Z1349 74) 122),(R u122 (R u74 Z1349 74) 122)⟩,⟨(R u74 Z2166 74),Z6252,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u122 Z2987 122),(R Z7153 u71 71),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4039,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z1488 u21 21),Z5389,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2308,Z6498,Z2308,Z2308⟩,⟨Z3154,(R (R (R Z7540 u37 37) u101 101) u116 116),Z3154,Z3154⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4647,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1649 96),Z5716,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),(R Z6670 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3384,(R (R Z7808 u37 37) u101 101),Z3384,Z3384⟩⟩,⟨⟨Z1148,Z4941,Z1148,Z1148⟩,⟨Z1962,Z5868,Z1962,Z1962⟩,⟨Z2775,(R Z6949 u70 70),Z2775,Z2775⟩,Z3569⟩⟩,⟨⟨⟨Z310,Z3852,Z310,Z310⟩,⟨Z1390,Z5249,Z1390,Z1390⟩,⟨Z2201,(R Z6300 u77 77),Z2201,Z2201⟩,⟨Z3018,Z7360,Z3018,Z3018⟩⟩,⟨⟨Z628,Z4221,Z628,Z628⟩,⟨(R u32 Z1532 32),Z5499,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),Z6536,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3222,Z7616,Z3222,Z3222⟩⟩,⟨⟨Z991,Z4727,Z991,Z991⟩,⟨(R Z1735 u50 50),Z5749,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u49 Z2500 49),(R Z6730 u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3436⟩,⟨⟨Z1201,Z5062,Z1201,Z1201⟩,⟨Z2009,Z5992,Z2009,Z2009⟩,⟨Z2795,(R (R (R Z6993 u37 37) u70 70) u101 101),Z2795,Z2795⟩,Z3633⟩⟩,⟨⟨⟨Z378,Z3874,Z378,Z378⟩,⟨Z1411,Z5272,Z1411,Z1411⟩,⟨Z2230,Z6366,Z2230,Z2230⟩,⟨Z3060,(R (R (R Z7436 u37 37) u77 77) u101 101),Z3060,Z3060⟩⟩,⟨⟨Z738,Z4299,Z738,Z738⟩,⟨(R u32 Z1575 32),Z5562,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),(R Z6580 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7711 u37 37) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1023,Z4774,Z1023,Z1023⟩,⟨Z1796,Z5808,Z1796,Z1796⟩,⟨Z2648,Z6829,Z2648,Z2648⟩,Z3491⟩,⟨⟨(R u96 Z1242 96),Z5100,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R Z6058 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2836 u115 115),(R Z7057 u71 71),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨Z159,Z3763,Z159,Z159⟩,⟨(R (R Z1330 u10 10) u58 58),Z5147,(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R (R Z6137 u37 37) u71 71) u101 101),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2933 113),(R (R (R Z7120 u37 37) u71 71) u101 101),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4007,Z531,Z531⟩,⟨(R u96 Z1456 96),Z5357,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),Z6424,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3132,Z7499,Z3132,Z3132⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4517,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1632 32),Z5692,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2435 112),(R (R Z6626 u37 37) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3333,(R (R Z7772 u37 37) u101 101),Z3333,Z3333⟩⟩,⟨⟨Z1112,Z4904,Z1112,Z1112⟩,⟨Z1866,Z5849,Z1866,Z1866⟩,⟨Z2750,(R Z6870 u116 116),Z2750,Z2750⟩,Z3539⟩⟩,⟨⟨⟨Z258,Z3817,Z258,Z258⟩,⟨(R u122 (R u74 Z1353 74) 122),Z5202,(R u122 (R u74 Z1353 74) 122),(R u122 (R u74 Z1353 74) 122)⟩,⟨(R u122 Z2170 122),Z6268,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z2991 122),Z7311,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z574,Z4101,Z574,Z574⟩,⟨(R u85 Z1503 85),Z5407,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R Z2317 u37 37),(R (R Z6504 u37 37) u101 101),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3158,(R (R Z7545 u37 37) u101 101),Z3158,Z3158⟩⟩,⟨⟨(R Z958 u51 51),Z4689,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1653 96),Z5728,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),Z6686,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3394,(R (R Z7814 u37 37) u101 101),Z3394,Z3394⟩⟩,⟨⟨(R Z1169 u21 21),Z5001,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z1973 u70 70) u101 101),Z5872,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2779,(R Z6957 u70 70),Z2779,Z2779⟩,Z3577⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3857,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1398,Z5258,Z1398,Z1398⟩,⟨Z2208,(R (R (R Z6318 u37 37) u77 77) u101 101),Z2208,Z2208⟩,⟨Z3029,(R (R Z7370 u37 37) u101 101),Z3029,Z3029⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4237,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5524,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),(R (R Z6540 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3235,Z7629,Z3235,Z3235⟩⟩,⟨⟨Z996,Z4735,Z996,Z996⟩,⟨Z1750,Z5764,Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R (R Z6771 u37 37) u101 101),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3445⟩,⟨⟨(R u32 Z1210 32),Z5066,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2026 u71 71) u101 101),(R (R Z6000 u37 37) u101 101),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2807,(R (R (R Z7009 u37 37) u70 70) u101 101),Z2807,Z2807⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3878,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u32 Z1418 32),Z5287,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2235,(R (R Z6372 u37 37) u101 101),Z2235,Z2235⟩,⟨(R Z3078 u58 58),(R (R (R Z7445 u37 37) u77 77) u101 101),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z749,Z4353,Z749,Z749⟩,⟨(R u32 Z1580 32),Z5577,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),Z6596,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7721 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1037 u116 116),Z4783,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5814,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2681,Z6834,Z2681,Z2681⟩,Z3498⟩,⟨⟨Z1254,Z5114,Z1254,Z1254⟩,⟨(R u112 Z2065 112),(R Z6074 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2841,(R (R Z7069 u71 71) u77 77),Z2841,Z2841⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1281,Z5133,Z1281,Z1281⟩,⟨(R u112 Z2074 112),(R Z6094 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2870,(R Z7086 u71 71),Z2870,Z2870⟩⟩,⟨⟨(R u74 Z498 74),Z3883,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1426 32),Z5298,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2240,Z6406,Z2240,Z2240⟩,⟨Z3108,(R (R (R Z7463 u37 37) u77 77) u101 101),Z3108,Z3108⟩⟩,⟨⟨(R Z775 u71 71),Z4401,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u96 Z1601 96),Z5597,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),(R (R Z6604 u37 37) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3318,(R (R (R Z7742 u37 37) u101 101) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u85 Z1070 85),Z4817,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1828,Z5825,Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z6841,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3506⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3771,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1338,Z5173,Z1338,Z1338⟩,⟨Z2141,(R Z6162 u71 71),Z2141,Z2141⟩,⟨(R u122 Z2978 122),(R Z7143 u71 71),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z544,Z4019,Z544,Z544⟩,⟨Z1473,Z5369,Z1473,Z1473⟩,⟨(R u112 Z2281 112),Z6436,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3140,(R (R Z7523 u37 37) u101 101),Z3140,Z3140⟩⟩,⟨⟨(R Z908 u50 50),Z4605,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u32 Z1642 32),Z5701,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),Z6640,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3352,(R (R Z7799 u37 37) u101 101),Z3352,Z3352⟩⟩,⟨⟨(R u85 Z1122 85),Z4916,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1924,Z5859,Z1924,Z1924⟩,⟨Z2763,(R (R Z6892 u70 70) u71 71),Z2763,Z2763⟩,Z3559⟩⟩,⟨⟨⟨Z265,Z3827,Z265,Z265⟩,⟨Z1375,Z5225,Z1375,Z1375⟩,⟨(R u122 Z2179 122),Z6278,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z2996 122),Z7344,(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨(R u74 Z594 74),Z4169,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1519,Z5417,Z1519,Z1519⟩,⟨(R (R Z2343 u77 77) u101 101),Z6516,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3182,Z7603,Z3182,Z3182⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4705,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1658 96),Z5741,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),Z6712,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3424,Z7828,Z3424,Z3424⟩⟩,⟨⟨(R u85 Z1178 85),Z5053,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1984,Z5951,Z1984,Z1984⟩,⟨Z2784,(R Z6969 u70 70),Z2784,Z2784⟩,Z3615⟩⟩,⟨⟨⟨Z357,Z3863,Z357,Z357⟩,⟨Z1404,Z5263,Z1404,Z1404⟩,⟨Z2223,(R Z6332 u77 77),Z2223,Z2223⟩,⟨Z3044,(R (R Z7376 u37 37) u101 101),Z3044,Z3044⟩⟩,⟨⟨(R Z697 u10 10),Z4249,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1557 96),Z5537,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),Z6566,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3255,Z7701,Z3255,Z3255⟩⟩,⟨⟨Z1010,Z4751,Z1010,Z1010⟩,⟨(R (R Z1762 u66 66) u97 97),Z5781,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2555 113),Z6796,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3454⟩,⟨⟨(R u32 Z1221 32),Z5071,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),(R (R Z6030 u70 70) u71 71),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2822,(R (R (R Z7015 u37 37) u70 70) u101 101),Z2822,Z2822⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5140,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2105 u9 9),(R Z6118 u71 71),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2891 u116 116),(R Z7093 u71 71),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3975,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5305,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z6414,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,(R Z7469 u77 77),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4449,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5658,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),(R (R Z6610 u37 37) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3322,(R (R Z7747 u37 37) u101 101),Z3322,Z3322⟩⟩,⟨⟨(R u85 Z1077 85),Z4860,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1846,Z5829,Z1846,Z1846⟩,⟨(R u113 (R u85 Z2720 85) 113),(R (R Z6856 u37 37) u101 101),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3512⟩⟩,⟨⟨⟨Z186,Z3794,Z186,Z186⟩,⟨(R u122 Z1342 122),Z5185,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R (R Z2162 u10 10) u58 58),Z6242,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨(R u122 Z2984 122),(R (R (R Z7148 u37 37) u71 71) u101 101),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4031,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1482,Z5377,Z1482,Z1482⟩,⟨Z2295,Z6448,Z2295,Z2295⟩,⟨Z3150,Z7535,Z3150,Z3150⟩⟩,⟨⟨Z927,Z4629,Z927,Z927⟩,⟨(R u96 Z1646 96),Z5712,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2466 48),Z6652,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3372,(R (R (R Z7804 u37 37) u101 101) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z1134,Z4932,Z1134,Z1134⟩,⟨Z1943,Z5864,Z1943,Z1943⟩,⟨Z2771,(R (R Z6936 u70 70) u77 77),Z2771,Z2771⟩,Z3564⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3831,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1382,Z5236,Z1382,Z1382⟩,⟨Z2189,(R Z6294 u77 77),Z2189,Z2189⟩,⟨Z3005,Z7348,Z3005,Z3005⟩⟩,⟨⟨Z616,Z4197,Z616,Z616⟩,⟨(R u32 Z1523 32),Z5478,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6528,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u122 Z3202 122),(R (R Z7608 u37 37) u101 101),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4719,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R Z6721 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3432⟩,⟨⟨(R u85 Z1189 85),Z5059,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1997,Z5974,Z1997,Z1997⟩,⟨Z2789,(R Z6985 u70 70),Z2789,Z2789⟩,Z3619⟩⟩,⟨⟨⟨Z366,Z3869,Z366,Z366⟩,⟨Z1408,Z5267,Z1408,Z1408⟩,⟨Z2227,Z6351,Z2227,Z2227⟩,⟨(R Z3050 u115 115),(R Z7410 u77 77),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z735,Z4279,Z735,Z735⟩,⟨(R u96 Z1561 96),Z5550,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),Z6574,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3261,(R (R Z7707 u37 37) u101 101),Z3261,Z3261⟩⟩,⟨⟨Z1017,Z4768,Z1017,Z1017⟩,⟨(R (R Z1788 u3 3) u51 51),Z5787,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2645,(R (R Z6810 u37 37) u101 101),Z2645,Z2645⟩,Z3465⟩,⟨⟨(R u96 Z1236 96),Z5087,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),(R Z6046 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2833,(R (R Z7025 u70 70) u116 116),Z2833,Z2833⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨Z156,Z3760,Z156,Z156⟩,⟨Z1309,Z5144,Z1309,Z1309⟩,⟨Z2110,(R Z6128 u71 71),Z2110,Z2110⟩,⟨(R u122 (R u113 Z2927 113) 122),(R Z7103 u71 71),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z518,Z3989,Z518,Z518⟩,⟨(R u96 Z1450 96),Z5326,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),(R (R Z6419 u37 37) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3125,(R (R Z7493 u37 37) u101 101),Z3125,Z3125⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4499,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1627 32),Z5681,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2432 112),(R (R Z6616 u37 37) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3327,(R (R Z7769 u37 37) u101 101),Z3327,Z3327⟩⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z4900,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨Z1857,Z5833,Z1857,Z1857⟩,⟨Z2744,(R (R Z6861 u37 37) u101 101),Z2744,Z2744⟩,Z3534⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3803,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1350 74),Z5192,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2167,Z6260,Z2167,Z2167⟩,⟨(R u122 Z2988 122),(R Z7157 u71 71),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4045,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u85 Z1497 85),Z5391,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2311,Z6499,Z2311,Z2311⟩,⟨Z3155,(R (R Z7541 u37 37) u101 101),Z3155,Z3155⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4671,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),Z5720,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),(R Z6672 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3385,(R (R Z7810 u37 37) u101 101),Z3385,Z3385⟩⟩,⟨⟨Z1154,Z4946,Z1154,Z1154⟩,⟨Z1967,Z5869,Z1967,Z1967⟩,⟨Z2776,(R (R (R Z6951 u37 37) u70 70) u101 101),Z2776,Z2776⟩,Z3572⟩⟩,⟨⟨⟨Z320,Z3854,Z320,Z320⟩,⟨Z1394,Z5252,Z1394,Z1394⟩,⟨Z2203,(R Z6308 u77 77),Z2203,Z2203⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7362 u37 37) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z634,Z4229,Z634,Z634⟩,⟨(R u32 Z1533 32),Z5505,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2351 48),(R (R Z6537 u37 37) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3223,(R Z7618 u116 116),Z3223,Z3223⟩⟩,⟨⟨Z992,Z4731,Z992,Z992⟩,⟨(R Z1736 u50 50),Z5751,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u49 Z2501 49),(R (R (R Z6740 u37 37) u71 71) u101 101),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3437⟩,⟨⟨(R u32 Z1203 32),Z5063,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2020,Z5994,Z2020,Z2020⟩,⟨Z2796,(R Z6994 u70 70),Z2796,Z2796⟩,Z3639⟩⟩,⟨⟨⟨Z379,Z3875,Z379,Z379⟩,⟨Z1412,Z5280,Z1412,Z1412⟩,⟨Z2231,(R (R Z6369 u37 37) u101 101),Z2231,Z2231⟩,⟨Z3061,(R (R Z7438 u77 77) u116 116),Z3061,Z3061⟩⟩,⟨⟨Z739,Z4307,Z739,Z739⟩,⟨(R u32 Z1576 32),Z5563,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),Z6584,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7713,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1027,Z4775,Z1027,Z1027⟩,⟨(R (R Z1812 u97 97) u115 115),Z5811,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6830,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3493⟩,⟨⟨(R u96 Z1244 96),Z5104,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),(R Z6066 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2838 u115 115),(R Z7059 u71 71),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨Z160,Z3764,Z160,Z160⟩,⟨(R (R Z1333 u10 10) u58 58),Z5152,(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R (R Z6138 u37 37) u71 71) u101 101),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2934 113),(R (R (R Z7129 u37 37) u71 71) u101 101),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4011,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5358,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R Z6426 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3133,Z7500,Z3133,Z3133⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4519,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1633 32),Z5694,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),(R (R Z6627 u37 37) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3335,(R (R Z7774 u37 37) u101 101),Z3335,Z3335⟩⟩,⟨⟨Z1114,Z4905,Z1114,Z1114⟩,⟨(R Z1867 u116 116),Z5852,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2754,Z6876,Z2754,Z2754⟩,Z3540⟩⟩,⟨⟨⟨Z260,Z3820,Z260,Z260⟩,⟨Z1360,Z5203,Z1360,Z1360⟩,⟨(R u74 Z2171 74),(R Z6270 u116 116),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u122 Z2992 122),(R (R Z7312 u37 37) u101 101),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z588 u10 10),Z4123,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1505,Z5413,Z1505,Z1505⟩,⟨(R Z2319 u37 37),Z6508,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3167,Z7562,Z3167,Z3167⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4693,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1654 96),Z5730,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),Z6688,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3395,(R (R Z7817 u37 37) u101 101),Z3395,Z3395⟩⟩,⟨⟨(R Z1170 u21 21),Z5007,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z5879 u70 70),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2780,(R Z6958 u70 70),Z2780,Z2780⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3859,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1400,Z5259,Z1400,Z1400⟩,⟨Z2209,(R (R (R Z6319 u37 37) u77 77) u101 101),Z2209,Z2209⟩,⟨Z3031,(R (R (R Z7371 u37 37) u101 101) u116 116),Z3031,Z3031⟩⟩,⟨⟨Z671,Z4239,Z671,Z671⟩,⟨(R u96 Z1547 96),Z5526,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),(R Z6546 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3236,(R (R Z7689 u37 37) u101 101),Z3236,Z3236⟩⟩,⟨⟨Z997,Z4739,Z997,Z997⟩,⟨Z1752,Z5765,Z1752,Z1752⟩,⟨(R u113 Z2515 113),(R Z6782 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3446⟩,⟨⟨(R u32 Z1215 32),Z5067,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2027 u71 71) u101 101),Z6004,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨(R Z2809 u51 51),(R (R (R (R Z7010 u37 37) u70 70) u101 101) u116 116),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3879,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1419 32),Z5288,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,Z6374,Z2236,Z2236⟩,⟨(R u122 Z3081 122),(R Z7446 u77 77),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4361,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1581 32),Z5580,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),Z6600,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7725,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1038 u116 116),Z4788,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5815,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2682 49),Z6835,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3500⟩,⟨⟨Z1255,Z5116,Z1255,Z1255⟩,⟨(R u112 Z2067 112),(R Z6076 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2852,(R (R Z7071 u71 71) u77 77),Z2852,Z2852⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33569 ok33569)
