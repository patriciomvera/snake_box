import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32962 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3473789) (lf 891820483057057842) (lf 1138821)) (node (lf 97318121824393) (lf 6641602564839673528336) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399367) (lf 115459526115370) (lf 14027399367) (lf 14027399367)) (node (lf 16175161519) (lf 107756703268884) (lf 16175161519) (lf 16175161519))) (node (node (lf 7527046286980976582788) (lf 878297595318222876) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288702993) (lf 7379472334386467536924) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 693629112224530440) (lf 1712209) (lf 1712209)) (node (lf 69827377979483) (lf 7305658333195195957270) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 46732801187861) (lf 1080958479508570156) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639145) (lf 8855419026968287068190) (lf 12416639145) (lf 12416639145)) (node (lf 119311441649815) (lf 9002749775282748817420) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326221) (lf 882790193923768346) (lf 3326221) (lf 3326221))) (node (node (lf 103364831715482) (lf 1144024267454660680) (lf 103364831715482) (lf 103364831715482)) (node (lf 17114325175) (lf 88520215904270) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 78068681359374) (lf 8523604055) (lf 8523604055)) (node (lf 3162439) (lf 8707809048879858073636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40134926016521) (lf 774708755769425936) (lf 1107996566926999602) (lf 40134926016521)) (node (lf 163831125213227) (lf 6420169582758764707864) (lf 163831125213227) (lf 163831125213227)) (node (lf 120410416455883) (lf 909835981346619425) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974509) (lf 909834881834975252) (lf 1974509) (lf 1974509))) (node (node (lf 96217938911371) (lf 878294296917508126) (lf 96217938911371) (lf 96217938911371)) (node (lf 32439284441139) (lf 9298077833243826683932) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432081) (lf 891787497708077064) (lf 14027432081) (lf 14027432081)) (node (lf 138004481663163) (lf 909809593067388950) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 963870386419859607) (lf 1080971124630487086) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 94905178124558541550665754) (lf 8043618180232095678508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 1062926485121548300) (lf 5973385289) (lf 5973385289)) (node (lf 3522841) (lf 9076707896060143026202) (lf 3522841) (lf 3522841))) (node (node (lf 855771900802187406) (lf 981901280086278228) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564861) (lf 111061479538708) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 9224317870850037137422) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391821) (lf 1062940778772709414) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9597722763) (lf 1080953530431176720) (lf 9224281871739832057924) (lf 9597722763)) (node (lf 130304007577741) (lf 7822131139562495524888) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 8707493781512778776584) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727329169461) (lf 1126010965704917012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072136) (lf 981874339568369694) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134152768102564) (lf 6862963501421172195358) (lf 134152768102564) (lf 134152768102564)) (node (lf 64327135158341) (lf 8707502790911056789516) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067245757) (lf 9002920917566147346454) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 2080612379) (lf 1144013272338382900) (lf 2080612379) (lf 2080612379)) (node (lf 4094074909) (lf 9298140900131284402234) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905995) (lf 78068681179150) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260711) (lf 90163309264932) (lf 3260711) (lf 3260711))) (node (node (lf 3557105701) (lf 1144052854756982908) (lf 3557105701) (lf 3557105701)) (node (lf 46734412161093) (lf 747686059164614682) (lf 46734412161093) (lf 46734412161093)) (node (lf 958501) (lf 84665214124052) (lf 958501) (lf 958501)) (node (lf 3391835) (lf 8707809049979369701414) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112709673787531) (lf 837759151089598488) (lf 9224434995226674561094) (lf 112709673787531)) (node (lf 34637770743823) (lf 6198817663272125448220) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062963875027648652) (lf 1062924286098046984) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114783927) (lf 7305604289999667413014) (lf 17114783927) (lf 17114783927))) (node (node (lf 188437) (lf 963862690173468712) (lf 188437) (lf 188437)) (node (lf 105015642742935) (lf 8043600158137004769310) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 7748308127873434304524) (lf 1761367) (lf 1761367)) (node (lf 1056895) (lf 8707601877799440515098) (lf 1056895) (lf 1056895))) (node (node (lf 120407194820747) (lf 954865386523361338) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564735) (lf 76974471151628) (lf 1564735) (lf 1564735)) (node (lf 1126020317460381850) (lf 9076473702282449567758) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277107) (lf 7305793448880598712356) (lf 3277107) (lf 3277107))) (node (node (lf 819750800968704162) (lf 7600761199080276983824) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 179226167328839) (lf 1098968476816801825) (lf 179226167328839) (lf 179226167328839)) (node (lf 68727060930637) (lf 945846087204503572) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457393) (lf 1062957271447273514) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 1098986069003108402) (lf 1597579)) (node (lf 11342766217) (lf 7600833256674315042832) (lf 11342766217) (lf 11342766217)) (node (lf 14027399365) (lf 115454224252961) (lf 14027399365) (lf 14027399365)) (node (lf 15772278959) (lf 129749620178964) (lf 15772278959) (lf 15772278959))) (node (node (lf 43433863553039) (lf 878304192388087836) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703057) (lf 8043591149838238384156) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 738665108498317320) (lf 5436465169) (lf 5436465169)) (node (lf 1702429936701104186) (lf 9076545764274534137878) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 47830836387863) (lf 819750800632234030) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 8855211866882985787432) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 8707610877302113878028) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326223) (lf 1062934181702942746) (lf 3326223) (lf 3326223))) (node (node (lf 17044242358287) (lf 1080976071694614604) (lf 17044242358287) (lf 17044242358287)) (node (lf 9371806279240076607646) (lf 88520752545812) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 882783596854001678) (lf 8523603999) (lf 8523603999)) (node (lf 3293511) (lf 9003074047650059616292) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188989886728962057) (lf 810737552788455440) (lf 1108000964973576242) (lf 1188989886728962057)) (node (lf 26941055131661) (lf 7526974227183351070744) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478226456770) (lf 1062964971585765458) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974449) (lf 1107993268392067092) (lf 1974449) (lf 1974449))) (node (node (lf 783713206245908618) (lf 878297595452440606) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 33538661834789) (lf 8855419025868775440412) (lf 33538661834789) (lf 33538661834789)) (node (lf 8855378520966094717072) (lf 1098953083654127624) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9372081034554964132026) (lf 1107967979624480790) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 31337759285257) (lf 819754099167117364) (lf 31337759285257) (lf 31337759285257)) (node (lf 104466222637210) (lf 8855337969871575646252) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384969) (lf 7748515293456293724172) (lf 14564384969) (lf 14564384969)) (node (lf 3473693) (lf 9076743924857162055706) (lf 3473693) (lf 3473693))) (node (node (lf 270365) (lf 1144030864524427348) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 134148203487252) (lf 1548473) (lf 1548473)) (node (lf 14497218720) (lf 747680004065902612) (lf 14497218720) (lf 14497218720)) (node (lf 3539277) (lf 7453367402570055188518) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13624270987) (lf 878287699444989976) (lf 9224317900536851087428) (lf 13624270987)) (node (lf 130304812884109) (lf 9297870665461944008728) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 6124958618387998687240) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443416757) (lf 1126015363751493652) (lf 16443416757) (lf 16443416757))) (node (node (lf 114908697059469) (lf 1135014319085289502) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772796967) (lf 7895981169550786134046) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 738667307118788620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139105000128700) (lf 9076743922658138800150) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 6107144219) (lf 927841589735833654) (lf 6107144219) (lf 6107144219)) (node (lf 8389107741) (lf 10805583914) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 945833992576466958) (lf 67626072694811) (lf 67626072694811)) (node (lf 3424553) (lf 945846087204552740) (lf 3424553) (lf 3424553))) (node (node (lf 99517413499013) (lf 6346364587667236257808) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 747687708901818404) (lf 117111747322053) (lf 117111747322053)) (node (lf 16174882985) (lf 909811792090447892) (lf 16174882985) (lf 16174882985)) (node (lf 3318163) (lf 9224434977634488516646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112709673787525) (lf 927831143637172248) (lf 9224434997425697816650) (lf 112709673787525)) (node (lf 11879702695) (lf 6862900449926877265948) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720623630) (lf 5682272789415183171592) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 140204310192311) (lf 9224065673668950442006) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 221207) (lf 1144006675268616232) (lf 221207) (lf 221207)) (node (lf 1107989974287311014) (lf 7822257243650597011486) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 47834326425623) (lf 6125012663782550487052) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 7453232287984164061210) (lf 3252619) (lf 3252619))) (node (node (lf 981886983952629915) (lf 981891933633462330) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341883) (lf 88520081686540) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 7305604285601620901902) (lf 6241869853) (lf 6241869853)) (node (lf 3391803) (lf 9076680879959936892964) (lf 3391803) (lf 3391803))) (node (node (lf 1384489) (lf 6420178585559972954128) (lf 1384489) (lf 1384489)) (node (lf 117661570228418) (lf 91270269976614) (lf 117661570228418) (lf 117661570228418)) (node (lf 68726792233005) (lf 1125990074983677972) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211639) (lf 1062958370958917674) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 13221568645) (lf 3506559) (lf 945864778902454322) (lf 13221568645)) (node (lf 12416524453) (lf 7600842263873569800208) (lf 12416524453) (lf 12416524453)) (node (lf 14027399305) (lf 134151224066098) (lf 14027399305) (lf 14027399305)) (node (lf 131957100495022) (lf 108856349179924) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 1216014783430656015) (lf 954852741669879836) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16174686383) (lf 7896044218846057807900) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 9224110701968642834440) (lf 5436416017) (lf 5436416017)) (node (lf 140204713140443) (lf 909809593067323414) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 5838921751) (lf 927837191689322542) (lf 5838921751) (lf 5838921751)) (node (lf 1515673) (lf 7527082324569524437036) (lf 1515673) (lf 1515673)) (node (lf 1108004270019068054) (lf 891789696731267084) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3457297) (lf 7748515301152875118618) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614550765582) (lf 963883580894396494) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499769) (lf 2818842644) (lf 499769) (lf 499769)) (node (lf 1056863) (lf 1098956382189010958) (lf 1056863) (lf 1056863)) (node (lf 3490121) (lf 9224471005331995918372) (lf 3490121) (lf 3490121)))) (node (node (node (lf 92919001325701) (lf 900809545336029200) (lf 1108019656671526962) (lf 92919001325701)) (node (lf 59926403964965) (lf 6198817661073102192664) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634058124478159274122) (lf 1126029660020228204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 1062958370958917652) (lf 16846332147) (lf 16846332147))) (node (node (lf 927837191354310794) (lf 878304192522305566) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 64324987297813) (lf 6862945487022662680606) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605092925651) (lf 9002893888271801679880) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727732084845) (lf 8707745990788493377558) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101715094462601) (lf 927840490224205876) (lf 101715094462601) (lf 101715094462601)) (node (lf 137451571470490) (lf 7600977388355065577518) (lf 137451571470490) (lf 137451571470490)) (node (lf 1777877) (lf 8707773006888699510796) (lf 1777877) (lf 1777877)) (node (lf 3408159) (lf 747687701452734500) (lf 3408159) (lf 3408159))) (node (node (lf 1319069) (lf 1080981571400237142) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 88520752775190) (lf 1515681) (lf 1515681)) (node (lf 1990851) (lf 891795194289242132) (lf 1990851) (lf 1990851)) (node (lf 3375445) (lf 9076680881059448520742) (lf 3375445) (lf 3375445)))) (node (node (node (lf 42333143965709) (lf 878294296514854936) (lf 7748542346939895201862) (lf 42333143965709)) (node (lf 1062952877965025420) (lf 7527046284777389129752) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323589) (lf 738665108095533064) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826975031351) (lf 1108019656671526932) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114908697043081) (lf 878297596123529256) (lf 114908697043081) (lf 114908697043081)) (node (lf 65425170161715) (lf 6641611579735509680158) (lf 65425170161715) (lf 65425170161715)) (node (lf 134704738771155) (lf 882782497342128140) (lf 134704738771155) (lf 134704738771155)) (node (lf 14093889002893577470014) (lf 9224470997635414523926) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 50031738740763) (lf 963877534855512118) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091067) (lf 74775447896072) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 1125977980355641358) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195179) (lf 882795691481907236) (lf 3195179) (lf 3195179))) (node (node (lf 810740302977712260) (lf 7600743184681767469072) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 918844288368394372) (lf 882795691481792545) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16846266603) (lf 1107970178647539732) (lf 16846266603) (lf 16846266603)) (node (lf 3473761) (lf 111055640870954) (lf 3473761) (lf 3473761)))) (node (node (node (lf 112710479093893) (lf 981874339165716504) (lf 9076897092324469669996) (lf 112710479093893)) (node (lf 11745419407) (lf 7895918118056491204636) (lf 11745419407) (lf 11745419407)) (node (lf 114912858300559) (lf 675614714251886600) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023641) (lf 7305649325995941199894) (lf 2023641) (lf 2023641))) (node (node (lf 679963) (lf 819749701120606252) (lf 679963) (lf 679963)) (node (lf 1515577) (lf 9297996769550045495326) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 8707556834106585333772) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 9224119719063502241818) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025421) (lf 918844286085726280) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228243487) (lf 891801246301208588) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 9224065669270903930894) (lf 8389369933) (lf 8389369933)) (node (lf 3408193) (lf 8707755005684329529380) (lf 3408193) (lf 3408193))) (node (node (lf 89462576903014139050622984) (lf 7822131135164449013776) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 48933166964745) (lf 882796795087323174) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091565) (lf 891803990382395412) (lf 139104396091565) (lf 139104396091565)) (node (lf 3187075) (lf 1062960569982205994) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 882795696314450053) (lf 734172510832263184) (lf 1126008766681628722) (lf 882795696314450053)) (node (lf 6789194545579406164104) (lf 7600977371862391160848) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 50033081294923) (lf 945863684692525124) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200706608) (lf 134148203626516) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 113809185431691) (lf 1080953531236483100) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879653521) (lf 7527172387765978988572) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 9224119709167897591816) (lf 16174948559) (lf 16174948559)) (node (lf 139105067032763) (lf 1107967979624415254) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 118209782161559) (lf 963877534318641198) (lf 118209782161559) (lf 118209782161559)) (node (lf 32439015923739) (lf 8043591158634331406380) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 882782497342373900) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 7453376403172240179226) (lf 3408153) (lf 3408153))) (node (node (lf 105014031999119) (lf 1135020366734786638) (lf 105014031999119) (lf 105014031999119)) (node (lf 466977) (lf 107756703195156) (lf 466977) (lf 466977)) (node (lf 761889) (lf 7748542316153569624078) (lf 761889) (lf 761889)) (node (lf 3244363) (lf 882796790993535014) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900803498022609028) (lf 954870333050617872) (lf 9002902928456405270596) (lf 900803498022609028)) (node (lf 59926403915789) (lf 6862900447727854010392) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458688525) (lf 6124949611188743929864) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315731) (lf 945866977925742612) (lf 16846315731) (lf 16846315731))) (node (node (lf 44533509398537) (lf 954852741804097566) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702859460773) (lf 8043537107742221467678) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089988771796639938) (lf 6051171644292049518604) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 114852675792889672658288700) (lf 8707754997987748134934) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 972878685320454294) (lf 963877534721294388) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124077) (lf 8043699252721969889338) (lf 4094124077) (lf 4094124077)) (node (lf 1777817) (lf 675618010907705358) (lf 1777817) (lf 1777817)) (node (lf 3522847) (lf 8707610890496253411364) (lf 3522847) (lf 3522847))) (node (node (lf 1368227) (lf 1135026963804553306) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 1107967979624341526) (lf 1630403) (lf 1630403)) (node (lf 958573) (lf 1098960780235292692) (lf 958573) (lf 958573)) (node (lf 3359063) (lf 7748542329347709157414) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1207006484530069517) (lf 878297595049787416) (lf 9002956972751445442630) (lf 1207006484530069517)) (node (lf 26941189349415) (lf 8043555118842196099096) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963875027697860) (lf 882780298318872584) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114783987) (lf 6125012669280108625942) (lf 17114783987) (lf 17114783987))) (node (node (lf 7674566190327676371080) (lf 900812295390167080) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633159703) (lf 7600869293167915466782) (lf 65424633159703) (lf 65424633159703)) (node (lf 118761551708356) (lf 1098955282677137420) (lf 118761551708356) (lf 118761551708356)) (node (lf 17114816759) (lf 7231862351899992031258) (lf 17114816759) (lf 17114816759))) (node (node (lf 102814874558603) (lf 1144014371850010678) (lf 102814874558603) (lf 102814874558603)) (node (lf 12684992669) (lf 88519813251080) (lf 12684992669) (lf 12684992669)) (node (lf 137453652033738) (lf 7305586271203111387150) (lf 137453652033738) (lf 137453652033738)) (node (lf 3326251) (lf 1062939679261081636) (lf 3326251) (lf 3326251))) (node (node (lf 161631296618535) (lf 6198808649475800924176) (lf 161631296618535) (lf 161631296618535)) (node (lf 47834058006599) (lf 909817295487451172) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 90163309215764) (lf 16846250187) (lf 16846250187)) (node (lf 3285391) (lf 135247849472042) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7526974222789667537028) (lf 878288799225069596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719405) (lf 9371657643955939688476) (lf 3288719405) (lf 3288719405)) (node (lf 13893198023) (lf 9002686722688942260232) (lf 13893198023) (lf 13893198023)) (node (lf 16443449529) (lf 9076536757075279380502) (lf 16443449529) (lf 16443449529))) (node (node (lf 3557007381) (lf 927836092177694764) (lf 3557007381) (lf 3557007381)) (node (lf 3825639465) (lf 8043699237328807100446) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 7231862344203410636812) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326217) (lf 909811792090578970) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736280076) (lf 963880282359513160) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325087) (lf 725164211931660302) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 7748371179367729233934) (lf 6376087631) (lf 6376087631)) (node (lf 3522881) (lf 8707773020082839044132) (lf 3522881) (lf 3522881))) (node (node (lf 97318121824421) (lf 6346436645261274316816) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614661) (lf 3355787297) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135039063399415980) (lf 1098969576328445972) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3375485) (lf 1108000964973576234) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 1335429) (lf 3506557) (lf 909834881834975282) (lf 1335429)) (node (lf 11879653543) (lf 6862963493724590800912) (lf 11879653543) (lf 11879653543)) (node (lf 114912455614601) (lf 107762944606258) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114734799) (lf 108856349114388) (lf 17114734799) (lf 17114734799))) (node (node (lf 1171471) (lf 810737553593761820) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 8043555121041219354652) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 693629112761401352) (lf 5436465229) (lf 5436465229)) (node (lf 69827377979451) (lf 7748380190965030502422) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1237015) (lf 1135001675037114412) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 9298140884738121613342) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415255) (lf 747674506776330252) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211535) (lf 891797393312727066) (lf 3211535) (lf 3211535))) (node (node (lf 846764701413228684) (lf 927853684363739212) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819226783) (lf 909815644944941070) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 909805195020812302) (lf 6376054815) (lf 6376054815)) (node (lf 3211591) (lf 9002956954059747770404) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40134926082057) (lf 878296495001272336) (lf 1126010965704917042) (lf 40134926082057)) (node (lf 163831125229611) (lf 6641530511643681980440) (lf 163831125229611) (lf 163831125229611)) (node (lf 113813212455051) (lf 909835987185123398) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175177937) (lf 945863679390810132) (lf 16175177937) (lf 16175177937))) (node (node (lf 113810124955787) (lf 774708756708950046) (lf 113810124955787) (lf 113810124955787)) (node (lf 1378133375436881971) (lf 8043735265026314502172) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948553) (lf 909801896485994504) (lf 16174948553) (lf 16174948553)) (node (lf 9372081034555501134042) (lf 945838390623223830) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 117659959230615) (lf 1135002774548742190) (lf 117659959230615) (lf 117659959230615)) (node (lf 94905178124558541550600218) (lf 8855274919476792344620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 1098955282677383180) (lf 5973385241) (lf 5973385241)) (node (lf 3375389) (lf 9224281848650087874586) (lf 3375389) (lf 3375389))) (node (node (lf 855771900802154638) (lf 1080980469741125716) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564857) (lf 115454224113684) (lf 1564857) (lf 1564857)) (node (lf 1777873) (lf 9224434964440348983310) (lf 1777873) (lf 1777873)) (node (lf 3440973) (lf 1098969576328544294) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10403029131) (lf 1134996725959720976) (lf 8707809066472044118084) (lf 10403029131)) (node (lf 103915460010125) (lf 7895918115857467949080) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 9076428662987640897544) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664576213) (lf 1062964968028782612) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849055752) (lf 981891931754414110) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134153036538020) (lf 7379472335485979164702) (lf 134153036538020) (lf 134153036538020)) (node (lf 46734814781461) (lf 9076437672385918910476) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067180221) (lf 9224281846451064619030) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 32437673631771) (lf 837769597188259894) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107765) (lf 9371927876426256826426) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 882783596853755918) (lf 67626341195803) (lf 67626341195803)) (node (lf 3309863) (lf 882795691481841700) (lf 3309863) (lf 3309863))) (node (node (lf 3557138469) (lf 5756068777307456864272) (lf 3557138469) (lf 3557138469)) (node (lf 5167980613) (lf 88521021210650) (lf 5167980613) (lf 5167980613)) (node (lf 565285) (lf 84665750994964) (lf 565285) (lf 565285)) (node (lf 3440987) (lf 9002956955159259398182) (lf 3440987) (lf 3440987)))) (node (node (node (lf 95118293049483) (lf 878304192119652376) (lf 8707809069770579001418) (lf 95118293049483)) (node (lf 34637770711055) (lf 6346391615862070296604) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 1098953083653881864) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 7453178242589612261398) (lf 16577650871) (lf 16577650871))) (node (node (lf 221205) (lf 981877088682983464) (lf 221205) (lf 221205)) (node (lf 135802505322663) (lf 7379535385880762466334) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 8707538819708075819020) (lf 48934106488855) (lf 48934106488855)) (node (lf 1056893) (lf 9002749782979330211866) (lf 1056893) (lf 1056893))) (node (node (lf 120409073901723) (lf 963872585778118714) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 738667307118895116) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 9224047654872394416142) (lf 6241869909) (lf 6241869909)) (node (lf 3391797) (lf 7748515306650433257508) (lf 3391797) (lf 3391797))) (node (node (lf 95668787273890) (lf 8043483056850111528976) (lf 95668787273890) (lf 95668787273890)) (node (lf 963883583378350274) (lf 1098968479837356068) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 68727060930605) (lf 1062939679260966932) (lf 68727060930605) (lf 68727060930605)) (node (lf 3482023) (lf 1098986069003108394) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 106663500660868) (lf 3408255) (lf 1107993268392067122) (lf 106663500660868)) (node (lf 97318121808009) (lf 8043555114444149587984) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 115459526115378) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114456239) (lf 134148203560980) (lf 17114456239) (lf 17114456239))) (node (node (lf 43433863667727) (lf 900809546141335580) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702701) (lf 6863008536317934354460) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 738665109035188232) (lf 5436448841) (lf 5436448841)) (node (lf 1702428837122097210) (lf 9224119716864478986262) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 47832447000599) (lf 837765199141748782) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515701) (lf 8043618178033072422952) (lf 1515701) (lf 1515701)) (node (lf 135804116066455) (lf 9224119711366920847372) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375377) (lf 1098962979258777626) (lf 3375377) (lf 3375377))) (node (node (lf 86440483642843358226989070) (lf 1135019267223158860) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516153) (lf 88521021014036) (lf 516153) (lf 516153)) (node (lf 778333) (lf 891790796242960398) (lf 778333) (lf 778333)) (node (lf 3342663) (lf 9076861023945032040484) (lf 3342663) (lf 3342663)))) (node (node (node (lf 84122371432581) (lf 819744752043212816) (lf 1126015363751493682) (lf 84122371432581)) (node (lf 59926672416811) (lf 7600761203478323494936) (lf 59926672416811) (lf 59926672416811)) (node (lf 8043708269824413548682) (lf 1098993765584617505) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177937) (lf 1126007667169984532) (lf 16175177937) (lf 16175177937))) (node (node (lf 927828394321764490) (lf 810737553727979550) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 29140480991253) (lf 9298140883638609985564) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 1107960283043086344) (lf 1728595) (lf 1728595)) (node (lf 9298289549712696230074) (lf 7305793441184017317910) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210772) (lf 837768497676632116) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 137451705696443) (lf 8043708252224643252268) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777879) (lf 8707745985290935238668) (lf 1777879) (lf 1777879)) (node (lf 3490077) (lf 9224317877447106904090) (lf 3490077) (lf 3490077))) (node (node (lf 270361) (lf 1144030866671910996) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 137449758998548) (lf 1548465) (lf 1548465)) (node (lf 1990891) (lf 82466190835732) (lf 1990891) (lf 1990891)) (node (lf 3359055) (lf 7748515307749944885286) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624369291) (lf 734173610880778264) (lf 9003074065242245660740) (lf 13624369291)) (node (lf 846773498580074636) (lf 9371657641756916432920) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130305886871749) (lf 639585917232857096) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664330421) (lf 1099008059235991572) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697059465) (lf 1144003926154002462) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508531) (lf 8043555122140730982430) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400632852) (lf 747674506507747340) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139105000063164) (lf 9224317875248083648534) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 50031738724379) (lf 927848737836482614) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 137449759055994) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 1062927584632930318) (lf 67626072629275) (lf 67626072629275)) (node (lf 3457321) (lf 1062939679261016100) (lf 3457321) (lf 3457321))) (node (node (lf 6641602578041397330052) (lf 6420151563962208682000) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289221) (lf 90170758348836) (lf 117111747289221) (lf 117111747289221)) (node (lf 1646761) (lf 945840589646282772) (lf 1646761) (lf 1646761)) (node (lf 3375457) (lf 9076897053841562697766) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95118293082253) (lf 954852741401444376) (lf 9224480033421971603530) (lf 95118293082253)) (node (lf 11879702671) (lf 7379409283991684235292) (lf 11879702671) (lf 11879702671)) (node (lf 12322848423588720590862) (lf 6051207670890045292552) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1144050111280234678) (lf 6125057705276382412822) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 417815) (lf 783720904101576748) (lf 417815) (lf 417815)) (node (lf 1107989974287310998) (lf 7896044219945569435678) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426781003799) (lf 693631311247785996) (lf 65426781003799) (lf 65426781003799)) (node (lf 3350935) (lf 7748380193164053757978) (lf 3350935) (lf 3350935))) (node (node (lf 981886983818403978) (lf 1080966176089964602) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228309039) (lf 882782497342234636) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 7453178238191565750286) (lf 6241820749) (lf 6241820749)) (node (lf 3506491) (lf 9224254832549881741348) (lf 3506491) (lf 3506491))) (node (node (lf 26940786663461) (lf 6641539514444890226704) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 91270270042150) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 91262283989012) (lf 139104127639757) (lf 139104127639757)) (node (lf 3252619) (lf 1098987168514752554) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 11074117765) (lf 3539327) (lf 1062958370958917682) (lf 11074117765)) (node (lf 11342749833) (lf 7600869285471334072336) (lf 11342749833) (lf 11342749833)) (node (lf 14564270217) (lf 135247849472033) (lf 14564270217) (lf 14564270217)) (node (lf 139653681889454) (lf 111055640870932) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 1216014783430770703) (lf 963859940924637212) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879686313) (lf 8043618171436002656284) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 747672308289945608) (lf 7583965201) (lf 7583965201)) (node (lf 140204713140411) (lf 945838390623158294) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 47832447049751) (lf 954858789453594670) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 7600869300864496861228) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 909804095509184524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3490065) (lf 8707745992987516633114) (lf 3490065) (lf 3490065))) (node (node (lf 87421577519247) (lf 963883583041880142) (lf 87421577519247) (lf 87421577519247)) (node (lf 499761) (lf 3355713556) (lf 499761) (lf 499761)) (node (lf 778273) (lf 7748515294555805351950) (lf 778273) (lf 778273)) (node (lf 3539273) (lf 91262820892710) (lf 3539273) (lf 3539273)))) (node (node (node (lf 92919001391241) (lf 918823943845543952) (lf 1126034055449444402) (lf 92919001391241)) (node (lf 33538124898317) (lf 6346391613663047041048) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 1126034058066739316) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 1098987168514752532) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 900809546275553310) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 7379454321087469649950) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 133605361361107) (lf 9076689871766028861448) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727732019261) (lf 9002893895968383074326) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 119307280507017) (lf 954862087988478004) (lf 119307280507017) (lf 119307280507017)) (node (lf 137451705688218) (lf 8043618184630142189620) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564368537) (lf 8707809035685718540300) (lf 14564368537) (lf 14564368537)) (node (lf 3440927) (lf 7231871364596804927524) (lf 3440927) (lf 3440927))) (node (node (lf 1319065) (lf 1135024764781297750) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 909815645481811990) (lf 1450145) (lf 1450145)) (node (lf 1990819) (lf 909809593067159572) (lf 1990819) (lf 1990819)) (node (lf 3391829) (lf 7748524314949199642662) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42334217707533) (lf 774708756306296856) (lf 9002920943954426413126) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 7600833261072361553944) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724033677) (lf 747672307484491784) (lf 114912724033677) (lf 114912724033677)) (node (lf 205617131085910) (lf 1126034055449444372) (lf 205617131085910) (lf 205617131085910))) (node (node (lf 114910844559501) (lf 810740302842593320) (lf 114910844559501) (lf 114910844559501)) (node (lf 30239992635415) (lf 8043564129339985739806) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 891789696731086860) (lf 134704470319301) (lf 134704470319301)) (node (lf 115457138711704186634616894) (lf 9224480004834669281302) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 87421711769739) (lf 981884785264377910) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685058221) (lf 738678858701897736) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 5682272792713718054926) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244331) (lf 891802890870865956) (lf 3244331) (lf 3244331))) (node (node (lf 810742502000967812) (lf 8043465042451602014224) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954873085387358340) (lf 882795697723179044) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726091) (lf 1125984577425457172) (lf 15906726091) (lf 15906726091)) (node (lf 3490145) (lf 115454224252970) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112711552835717) (lf 1080953530968047640) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226767) (lf 8043492070646436053020) (lf 12819226767) (lf 12819226767)) (node (lf 14027448519) (lf 7305586267904576503816) (lf 14027448519) (lf 14027448519)) (node (lf 2023609) (lf 7453223278585886048278) (lf 2023609) (lf 2023609))) (node (node (lf 679987) (lf 837764099630121004) (lf 679987) (lf 679987)) (node (lf 3825655861) (lf 9371783745845017919518) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 9224065668171392303116) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3547567) (lf 84665751126042) (lf 3547567) (lf 3547567))) (node (node (lf 51129237069837) (lf 918844288233209928) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341855) (lf 1062926485121409036) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 738668407033200654) (lf 6241755165) (lf 6241755165)) (node (lf 3440961) (lf 9002902910864219226148) (lf 3440961) (lf 3440961))) (node (node (lf 10920724719606218145828) (lf 7895918111459421437968) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 99135164195684672269221896) (lf 891803996489564198) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507057627309) (lf 909818389160312852) (lf 132507057627309) (lf 132507057627309)) (node (lf 3219847) (lf 1126010965704917034) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1122313) (lf 734173610343907344) (lf 945866977925742642) (lf 1122313)) (node (lf 32438747504683) (lf 5829873772398985314328) (lf 32438747504683) (lf 32438747504683)) (node (lf 181424653697099) (lf 1098986069003108385) (lf 181424653697099) (lf 181424653697099)) (node (lf 13577380161132188794928) (lf 135247849472020) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 96217938927759) (lf 1134996726765027356) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686377) (lf 8043681221830785957916) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 74770146476040) (lf 14027448465) (lf 14027448465)) (node (lf 140204578791643) (lf 1125982378402332694) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 118209782210711) (lf 981880387217866798) (lf 118209782210711) (lf 118209782210711)) (node (lf 67623924949035) (lf 8855247897879028072492) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401685) (lf 891789696731332620) (lf 5973401685) (lf 5973401685)) (node (lf 3424537) (lf 7748524308352129875994) (lf 3424537) (lf 3424537))) (node (node (lf 7010483411371519295630) (lf 1144027565989544014) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1056825) (lf 107762944606228) (lf 1056825) (lf 1056825)) (node (lf 1056857) (lf 9224281842053018107918) (lf 1056857) (lf 1056857)) (node (lf 3260747) (lf 891803990382493734) (lf 3260747) (lf 3260747)))) (node (node (node (lf 900812294115631236) (lf 963859940119330832) (lf 9076689904751377694788) (lf 900812294115631236)) (node (lf 90673421238059478307602444) (lf 7379409281792660979736) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710733) (lf 630578717441228808) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 1062960569982205972) (lf 2007157) (lf 2007157))) (node (node (lf 82208726765350394861289480) (lf 954870333990141982) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 103366442524836) (lf 9297915704756752678942) (lf 103366442524836) (lf 103366442524836)) (node (lf 1089990970819895490) (lf 6124958620587021942796) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 114852675792889672121417788) (lf 9076689879462610255894) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7969822190145161576584) (lf 981883685752750132) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124061) (lf 8043735281518988918842) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 693632409685622798) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 9002758795676143108132) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 1144034163059310682) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1107967980363235350) (lf 1663171) (lf 1663171)) (node (lf 892997) (lf 1107967979624251412) (lf 892997) (lf 892997)) (node (lf 3424599) (lf 8707773021182350671910) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1207006484530167821) (lf 810737553325326360) (lf 9076743949046417866822) (lf 1207006484530167821)) (node (lf 26941189349391) (lf 7600842268271616311320) (lf 26941189349391) (lf 26941189349391)) (node (lf 936861435992506508) (lf 891787497707831304) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577880279) (lf 693636808805924886) (lf 16577880279) (lf 16577880279))) (node (node (lf 7674638256168252850316) (lf 918826693899681832) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855638) (lf 7896017198347805163550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134154915848402) (lf 1107962482066096140) (lf 134154915848402) (lf 134154915848402)) (node (lf 17114816703) (lf 7305649328194964455450) (lf 17114816703) (lf 17114816703))) (node (node (lf 120407060603019) (lf 900822190994817082) (lf 120407060603019) (lf 120407060603019)) (node (lf 16980091053) (lf 909815644542287880) (lf 16980091053) (lf 16980091053)) (node (lf 120410617757850) (lf 7453160223793056235534) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391789) (lf 1098968476816916516) (lf 3391789) (lf 3391789))) (node (node (lf 161631833489447) (lf 6420169578360718196752) (lf 161631833489447) (lf 161631833489447)) (node (lf 1468220762757857351) (lf 945846087204503585) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1941613) (lf 882795691481792532) (lf 1941613) (lf 1941613)) (node (lf 3375473) (lf 137447141163050) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7527046280383705464964) (lf 756694358065217564) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719377) (lf 8043537106642709839900) (lf 3288719377) (lf 3288719377)) (node (lf 13893197967) (lf 9076473698983914684424) (lf 13893197967) (lf 13893197967)) (node (lf 1777849) (lf 747680004334469142) (lf 1777849) (lf 1777849))) (node (node (lf 29139004497941) (lf 954857689941966892) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 8043708244528061857822) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 7305649320498383061004) (lf 135804250415315) (lf 135804250415315)) (node (lf 3178765) (lf 945840589646413850) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736230924) (lf 981894680869027912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325179) (lf 693632416597884942) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 8707601871202370748430) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 9002920925262728740900) (lf 3547567) (lf 3547567))) (node (node (lf 101716168335525) (lf 6420223621556246741008) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125765) (lf 10804936746) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080994218401956012) (lf 1107976775717404692) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3391869) (lf 1126015363751493674) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 1597573) (lf 3539325) (lf 945863679390810162) (lf 1597573)) (node (lf 101716168335497) (lf 7379472327789397770256) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270279) (lf 108862456250418) (lf 14564270279) (lf 14564270279)) (node (lf 17114734767) (lf 111055640805396) (lf 17114734767) (lf 17114734767))) (node (node (lf 25840603766799) (lf 819744752848519196) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288670225) (lf 7600842270470639566876) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 9224065665972369047560) (lf 5436465225) (lf 5436465225)) (node (lf 68727731871803) (lf 8707610882799672016918) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 2080579607) (lf 1144008874291871788) (lf 2080579607) (lf 2080579607)) (node (lf 1515703) (lf 9371927861033094037534) (lf 1515703) (lf 1515703)) (node (lf 135804116164807) (lf 747674507313201164) (lf 135804116164807) (lf 135804116164807)) (node (lf 3244303) (lf 909811792090644506) (lf 3244303) (lf 3244303))) (node (node (lf 103364831715468) (lf 954875282128011340) (lf 103364831715468) (lf 103364831715468)) (node (lf 17114325167) (lf 945844441963970574) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 1062927584633110542) (lf 8523604047) (lf 8523604047)) (node (lf 3227975) (lf 9076743930354720194596) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188972293469110281) (lf 783715955024183312) (lf 1062964968028782642) (lf 1188972293469110281)) (node (lf 1417261) (lf 6862891440528599253016) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 1062958370958917665) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177905) (lf 1062957271447273492) (lf 16175177905) (lf 16175177905))) (node (node (lf 113811198697611) (lf 878296495940796446) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482805) (lf 9298113862040845713436) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 945830694041829384) (lf 14027399313) (lf 14027399313)) (node (lf 9372081034555501134010) (lf 1062931982679687190) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 117659959279767) (lf 1135014320159031342) (lf 117659959279767) (lf 117659959279767)) (node (lf 138001394393243) (lf 7527172396562072010796) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973286937) (lf 1107962482066341900) (lf 5973286937) (lf 5973286937)) (node (lf 3391773) (lf 8707809043382299934746) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 1080980471888609364) (lf 1318945) (lf 1318945)) (node (lf 1564849) (lf 115459526115348) (lf 1564849) (lf 1564849)) (node (lf 1777825) (lf 693636807732150292) (lf 1777825) (lf 1777825)) (node (lf 3457357) (lf 1107976775717503014) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13624254603) (lf 1144003925214478352) (lf 9002956971651933814852) (lf 13624254603)) (node (lf 130304812884133) (lf 8043492068447412797464) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 639585915219591176) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980549845) (lf 1098993765584617492) (lf 16980549845) (lf 16980549845))) (node (node (lf 79724190736521) (lf 1080953531370700830) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675520925860) (lf 7527046288075924013086) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135158293) (lf 675616911396077580) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664527037) (lf 8707809041183276679190) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 50029859676187) (lf 900819991971561526) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094009373) (lf 9298113888429124780108) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 891790796242714638) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326247) (lf 891802890870800420) (lf 3326247) (lf 3326247))) (node (node (lf 99517413531813) (lf 5829855753602429288464) (lf 99517413531813) (lf 99517413531813)) (node (lf 5704851525) (lf 891797393312587802) (lf 5704851525) (lf 5704851525)) (node (lf 1974473) (lf 882790193923571732) (lf 1974473) (lf 1974473)) (node (lf 3490139) (lf 9076743931454231822374) (lf 3490139) (lf 3490139)))) (node (node (node (lf 112711552835723) (lf 900809545872900120) (lf 9002956974950468698186) (lf 112711552835723)) (node (lf 11142112670088899641358) (lf 6420178592157042720796) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 52232104534087) (lf 1107960283042840584) (lf 52232104534087) (lf 52232104534087)) (node (lf 140204310421719) (lf 7748326147769501958166) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 417813) (lf 1080956280485314600) (lf 417813) (lf 417813)) (node (lf 135801968320663) (lf 7527109338470707314718) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 9076473701182937939980) (lf 65426915254295) (lf 65426915254295)) (node (lf 1056881) (lf 9224110711864247484442) (lf 1056881) (lf 1056881))) (node (node (lf 837756402579759242) (lf 963877535123947578) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228341807) (lf 747686058225090572) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 693632410759413774) (lf 6241869901) (lf 6241869901)) (node (lf 3424567) (lf 8707745998485074772004) (lf 3424567) (lf 3424567))) (node (node (lf 100066833784994) (lf 6198817656675055681552) (lf 100066833784994) (lf 100066833784994)) (node (lf 113263121064130) (lf 1125990074983677985) (lf 113263121064130) (lf 113263121064130)) (node (lf 62129722466349) (lf 1098968476816801812) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506545) (lf 1126007667169984554) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 9463472261) (lf 3441023) (lf 1126007667169984562) (lf 9463472261)) (node (lf 11879653541) (lf 8855211853688846254096) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 115457378631730) (lf 14564270277) (lf 14564270277)) (node (lf 139654084772046) (lf 135247849406484) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 1215997190170869775) (lf 918823944650850332) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11879702697) (lf 8043600157037493141532) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 9002749773083725561864) (lf 7583965261) (lf 7583965261)) (node (lf 140204713140467) (lf 82466727870486) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 3691241495) (lf 900815593925050414) (lf 3691241495) (lf 3691241495)) (node (lf 12416524441) (lf 6862999537914772619308) (lf 12416524441) (lf 12416524441)) (node (lf 1108004270019068102) (lf 76969169731596) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3408145) (lf 1107970178647736346) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614550798358) (lf 1144026466477916236) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516145) (lf 84671052595220) (lf 516145) (lf 516145)) (node (lf 778329) (lf 945833992576712718) (lf 778329) (lf 778329)) (node (lf 3424585) (lf 9224434976534976888868) (lf 3424585) (lf 3424585)))) (node (node (node (lf 92918464454789) (lf 837759150552727568) (lf 1099008059235991602) (lf 92918464454789)) (node (lf 33538124898341) (lf 7895909108658213191704) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634004080183119200394) (lf 1098993768604794962) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177905) (lf 909835981346619412) (lf 16175177905) (lf 16175177905))) (node (node (lf 927837190414786698) (lf 819744752982736926) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 64324987412517) (lf 9371927859933582409756) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033618231379) (lf 1125974681821003784) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372076526007534436538) (lf 7453367393773962166294) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 84628054252200188107210760) (lf 900818892459933748) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004373065261210) (lf 8855419034664868462636) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 9002893890470824935436) (lf 14564384921) (lf 14564384921)) (node (lf 3522845) (lf 9224434971037418749978) (lf 3522845) (lf 3522845))) (node (node (lf 270353) (lf 981902377450422358) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 738672804677034006) (lf 1548449) (lf 1548449)) (node (lf 1925315) (lf 82466727706644) (lf 1925315) (lf 1925315)) (node (lf 3440975) (lf 8707745999584586399782) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1155085) (lf 878288798956634136) (lf 9076861041537218084932) (lf 1155085)) (node (lf 1062952877965025444) (lf 6641602569237720039448) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 112713566560397) (lf 675614712372822024) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135041812513849524) (lf 1108015258624950292) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 114910844559503) (lf 774711505823563816) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508519) (lf 8855211861385427648542) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400518164) (lf 76968632680460) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104597409980) (lf 9076861016248450646038) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 3959676955) (lf 954863187500105782) (lf 3959676955) (lf 3959676955)) (node (lf 12685107373) (lf 725156514947497992) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961242) (lf 1098956382188765198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3506473) (lf 1098968476816850980) (lf 3506473) (lf 3506473))) (node (node (lf 810742502202319010) (lf 6641512492847125954576) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 954875284611965122) (lf 90163309215777) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16107765928) (lf 1062934181702746132) (lf 16107765928) (lf 16107765928)) (node (lf 3408225) (lf 107756703334442) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112710479126669) (lf 963859940656201752) (lf 9003074072938827055186) (lf 112710479126669)) (node (lf 105015105872015) (lf 7600770212876601507868) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 6124994647185017716744) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023669) (lf 738672805616582678) (lf 2023669) (lf 2023669))) (node (node (lf 679959) (lf 810742501865848876) (lf 679959) (lf 679959)) (node (lf 1107986675685179542) (lf 8043618172535514284062) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65427317907527) (lf 693631311784656908) (lf 65427317907527) (lf 65427317907527)) (node (lf 3416479) (lf 8707610884998695272474) (lf 3416479) (lf 3416479))) (node (node (lf 981886983952621706) (lf 1135009371618508858) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228309023) (lf 882782501436162060) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 7748326143371455447054) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 7453376408669798318116) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 6862900443329807499280) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 882796790993436705) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307900154029) (lf 91262820859924) (lf 130307900154029) (lf 130307900154029)) (node (lf 3277175) (lf 1126008766681628714) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 13221601413) (lf 734170311808974864) (lf 1098987168514752562) (lf 13221601413)) (node (lf 11879653513) (lf 8043618164838932889616) (lf 11879653513) (lf 11879653513)) (node (lf 7969930299079227113608) (lf 137449758998578) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1974385) (lf 115454224252948) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365067) (lf 981874339434151964) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879686289) (lf 9297996768450533867548) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 7453232278088559411208) (lf 14027448525) (lf 14027448525)) (node (lf 139105067229371) (lf 1062931982679621654) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 100615985504407) (lf 954870335063883822) (lf 100615985504407) (lf 100615985504407)) (node (lf 67624059232283) (lf 7822230229749414133804) (lf 67624059232283) (lf 67624059232283)) (node (lf 1108004270018969750) (lf 1062926485121482764) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3522833) (lf 9002893898167406329882) (lf 3522833) (lf 3522833))) (node (node (lf 105014032031895) (lf 981897979403911246) (lf 105014032031895) (lf 105014032031895)) (node (lf 499745) (lf 10804936724) (lf 499745) (lf 499745)) (node (lf 761945) (lf 9002893891570336563214) (lf 761945) (lf 761945)) (node (lf 3162443) (lf 1062940778772643878) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110511187435657) (lf 927831143100301328) (lf 7748524331441874059332) (lf 110511187435657)) (node (lf 59927477723179) (lf 6420178589958019465240) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551710789) (lf 630578715964833800) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846348531) (lf 1107994367903711252) (lf 16846348531) (lf 16846348531))) (node (node (lf 9346855575561) (lf 918823944785068062) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 7600815249972386922526) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 133605361377491) (lf 8707809033486695284744) (lf 133605361377491) (lf 133605361377491)) (node (lf 114852675792889672658419804) (lf 9076680872263355498518) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 828750302635278472) (lf 954870335466537012) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548349) (lf 8043618185729653817398) (lf 1548349) (lf 1548349)) (node (lf 1777865) (lf 9076861010750892507148) (lf 1777865) (lf 1777865)) (node (lf 3473695) (lf 7453232293481722200100) (lf 3473695) (lf 3473695))) (node (node (lf 1319057) (lf 1144031964036055126) (lf 1319057) (lf 1319057)) (node (lf 855787295642878112) (lf 1062938032812687382) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1597603) (lf 945838390622994452) (lf 1597603) (lf 1597603)) (node (lf 3424597) (lf 9076689888258703278118) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42334217805837) (lf 878296495538143256) (lf 9224281872839343685702) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 7822194189957278826520) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 74769609424904) (lf 130306155323533) (lf 130306155323533)) (node (lf 205616661053494) (lf 1126035154961088532) (lf 205616661053494) (lf 205616661053494))) (node (node (lf 114910844559497) (lf 819747502097350696) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424633258023) (lf 6862999530218191224862) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 945832893064839180) (lf 134704738771141) (lf 134704738771141)) (node (lf 14093889002893577273406) (lf 738675004102967322) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 102815008792731) (lf 1080963977066709046) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058205) (lf 747686057956655112) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 675618012249899022) (lf 138003407855771) (lf 138003407855771)) (node (lf 3260715) (lf 909817289648783396) (lf 3260715) (lf 3260715))) (node (node (lf 1368103) (lf 9297843639466133225488) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 891802890870751265) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056427) (lf 747687700647411732) (lf 2056427) (lf 2056427)) (node (lf 3514795) (lf 129749620244522) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552966797) (lf 1134996726496591896) (lf 112711552966797) (lf 112711552966797)) (node (lf 855780697969049742) (lf 8855148809891132719132) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858267791) (lf 7453160220494521352200) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007257) (lf 7748371183765775745046) (lf 2007257) (lf 2007257))) (node (node (lf 1946361877) (lf 900814494413422636) (lf 1946361877) (lf 1946361877)) (node (lf 3825655849) (lf 8043681222930297585694) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151126) (lf 6125057699778824273932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 882790193923702810) (lf 3178761) (lf 3178761))) (node (node (lf 85835946946058649289785356) (lf 927851485340483656) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819325111) (lf 88520215658510) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 738668407570071566) (lf 8389369885) (lf 8389369885)) (node (lf 3473729) (lf 9076689887159191650340) (lf 3473729) (lf 3473729))) (node (node (lf 10920724719606218145800) (lf 8043492064049366286352) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12101460473106039095304) (lf 909818394999078950) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 139104127393965) (lf 945847186716147732) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244411) (lf 1062964968028782634) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 22541666230281) (lf 878288798419763216) (lf 1062960569982206002) (lf 22541666230281)) (node (lf 1342104577880981547) (lf 6198808653873847435288) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181425459003467) (lf 1098986072023400516) (lf 181425459003467) (lf 181425459003467)) (node (lf 1657395039200477232) (lf 137447141163028) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 113810124972175) (lf 1144003926019784732) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686353) (lf 7822338307344378200092) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 1125974681820938248) (lf 14027432137) (lf 14027432137)) (node (lf 140204578660539) (lf 882787994900512790) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100066162573463) (lf 981891932828155950) (lf 100066162573463) (lf 100066162573463)) (node (lf 67623924949019) (lf 9371756731943835041836) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401673) (lf 909804095509250060) (lf 5973401673) (lf 5973401673)) (node (lf 3473689) (lf 8707755000186771390490) (lf 3473689) (lf 3473689))) (node (node (lf 720663361889681550) (lf 963886879429279828) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 401441) (lf 108856349040660) (lf 401441) (lf 401441)) (node (lf 729121) (lf 8707809036785230168078) (lf 729121) (lf 729121)) (node (lf 3293515) (lf 909818389160411174) (lf 3293515) (lf 3293515)))) (node (node (node (lf 900812294652502148) (lf 963877532305375248) (lf 7748542345840383574084) (lf 900812294652502148)) (node (lf 97318390243469) (lf 7526983234382605828120) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 630578717978099720) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566549) (lf 1098989367538040852) (lf 8389566549) (lf 8389566549))) (node (node (lf 82209907356971112272592904) (lf 963859941058854942) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1098981675520925860) (lf 6420241643651337650206) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089990970954113218) (lf 639588115719241740) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 114852675792886373586534460) (lf 7748542320551616135190) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 972878685320454280) (lf 1080962877555081268) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107771) (lf 8043744288718243676218) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978123) (lf 738668406630416398) (lf 67626206978123) (lf 67626206978123)) (node (lf 3211559) (lf 9076545771971115532324) (lf 3211559) (lf 3211559))) (node (node (lf 29140078370853) (lf 1135039058432458864) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 1125988427595989014) (lf 1728707) (lf 1728707)) (node (lf 892965) (lf 738675003700232212) (lf 892965) (lf 892965)) (node (lf 3539287) (lf 9002920926362240368678) (lf 3539287) (lf 3539287)))) (node (node (node (lf 86321394720907) (lf 878300893584719896) (lf 9224317901636362715206) (lf 86321394720907)) (node (lf 34637770743847) (lf 7896026202248525037592) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062963875027697804) (lf 909801896485748744) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577880247) (lf 693636809342795798) (lf 16577880247) (lf 16577880247))) (node (node (lf 7674638256168252850312) (lf 927833893154439208) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107859607) (lf 8043591150937750011934) (lf 101717107859607) (lf 101717107859607)) (node (lf 134154714497220) (lf 1125976880844013580) (lf 134154714497220) (lf 134154714497220)) (node (lf 17114783935) (lf 7453223280784909303834) (lf 17114783935) (lf 17114783935))) (node (node (lf 120409073885339) (lf 918836589504331834) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091037) (lf 1125988426656464904) (lf 16980091037) (lf 16980091037)) (node (lf 137453652033690) (lf 7748308128972945932302) (lf 137453652033690) (lf 137453652033690)) (node (lf 3359023) (lf 1107975676205875236) (lf 3359023) (lf 3359023))) (node (node (lf 161631833538599) (lf 6862891436130552741904) (lf 161631833538599) (lf 161631833538599)) (node (lf 179225630408775) (lf 945846092506480676) (lf 179225630408775) (lf 179225630408775)) (node (lf 8389533805) (lf 891802890870751252) (lf 8389533805) (lf 8389533805)) (node (lf 3408241) (lf 891820483057057834) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7527046286980976582794) (lf 774708756574732316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703087) (lf 6420241642551826022428) (lf 7583703087) (lf 7583703087)) (node (lf 13893165199) (lf 9224047651573859532808) (lf 13893165199) (lf 13893165199)) (node (lf 135256306548920) (lf 747680004871340054) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 46731190542357) (lf 963864889196724268) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 8043735266125826129950) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 7453223273088327909388) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195149) (lf 1062934181702877210) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 1080973872671359048) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819292335) (lf 738678859104550926) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 9002749776382260445198) (lf 6376087583) (lf 6376087583)) (node (lf 3178821) (lf 9076707901557701165092) (lf 3178821) (lf 3178821))) (node (node (lf 92919941079177) (lf 8043537100045640073232) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512069) (lf 108862456250410) (lf 13490512069) (lf 13490512069)) (node (lf 1135037413930401964) (lf 1125991174495322132) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3416479) (lf 1099008059235991594) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1335435) (lf 3359103) (lf 1062957271447273522) (lf 1335435)) (node (lf 12416524455) (lf 7527046280379342618640) (lf 12416524455) (lf 12416524455)) (node (lf 13490512009) (lf 111061479538738) (lf 13490512009) (lf 13490512009)) (node (lf 16174932143) (lf 115454224187412) (lf 16174932143) (lf 16174932143))) (node (node (lf 43432789811215) (lf 837759151358033948) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703081) (lf 6862999529118679597084) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 6125057697579801018376) (lf 7583965263) (lf 7583965263)) (node (lf 69827243499579) (lf 9002758787979561713686) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 30238650343447) (lf 810743601377476654) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 6641602578033813061672) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 7453232280287582666764) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293455) (lf 945840589646479386) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 981896879892283468) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1062927584633036814) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 1125977980355821582) (lf 6375989279) (lf 6375989279)) (node (lf 3260743) (lf 9224317882944665042980) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188989886728896521) (lf 878297594512916496) (lf 1098993765584617522) (lf 1188989886728896521)) (node (lf 26941055131685) (lf 7379400274593406222360) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221707) (lf 1098989370558283850) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974481) (lf 1098986069003108372) (lf 1974481) (lf 1974481))) (node (node (lf 113811198828687) (lf 783715955963707422) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638579237) (lf 8043744272225569259548) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948497) (lf 1062924286098292744) (lf 16174948497) (lf 16174948497)) (node (lf 9372081034555501002938) (lf 1098960780235522070) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 13745439023113) (lf 1144009973803499566) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001528610971) (lf 8043681230626878980140) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 1125976880844259340) (lf 14564384981) (lf 14564384981)) (node (lf 3440925) (lf 9002956948562189631514) (lf 3440925) (lf 3440925))) (node (node (lf 270367) (lf 1135023665269669972) (lf 270367) (lf 270367)) (node (lf 1564833) (lf 129753177489428) (lf 1564833) (lf 1564833)) (node (lf 1712289) (lf 738672804676943892) (lf 1712289) (lf 1712289)) (node (lf 3490125) (lf 1125991174495420454) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10403045515) (lf 734172511369134104) (lf 9076743947946906239044) (lf 10403045515)) (node (lf 130303739076749) (lf 8855148807692109463576) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 5534662808028219293704) (lf 130306155323595) (lf 130306155323595)) (node (lf 16980549813) (lf 1108000964973576212) (lf 16980549813) (lf 16980549813))) (node (node (lf 97316511015053) (lf 1134996726899245086) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 7600833264370896437278) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 693631310173995020) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105000128748) (lf 9002956946363166375958) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 3959660571) (lf 918834390481076278) (lf 3959660571) (lf 3959660571)) (node (lf 8389107757) (lf 88520216551438) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 909805195020632078) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408169) (lf 909817289648717860) (lf 3408169) (lf 3408169))) (node (node (lf 95119098552453) (lf 6198790635077291409424) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459212463857270853) (lf 891801247240732698) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1974441) (lf 891797393312530452) (lf 1974441) (lf 1974441)) (node (lf 3539291) (lf 9224317884044176670758) (lf 3539291) (lf 3539291)))) (node (node (node (lf 86321394720901) (lf 918823944382414872) (lf 9076743951245441122378) (lf 86321394720901)) (node (lf 97318524477583) (lf 6641539521041959993372) (lf 97318524477583) (lf 97318524477583)) (node (lf 43435743043599) (lf 1125974681820758024) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204310421687) (lf 9076491721079005593622) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 679957) (lf 1134999476013858856) (lf 679957) (lf 679957)) (node (lf 855785096552431766) (lf 7600896314765679738910) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426781003847) (lf 6051225687487578062860) (lf 65426781003847) (lf 65426781003847)) (node (lf 3219847) (lf 747682203894595610) (lf 3219847) (lf 3219847))) (node (node (lf 981871590655615114) (lf 981886984287633466) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228341791) (lf 88520081621004) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 693632411296284686) (lf 8389369947) (lf 8389369947)) (node (lf 3359035) (lf 9002893903664964468772) (lf 3359035) (lf 3359035))) (node (node (lf 100067236438178) (lf 6346391609265000529936) (lf 100067236438178) (lf 100067236438178)) (node (lf 117661167575234) (lf 1125990077601628196) (lf 117661167575234) (lf 117661167575234)) (node (lf 7315497005) (lf 1107975676205760532) (lf 7315497005) (lf 7315497005)) (node (lf 3539313) (lf 945864778902454314) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 11074084997) (lf 3473791) (lf 909835981346619442) (lf 11074084997)) (node (lf 101716168319113) (lf 7379481334988652527632) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495625) (lf 129753177489458) (lf 13490495625) (lf 13490495625)) (node (lf 139654084772014) (lf 107756703334420) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 1216014782356914191) (lf 927831143905607708) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 11879702673) (lf 7822257242551085383708) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 9076536749378697986056) (lf 7583965257) (lf 7583965257)) (node (lf 140204713140459) (lf 891795194289405974) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 5838725143) (lf 918829992434565166) (lf 5838725143) (lf 5838725143)) (node (lf 1515689) (lf 7379508371979579588652) (lf 1515689) (lf 1515689)) (node (lf 972895731106496662) (lf 882782497342308364) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3440913) (lf 1125984577425653786) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614550798350) (lf 954876383787122766) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516129) (lf 90162369667092) (lf 516129) (lf 516129)) (node (lf 778321) (lf 1062927584633176078) (lf 778321) (lf 778321)) (node (lf 3457353) (lf 9076897052742051069988) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110510650499205) (lf 878304191582781456) (lf 1126029657402867762) (lf 110510650499205)) (node (lf 24741897609229) (lf 8043483061248158040088) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058123378647646346) (lf 1126015366369067090) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577896691) (lf 945864778902454292) (lf 16577896691) (lf 16577896691))) (node (node (lf 927837191354318991) (lf 837759151492251678) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64324987412501) (lf 6420223629252828135454) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953392339) (lf 7748515291257270468616) (lf 120410953392339) (lf 120410953392339)) (node (lf 2072701) (lf 7748515298953851863062) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 918833290969448500) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1126004373065261210) (lf 9298140892434703007788) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 8707754992490189996044) (lf 14564368585) (lf 14564368585)) (node (lf 3359007) (lf 747687700915863588) (lf 3359007) (lf 3359007))) (node (node (lf 1319071) (lf 1080981569252753494) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 88520752709654) (lf 1515697) (lf 1515697)) (node (lf 1925283) (lf 882787994900283412) (lf 1925283) (lf 1925283)) (node (lf 3457359) (lf 9002893904764476096550) (lf 3457359) (lf 3457359)))) (node (node (node (lf 24740957921293) (lf 756694357796782104) (lf 9224471022924181962820) (lf 24740957921293)) (node (lf 1062946280693858444) (lf 7379472332187444281368) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871693) (lf 693629111150739464) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023543) (lf 1126029657402867732) (lf 2023543) (lf 2023543))) (node (node (lf 97316510998665) (lf 783718705078321192) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638307680295) (lf 9297933719155262193694) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530437) (lf 76969169551372) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 9076897045045469675542) (lf 2089087) (lf 2089087))) (node (node (lf 6107160603) (lf 963870386754863158) (lf 6107160603) (lf 6107160603)) (node (lf 12685107357) (lf 630578723279699976) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357895706) (lf 1107963581577723918) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522857) (lf 1125990074983727140) (lf 3522857) (lf 3522857))) (node (node (lf 774711505958748292) (lf 6862873421732043227152) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7822338331541218279556) (lf 90170758414372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941739) (lf 1098962979258581012) (lf 1941739) (lf 1941739)) (node (lf 3440993) (lf 108856349179946) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112711552868493) (lf 963877532842246168) (lf 9224480037820018114642) (lf 112711552868493)) (node (lf 12819226791) (lf 7822131141761518780444) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 675614713715015688) (lf 14027448523) (lf 14027448523)) (node (lf 16577896665) (lf 7231862349700968775702) (lf 16577896665) (lf 16577896665))) (node (node (lf 417819) (lf 878300894926897196) (lf 417819) (lf 417819)) (node (lf 1107989974220062870) (lf 8855274911780210950174) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65427317907479) (lf 7748326142271943819276) (lf 65427317907479) (lf 65427317907479)) (node (lf 3482023) (lf 9076545766473557393434) (lf 3482023) (lf 3482023))) (node (node (lf 15944730714125) (lf 1144016570873266234) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341879) (lf 891789696731193356) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 9076491716680959082510) (lf 6241820701) (lf 6241820701)) (node (lf 3375425) (lf 7748524313849688014884) (lf 3375425) (lf 3375425))) (node (node (lf 31338833174537) (lf 7600770206279531741200) (lf 31338833174537) (lf 31338833174537)) (node (lf 40136939708425) (lf 882796797234806822) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091597) (lf 882796790993436692) (lf 139104396091597) (lf 139104396091597)) (node (lf 3449251) (lf 945866977925742634) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 13221798021) (lf 878285499884830736) (lf 1107994367903711282) (lf 13221798021)) (node (lf 12416524425) (lf 7527172381168909221904) (lf 12416524425) (lf 12416524425)) (node (lf 1663051) (lf 945863679390810145) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706640) (lf 129749620244500) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 96216999387275) (lf 981891931620196380) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686381) (lf 9371783744745506291740) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 9076545756577952743432) (lf 14027448521) (lf 14027448521)) (node (lf 139105067163867) (lf 1098960780235456534) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 118208171548823) (lf 963865988708352046) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638576115755) (lf 7896017206044386557996) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108003719927611542) (lf 1125976880844193804) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375385) (lf 9224254827052323602458) (lf 3375385) (lf 3375385))) (node (node (lf 105014032031887) (lf 1080977171206242382) (lf 105014032031887) (lf 105014032031887)) (node (lf 466993) (lf 8657453076) (lf 466993) (lf 466993)) (node (lf 761937) (lf 7748524301755060109326) (lf 761937) (lf 761937)) (node (lf 3195211) (lf 1125991174495354918) (lf 3195211) (lf 3195211)))) (node (node (node (lf 756688309946753156) (lf 954852740864573456) (lf 8707755023276515573828) (lf 756688309946753156)) (node (lf 59926403964941) (lf 6641539518842936737816) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 6051162634893771505672) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 1126008766681628692) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 927831144039825438) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 7895963155152276619294) (lf 134702591025317) (lf 134702591025317)) (node (lf 981902380739748034) (lf 639588114242846732) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 114852675792889672658419772) (lf 7748524306153106620438) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 972865490711134344) (lf 963869287243235380) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124085) (lf 8043681238323460374586) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 9224434963340837355532) (lf 14564270233) (lf 14564270233)) (node (lf 3490079) (lf 7748380198661611896868) (lf 3490079) (lf 3490079))) (node (node (lf 1351843) (lf 1144031966183538774) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 1098966829831716886) (lf 1614019) (lf 1614019)) (node (lf 133056612024482) (lf 1062931982679457812) (lf 133056612024482) (lf 133056612024482)) (node (lf 3539285) (lf 9224263840848648126502) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1206988891270283277) (lf 783715955561054232) (lf 8707809067571555745862) (lf 1206988891270283277)) (node (lf 1433647) (lf 7895981166252251250712) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 74770146295816) (lf 130305886822541) (lf 130305886822541)) (node (lf 1684415537855774774) (lf 6051225692985136201750) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 6493974569610265067656) (lf 837761900606865448) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 65424633258007) (lf 7379508364282998194206) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098997070630109380) (lf 1062926485121302540) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14093889002893308837950) (lf 738675004639838234) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 120407194837147) (lf 1135007172595253302) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091061) (lf 88519813185544) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 675618012786769934) (lf 138003407790235) (lf 138003407790235)) (node (lf 3309867) (lf 945846087204618276) (lf 3309867) (lf 3309867))) (node (node (lf 30239724216359) (lf 5829873768000938803216) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 891802896977936420) (lf 1630279) (lf 1630279)) (node (lf 1925323) (lf 90162772344852) (lf 1925323) (lf 1925323)) (node (lf 3539297) (lf 134148203626538) (lf 3539297) (lf 3539297)))) (node (node (node (lf 6346382602072256233604) (lf 734173611149213724) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 9297870667660967264284) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 8707538817509052563464) (lf 14027448463) (lf 14027448463)) (node (lf 2007225) (lf 9002749780780306956310) (lf 2007225) (lf 2007225))) (node (node (lf 3556974613) (lf 918828892922937388) (lf 3556974613) (lf 3556974613)) (node (lf 3825655833) (lf 7600977379558972555294) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215052822) (lf 738667308058443788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211529) (lf 891797393312661530) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 954873083104755784) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325103) (lf 725162012908371982) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 7231862345302922264590) (lf 6376087639) (lf 6376087639)) (node (lf 3506497) (lf 7748542328248197529636) (lf 3506497) (lf 3506497))) (node (node (lf 10920724719606218129416) (lf 9297870661063897497616) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12101460473106039078920) (lf 1062940778772611105) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1135039063399416012) (lf 1062940778772611092) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3277179) (lf 1098993765584617514) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 40133852274697) (lf 756694357259911184) (lf 1098989367538040882) (lf 40133852274697)) (node (lf 163830319906859) (lf 6346382606463792283672) (lf 163830319906859) (lf 163830319906859)) (node (lf 181425459019851) (lf 1126007669787672644) (lf 181425459019851) (lf 181425459019851)) (node (lf 13577380161132188794928) (lf 891820483057057812) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113811198713999) (lf 756694358199435294) (lf 113811198713999) (lf 113811198713999)) (node (lf 8855234388183685070992) (lf 8043699236229295472668) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 882780298319118344) (lf 16174948557) (lf 16174948557)) (node (lf 138005018534075) (lf 891795194289471510) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 117658348617879) (lf 1080959579020197934) (lf 117658348617879) (lf 117658348617879)) (node (lf 67623924883483) (lf 7379535393577343860780) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401625) (lf 945832893065084940) (lf 5973401625) (lf 5973401625)) (node (lf 3490073) (lf 9224263834251578359834) (lf 3490073) (lf 3490073))) (node (node (lf 855771900802187414) (lf 981901277938794580) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 96718788214909369626001440) (lf 108862456250388) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 663585) (lf 9002956941965119864846) (lf 663585) (lf 663585)) (node (lf 3342667) (lf 945847186716246054) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900812294652559497) (lf 981874338628845584) (lf 8707773037675025088580) (lf 900812294652559497)) (node (lf 130304007577765) (lf 7600770210677578252312) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 7453115184498247565320) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389566517) (lf 1107996566926999572) (lf 8389566517) (lf 8389566517))) (node (node (lf 82209907429036952849072140) (lf 963877533244899358) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134153036562613) (lf 6641602572536254922782) (lf 134153036562613) (lf 134153036562613)) (node (lf 1744981) (lf 639588116256112652) (lf 1744981) (lf 1744981)) (node (lf 139105067245805) (lf 8707773012386257649686) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269787) (lf 1135006073083625524) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 8855419042361449857082) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978075) (lf 747675606019375118) (lf 67626206978075) (lf 67626206978075)) (node (lf 3227943) (lf 9224119724561060380708) (lf 3227943) (lf 3227943))) (node (node (lf 3020234789) (lf 1144046257687216240) (lf 3020234789) (lf 3020234789)) (node (lf 1613893) (lf 738675003700289562) (lf 1613893) (lf 1613893)) (node (lf 958533) (lf 747682203089190932) (lf 958533) (lf 958533)) (node (lf 3359067) (lf 9224281855247157641254) (lf 3359067) (lf 3359067)))) (node (node (node (lf 95117487743115) (lf 819744752580083736) (lf 9003074066341757288518) (lf 95117487743115)) (node (lf 25841409253391) (lf 8043618169236979400728) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062962225558880396) (lf 945830694041583624) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114783959) (lf 7231817313704694988822) (lf 17114783959) (lf 17114783959))) (node (node (lf 7674638256168252833928) (lf 954855490918711336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 6863008537417445982238) (lf 135802102669479) (lf 135802102669479)) (node (lf 134154915848388) (lf 675616913275142156) (lf 134154915848388) (lf 134154915848388)) (node (lf 140204511772862) (lf 7748371185964799000602) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 102815008776331) (lf 927843788759089210) (lf 102815008776331) (lf 102815008776331)) (node (lf 9298010295745849426076) (lf 88520081440780) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 137453651968154) (lf 8707538820807587446798) (lf 137453651968154) (lf 137453651968154)) (node (lf 3457327) (lf 1125990074983792676) (lf 3457327) (lf 3457327))) (node (node (lf 100617059377319) (lf 7379400270195359711248) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167279687) (lf 1062939679260966945) (lf 179226167279687) (lf 179226167279687)) (node (lf 7584194637) (lf 909817289648668692) (lf 7584194637) (lf 7584194637)) (node (lf 3441009) (lf 945863679390810154) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7527046286980775231620) (lf 783715955829489692) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288703017) (lf 6641602571436743295004) (lf 3288703017) (lf 3288703017)) (node (lf 936862535504150670) (lf 6125012661583527231496) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056315) (lf 7231871356900223533078) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 981879287706239020) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 8043744273325080887326) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 8707601870102859120652) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293453) (lf 1125984577425588250) (lf 3293453) (lf 3293453))) (node (node (lf 87971467575436) (lf 1135017068199903304) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819292319) (lf 88520215838734) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 747675606824828942) (lf 6376054863) (lf 6376054863)) (node (lf 3293509) (lf 9224281854147646013476) (lf 3293509) (lf 3293509))) (node (node (lf 11342766245) (lf 6420241635954756255760) (lf 11342766245) (lf 11342766245)) (node (lf 110514274869385) (lf 111061479538730) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135039063399170220) (lf 3355787284) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3441021) (lf 1126029657402867754) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p32962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6d406b40dd836a03721e8c3b707a1036e0da80da82ff06c40bf41838362060a216c3bb0859068e0d781a2833f06bc0cf43cf876e0f3a25cc3bd097112de1de84b6a0e71b9483943cd876e0f321f3c3b907cd0f961dc83e489770ef425d44bd877a12f2214c3bb085110c61dd8430827b06cc09e4137836604da09cc1b30271078e0dc81e288570eec215442f877610ba0f2c1b903c9079e0dc81e683c306e40f041cf836e073a0e5c1b7039507360db81cc83a706dc0e9419d835e06720d0c1af0341456e0da915a8e4b0edc39251478366451a03ac35900e91d263f78748900f3b5c8b38e6c8a831b3c29d85410d5a1b5418988070442202411a876f8ede0e7a3bcc39f0ef61de28c1c1930155460623e83e8a2ff0104062807aa2fb064c88c517b818a02a28b3c04722cd45e6273854521051d76404875ca2ef0edc88051758c7216da8b9c00d0fe11c263b687088fd71fac0ee47078f921c1a8b8c02d00151fb62a984308fb31f643f647f78fb21fda8b7c46722c9423684681dca2db152c20f516b845e08828b4c1930249459e0c980b0a2cb42440ee5163887608dc84f4b2f96421a0c597509fa13e08828b0c08701122b4a8afc1a901fa0bf4097470f803e0a04027870e8c87190c2db511b8dca446a8aec29501b5087616a831b03ba41e410e515b894e0a7406e515986ba1b2a87bc49521ed455e006817ea2ab12742d4461d8dca18728a9c1b3022e068a8a8c4a501b5453e32586c8a29b0c2c323867c830b06c40c2514b852a09428a4c3490d751c5e39787168e4b0044392514782320c0c89b51458a52450e24b85a8a28317142e3803aa27f0f0424584428e23168438881908f8f06a419d814b02ed1ce60c6854d0f8e1ce20bdc1ad00a215cc0bd513d83520d14027817aa2770ab41588e10a273011421551378a5a04e289ac2130075428e07e856f214544ce3f287138faa1c4a898c289092602fa857c565215d2d0e2ba9129152e1af2582c507023d2bce1dc801107fe0f42556c57506921af40bb8a9790061cae3ea872a8c5f18bc2db4a7995e62ab454b815114f12bce5828af3028a2d0a852c3c908c11bce37987388c3f429430f4b058296050c582512f835204bc38c8176a25b06ac2ba80fb22511d2e3f1874aa14706ac851471b8fde1c6a3b9c773073d1c0e38180908e1f06ac09780c30e361fbc387471f8faa1c7a895c049001544a61a4817a8e231cbc3e546ef8dde1c423e3c6f30f8d1cbe404872ea14704bc38c817a8fd31fcc3f4475b80be002a0e8c1b703a11c9620783d08e2b1bcc38a423b8506178c1a3823b0c3e428c3ad47198e4a1ff438c47e18dde1f82893c00d04a91e3e3f1878ea24b004c005474f8de61d3a891c04b001544862e181f68e7b1cf43c0511f8512124c30f47fb8ffa1fea3bfc7c90efd447631985b68e431bcc390511b850e187a88cc04702d9445e0c981668fe3010c005473b804e1cec37ac7f10de9445628383e8a227011c005511186f2057c0d0510f8ad215dc88650f1a1da43c21f4c3b907d143f624e90fca21b431c0bd415982b2002a885c04300f506060d881808ddb168437686d28ec7168485586eda1b61f2a15ac6ed0ec60ad2884c1b1069e441e1ba83b4a1c70df48715105a1e6156a83ac3af074641d2881c089010e28d2880c6310b6d43fe1458250a1fb0f2420a50e9881216a284dc25f21350f561db849721d216a4210852f07a943ee16b82d91a0943e61e4845aa1ef108423f50f5947e021452d47718ee20e7a874c49721d216a2879c4b7097218e42af50f183ce0862877c3b707a5437686e839ea1db06dc0dc8218a1d70edc1ea50e987f611fa873c3b9001537ee1698dfaa1cb010c03b50e383be0b9a863c5a10e4a1ff43e647d3a18e05d203ac1b100ea060a3d9c7fd0f651bc637887d30b411e9e3ea87a6a1c30bcc32890df873e42ac86ec76f21b7202440350d98842156a7c3cf870a8e3dfa86bc7fd0ec543565e983b4a1a70c747e650d18ba217f2867c5d10bf543361498353038a092a5f3cbe70769432e31a85b6826b06cc09a419b835e066a864c5d10b6d431e395839f0de21dda862cfd50b723f5a861c5b91f412fa65f483b4a1830dd419450bf9f2216e47c650bd9c1216e4705508588364214110413b836614dc09d50bb836604ea381c41b0e061fcc3cb50b9876e16da85bc093216b1c143c250b3a0ee1e5a3f5c0930e7e1c163f587048daf1b842c086d68ecf20243b350b18baa16da857c41908811ba638286e90e7e07621f1c3b907c542b637085850dad42ae37086d6a1531ff439250a78dca1874852c39f0fc21f8c3ba50a38ffa1f723fac7eb0fe9428600483e88f7320243dc47ab90121eaa84fd085083942763a8821ea1371b9c84b5099801a1182846d08d07b91e263e48788a12f097c11147598082422a375c6eb0eb1425620f9093a10a088a3bec77d07b91d163758744a1231d141f086eb0f15423e3f98702a11b1e243e487428f331fac3cc508b802a002a37dc7f10df51d863ec8760a113031402080aca10f1e7420f50858eae1e763e4879ca107107c840c3e10efb1e0c3cb473d8fe21df2373c7510dce1cf40ec405b847210ec0b7805aa0ff010400547838fe61e0a3a9c7eb0ea541f6111907b83ba41e63a890778fe61cf283ac1b904e941ce24782870c39) (ReplayFast.packedGroup 6 0x3e0c31885d52172000c8fe910308ce35e42318f5705aa2f7432790e9083a14ec8ff83df07d643bc07784d51dbe44a4289894f05db0bbc1d182eca3ff14ec2338d7908c613c473a912901de3b7a874c6310baa42e4001843321d60f4426a90e8a207440c1ee51fd8baa3d5c16a86312172000c32787970f0641dc40381dd09c213c412b825f1cea35e40778edf22d2459c0c98463023e0f7418183eb05d243bc36d83270c8a1a928f6c4330839201e83b880703b90f6e00a85d50c720ef41f583db07be118c27084b9099e0f248f685b70b52001c25184a50c2201ec03c828b23f70d64126480784ae201a79bc5bd237608ac79b85d50c720ef45e485b91e76134c2db91f9800647ce87790eb081a45528e3c3130d590f6e1f583db23e6107a5e9c5bb0b7a2f4a8c4c4d321dd2f4e8e385b923122f4c8fc83e507ce11cc27c85a8a3f3100420285a8a31318e41dc85d50b6e000c1fe83e507ce43bc23984f909a6462239cc57d0e71471e11591c71ec547de8bb85b91f05471e11585d517ba0ee42ed84170b723e0c88083fd239e000c1f283d108e6471c22e51f585aa31c28f9c53b09c2479a8f8c5cd061e19f28f7c3f70f1e1f3a8f6c3b3075a06c40da824d010147ae00a83d0a3d3134c25c51e78c7212f2115c5bb045547960638076840f081c0f1518f846e33da115c5bd0456463a8f1c20705ba07928f0c3a5075e09a410182eb03c10b3607380ed1b4d08ae11585bd0b7206e42ea82cca3bf17548bb51db84d2475e10181e2a3ab059c0d885a8a39703cc8c6c0e71c1d1c1e3838756a11703b474f46a98dd6087a353c3fd07c9164635485ab0d4d114e00890ee859b45dc0798f5a845708ac2de85bb231d08d639b839e8457472c2c880ed046e08ac8eb85bd23aa16e42f39081059a03cc6ba8e6d19ee010400a80f11dae064c11a82230ea21d5c3c1879d07be0f8420e83eb08c614ec1e880ab00da059a11ac0f1210235d418982350e86422a11ac79d083a03c429d8234859b420412b80f31aea39b45e78f5b19ee0054166878307be0fac87783d109aa114c2d442cd8f2e106c0788463059916468e5822b23ae16f42dc80ed0baa12ac327918d0ea21e0c83b87e901e247541f0846308ce164412b91da8b23184c367865705aa1642845c4ab0c9e422c8edc1dd058e0b546ba8e6d1dae3d6c8b486750a19422e12b908aa31b088410f825704be4754078908b862603cc6ba8e6d1dae08d48b3853b08c6420a403c7830fd246341f04591900e35d2166d1671dad08d6736917d1dad08ae2de85d50cfe0ff41f280f108c611f48ed825f2116088c10f822b046a179c20d8797211e41dc048809303ba06b41b682d505b20b34190876b0ece1cdc3b785910319477639b876aa1170edc3ab879d083616e4219843b07a2000c00a908b19cd476e0798d74a3b3097c0ee51d789c2473c27385bd23ab03cc7a951d381ce333a8e8c7af0f9d473e1fe83e6a39b0fac1ef51cb8b7a03cc79851c98b723cea8e3c015238b43bc8e1c5270b514706295867ca37f1fec3ee51bd8b7a46ee2dd8f32a373093448251b78606047a8dac25f043d46ce89f86d4a36307a40e751afa07243846ca51ad83fa072a8d5d199233d42062339081083546a602391a7832602a28d2c1e703c6065c8d1c30105d546863f0861ca3330c948cc519f8c62175435686ab0db61b041da519d856e07ec0e8519b894203728ccc3270769465e1ae8184a32b09a40fc81e2a32702d402c519189ce13ac738518f81e63d428c6c4632317195c3678612a3132f8c2d4508ba2ee422c68051878dfe1d5a845c0432115457e13881e2a293095c10f4655808600541db800a8a8317541dc90f485a30d3412842cb8cfe195432982d10596150289fc6f1102144a68b3917d04ae0c4c111510f8772438e0db90e2a21b005c0e9510388360fac21983d0a1eb06dc88043ff87fe00e2879c43b0835438e00987f0a1c3119c1f050a38c361f843e74b4386de438239cc1a70e712ab60d4910c8fa706a43e948098352443a387c4910e1d1ff60d48b428fe70c0487147ef877a43ca3f6c52321451f8e0d48aac84771b8c11d47d7a20643d23eac04b0fd91f46291915e8f9315ac89f47c58dc645223bdc1a9225105e60d4817882ef06a40bb4175835205d2369c6e10da51b5637086d48da31b8436840bb835a02ea05ec1ad01791ade37186b6818706b406140bf835a02fa30cc6e50c31185e3728616825f06ac097412b835604aa096c1ab02591ae637186b88d7b1b8c35e46b58dc61ad235dc6e30d75186e372861a8e5b1dec39647918faa1f123b6c7d50f211cde3ea87368e031db438046f98eda1be237fc7c90dfd1ebe3f187ae8f4b1f8c3d2475f8fc61d7a3ddc7ef0f751ed63f787b48f1b1fbc3c647658fde1d923e0c7fd0f811e863fe87a08ed31ff43b447bf90121efa37bc7f30ded16863eb85a08f9f1f442d047cd8f9e16823e5c7cd0b411dde3e585a0873f1ddc1cf47758eea0e7a3acc3b70eb106360d3818c831f069c0c7418b834e062a060c1ad018106460d38190a237123c88d51578362455a8aec1b522b945460da9150a26f06cc89b43d3802e0f4a89cc3bb227146161a690fea26306b489847c78ad21f1a88fc6e5223d43f629790fca22306bc88850f9893a43e206fc1b501bd03660da80d881af)) (q (ReplayFast.packedGroup 6 0x5c0e7524f801a179a926c31f0445492e30e9133018149261f583dca48f060403c5183808e460a922c50b05d1490e5a081431555490628384bca47f08dc229517f801a45fa91ec04b0aa610ba049c70701252b7e5758adf021628e291dc045089a10b291cc3eb246f119c3be5235801e07f401e5229801e48a2919c18502c948c60c686f30b4148ae13d922aa45f00441e8522d85aa4592849d093083548ae0c780c10dde1cd2914c1fd039d489e2e785b688a7114c20d5225877206e42db5125836e4492911c02f01bd48863fd87caa43f447c899913080cf011c0b280670151421e8438756a43b10842ac521ba39e116a3bec77d083548660dc8758a42f1f84407521583fa078a87ac5d121e948462e98045089e10b2906c7af101d482e2e7860ca413174c2164397835a1f3c3e686ef0e3603041cb812ea40f005c1e8520586b20942900c383034147fe31c8555097547ee1f585cca39703bc80251c786fa0c0c17451b1836e471a8d7c0e71b8942ce14780de8e031c043cf50598ff61dc26cfd0b3083530661bc8328818f031c31c83bd010206dc85848078aaa479a3f4c1b70b6d1f6616c8d568f1308948d8474388c60f82329c34b0651179e1de87f0853f0ef4889421186a60a2c1da40c78ca6031c04087d9053e16ec9028c190fd21d0c39f879d0ea6087c1118225046e179c1898789083a084410692088fd3077416a90048f13073c1e9c01317e2416214fc0810baa06dc1db801722ee0f4c14f85b9204e0b5407781dd1e4e1d0c3c4879d07b6444c6cf47d98baa194c04085db082e1fa43ec91db23fa09bc90a92048fd317543298081036e16e48bb8fc3185a07fc8ca8017039e07440f181e506a609bc17f83b48ca7031c04081b70baa47ec8e592010b7616e43298005220247fa329c0810b7216ec27383d70ca607a4108820d03b21d0c39f87890f3a1d4c078821f0446179c189841d0a761fa48d78f1522fa3acc0708e268fd303cc601919e8ca7139c2ea81cf03a208941a9821f0ea21e0c3f48807240e43841f082d507d6118c2e6830b0c52194c36786131b12300c13983b4a403020427385d5036e0edc00b80f122ee16e40798f0b24021d4410f82370caa348a900c78321c248428e5d1fb018e472c04085d5036e45dc2dc920103fe482a900c01709ce073c112821f0ea21e0c87080f31f46364413891fca3f747ec90085bb2419482629d919ea40302042a09200a3f702042ea81b722ee47ec2dc9208a42b07fc0db9101001200140e881cf233a0d4c87f83b50b4e06c40da845900f1472e2dd91caa427143408f42cb898237e2063c0c70595483e1848bed8a6604e2165c2570596097c5f685bb240740148fbc0e51c4541660098d1e97e3039466a4bed8baa02040db83b7002e45dc2dc8d9f204e03bc8898f26859702048fe82cb0fb316ec7d542cb810247f42ea81b722ee16e47e1429f8baa02040db91770b724162063c0810b72483c07980c70b7603c478040c7810216ec2dc91f704ae480c273920f23fa0b2c5f680f30c9e2fc480480c7058e0b643ec8e9c818f06dc2ea91010c9e201c3cb829f036e175488080051806106c20f843b0a76031c68c4bf181e636225f6c5bb010247f40798f988fb3064c8b4811d0a5a1432165c4e70baa097c233825b21c22fc45f68faf0f0a1e1c31887530f321f6420f82cb1f31483e12b91fd0baa06dc8bb920f242603cc0788f0aa427005c1db81b701e648468898d90a41f097c905c0f31f4547de2dc85bb0baa480c905920c853f118c8b382ed0a2e2542063d1f7041a18a4063823d053d48360799000a41702040db9177241303cc80a520789ce0f7a901d203010215041e992058b7616e482243d397a60ee48e783fd07a6149c2dc8c2d0b51480e040854123f648062dd85b923ff03cc80451fd83fe078a8fdcbd30772473c1fe83d30a4e16e40798c110b51437686e86d4a3f3184414e80aca3ef46ac8f9c211056f0adc0e851c7802641fa8c5c0f301ce37b28c4c23700b11aa610984070b99114e354879e85df03946f0422b881e114a040c22b0c720ef417781b9216101f6040800100f9440e35686a306a21b32874c00d00793cde182867c9a0347ec03c4bd388e6195e20083e484570bbc11585bd0cae16ec7b146578baa06e411591f687b7119c88142ef8b7a2f4c79b82ef0b760f6c7a8851381ca376a1edc639077a17542db80030b720f6c16a8bcf1eb6134c8f943db8b7616e42ea8513231218e41ed87850f0e1e2c3a987d90e8a43a40ee84e104ae195c367861308c6106c20f85e70a76471c11043db8c720f6c20e853b0976462c2698f5a87b718e41de85d50b6e000c2ed8433087643ac1e884d307b634028c5c6390976134c0728de4a31318e41de85d50b6e000c3cb878321d213841ef880707d60b547a891891eb543a631c84b923ce155487484d31ea244a60778ed8a1d33d6c5eec0ef1dc5144e2ea863917ae3d847b984d323f242e2177c5b90b763cdc5e985bd04563d8c7b78bdd1f0617547ab82d523fa0bbc3c287870f161d4c3ec874503ba095c874841b083a118c8ff918a85df08ac2de8f370b763d8c5e98f6f0b723e0c8fe85d51eae0b5431890b90006440c23184671af20bbc3a89077100e077427880ef04ae39d48b38ede85df08ac2de8bd31ede3cdc2dd8f630b72) (ReplayFast.packedGroup 6 0x2c042498a8d14f22a6c327866315fe160436988110de24cdc54fc6470d992a6e0d78143036a27d419d85a5229a3cdc99b8b030c761ae44008a918fc24b52546c5a5074e19849918f368bbb14fc0a181af1182230c05c81b1151a0d941b1836915a62b8453c81df0c0a2c045488b030bba0ec41d382e88bbb1b642ee8c3095230eb436585438a861b32546c53f02861ef40da81af13ea02e40d281b1075a2a3413d828915a62c0430085c90c0e181457a8afb14f24adc24885850d961b5499b913e951b14fc0a187bd036a06bc4fa833b148a06943b9839f0e361c4c54185cb15e92a2e35c8b029507007c248812f14f705bc06147bd835e1b942e38b008d5f007414292e9025d14fe0d8853f155606c41d686cb0d9a225c44a928a8a870e9c347862f264514fe3578a450a7e164405c8c31036206d44f181af0a862aa42f085e3153e2a0c3de8b5d003e007454d85cb14f51ef60da85a703661ef42e5840f213200da3dec1b5075a0ecc0d9803f0072084c8934543836206d44f181b30b8e171453d803f003a2d7229fc6af0b4a0ec41d3853f0dbe19f42ea86310d5514fe0d781b114e6291405c81b30cc2197c5468121020e1b645de40b9835e06c41d381b30cfe4cc436f86610cbe048405c853f063e29142a18143154e2a340898bae8a8706bc0d9812115c22bfc0858bae8a7f06bc0d98121075a19fc3658aed16822cf459a8113176a1ac43368bb6817319fc1d386df0c9e0eb436581af034a06cc29f85490a864cf499c8a950dc602e40a28ae715be2bac28f86b38f9a13d63dd84f481731b8c0d781b3024206d40d281b114d227745458a91020e0bdc1b6851f09ea2ed43de87b90d661c843b78777017204b299ec1af036205440a5868514ed4cee0da81af13da0a245774a95835e06c454a4ae7836a06bc4f6849309122bbc3018ae6a67306bc0d881b3144a051451c5337828615d45814a45835e06c40d98a45028628ba998c1af03624cc453c533581824cce3778774a6630eb433f86cb265e4cb40d78aed03620504549532f835e06c4343868324d14cb60d781b10d022a5654a8af0a657038c0788de0a6534ca46f284c31ecd4ca626084c51bb54c9e0d481ad034e275c01a8a6aa64b14cc09e5323a5161b7a990c51d0afe1682874c0db21d2037298fc29501bd4c7626a85a8a637112c217531985ca4ab298bc3e7092e0fa298ac35305754c4e1ad828b04954c4631a85d10d59024e0498222a61f10bc24a8430a61b174431886bf0d554c2e00883cea613093c47b51178002445a983c5ab09794c16185864ca607113421551038bb2440a980c4950c72479c8e184ba896f13f425b52ff8bae10c283fc00d20fd4bf61fe85cca5f707fc2e652f9836a06c41d685a70766116403e824d25ef06d40d8801300f149161d881af074e06cc08e9245023d4bd636c860c97c7170c5f152f3835e06cc172811ca5e306d40d780aaa5df170c5ec52ed8b862f2a582c1af03662c12614c5bb18514bae0bb818d0e5e1c8a974c71b0ee54b9e2c48373031d4b961a486b8969b06d40d981e9003a00fc5a652e38a120ba295dc49b25754b8618382ff03c94b7e009824703a54b76023819324654b6e20383e484a700dc01e84a522b9093e12783ab04a54b6617f81d0a5af00f401b8529094a16a296ac28909261872969c3bd07720eec23f85a30a194b461de83b9259f14a428652cd810a0dc40c852cb87720eec24b847ea5930de40d052c78a5e149c1f34243848a08fc1da423d847a090c1da514f86ae453a962c7fb0e8d48d62eb847b0859485617081e68423465406b41fd801e07f49149215232a0744137923504214b0e0fe800f23fa074491492c183ca0df417f8210a46b003c91a830903a148d601b915124694afe1c381a0a57b07fc18281e4a5770a3c04f80daa5731a7436f52b78b221ab431886cca56b0e0436f5143802e43ac903852f22854ace1f292a307d14ac691086b8a55f074c18381ce841f003c10781d0a55b09c40f352ab839e0d4c0e852a983fe07928d6c00f23594a9e2a891e6a54b08240f152a38a524552950c34f02ba060294fc37f0236068a94ec463016602b294dc293069a0ed294cc1b50366003c0fe8036a52f0cac0b2529598064a4e2e18bce8dfb17e41ab86c88def1bdc37e52918aa210ba947c041018a00348bf8079251b0d640c042838bc60a0a945c5d5220107ce3a78779059e07ca944c0fb0a3e04aa943c57500aa17a40bc8a970d754a1608a813885070a0c30d4669870219a436f520988964822540c35b0bea1b2a502c539062204f24efc9df00a2015450249df9502014c4ef5283853a037a940c5290a6e048a93fc539027149f636585d524f744043665279801a061293bc13d0e4a137a38cc7190255461e11b9189230e087a93ac5510c7212ea8f5c45723d549ce31086470bf149c6310926d24df0e14306526d8c421842935c6210bf50cce75184c11d390cc618d831f1b850b0e19883a106650b0616183a9058149a69218b02952b051454a5267a42e1872932c237043d2ce647388e50bc62332376c58906e61bb257cc3730da92a7e54f8af902862ce2931c55502cd498611b90849583298c565814b1581497e257855aa4bb021c0428452a4b716bc2d986a302c61a9292cc0c50071495e0bc9255a262494e3778728a4a3))) (q (q (ReplayFast.packedGroup 6 0x2b84572863f04762f9c26b82c51665135e0b4831d179d08ee56f83ad15a61b245708ae50c7a18fc37185c102d202e40da81af034a06c40d984d714f22b8c5498a5f142a29ec59983490e962c2c2e5821304762cdc00f8b5c8e970a1400e82fd0eea1d2c0fb423b836a28540d88a9315ca172c2e381c5166e2cfc5978491009e08ea571c1af036205a405c8ad315c22b7c1d686c915ca18f426b8a79265e2b8a26bc3b10b4a19f40db86590b9e1fa485c83bd09ae2682571c3b10b4a19f45698adf0b7e02e45718c1e95cb05a40d781b124d12b8656f85bf0b820eb456986c902d202e42d283b107660e9c570933d17ce307c571867c95c32b7c2df85c1075a2b4c36481690b4a0ec433e8ae101c62eaa571c3b70b9e1fa431b8c1501e630ba570c16901720ec40d781b1075a0ecc1d3854b265a29e432c85cf0c4217e42fb8ae117b2112c86a4ae18b4e06dc3f4824721720eec22d4adf8172173c5698c33075a1b240b480b9035e06c41d38c11063a18842fb8adf0a9615249968c27185a29e422586df0776307431b87e917c52b7e05c85db036a06c45498a1516822cfc1a485750d7a0a2424991bf0c352b4e1d885a50cfa02e436c9310954f06bc0d9811e953f011421745918c16164254dc5d10c4216dc541868d0bed2a362e485fa95171b7c541c5cf0c42183a535c6370a0a12f23dec47b25fd05a60d781b102d21ef45e147d18512124c85147bd835e06c40b4871e8ef7174c3b9c045089e10ba38fc0e517151abe269868f8c6612ea321c213006d166e92980c28793007c58f40b9835e06c40b480b9171603945e1438b8426073a12ac2fd0d5d05be273922c829f097c22940b9836a06bc0d880b902de053c0a8814b13ae095453a828909260f241c58a7906d214fa1c5c3c9036205bc0a78151036a06bc0a589d704aa29d424986e510f221dc0d283ad07164b543f286f10ace158c53b8a6f0d961b3434786428b2b1fec35d438b836206bc43c81b3143621dc28f838a8a871a3c2db43c9829e05bc0a8814b035e06c42bd8a7910f221dc2bb838b8f7a29c212ac16f029e052c0a881af036209542bd857914f2180c536425582de053c0a8814b04aa0f240d781b110f221dc1c58a77067a159c37181b513ae06cc50d80b90b4a0ec40d286f110061ae431d85c514d6007c2e3867d007e2d7436c859084ab06bc0d981b11436149412a43c9829e06bc0b78151029606c40da89d7092209562e28a6a829f150c0d7814f115e22c40b781b10792165412a85770af62bac3de8a788a8706bc0a788af116202e40d883ad0dc21b8c5a58a790a862bc22cac1af029e05bc99c85230a4a2ba457185950b8a4cec0d78aef079206d44f685cb1562007406187130fca18722cac1af036a27b40d88a690b4e013402890a515c90f260d781b513da124c2488aef0b8a2b8a12ac16f035e06c40a78a690ad206d44f69339034a1bc43e585a110061d3485487b30e2a1c8412a8aef0b8e17145588ae3050a0bf4541425582de06bc0d8814f14d215a40da89ed267202e41d685a70c2a0a242ca863b0d9a2a543e285e10bc62b94560859b15d2095456a82fb225a2a0c02690a515c509560d781b513da0ec41d68255009a030c00e82c5038a2ac212ac3ad0b4e0ecc12a8461038a0f242e6459b835e06d44f681b114d20eb41d980fd0c821dec56a804d04aa06ec0e28ab1003a0bf40fb4595835e06c453483ad25ca2bc4366864515d203f4266858d8b762e9a29fd2670da9053e0a7816e873f162457c438b875a49f20b7c39f02de259c4b481b314be06c454981b5142a06bc57680b90b4a0ec40d283ad0b360e2c17e82f705f62c2c59a8b330b8e2a3459f8a790926162429f86cd0cfa172c921864f166e15d429286ec8a7f06cc52f81b1152606bc57681a50c7619243238b3b248615bc29192b0873f05bc4b38969035e2bb405c81b1075a1b843718b4b14f2490c347927a871705bc53d859b071606cc52f81b1152606d450a81af15da02e40d283ad07660e7c3b887730e261c7c2c687fb0e922cdc2ca8b0b003a1f4459d853f0d9a490c2e285750f8a07dc59f81bb0926178c0618b21009a09522cac16f14f6166c1c5859494f7259c4b481af15da06c41b9836d14f22a3459a459b836205bc54981af15da0eb41a0834916662a7c92145958366297c0d88a93036a28540d2839f0b1a172c59b458d8e3e1c4c2928a828a7f18ec32292430aea1ae21c5c1b5142a0a141448b0b0b8e2cfa0b7c0b9036a06bc0d281b1148a14fc0a1833b118627d4460816f0b1a166c2ca85230a3e149457e8aff15ea0e2c3de8a7914f62a2c3bc828505122ae42e48b00951706bc17e85cb157129ee2d283b1035e204c40286d30c9e19f431d864515151ef62d283b1074e197c2eed3230cf90e2e0d788c1118606c41b1836915c22a3453c416f835e14fc0a188c1036a27d4461833b148a02e40d281b107162ae400e828505fa05bc53c85dd16021b9424987bd06c62a3457047bd85fa0a1400e839f0d5e1c4c53d45dd836a06bc4fa81a50c06181457d80af15a612248b08365168e4cd20b7ca4505fa06d40d7814313ea0a1400e833b034a1b841b486af0ef20e7c0b788130e26030c2c786d4871706bc29f8143118206d44fa88c3148a02e40d281b1075a1ef42ee838b05ee0bec5708add0b8e) (ReplayFast.packedGroup 6 0x47ec0ec52b18c624ac28dfc5d9237d3f962ec8fe4a66b174c7ea533183a2074c0fd823c84db0b8c13681e68d131b843718688a65f07a42e6462f8bae18ba996c5d30c5d4c8e2dd8ffca64316ec809531b84260b12988c5471fe541562a49054a6131afc2fb53038b8616fc77152ff8b764b9297ac5bf0b863d6a974c5bf1c314b962df902ca5c3191c2ff52d9886617f2961c6210b9947ee0f491faa5830c041744f3b8b7e3cea93dd27b0c994ae62df8f8ea56f16fc6f252b38ba24402958c6bf0c994a662dd8e3aa52317242ff528d8ab602da944c1ff039d35f62df8d7c9f2316fc7c852878b7e39127ffc31d1ffd4a1623685a8a50708bc84f527f8b7e394a577c5bf1c950cb61d383ad065a2bba7dfc5471f7d49f637e81d2a4f714c426c4eef85ae3bba8bac5d522e949de163812099230c6c6485273a15649c60c886f38de6204a936c5d9219549660ff9258a4d30c6c7785267a3fa07fc0e892c1039d49660e881cf255607940f192e1051609441be92f9047930562ec8c149607175c5814eef9cce0b4c7774f4f86320c747a752538bb245d27b9c2af1ee5490e1a582be88ab11542d4522d88ea16a28f4c5570ef547561d2824ca29308948a451bf8aae10ba8d1c37d04e9467e18e8feca337168c22c928ea2c3156c356514d853a0a6c01d405b8876016c380841ca2870de40cf508388ce420a3d1c3f70f1a1e8a89fc6cd0d491d763ae8264a25b0c6c1115127846e088286bc6d90d594356158902ca15f0a643b950a5806e454401e47918f22200a851c721100942660fa8f958e9e1f9a681cf950472340a806c52f0a662a227f2c55708613c5e7f28f17063240326aac0c500ed34e619d87ec98670fbc1ee41378a5a04da3d9c7b3007530c660f8036985f0a3c1da4c2d8706067a613c4e707c1307e09a81390a6e00ea60ec52709b130560228bb50b5211b42164c11852e0a7403d4be780ee466c03f4be3836206d403b4bb786aa0d4c5db83ab06aa0d4c06e807697b30d2c15e46b18d621a2a5dec41100752ede03f84a100ed2ed622485a897570fbc1ef4ba783ce468c0f14b8ba51a01ea5afcb4315c12d1e1ba8b4696bb0d3c0c04b4ba61e16a25a3c37703cd2d0e2d184de96830e0c3094b3f9aae355418c8d52967b01e41ac807a96770e0c0d14b37851e037259ac4f9166710141f34b2f82fa0ed258fc0eb01ca34e2124c1650abd0906124824107692c2e0738d40960711e4959842c9603101428083e695ff0114237844908592bf627e84b895f7154452f930108612be620383e695eb142c1f34aef8aba02da576c52d07c52bae148827483e70bd40f94ae98dc22d0a05cc1ad01711f460d687d084ab06b412a4ae786ea0baa572c5cf24e52b8e29992768ddb069c3764ae18086475211dc36304750846242932083fb084494c81fc95bf450c2164add816e467a387c5250e1d1ff61a487fc8e9712543a54ad38c6647a2555c34d02d12aa618092d8954706dc9844a958baa432a549c2fb25112a3e1a392869513003492c47e38dc61f8a543c483215d29ee2ba92e494f3174c98d4a778baa4bd2539c045260529be2e7926c94d30c0c9424a678b9e49c252fc5d925211f561de87d48f8b15d43e24a45870e1b7a50ac3870345278e94c92c293bb129c9414897862249fa444c37b25711ede29d84e109791ece18681388ee7126c06d4771857207323a5c49707a11af62e085bf03ee0fdc3b6874c8d430e941d782e68d2b0a2c13a463d86120afa30fc3510d2a1b2218ac1ab05f61dc2162c013048e073a159c27d0c3908ee19b82f30ee905ce146837d03be09d20b8c3af07560aea0b4c6a1065502e614484930c3d02de05c823b261a05a40d781b102e205cc99c82b3028a22bc458863d14f202dc99682c515d203f45d542c5835e192456a80fb175502de0d781b102d202e498681730566051445888af0c7a29e42bd86e1036a27b42b493390c760694322864715d22b5429180fd05f602da159c16902e64ce405c930d0c76176c0da81af034a06c4443888913ba29a431e857d14f21b8415986450c8e2a3c54385630a460bec07f80b79756152c2a48ba10996174c3b987b70f662d7c39087cb016e04ba159c1af036229a41b9857d152a4cb42b382b30d6905ce05c930d0c7605a42ed81af0362052c0a8887710f218f453c86870af60da40b98a77067a1adc159c7f921b61b520b9c1af036606c450d86450c8e29bc53380ff175505c605c823b261a05a42ed81b5035e06c41d38171148a1d2c0b986e5058a1b7c53c83690d7a278c144911f05661f9c3ee87fb112e0cf419b831515551af63728169148a18ec05c85db036a06bc0d28143067627d4144911f0fce1f743bc87fb05f62b743238ae5266e1af244bc63b034a06c435b877915560bec18ac64715110ace0d781b102d202e49868897112a18f453c8a7306ce291431d81a5062a4cbc18e86450c8e2a8c54482fb01fe1dc486b82b282e706bc0d88aa902862c020b8c1710e962cfa0b8c1af15da06c40b480b904764c344b489670c7a29e42c486e114f606d450a81b314be2a4c2ed81a50512124c88f87e50fce1c4c0b88b0b0b962cdc00f8525018605cc3784171803a0bf406181710ef11d2e31080b88c7b0e9c36f84d78b9e18ba162c66d04770ec41d683b3074e2b4c3648adf0b82)) (q (ReplayFast.packedGroup 6 0x2714426884b034a28e410d8a35079e0c04452c8a514764544458c15b223122961f5803c91430d6412546bb834e06ac0d689c5005a28c40178a3b002200040d2801b0506292c93c834f06aa28e40b68a37043606f451a8b8f0d764aec5238a3f094e228452091c314860f8c1ec8bd4914306b40d381ab138a0f042618a3d17b6154c9bc481d835a069c0d5806d138a2e441d58295051e28cc51a821b147249e403181a7035601b4426884b02b11ffe149824a8d770e741cc911b1f2a07da1e7c37d185d01b60369197079e00d4015806d00c61aec8a381a7030a0eac1ac88a515922b3c561804701b62e8c3b984a1159a17fc56383e3158a17841ec8c248d770f3c019802b0606089435d8355039e0aea35dc225079e00d4019802b00da451c18180631722069c00d81cb0ffe0d3c35d8ad715b62b5410d8ad125762b641f1881c8fff01b40c246bb844a072c14181a7069e1aec46388c915762bc40ad81bd171e2f7c5e682af06362f849868be48d770d3c11281cb034e1aec55881bd171e03945e646bb869e0e8411281cb050604fc2cc839d07320e541c7821b0f221aec3fc87ff0ece1d2419088a1037a2e3c5ef8be503e20abc2e881d517c20ba431886610d4922860d38ab3155e2adc95d83e3156a20761ec8b6f045e2f523c8c2250396069c18d8685179a06f444f88a102b62ae21e7c06d228e018c5c881ad034e006c4f983cf13d206141d58359069e0d741aa89e713da27dc4f587910a662074008800f006213644f28807037a2f9418d8bcc903b069c0d689eb13ce0df440e881b0b320e741cc839502b6444c4fa817304ea1a144f281cb03aa06f414188a983e24b1435d4791834e06b44f589f7103a206c09f8599072a27c432088b102b627d434288a90f221ae20adc15b001522c60d381ad13d627dc4f886410022003c0188a4b13ca06f45c78be109862f6c319864c915316642c98685095a15321e7c06d172206b40d3818506b20d3c4f3821b13d901b60318043001a2d8c031830300da0f3c0be8b91034a069c0679109076a0df45b588b1043622a25b5c1a71722010c00691731732086c45343cf808600341e7406d80c606b40d3806b103620748b9406380da018c0bf800d018a2d8e0d681a71036207400548bb917622e40054a4b96d608bc5e84283846208dc5b1406d80c601040bf40638506292c0158063172205fc02e80cf00da0c0c88481a7079e086c5ccc8af1162002a1e7c1a7114901b6525817f019e0174141802b079e0d5403648a591462294005406d949605fc141802b00ba033c03683cf860606940d383b506fa2e62036c283149600ac0bf806d019e017401a81a707420d741e78b999152229c00543cf84ea06e41e7853300160f441de84d8879f069c1e78bbf230a2e6445d9350a30b0ef49a84bbfa6a216c43264a4b82fe06b40d38a4b230a27b2525c063001a2e440d381ad13ce086c4f4817313ca06041aa89eb03964e0a031c1ad034e0d64525881b103a060c006806300152e1e5fb825f170d0a0e0d581ad034e27141418a4b86b201ac0c14283835a069c0d589c51722167c1ce8399071e164c0d2801b1466461451c821b146a05cc1be828f04ea28c40ea9229076a0d741aa8a49146e06f40f88749235a2efc40687df063e1b541418a4b0c0a291a914c1a7035628cc5c882ff245228dc9c1c1bd177e0c645e6515d80d645729c0c21b1469305e0628c16a6ff0034017802d174617329bec15726e7455c0054c2b806e0c045fc4c1b86b249e260bc37f03412f1617f820e9753078c1734ba3894e4dca5cecb9d01c62f125cccb99182e2e8c2638c2a97332ea45cc84c518352ea626084c317514dee1aa82baa6f3128422d4bf986b20ed41498bf8a40b0a4c902537788a20f4290ac155230b0d3c8604bf9852a00da5c8cbf901ca2e42883c355030941060d581a9035a069c50d802b13ad3f1e17f91069f87156c9864fbf84de48527ddc2e503c93ee612191849f5310242e6420384d2080c0f04d999ada36642a58da09f0f3e1c2a3854920813e1e824854b20793b767c38ee51dbe151476e4f879f0e152c2a48f769a0f005c0e8443d9f763ea421e8d069dd33ba47e38eeb0a963ee2774cfbf0a9215147744fbf9f7e3bc27d7c4210abd0b2e1658fab1f5e13146f742cb9f860b2c6fa4fc3898e130c7e15375833e02a23b7c33705f21dba9b9c29d01b54dc61be829107694dbe09e811ca6db18849b5c5fb0bee4da61ad86c8a6cf149c5a55359a6b243ba9b2c98b1546178c4c45363886e10729b0c1b91f2603946f546798cf214e4091811f26bf0dfc174535d85860cac1bc8166a6b70d2c15d5359a54643aa7cbc31d1f2d4d5e496893107b224da9aac23911e94d4e22683d0a6a306e40054c858636321238bc717031d2ba62c08ae8a663004c99847d18dca1f4205cc6e501711bb637086eca69f06e486552538776494a57dc5d915f51ff637187fca49f06e492743ff80220ffa8dfc04b237d3f960258fe495ff175c57f534d801a031401d4aed8a6e2bb29a5c045160549b61dd926ca69318c42e89224a68f0d34194534588f20fa29a1c3bb03721764880534184120792835c54720d54cfe0db90c8a67b084c00781d0a677001493348c38312230a99cc1b922570eec89550d18d7e434299bc5c11fad47ee3c1907707ba) (ReplayFast.packedGroup 6 0xc6c76b4283808601142af41f787460e8415d41f586fe048c0ce41f18b0a1b8414490de83bf048c0cf41618d2629120afc3d109b1054e0a98f1920aa41420a9c15320ba152c78d41538a8e151478f405f8776448a02ec05f05be0172035c3d907e9018e1ec846a80bb069c0d4805d00c641040d689d710ee21e4035815f14d901ae0a987ad00ba06a40d3805f00c64c9c041859f0b2601ac2354153834e06a402e801b00be018c82093270b3e16743c6816102a629b20b0c1a9034e21dc43c81ad13ae057e04c800a82a70fd4035c30307b229c408c913680c7017c02e81a9035a069c00d806300d6275c99380331746298453a859f0b3a0e741cc861d0fca1f9c3b6874f22420fda050c59f073a0e3c2c9853e80db485c36a406380be018c0d4805d034e017c0d689d7006629840678035264e01b40068b910b3e16741ce8399003602840ea91a314ca17343108b8702a60fdc3c9874f0b7a07da0a9c1a9034e21dc43c81ad13ae0e741cc81530e9207dc118875b14c5054e0d481a70b3e1f7c1598a750c4216ec5c340a18352069c530859f0b3a0e741cc81f50e9a1d243b687df07ee06a40d38a6120e629d430381e30c4216ec5fb406d80da06a40d3805d00be018c8a38a7080db13841f4805f00ba06a40d3806b264e29b41ec805d034e06a443b887922e62e72035c05f00c70dfc08a81a280bf017403181a90356069c50d929f145a01ac1bf8847035a270c424800b00da287c14a805f01b61dcc8a884a114560f8c51381a114520f64025816118421064517406d835606a402e88471092069c50d8b9100c601ac00581ad138601b425280a101b60eac1478a21043628940af90c0814306a40d5805d108e21240d38a1b00c60dfc8b981a080db06ac0d4805d108e21240d38a1b1722018c035800b007a05cc510821b22222892035c1a9035606b49bf89c280c706a40d5805d108e06b44e181a71436212404e80951456018c08d8193001628b40178a2707c60f645ce4063835206ac02e81ad1386069c50d809b06fe01ac04a806280d706a40d5805d05fe288c0358a1f060228740de81ad1386069c50d8095108e212442a800a80d706a40d581ad00ba270c062806b075220ba035c05d035206ac0d38a1b035a270c04d809506fe018e423884922e22ea202ec06306fe01740358355034a0bfc1da80a10306054c1e782951722485441181ab00da2072050cb9100c648541bf8355034a0bfc1da8823035606b40508bf9006e0a3442840a186aa0bfc036c00f057501ae411805d00c62e442cc839d07320e540d581ad0036213403681d5037246b43c8834f06ba01ac0ef842b102e27344e489cf10a2271c4ea8283014206f49be81f113a61d1c34285948857077c0358791069e0ea4031837f01362ea40c9842a83bf01ac3c8834f00da21344118063172206ac0d681df10a20254016881c80d71e441ae834f0756213403691ad03720754411806306fe2e440d581ad00d605cc428802d103a054c0d0406b80c64a7c411805d172216641ce8399072a06ac0d6801b214a0004002937d00d627344e489cf13a6271c4ea8283037a1a14454406d80ba018c1bf885900da17fc0c1819305cd17fe0368859109a208c031837f172206ac0d6834f05ce064c2158817102a21440509372885721344118063172206ac04d809522ae2072036c84d10460174031837f172206ac0d6929f0f220eac1a7835d234621440d0815302ae01ac007881c80d72e8c06d91510ee6128421583e30bfe01ac036479180c62164426882300ba0dfc5c881ab034a21740c183b502a649e40ad8791051e218e146803690b32134411805d00c62e441d783a90602216493c90a490b3060c42e819310b121760aa818290b3216404d8095035649e440ec15b0f231e4440e800a90b306ac0d689cd138e272401b81bd10ab003c5c780e1175921464e589c90436273a426c82300ba018c1bf81a506b220bc60d8bf8905f0ebc5e2824a9047018c16fc115112d072e2fc85fd093e116a035c28317be08bc5b9405d80c60dfc0d2805d060604540ac806b018a033c597819a82b306e4173406b80c6017408a8303001a0dfc5c881a5035a067c0d1815502fa41fc41783b5183e0a4c14688230436209a02ec00d035606b402e80c50082205c40a800a80bb018c1bf81a502b2033c02e83b502fa068202ecb9100c60564067921500ba01ac94f800d06fe06ac17f83010396305c0ad884d0016179c1dc886f10aa214442e8791037a09d45ea8bdb05be0b7427491911cf1213683a881d90a6086c42b479190aa086c42c415b90c2218c0054159801a018c1bf8b91035606940d68c2b006e27240b989cb0436273c0aa81a080db06ac52c8a5314ae2944527841907b23082031c1ab00da069c0ac806300860034426884b001505660d681a7035601b44e2884d1096018c0ad800f15520564519829522122294109815a82b3056c00781a7035601b4426884b00c62e443c88159147222c49c04791844a056c35dc00f039d056e0d381ab00da21344258063172220744508a3305061aec464834f06ba0d5451c8a49146e086c51a88b1146206f45ef8b8f02b61e445e68be5055e4c345f048b1916205ca464cb9100c601b40d381ab103a228451986bb109a212c0ac8b9100c601b40d381ab103a228451986bb035a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e0408f84e10676095c10f87510f0616648708c048b3303d42d283b1075a0ecc582869f0eda09449a4867c867701cc8fe80f4849303ac0708b9481eb01cc07a8009049206dc1d685a707660e9c19d869508fe29bc1288043065e1c7c858433b81ea002403983ad0766011c020832f0846094431c933e824304842db4147a36a050683c91d8824300241d683b30e92175412882830b3103d60da81af01ea050405492f10c12118c12b812104920ec40d883ad07660e9c0d98149028e108c08e811f02ca059c16384e1062614ec84a8be922ca2ff20a4c32f0e9a1db20a0c0f5024206d40d781b1015202ac12b84630c1205040b3861c82830504197855b028f0ef431c85ec828314ec0d781b102ca0c4c84a874d180203cc5fd412181ea09246118bf502822ffc11281b5035e02a4978825708c64274082c1af03661e0c83b83e103ba138493b40f581ea2e0c3ef8bf504be089410f80f517061f7c5fa825f0492308c1d3869500e606d40d781b30ea21e0c83b91d903b20b1c0f4810516b6050409084e107be008c01089ca82831d3c5d94105836a06cc007803681eb09242d3847f074e1a5403983ad0766051c0398249074e1a542d3847f0fbe03d411281410a76427c1898105035e06c40b24141835e06c40b3810596f2038c5ba40f5844a06d40d880f508ce2fcc8da825f0eae1e740a089db0292041420e4149875a0ecc0a3c43325ee1fa20a0d1b50eae1e7412f8467035e06c40438a65020a1074219805125ee2dc2082c53b035e06c40a48167178d03d611281af036203d40828141210a114c189825f028e205a0a0c105036606bc3eb822508664bdc0288b6516e246d412f87510f0641dc3c84105835e06c4542808514d903d611281b5035e06c40d98a1113de27444f0825f04c22fcc41184330ae64bdc5b2843717de005c1e883eb07ba1e143a987990442107c07a810502820cec2be92ea904706bc0d890850626050c40bc16517811f7e12485a708fe0e9c34a8073076206d40d781b1075a0ecc0d98bff17d22ff45bf84670fbe27bc4e88817002601e421992372102106c1f584e102121e5c5d7907702420b1c0ed81e9004600fc5ab4817875a0ecc3f4ca6f04a11f7e3f48467035e06c41d683b303661f5c0428a6d102e09445b385cf00a21f7c57b4817836a06c40d988168fd3119c0da81b10366296c50887e9102f004c03c8433246e0fac00f803916ad1fa60da8a1103622a141d683b304a22d9c2e7805116621f7e2f986108f2307649248b4c8493092419783b9084618e42ea85ec865f0eb41d3832e8e9f03845d047498b9e1fa22cfc3ad0766094402192f884930e9c3a480830d2a0ee403983ad076609243a6804304a2173c3f486370c722a2a124c3b900e606dc3b68a9500e61db41d3874901061a541dc81b70b4a0eb42d383b304921a7c92282510a22486c54d42498eda17541dc85ed04920ee403983ad0766167c12847498e921d3a3b6c3ad074e0cac2ac80b68e9f1db43a781b5035e11f40554773808e02a2211c3ad074e108a3a4cb050e9a011c3a4476d808e1d3e5c080f31709167e0d781b102ce15642cf933e8e9b06bc0d883ad074e498c94b432f865e157c05b474996ee03845ba4747a67e094234fc0430d3d17b63f48072884f174485c407387660eb41258073036a06c42f680790012093402184270ba2001c2db871f884e18e434fc55b0b39196e843821e8bdb000c00283b3075a092c0008249049a06bc0d883a721924a5c213453f84321732213c55f0b3101ce03983b3075a092c1268457180603945cd442386524a320e4c5a5035e06cc1dc83bd023a047c172850c838f420c6024073877e06bc0d883ad0b4e0e9c032845b00e6108421180b702ce0ca2039c3ad0766019412885f50bda169c1df845b049606bc0d883a700e6071c0008431039218cc318832b0d3d07260e483bf24f61f542c641c7877606dc1d6842680e714fc1d983ad00ca092c0e380730b4e0efc22d83bb04a217cc2f685a507621fa42e684150cfa196c1f4453f8b4e0efc032845b07760ecc1d6824b036e109e1d3800b00be109c29f469f82ca157230ec5930c3901ce03283b3075a01cc125461d976203a45e1444f84be0762039c00f036a06cc321406580e6019412381af03620eb41d3844f0c3a02dc2cc92630651166605b85a5035e0eb42d383a70b31187612383bf25f216562a9858d8b1a164e077871e8b1b2e540718bc2889f30a4073858c80e701cc1d683b3049a113c9774073877e089421985a7082e116422d82470bda17cc03980650b2616542e18bcb17ae17fc5be847f08ce114c12b86108bff06d40d78271015109260d781b1075a0e9c2ce859f0c720cac124459f835e06c42ad85590d3e05922cec5a5035e0eb42d383a7016e2b84194459995c20cba2cac1b921cd164e2d383bf082e116c22c85f30bda091c1128433074e164c34a861108c6170c5e48bcb029e2df22c9c5a7077e105c22d8065036a06bc05584330b4e0efc20b845908b6091c032822508c6164c12b845325d9164e0da81af015114fe19480b688d71a7c2d281af03620eb41d381b3244a0ca493192f3242510ae186913687ef0e3c09c43f58a6219f21cec5351e6d0e6629884b8872b080413381e2871f14b429984b885ff0a6406f41c5838a193216fc31f0567) (ReplayFast.packedGroup 6 0x24e12f8092905f25244a5800a9047019425c4817a1d643bc21992388fd342440ec47df892e128c53b47d792e225cc2db47bd95fe0e2a032c06526b10f3e03283ce8f2301948e2477380ca4dc23b6c06526cd1d3e0328b4a8e9b01948e146e980ca3ee234fc0651f8d190e032933a8c3b0194998445580ca11522ffc06524cd16a603292848b4f019491645a580ca30522cfc06515f516760328bb48b2b01949a5459380ca2c0a120c06504811636032931c847b019411e424380ca090a2a0c06525ad108e03292a287ff019498043f980ca4a6a1eac06515bd0ed603291aa876701948cc43b180ca45521d6c06522890e9e03283d4871701942d4433b80ca0ed2141c44505060004216428387f211141e8426380921ef2124c06f263d072600b81cf240e17cc2e641c7a29e4a420dac4e7210106ce0c991690363047c0d7c30302790696225920900020f420b4c01122550526233841a82530edc54a41058896174c2fb40f58a8a107205bc00f071501ce024923480cb09240328b8900ca03945d8406585060194039859d16d101ce03280b7075a0e9c0398329035e06c419d407385062e041ff81c702d201cc0328103076206d40d781a503620eb41d983a70366150413a821901ea2d245f48b57179607b405a89fd13b2271c4f289fb13f215a41a281450afa09e413192eb031a04a411a40f58766071c1d883ff0a8208641d38275084607240b4807300ca02dc18981b5036603d45e48b53020a097c05a8bd713f6272c01183fd141d03d60da81af036208bc11087570dfe03d45aa825f13fe2af453e805124b903d611781b5035e169c0d980b50292464c4f389c913f2022c21980f5004611fc1fe85928a830ffc21181c9076e05a40e3807300ca02dc1898283036a0eb41d381b917f60cac5e78b59045e02d41108a0b0ea21d5c84786ff232610cc20c843b0122303c12b8a9a87ff0ffc0e4442382d20a0c60343ff8022103c2ca432d845e42120e4c1c705064a520e3c16900e6019405b81af03620eb41d381c70652059c0009288838f06d40d98541035e06c403281c702ce07220e3c1b7000200240e341c9875a019430e80b6820b119c12f9097020a1d420e3c16900ca02dc14181b5075a169c1d983a717f60ca4603859d17d649145ac911316d211fc6028b8104ea119c12f80b5142105a603280b7035e06c41d683a706521ba40b34149816a08bc4ff41418282425a032c53b050606bc0d9858d0292301c03284231702071c08f4065850616340a4806518060edc603807317f606d40d885a70eda05a40db80172226074c8728b6907fe072422e85d1076e0ec41d69101057d072600b81cf036a481c0e48c0f046e0cb450343ff802e073c219843b240e303c0e4c5d1151905a62c681490eda0a0c0328c03180e01cc5fd853b179e0ffc00a81c916d20c4c34c8169045e458c84f92d9181d0ffe1418bcf0b4a06d40d890e516d208bc1ff84330876303c2e890eb0bfa1afc26d43ff8a760a0c0da81af083a1e543cf86fb0dd6016410f82570ee60cb629d841d0f3e1bac10f87950df606d40d781b31702464c92e8b5901122b141ff90f7158d05262a9855706590196141858d0a7606bc0d98c0700ca011c08f8b810292071e2708283160a071a0a4cc0b01ce2e52032c5a700ca0efc22d8c0700e62da45fd853b035e06c40b2814906261a640b491630bfa303a032c04300ca004c9494065836a06c45f1806500f1108e023874c8507108c582828301ca2e7a2cac1b5036600e22c9c1b50362277c54c8a17009e2c92141c4230c860a0c2cf8aa709c2165400085ff0a761a7a141c6430a76108c1de83b1035e0eb41d381b30b26047c08e84e10a120ba40dc800b05060cac3a785950d3f039434f474f875a4b7499c855e8d3f1a7c5ba45938846164c321c6430b191d1e1de90b08c8706cc0d784230362059c08f864309620ef405b83ad074e0cac38fc00721611ba61d683a700960ca234fd0831741164e2aa859282d30eb41d381688c870eb41d380b7097618e4195461d874e0ca22f6c44b07a1167e21183b1035e0e9c0d98aa725c604721e5c3cb0975166637480908a83003c321446b83da0762211c0f301ca2e92196c32d035e06c41d683a70eda0cac0258164865f0ff457a41c9800206bc0d880b702ca156a090c43b04be48fa07ac1b50362282402a89e080e701cc07a81c9065e17fc2358120865f0cbc2d3847f01ea072403981b708d604840a48a9514ee00141db862124b10cbe0e48073036e0eb41d983a7077211ac19783290b320caa197c423039211ac1dc8073036e0eb41d9874904a2004c2f3832f0baa150436c913e8847072403981b708460ee4235876d267e167c1d683b30caa09422ccd33f04a219542cf446b8c6e18d43b641c9839211ac1978047029111ae2358639077a072403983ad076617b407a85ff039111ae07a81c900e60ec41d38423008e11ac2cc45ed80821d1a19dc04702cd072603980f5036e0eb41d9833b029217b40e4846b0c72002c009874688d703d40a481af03620e9c211816502ce2aac23545ed80e603d41d883a70b310cee03980f523fa0cec124800100e617b40b981d100e60ec41d682bf024218c4319876c824300240db81208bdb06bc0d9811d01ca2e222ccc2eb25510cee1248225035e06cc5fd8c071762)) (q (ReplayFast.packedGroup 6 0xe8c56f8ad920ea2bac1f584a5093a128c055860d0ce6102421e81ed036e211416a8975a5723da2422ca251eb510f60dc81b7087a0a840e08f30887b16bc003842d037210f400e8975105a20cc422832902c63e7420c883e887b16bc003842d000606e4434815b10ce0ca40b1816102aa10f443848458d9e16bc003842d000606e44ba882d10662114194816102aa10f620c85f700f210f2575c30f15c3189c2e64adf90be2a9c00e84a510552b6e4aa921f10552b662d786270c212b5e0c9811c95ab19dc0db88a88fb716bc313860c887319dc187830b060a0c4446986730fb62b5421c87db07152b563ed830f15472b441c547db8fb60c2c18788d30cee000c18283110a5614d401e8aa295a3125c567c4990b992a8e42781b702462a8c6358c71055a31e23edc673061e0c444278acd158e19ec18588d3060a19dc21cc439109e06ac46a85af07520e8c5e986270c22145447291f120ea047437284a50326207c194828925aa235c3f0823a88732374240884f035616bc470857f0a3e189c30888e523e241d437284a5093a020c40f88db05124b543ed87e50f561c4c3788469087202fa566c67b07152b2e74f84e71d452b267548e79055a3b3a563c49b092e207c562c01f11b12b0e46d88e5103e000c00385af00f623342fd80530bca3102560c2d705a6325a444c4af0c9921164158845107e0a84444882c92eb25d4252883491cf0084432487b92a624ec15089668ffb16bc2fb88d311ce236c47288cd10f6178440487fc957b06dc55e82d51576323a55ec1b9036e321c1558c5295770aac16a8c6495730c7418c8c9c956f237446c83d911c12ad600e802310612ace63e8c7518de28346344ab18a4614944bb4a7591a624b44418933004629d23fec0fb0ff92abe0db8c891922322a555c8cf037a23aa554c2d305aa36ea553c8d500462512551c8d50216238254dc8f907b223f254cca99129e041c45e4a998212042c4564a8d9116224c1ec888e912303fc07d8890950b3a0474484e71d0529f642781d710ad29d642d8d391255299618b858914c929260dc8301149129c6313838a94db06e49604a6586320c6c379c18d0de61b4a531c5830b1226d2530c1b70575296e00382c306ee232252cca351cf1295e575860c947f16cc51f4a5387ce14042d34a519fb203947064a4f837216bc08f8a37024a184c525c30314930e041744a4785824d5a521c94f07b22512520c28d04e928fe2978529097128f61f28a3b88e60e2a51bc1b9023e471c0924a33946628dc1c54a398b823b3a51bc1b71cf2170c2048eb4946706dc5198e78946b170c75a4a338b86103475a4a31803e007449685cb11a528be24a807a945b040407f88469457126c03c4a0f941e23b2514c003000e259c0a28b98944f0a4c87641f583ea0682512c5bf1ea1287e0db8a1e94470abc7ac4a219bc608dc6644a1f85be286a50ed3291ec63e0c2638de0943706dc7af8f4f1dc928260018007036e093c1a68a08942f2a5c0bb4a118bb608e421d8aa2941b152c5064a0f91f6040443e4a0d863e259a505c5bb1c1d282603c82950499281e2e18fcc94073f5c1588dfe93ff039472249fd9b9e0aac78549fb836e0d3412545f186b606dc2f88297049927e64fc82ab21a927e670b82ad1c95120e241841908d127de49f8101134d27d61a6816a93e708bc68449f18b863e624f7d1a3123527b62e18dee93a7274c7a549eba3763ce24f4d3111ff5279e77c85451df5279654b8a7a93c3001c1a5935c93bf401c21b901c93b72764693831919e5276618f831b19d9275e0db89d70462343c21a8d1293af33e421a8cfc939b06dc4e68ce693ab348418c8d1493a716ec7a149d19a6e348418d8d149093212477d49cf8b863b724e6c9cd047208bc77e49cd99e208c4675498591f601544c249cb809e014447b49c9803604b24e3c5c31f0d27160db82c09137170c81f4809836e1c841178ff1086e3f82390cf65086e3de238ecd2b0b8633fa0b8c1b702e1194e44d85e911190f261bc8652873706e46dc8df905a63862108c21101f603f42988b14842314642d1821100360e6c59689c50dca037406f804d155a160c2bf8acb013a2caa1cdc01b0a32168c0d58577073620242d0804d0e5a037c3e383c914050e6e00d85a30dca2c8c594814b0046007c5848a0d171a0bfc021816a842314640d582110aee1c742d086e507362c8c0a5912e8e3b1cb439087c7025e0bec58642118a3206ac5908b19164e2cb417d86e5225e04bc09f81430e3a1c8456086ef042206845958083013a282c060c28901812716593801f1415270e1d583af057d25ce33486128e3f002438f41af823e049429981ae92e3064c08f494b9bee03947d048c982ce0d3c1954205a62e0e2a100c201040a0cea458c35d030122a64548c8b191a0abc62848a9915232a41588c5691530ab41558c6290df18d42ea90d690b310241e845078002216428391cf07fa21761e884950f21141e2e085c31e2a141c31991af1e21141e2e185bd1e26002400390c90b6e174c4378f11114a141c42e48a58abe12f2437c5c3235d21662e1886f10b21a9c8d748798c66134c411486f8d4e445442ece5f01c2371242cc6a71e2121561de863921911d6e1dc800d036e02dc109875b080f101c01d48518b763e02426c5c31fbd2126795831b1e0d) (ReplayFast.packedGroup 6 0x17ea266c0e51e1113266e785b91b9912ce2e09014891f4bf418791c1239d110638f859287e714a41c5439786ea0fe2159c2b31da908461de83bb0ab1030696a9133018105ee187833a825f06a42ba92210f89025620690ee80a30d6c1ab835106ba0ea419a8b0d14fe06a409784810b46110458a856f091e014450084a7094a126c2508b1b161e2c4c58886e5078202543598139027a150c00d91ee812b0d6c1ab812f00a228042528b0f08822c542508b110782129c58d86e509360e8419a83a906a22c341ae8a7f091e15bc24081a902f616843e6872d0f6a05dc3e384c9027e050c5948b1909562afc04a855b0aba1a5c216417b86b60d5c09780511402126c2598b1280a31104097835706b623b41ae8351161a23bc1d4833507420fcc1cb8051161e125c291405187420cd41d4835d06ae0d6c1a88b0d025e11041f9839714fe2c542b7817b165205dc39487a504222c6c2668b13092a2c4402885df0f9113361ab835b096723b447783a9074212ca108c33506ba0d6c1ab8a7f08822c542b78351025e0fcc1d08b0d02f62ca40bb87290f4a1c9c3da83a9072e123c24c849f16262c442c2857900a20f0458e8b190f92133434885db042105ee1d0833507520d741ab835b06a22c34097844107e60e5c53f88ed11de020c0bd8523962612ce2c2857f163a177458b417b892a12645888b1b00a249540bd439794fe123c58a856f0b4612cc09e8a4d072e1b945a88b1b003e128c58743978b4612040d48aad0b4201443968b1102ee12745948b0f01062cc41cb44b394fe2c542b784810352006c2918b1b0dca1f3c2d086ef0e5a030425981768a4702cc58a8a7f0946127c587930b162201f41e0805119a10fce05983a1066a0ea45868a7f091e2c542b785a3090206a43598139027a006c1f98b1b0946126424f8b0f26162c4c588807d0782150c0288b6d0af616821f9c6b30752168c09e801b0272040c1d08335161a123c58a856f090206a4372852300a22c4424e8495161e2c4c2a187770f9e1cbc3dc878f14aa2afc08b8b1707b20fcc26184f28a8715fc2c38b17022e2afa291c2890dca2c542b78481035223bc2bd80c30b421c348548179027e050c0a58b29157e2c6408b8b17220a15fc2388b12891f2c542b785a30a42148c28d8b0f149a2c5c24e84a509462c445008b1b091e2cb40a18543157d123e5488728888304bc1ad83570752123c58d84a3093e2c3c2208525149a11963228ae288830d741ad835714fe04bc2478b1b093e2c442b984a71402014424c8b1300fa128c58785a3090206a41a88b0d07520cd41d08b310af61ea42f58793077e0fcc543844107b22c642328b170b4212bc5a7801102bd17ae0978645168515ee396871502f202f4259c0831651123e1ad835709662c74247812f0b4623b447783a90742191459585dd0cb2168c25e84da89670d6c1a88357161a0d7453f848f1632052c2b4812f0b460ea41b486870af61914595864f0da6202c3e0854d0956136a247c615025e0d5c1ad88ed11de191424786c70966173c2fd44b3888e17ac2ac84b30b6d123e1d4812f0b462cac1ad835711da23bc247412f86ae0d6c1ae8a7f025e15bc58a86178a620e2a247c6972195084631d86c6825f0d6c1ab8b2f025e2c6c59a838b042214641ad8357161e123c1ae8a7f03520e842ed86c30c2e19c429587e50dbe2c5c3788581163908461ab835b165e2cd40978211071614645878b1b091e0d7453f81a906a22c341d08b07163a0da433a852b0d8e2c5c33f8581236508461c5835b06a20d5c1ae8b2f025e0cd41d583a10a7229fc5878b1b091e2934108852b162d2c1e34886df0cda1b1a2a1c117226d04be59a835b06ae2cbc58788ed11de171c5838543163a095409787ed8cea0e2a12ac671071504be1ad835106ae2c341b4835d14fe06a41d48335238219f45848b170a3214c452686b30b022c5401182fd04aa1fb40978a01009a1c6c4ee8b270f99150e1d08542966b0d5c1ad88ed11de0e843708b1d0a870e2c33886df0d1a150a598c01b003e04f45264b29827e2ca2597c53507152cb60bc817700a21acc500803502792cae322867c9653050c0d08abe964f0d6c1ab84810916123c5888b1b0bde08ac2304a55961a0d9c0a1818d0206225a359c6b3149a03f458a46b3820203ec52a4577895a15dc3594135862204d2592c37903452c8e88b9112849312841244b21801a01048bf835900f12c2629c83110cf92c1632886d280c715fc0314b038cbe47022eec65f0a561772060c49301812bfe5818aff1fd208e46884b039ee233ec11b8f4495ff08c41178d2e95f714b41c54af7821204b257ac34b06ee0cea578c0f301e23c12575c62124152b7e5e98b3507152b569048a79074e17b2566c4cf07150bfe24d82fe956b03bc551c0e31bb129f61568936946314d4512c497071519ee567838a860b0c14187867b1545239e55a88e7102924f616b8dfa903b22a4494443d887a47d463d46778006001c40e443d83722b0416c8caa887329f442f4305959a10e41858311060a10f442d8a31004620a4252892c860b0c3c570831106160c3c33b8ad5060a24a42408439094a128c414893d050a289441489310372001c48380ad03ae02246244a25a0ea020c9254677800600dc252803c887b10e433b80070b5e0c3c18283110752))) (q (q (ReplayFast.packedGroup 6 0x165c33686210d99163e51883e68b1726a432284da814318a418285b30cd616bc05086ad06a2184c3b98a76814316cc33585af01420df430944f791622272143c907119e17ac143827f123e17c447540a18c521a640db8357060a16cc335864f037219fc0ac810309ee0284531858b175a163a2f5c90b0ede233a2c7c64f000e06dc4b7899b12822274474835d14ee17c43b98905124e02c450e808b043635ca2c5c0a10c5216cc335867f0b1e22741ae858a8b1f298c2d9866b060a0564081864f06e62d3440788110fc21cdc0c8808302e617ac1ae833b0e3209dc14c866d0d9a176c30c8841010e265a050c1b70c520d5c18285b30cd6193c00180070cfe2e6445e88cb10ee22ac1b4858106ba1b4c19d90db0142227c2c5c71914ed028613b86e106d21dbc0d680a110360a7446244f78b6619ac18281590c521a6433f864f020613dc08f85b30cd606e40038a05006a02ac58b44f78b1626d4465896f133626042c1836702860f6428e818d09ee1eec399458b8b162e942c7895b0f9622ca5d2c8bd12c61f2e0a186f28b1f000c003851d0b1e2e6445b836907b21f2c369458f8a3a1bcc5a68143101a257c3dd83d909ed162e2c5858f0b0216145d28978975b0dcc5a688110e6e06440418b16944722d44c686f394c60dcc37945e98bca17a44de49f9836e27e46f18a231f112ea624d803a974b264445b899b0a3a1bb25cdc62717352e764128087122118a62d785b30d4a19ac1ba830502b2047c29c8629075629c2314c305067618a45ce4ba1836e2f625cec539060a0cec5ce838b0b9a2e7e2088a04973b08545024a7194e22e6e0dc859714ee09d4514c4770715052e514814b028623025c6c38506ee1a925c1c37902c606820e2c1c525622e341a9830b17052e561ba82e8882b15fc3fd84149723061c2708a990226217a2f5c89d10fe17ac44746d18b46116a2b9c58924e21b420e2c621038910560d6851d0ae5071631886bf171a0edc1dd85d10bee10540e282c50b9a127422d44158d7e17442fb8675076e0eec5c692b1061610545ca85cd08222e4435f85d10bee4ac45c6867506a60e9422a824a972b2e3435f85d10bee19d45ca92b0882b17442fb84150b9a2e5622a90cc882b0edc1dc849d08292e46120845a971f14ac1c54b8da1a2174435f85f9093e1fb25c5c4eb05b2253a5c4c5c31d552e1e73a85c31d5d2e1629c838a970743d415d4b81846e464a214c5d90aa210a25bfccb9046e35ea2f6c44b0bda14bc8754b7d8cc24ad25bbc0490b2501be31b84bc807f2ddc73f87250456103c05b933d042601bc907803e96f301148924b778b764c6c7424b75877a3a0c0798e7c96e743cc21d80b50f2a1bec8c44b71808203149ba46e784be1b9c8da41c98426103c0e44b6f85aa076a5b6c49d0a6a1052593c3fd164d2dae68e85d30b7634825b4c0e319d92d160558c2d01592a961de8637244d2a860008878855f3e0c1578f568ae336c42b88dba898313046dc8eb309863b1a260c4c11b6a131c7574a9d9cee39b41578da68f9720343dd84f6898313142608dae887f15ac21f46d78ca21b5a2b9c4910f9515c62738db4891710a4216804b0ab910fe245843e8adb15c42b9856d0ade2a822b9c571153a15d45a245718ad615c42b98aa4887f0f0421f4b67864a1a925b2c3b90776027423f4b6381364802378c1ad0de1191e15582b11d4d0d5e1ab8646955717bc22c4a1d955606f4451890511f217ae1b885ea92ef000c87781b9036e008c50e897696b703ec07e893295532aa46d64b5983720bb44c08977125a2514432897901fe042c3288dba8f9f1b8486e47a58ad614843e787a50f912d5e70a8e190982383a5aacde11c8a0ab470a46d786de1b5a5a9cd131a6208c467e47638dc21604328876296a31a6436546478616191c15e4b4d86e61b4a4f2c9e502f12d2e2d1850e9693127c1c54b37888a0e2a59ac74d07d10a0e23682828b1b01242c6847124112cc6024859e8b370a042cd4b2d971601e2594c497094a02aa593c3e710ba0f9258ec01526a50f2e2698633079a0f2c87748ef964623bc8be4b1b802e17fa58cca050245202e24d880a962f175453b86130522468a285c50b26892c5627c838a962714ec84145fd86ea0dfc0b2407d80fa17f488588b0962301048f2420d841a073a3a3c6390e8d2c3e2a4854b1fdd2c3621d9080960b038c0748db495c7168c23f40618412018255fc28b049a48441254aada62e4b1c1c54a1d859607b450e412b85ee042c0954a9186ee0fe234fc34b0d3d2a1e24a838a94ff14d433e464380222be411592db0a4e1d2c1c545dd836e190c2db4097808a167a030c1e3076e103c0088725007612849a8809700c2177252ac3a1075609d2526c445159927660b6893d82ce23be1a781849017027c59b47cd89360e2a3e3c52f07151ee61468219074609d23dac44b1d5d1ea605a843b230d1e4e0b38b2502d51e3e21a92368e5b1db425d4729819602aa393c387033d1c7e2c08b048e330a6c180833a8e2b03f42b7871902ed166e89e804f0b351ace128933f0495165e36c85d50c1d121604283710b16165c9154063890a018a34bc09d1429196688d8021213117ae2c4808b24e5177e186821882f315d41a481788bbb0a3c06d45a1955224f46d4457b870a1b7a2a1cceb13b233ca291c5f72626) (ReplayFast.packedGroup 6 0x21b48778107025b3a742e18e6c821b043c05081b90ae6043451b82ed129e04b40dc87d91afd04b633f8111136a15cc086839f10221cdc0508a3706e6298c2d985af0b163a840c69083027e14ec09686ac8b1702840dc810d146e0bb44a7857320ea04440838369827221b2086c0a10222245c086808b010a26443e6883a821b26d41b98a630cfe043408183688ae7044405080070106043451b80b10f9a02a2086c9b506e6298c0dc867f05da253c0868369832207ae39b88110da9043e08880a1021e07ac0928ea9021a0da2271c4a70c190da608780a103d604947548111129e2e441b48f0d100e40a42748287202d0da60508111021e07ac0928ea906d219fc4ac894f172216cc09f8b5d110a05144a98699050e255c80b857509d2138c3769029090213de1c7838a86d3253c5c885b30b5e1a944a18287202e13a481488071e1a050c458888483d702840878fd903723e9408885b30b5e19fc1768103146e047c181856b05d21a941b08369027e07ac0a18a3702063f640dc8fa514c613dc5a688110e6e064412f88b110fd0da60dc82ed023e0c0c17483a106c215ac0818a630de606344b7873114c21da44a083370641043e2d9810f09720284178434782260b4c4b1831926c10bc607280f31c8d0a1e1f38537040904ae2e19046821f044453180a10b6616bc33f812b021e1a941a3812512b2253c5a688111026436c39b8a5112860da45c8920f12520cdc1b986e1034e0c64973808317da0bc418690750ef2096c143436994ca3a621a3c5af0b66043c35280a103720bb408f83030a662caa0f5c96f1216097c2b9410f8142043c2f58124821f04ac08880a1037219fc176894f021e07aa153c2a705521f3a0f5ca6303720bb44ac8b4d10221cdc1b98e891d321bcc0c8813f0106097c0968908825704440d380a1037206dc163836d024a07ac4da81131d120b241b4858b027e18a44828347159204ac4a043479d3206dc73c8231044e2eec33f863b0bbe27041a390590d6d18a674c81b91d12001c0db834d268e0e8c1d283770496249c0eb825f11d235848bd90ec8bbf06dc73c8e9906a21afc1948ecd074a08c48dc458b94c6399c0c687310ff6162c31d86450b6616bc33f86a31382057453d889c8b1706dc51c8e7886d316cc2d781b70d4a25bc1508629128107ae2d985af036e19fc1b48e7903d61a942e086451d9d0da60dc81b7020e044c169886d1e7a483c325893683d7298c5a688110e6e0db40dc81b71d123a6473c86f3032204fc041825f025604b43258906825b06e41bb8a55065104ae0db834b06520e8c15d4111814206e40db867f117a232c2c582ed115a0dbc328871f101a1c6c2ef811103d6212c54c851f05ee04ac0968e891cf207b4155889f11560c1c9ad41eb8142232c1b488b90b16177c08888bd0cfe06e417688ad06de1c7c40986510dc2483c45586d303720bb445682f3036e2ee47448e7905521de474c8259044e07ac45388a3113e0c3454846d3917a06e417688ad0ca206dc1698f3d0c970aac2d04111917a06e417688ad0ca2044475445df917a19fc46580a10372162c17688ad06de1c7c409865106d222e437085b30006001c2d781b70d4a2e643258a991096483c455833705e60a846098fa51fb23d743bc8277044e07ac451889f0be2177c01988c50512206a325c00700062e640dc82ed115a06dc75482a1115618a632582c08b170da445c80a10b6616bc092811f060614cc2b58b2b0d4913d62f8860e86d3232c45e80a10b6606e42d784bf097213d41b486ad118212b42c582ed0bd746dc2b5458b917a06e409288ad0ca240a47e282d31d9113d646588bd014216cc2d786a5118e0c142b58125115a194427a863b0c822e8445544f5897e16cc0db84f526b619322b5c1b9172913d681881b91f960bb476782d311590da6465800700061a645cc85b3097e12e445e80a1037206dc182835711560da432888ad05da0ba451b811f07420e944538b090d7e0934451821b140a13d47e98f490556381a27ac4e7097e2be41158fdd0986380a1b4c1b706ae22ac00380030d322e642d984bf097222f40508369024a22b41508ea920522a64274884b202e119657c813486d319fc46588bd0b02001c001869917320da436988110a361b8405081b905da047c29c856b149d02862d98003000e19fc327866b060a18a40508465117a232c2c086e10b1622e428d84f50d322e641b486d3102219c42b5ca87071622d4240849b0ad61bc440d44f58a36232c2c085b30b5e19fc35688c106a20dd41948563095a056409f854d020613d43e1458b814218a4298864500062a1c518838b07a22d0a232c0a10c520c142d9866b0c9e16d433f85eb06fa0564081811f0a721f2c3b7858b150e0e2c23784651352441409f86f288cb047c18284648b17193c2d9866b060a18a42f5837d02b2047c29c87cb0ede040c2d7867f0d5a01bc1a88329027e1bcc2c547cb89020e2a3b7c5b30cd60c142f5837d02b2040c0d386290c9e16bc33f876f0d5a0d441948773027e1bcc4da89bb137e146c2b186e50aed1dbe2d984bf097219ac18285eb06fa056408f85390206298c0d380a10c52193c33f8699150e0e2c24c846f0ab604fc3798a23136a25bc4df856b0a360d9c37292308bd70c142d9866b0bd60e841d58159023e14e453845eb8c52)) (q (ReplayFast.packedGroup 6 0x2a412f8d58867306e415482ed000e3a4c75b8339128a0f644a4860b09362424054825f1ab90ce645680071652129424b83391ab90ca6456810f262e04340018007036e2e2c2788fe71ede170c81a832907a22ca425284971b2e0ce6415808712910ca6222845120a2031c82b410f970a043a190cf6f05f3170c81a42db82563e12154ca8505523ed42748fc4855313ac2788fb2854f0b5416c8aca850f3b2416a8ea2821f043c12a810d03d604941c582798b66000c0db85350a62025433a83e7097215c416084c11266191c54e41eb97222a64425410f814206e40f58303023e043a0f5c0a1070206e433082e8821b0284086814d824a06e41c0811f0606044636c82e8821b028436c8305021a258c0dc8007036e0bb44a78111029a0a8449b818b063209649bd816483174d8416a8e98829b043405081eb0d2204444b189b3067a081445e8e9f029a14ec1b3867f1cba0c842ab876b1d421cdc841818a822306e4176811083d706e4176894f12c622f400389ad02da07ac13c81511ddd09e60dc82ed129e258c45e8007135a05b40f5815104b3396416a8e6683d7258c45e81b9000e26b40b681511e1a397416c8ee6821b0434050837b060a0564088ca99112e21b2086c0a10d3a16cc25e810d1d2603cc746410d917a02841bd869d135a09e434989b3022207ac4a7863b021a096213cc13f028a0ca41a7889284b30db42be85670cfe063439887330ff61f043b286b90d6a153c1c880c705b507ae05088bd0222253c08681b71cda170475341118372043e36c82ec821b0db434e89ad0d260dec0db867f021a043c1648111138a24dc36c8ac8822315f44d98567022224dc1a58329027e03cc39c41118c7626cc37181a703720d0c35c83050ff220143978779032209dc12c80830676295448b410f83723a24182866d036e06e47358e87174229f2086c5b30d3a12f40dc82d5050d02862d981b90b5e06dc050810f021a09e408882ed129e0b5416b830503d624dc1ab86a51742192425c828781e63a0a0f5c1b905da253c16b81b705aa17aa088c1eb022209e44da8373021e043453180a1037219fc9b082d5129e0bb4081811f060615ac174896307420a1c49b83370a9a04fc0a1818111250a1e0dc830305d20e845304279821e04340888a63014216cc0dc85af036e19fc17c839f05da040c51b811f060615ac17486a506c20e841d2828708ca2c241ab86bf049a192c34c82791216241c19b854d027e050c0c0887e84f3040c13c892b11da0ce42a6813f028606044414279820609e415488f30a9a04fc0a1818110f909e60d38279054d1a660db8f4509ce3d22325c10314c625bc4828941067e153409f8143030222722a6c18d23ba0c8a232c1b901420e7c176811f060616bc2d9856b0d4a12e41c78b2a87ef170c76a439f821a043c17c936105aa044405085b30b5e049418284650a6219f459586490d4a24a410284cb073e201c1fb8b5d1722217c44280fb1b55132e27384eb1d1d11962d984b9073e139c27582051d1d0e7e74984f1172211947f342f9821a043c0888a63014206e40f582ed073e192c32886b705f218ec36986990c8a254c4a6851b095a158c2a687b1099603fc44b885e8a9b19fc3df80ef0a991b4e0dc82ed0c96194435b82a505f218ec18285b30b5e19fc351864d12ae14c409c92a11722217c4428a7b21462a4a35bc651060a06dc9ad89288c9706e417683050b66256416a82d70c9625045d0864909720814542464b836e06e42f5c64b1cd50e7e05081b903d60bb408685b30b5e06dc3528357073e25644b782a112810e7e08780a103d616bc2d98205036e1a941ab81110ca20be432284b9112e0e7a2efc0330b990e7e0dc82ed129a24a45c8885f01fe15c217cc30503720bb42d98003161219f453f8b910a6243bc25c84c1129907ae086811114c602842d981b90b5e06dc33f8103146e049408f83030ad60ba4352836107420e942ef86bf049a17ac17c835703d624aa17cc5eb034e07ac48588f304f20cfc1cf87cf10220be439b88d7259a43b4019882c83d70c640f5818c8bd725bc493821b1209177e0508b09023d0ab62ef82ab055a38ca2efcf731bb915ce0db8b55055e06dc1558b54821b043c050810d0ae6177c092811f060615ac2f546298b7a3f522f5c5af0b661a9427381b70a722c2459586bf097240942de8f568bbf139c2788ea3100e39740718dac8ae7043408880a10ae608140dc82ed1d3e225c5c84573821a044453180a10b6606e42d781b7146e049408f83030ad60ba4352836107420e941438fcf1ea615cc58486bf2026093411888ea8ae706e47cd8fcf020616bc12f81911b16184c399847707161eec28c84f306d3039c708410d821e02842d985af021a0da451b8125023e245c181856b0d4a258c1438fcf0436177a1b4c1b905da253c102833383723a7c16c8f9a840b0f9c29a8204821b044405085b30b5e0434953833306d228dc092811f122e0c0c2b586a50d5a258c2ab85730bbf13d447e457384363f4c0788ef286d306e4176894f060a19f41b492a70b6616bc0838ea30ae61914351855701e239722b9c1b71cda07142de8ea48667000c0dc858b05da253c29885390a6a267443690ef020e0ccc33a8ea6821b0444050810d0ae6162e29c811e8ae7000c0dc81b705da253c29885390a6a) (q (ReplayFast.packedGroup 6 0xe2c29880a1025e0a5435b8325036e04341af81c5058104be1ae84f2821b3f940018075071614d429890ef08b20c9419a82950a720fa409f8007036e19fc35b807f06be15c40978575058218ec4f2810d01fa261214ac00300ea0e2c29a853121de14e40508111032e3f9440385af036e1bc492d8357052a0eac1ad86c106a21b0c22c85670b8e18322b3c3e90006001c03f812f036e00f42b380df05fa25dc02a88a914e90a560018075071614d429890ef060a16bc19d829516221b443ec862d0bf51f6633a86cc852b001c14a828b01591f3e2d985af0be20a5c1d986a48f971b0c35247c3854e33941698d248aef001c2d7826b23f1044603a838b01421f2c50a8111022a1f0a088c0a10f9628541c383050372044409145638ac615da3e5c075071619c43e547cd8ed22d6c42d47cb814201d41c583050f821f0c0d183830ecd1f0e29c81228f8306e49af47bf91ce207c562884e8f7706e49b082cb12c223ec10d89128f6321ac46f801d106d1dbe23d8fe48ddb0fa40dc82a9036e0a9c0858ebb1cf23aa43768aa88ed721b421c82a88bc721cc42985e310e91da6516889110d51d9e2d786128ecb191c6d64731837224dc49482a7055101d6398849900ea1f6a398c0750dde0282097c12f10d11cae0db83a123a917a60d083a1030101562f4805511ed1ca60db869919991c7e51385cc8de716bc98446f18b6616bc0ab81550d591bbe0dc85af0c1e183423b8383092e09d414685cc8da7125c001849b00761b4c42746ed85564d5a03ac6d900e91b4e24a8ac7158504be0db886d10ca04bc42946b7800e1ada35cca9b11e91ade348869302d51ad643e88ed01f6214a34eccf10c96275446b40558bd2015443e45e98d3a013c2f4469d9032014c4464699944208bc1188cd68ca720ac150882c89e716cc2d7815709e517a602a8832882b17a420a464b837206dc6848cff03da310202ac9cb00aa20822f5c49d0b99179614985cc8ae306dc12785711331160e410801f10a500ce0dc81b7053200cc10c406b8a3a01aa0bac17502f227da2bac1b710fa2a3457f4571836e26cc481812f12fd15b618283ab21da17322b3c1b711c2233446e812f11b101d618280748a9f013490f454d80a6179490f44f382aa1aaa20ac9010bc2240a114c4a70acd06a60db883b104220d4418812f87b22bfa087c95d093a256a03ac0a1070e06e433f82e90c4e159c1c6863b021e4afc0ef808308ee050c19d86c104524c5c24081b9036e12742e68219003604bc03a817f06aa0d3c02681a9018202f44d7899712fa1c2c3d58062835316bc2fc883b105621044218835105a20c4410882907b2178c1509012825f04bc20a88411032210c41a88310dca06a42ba8a7b0afe14749104415818222644de899712fa15d453d86e30829058640c89e51085043e05083870c4e159c0dc85af02c2125424e86110b9a0a3413a8193021d0586050838d070e189c2b38003000e16bc0db816107260cec36083590bee01e4127439385160a4c5688ad882c302841c683870c4e159c001910b02c2055c1da83ab030908a65cf84a882c302841c6863b070e0584114438d8b4619f2114c003000e01fc31385af0bf6201c09f80a10ace4c5c24081b70cfe04bc2a682290646223440c887d0ca613ca191c9e514f6272c40091a1108108a609f86270b4619fc13b838d07260cec1d9835f0a9e19f4324856d0d721fe440088030ece1f8439583230ae205e44e58229104115c644c92d51031159e2d7849b08d2026c3084161800e0584348816a8a9b16bc2fd81b7137a210c4c5854d120513ce57f805309e5153e4b6895d110e2a3c479454d80a6179457f84f39a6a139c6994469837216bc24d83430c2102fe37787af0fc202fc234843b223d139616793328907120c2b291d088cb006c060433388ee001c2d780ad094e18420a1c477000e09ac06680ac825f26bc41d89b325aa224c3ee87fb14f5043e00181b9036e173410c88970071043653d8575142d02860dc80a1021a043c0978143060a11941768333112e07aa199c4e50652358419988a709e612642538b9c89e706dc73c800309de1d2c51a44ef8b5e1842272c3850c16132c5198ae0899706e400381b7051a0864394827488cb1b64050439f873e229c044881a873f022c04388248723129c00191408673000c25384a300750cce0dc8e991d12097c6b04329800e02a424d80b0829b10cc8494143829a0282097c0a10372193c09781251496047a097c64f021e4c5c240810d014216cc0dc82ed065212ac40392a723ce12e4348869d067207ac27884ef09ca0e4409783331e0622b44a18143110904be0db867f05ae22b44ab89430dc622140a1812f1dee020478c439183020ea45f643398c9e06e419c83911cb203bc73e4391836e0b547468e6d1d420204752839108a2170c74e43918b5e18ac2fb433d8b5e125424c85f6867306e41768007115a250c19c89490c16126c484882b0152021459f4339915a0d9c0dc8339167e022c1c84339915a160c0038083165206444a287330a3a0f643dd84f28653193c0dc82ed021e4c5c08680a1000e16bc0db82a9054e22b4194833909ce132c19e8949073e02ac05884a1094e03242918aff049e23c21cfc1b91ab2097c1c8c087121220ac1c28343851e09d219ec1b905da001c305849b1212) (ReplayFast.packedGroup 6 0x1b8c3e2828520b10a0613b829305160a5c42784390cb221ca0f8c1b706a605c4125410b90ca20542488847000600e40ba804f021605dc42788e705ea07c20bbc1b9036e0c1c0b8821882172054423804f044a000c01c885b0da2239c427810b060a43b2085c3ab051a306433b88610542343205cc161000600e408d8075037206dc09f83050a560e2c1a2817710be2054423885b05e60d0419182250502013c36888e7109e171c10c828d10e60eac42b86e506d61f4c05c85710bc61914085432382ee000c0b08345007206dc4298323049e496c35f856e82ef000c0b0834500ea00e408d81770646496c272866d0adf0c1400180390a2217c438f4511800600e40db88f511da160c45444e580ea14ac182813f023606dc33e8b2b0d7e47fc558824f0a2223c4476887d11f6040c17b83410e290c8e03a852b07161204182813f02c216cc0dc80070b5e06dc33f865f16061adc31d8a3d0c9a2b84313850d144e08642fc859f09a621f4481827708be0c8a1a2c0750a5606dc16083570c92496c8ff82798cbe28f428641778a560e2c2408305000600e40ba8177125a24a4441882904f20bdc02781f1969e0d120bbc305027e000c01c864102ee222c027883082ef14ac1c5822500aa125424f833f05f612040ba859b0a4a05dc00f804f09ca15bc55e888f11320b3c16a865f03e222720bbc33f027e2064420883501f61b9430c865302c620fc2b48579218e05da320c33f05f6000c01c81b9036e1a742cd86d10046007c40f8819043203ec13b86408da306dc2728c37055630d234ec33f05f606e44a2888b106203ec140864196c2186466582cf0fa518660db8ccf1bb208bc6ff459b90be20ac442892901f61c3a2b7c1b9036e4d84643822f187113960db8c8b193608bc61e434583720d14140804f018630e42728c3c8acf1a54308439b84fa0a244124161873616bc0038075075a14a41c5849d085a128c00181b702c201e403d835908020934145861088030c1403a85b30b5e1bcc12091c116060de40ca850922c1058603a85af075a14a41c5849d094606dc0b085230c21058603a85af075a14a41c584a30c1a159c1d581b7049e0c142cd80750736045c2d78007075a14a41c5849d085a128c33f865f160618ec3088143082210245e985cb24021004967813f23fe2cac0c280550ffa186400e81608acf06dc12783050b3601d41cd81170b5e001c1d685290716127421684a3037215bc87686410cbe0e1c581833b0c76184420486c114aa10040c9817f00aa1ff432585670c31190603a85290716128c1d685af0c19159e18281b700ea0e6c08b856f21da093c2d78007075a14a41c5849d085a128c1c38b030676102436085670801166e03a839b022e16bc00383ad0a520e2c24e842d094616cc00181b9036e0c141ab85f70b3601ec1608171220e0aec3248055069643ac352865f0ade18448768619080229540c9869d0acf2ce420a85668c3330ec6208c43018e30fa2cdc1b7262915d613a8610880306dc1278853109e219c20088148ae31da43e688828adf14a4208838a8803014c4eb864a873701d4294838b0736100428a4567803a20ca1cdc0750a521f7c1c5411b80ea046c192c1b90cc60bb2085c00316864ddc36640a188ea0f9203ac1b9014201d4182838b0a72042c1bf81aa82170c9408580a10b6616bc0fa81230e4e450c1cd847b22c10e6e2d787271682067a192c075055b0e2c2d98398852b0ab480a913b1ea509e600d8023003e234c414829921d908ee1c385390cc2077a086cf5d0b86402a085c0a1021a1bc41c3830502160d6419d829309e617c403a838b0a6a1732086c075071614d41f3823b0216043403a838b060a02842d981b904f206540c981230d2a11fc17491bf0aae1b6433785970be6440a13cc10b060a08ec001810d01420f9c14a809d0072289c2e686030f9d042e03a838b0a7202840858075032a0e2c18281b9024606ae33882e8821701d41c58b3300ea0e2c29a807504aa08ec0038003021604340508295013a01dc403807507160c140db87c10a6243bc1cd816b064a0aec0d580550ede1b420d5c0030072001c03b81b9035609e42b387310ed21684667439b800601d41c5810d0142042c14a809d0a6243bc18287c1047600e40038077100e06e42ab845b00aa06ac13c839b21f6159e44288f1128a2534415849101fa15bc00f859a873733840798cde852b043403a800708fe155c3c9427983563394621812719b508ee03a8b84821701d41c58539021506ae0dc886d10be1f0c1544175835a06aa085c0a10de204bc279815502ae04340db817503260d5c0c2804d0c0606e40508387060a0b9c04e8083067609dc03a838b04aa19d436685db15b6042c90f823b035706ac40a410b935e21cc085827884771b9430c921f0fc220a411d882c82eb0c140508a1510de04463e08122821b0c140508111032e04342bb833a821b0eac182811100ea0e2c29a8539021a06dc7f280a1032e0a5409786b70ace093c54490ed0006001c29890ef08b201e404d804d262a0cd40dc819305ce020c1f48807027e09543b585b30c9a15c45ad81750e461eac2ba894f1366267449b8641073515d6376894900c625122b8c8930dda22122b3c0030a6a14c48778539000e16bc12086d10bee171c01e80df06bf1814056410d80ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1254307825720ea0eb400180cd000e01ec1c686c105e601d427081b9036e28f43368b2b06ae14348ff818500aa05fc3f48ccb01c633a20bfc1b715fe283c66940db81421f6c1c540a180fe01d40dc80070db61b64524838b01b60a34305827509962ca4050830d023a145206dc38b15b201fc03a838b06520e3406682f30db2292436d8003000e126c24a847300f6143428a811d061a0e4c19d817f00aa498c06d872901c6273206dc8f111d6036c0bb417f871a0d3c0bf855515b90e4e03f8a49023a0c3410a813c871b01d41c9852b07190e4e1cf839300fe01d42958401800e16bc1c584e3080213ce0dc84f289c711dc27181f089e70ddc520438d872601fc03a86db0db20e341c5439f80ea13d4295839300fe01d41c5839f07420eac5cd84f289eb01fc1c980750db61b645c7838d89e60ebc1c644f38b4629b40dc80070b5e0e34186811d09e628f428a44f3875a14a414e838b0156128c2ba44e5882a27e21c9c075072614a41c585af000e0eb425187df00fe2ca430890750719137e001803b067211a606584688803183c1e4c4990c250e7e06685b30b5e1a9436686230c1a12542fd439380ea14ac570838a86c706e451e84ff0a020bb21afc58903210d0e08e88ab125224cc42d81070981046e08d83ad0b99036e45180851041033603a80db019a0a7629484a5071509e6456894901162422066c0cd01b609e403a80d1171d09e606680db053a202c13c80c9171e01d214ec0db053a01fc03a8329171d0a768ad80fc85030c1451340db80ea14ac06d42798b6606e42d78695171a1b6c2f8860c81b70334112807f00ea13842d981b9000e16bc0db80db0be20d6c0f8827904ae0a2c34a8385049a299c1bb86bf08c60eb43568a3d0b9a14ec3de81e905020a743f483430cb617047f543438b82414a14ec1b926c2196c2e08fbc850306e40db82810fd24d8432d8f34850306dc7b6865b1e8909e603a85af036e18442cb83ad071647c424a83930de609320f8ca290155036e0668003000e06dc1c580db093e304403c83590c56093206dc38b019a01fc0dc80070b5e036c39581f1092a02ac2b341f1800e06dc06680db000601e41ac824d07260e2a06dc5af08aa17da066c07f0b6606e400385af036e093c06685f30bea036c0f8838b067a02ac3088b8d0d29036e0f880da821713fc1c540db819a0366250838a819b06dc12786210199034e1cf88b7106a021448840cd80ea2e3c0db824f0b6616d42d785f706b60e4c35940b9915e20b4042890a80ff02e4066807501b6042c03f80d3000603642d184a507ca15545d18a770a19034e2d78ba316c6184203fc0cd01b602e4001800703e20e2c25080d300fe055c2f440d38b5e001c08580b903e20e2c250842d094e0334069819d0342100439540d38172042c03a81f1071612941f280d301b61554287819504f20d6c182833a84f301d40f880b90716129406d855504f2496a085c0cd01b62e0c05c80750b66000c00385af09360e2c06c810b033a2d8c0d092bf09fa0e84352818121b213d403f410b800601d405c80cd093603641d687910716036c00385af0aae055c57185010d2e042c59d860f0be22aac03f40db817201d406d812f89362e3a06cc38b0a5a036206dc0cd01b602e41c3807522a60a04001834322b60a742a08217025d0d165ab84c5098e40121a1c0db019a02e41c3834109dd036e05c80cd0b5e16cc356837906821d9a06cc0db01b20a642a0434183720d0a140c0cd0b6616bc0d092bf06f21ab2066c0750a5602e41c584a5094e03340658280825f001c19d83b3025e05aa05cc0750172045c44b4323817a487c386897d134626243d087c88217496c08541618cbe1452085c5b30b5e1c9c8a186a48173058403a85b30b5e06dc05c810b06aa0c14295834506ae0e2c1e486a5070e4afc0a1833a82ef06e465d8cbf05aa330a085c0b902c201d40bb86f1021647fc13cc52b04f1042e05c81770de201d408583051605042e322810a82ef02e4458810b81720584001803900ea16cc0dc85af036e13cc085852707160c145ae86a5257e050c10c8ae0821701d42d985af0c9a06045ae83a916061a9205cc161000601d400380b900f201dc085849f171d042e2f2810a81fb0c1438f40b981fa06dc1ab8075017203f41e48161000600e40bb85b30b5e1a9495f85cd0a560e2c30283328217000c19140fd81fa042c0018161064700e4140c1b9036e0c1429f40fd800602e40b0807501fa149c1c5849f07a2137c03a85af000e149c1c5849f093210b492f85b30c8a1aac351835f259103f62b880fd044a07c41c5849f00aa188c39441f18a5601d208dc499171d042e05c8075074a06842958143071503f60b080fd03e20a4c14b85cc81fb042c0b080030072046c47888f510fa160c1408341036e0b0419180fd0c9223ea191c1b706450d060db86b5064731842de8c5085030bcc0db82c105010bce03a85af0d7e071486885f90a4e2d22140c8f50b06000c01c81b9036e1ad4476851118a6315c628866d157507c60b08003007201d42da85b3037216bc0db824f0d6627ec1d486c304321a945818075038a2b843a6410b81720584001803902ea046c2da85b3037206dc33f885f10ca2054423810b10a6093c2ed81f110b60bcc1a082810d6627ec1d486c310c2086443a8363109e) (ReplayFast.packedGroup 6 0xb041588877127615142a5884890fb210c03a85b3000606dc41186af10b20b0443b82b112761a1449f86c70b262b32158c859108601d416182b11fae28344fe4877908601d416189671256152c43ac2b11e1521be4218075058606dc7828fd1063e259c2da86af1c260b04437901e90e701d42af486f856224aa435c1b7058201d416187fd052a24aa434c1b7156a3b5a433c5c11c3121964218075058606dc76b8f41141a3d5242cc84300ea0b0c6e18a0d1bfd21562d9838f09fa213e0fa811e909707d40d7484380ea3c3c03a80e31c39206e31b84bb0eda01ba40cc1b90a15205640a88191ffe3bf240cc31b06323cb240acfd5205e0c7c784480f845e1b9a406c4a307152016983923c834b126425181a49007134c56983ad079904162e9810526d217ea400c409079911c6238838a8fdf00540228ad48e8f01d43a341b1836204923d6c24d167a093a06fc38b0a5614c43f7406985321284034802d01bd1e363c687ac8ffb1ff47e7919f1ded1ff63fe87dd063e40623fecf0306363c7a1a9c9c306a609423fdc09d0071049e65981271c691fe688692af24851f86226804b13b11f7618e83191fd90b4614982d08fb30eb458e47d384621b9a3e6cb37085310a451283d08d1b01d488045a98ba6012c2d4842c8ccb01d442a459584ae4a922c9c451081648ba285c633244d141e889804722ce02ac147922288f314041c5444188a22162202c5cf0cee29bc3108a670486148a14bca1502ed07ee20280f10bae11e433287690b2a11041f2850b0d1a172414b8593009610140fd87cd0a0d1f3e2dd8ee08f9b170c3e2c0f31dad141e07885071db11f0e2dd8f588f7b16ec7ea472b89561caa333c66725691da63b4804b0b251da63b4840501e603b472e476981e2101214bc1cf25560a5a245c5bd1a6510162c9804b0916101422085bb0ed11dae2dd8fc08e3f16ec812468d8d1a11e42eb86110af61832282c6df04ea184a245c48b080b11e420283e50d1a11e42eb849d094610b4308860d214214142bd4405880a11e41f2448b88f2175c38f868d09151c7e38f84330d1a11e45bb85930b2a07ec0258fdf2086364c8248d291e2208dc18f82210eae1bfc5c092db195d1c7e3b584790bb61d8c1f485010e3d1ed6223838a8ed707ec3b547ab9e2e1e863d0831f06363c023d0d0d31de91dae07080eb1c1d1d8e3da8ec48d1b01d42eb83bb220207ec220868d24ea1d8c3b5904301ce38923b5c4410d1a49d43b184791fca1da407992e48ed33c940718e428ec711e47f281fb0d1a49d42dd920301e246ba39dc5bb0b7216f47b3472b81ce13fc0768da4855f0ac4157472981ce385a391cfcd1b12097c7cc44f59936312c12f8c9282ff13d465e817f1ae51c7e1d883e48d1b11e45e98b348ccb00042c9444188f2175c5378aeb0c4219942bd84410d1a17dc22383e5080b10141c5466588f22bac1dd8593268a001c33292268e2b10cc8c94297a1fe094414b861083f711e435341f983f207ec19d461d83f207ec30e82b906750ff61fe84008e1f031459041798f8a2a5c0bc470d8cfa2c2429581228e0f031c721417b852605ea379c26308f6459c2ae46f1a32e05aa374c46722f11b8e16a831b02811b4e27091cc8da3012c2cf46cd95a61abc2708b128d6f01d454a419f822e067a35ac51d0ec51ace46888cf00151ab61838af4831b161c0c646a5808e02c234ec02f094a037a33dcda320c2119c83446778b9e49aa100c20103c5196652286418ab205b2317c5bb1bc518667b485bb1f1517ce2ec91768bd3113403945e38e0e02422dac5b52056152c80d45b58a8e1524811459b871a00ea116c2d30459158e03a83b92565150e4ed85431a1a0c7468b415f895e057a036c06d223d146e28d8562868b18ec1a2457989321b4a12cc56f04b115d62e7936c8adf040c777451f8a3e2bda2b3c3bb0c5d15061bb86e886bf0dcc1af451187762de2287c49f155513fe0788b04894f14c4595439786020e5a200c47d07c90e7e1a88b50872714bc1d841c7a3d6115c12382c525be172486781c6871b093c1498d008673097c2338d9f03b1071e928801721d6071c903429d8e760762116c2d71f6105de3358b4b171d03362de8e3a81430e0c1be811c80ff08b43bc407580ea14ac1c680cd00fe01d42708003000e16bc0db80a102ee100414e8393085a43441c584a70672128c03d83e507a213fc57f839f0a1e20245a9864b08ce2372287c983116a021c419439f836e2bfc2d78007085a0e7c11c8237161a3d1a27fc8a311f2021c410439f8b5e001c21681b715fe275c5a9846713050e4e5a4829d87160a74208840102ee020c2d7860d0db606e453b807f05e641d4174807517a64dbc28a429d814217320bbc0a100ea0e7c0bb8b4902ee02842f5838a82ef028403f8075000e05dc0f88393053a17321c9c00700fe05dc0f884a7071505de1c5838d019a43442d78007085a01fc00181b9036e12043138a770c1a184436d907514aa0d0413a82e900f609dc1c984f5114623e4410890111ee23c42c380bf02ee0db439a8055031e04fc0c144f596fe08bc1188cc08803028403a839f875a19ea1c9c1b71ae6360c6c28a1119790bce2d78611094e034a0bfc22f0472361206dc3ef018102860f4807f00ea16cc00385af0142036c231840107161a94271849b0932)) (q (ReplayFast.packedGroup 6 0x6e427d427988ae14ec0ce806500ea06e42a3831906363c8c6b88ef105a6097c13c89110a0a0bb22a3c4570b6614ec25e819d00ca01d42d7936105a6151c18e8d6512e609e22a3c45700ca4d84169853b033a01d40dc8ff31b0e3bfc13c815105da22dc282ca6b08ce1ff222bc06500ea115c18c831d1d35115e03280751cb60c6c73441f7833a03fc22b8b3f10e626544608087107e07dc045891a83ef16bc0fb926f068107de83a81b914aa019403a82c3036e0a443b9827503ee21ea22bc0ff00ea157c22b44fb8d42468a22bc399033a01d42d981b90b5e12f443888c1020e254c35086692346184a1ccc0ff033a062603a856100ca0b0c00180070732259c5cc84570312152c2a480eb1d79062627d85471b42062476544fb9b360624761445780ea0b0c2b0896700ca115c0798f2a88af115c0758e6488af151457843c580ea0f144f38efe878b2c3c03a89e8873301d42b0806507260e6418e8ff31ff63a6c6c38547031223021ccc393056201d42b080650372212477f8e5b1df235942a282d3132a23044a9808b0d4227ba1c9c06500ea0c64198c0f310910ac603a856100ca0b0c0dc8ee926c2259c18c926881ff01d400385af086203fc2ae423995320b4c0f58a5c81ff16bc003842d01fe0e2c1d8849f094217340018039037206dc3dc8ad882031efc62340ff8b6604042d980ff073104de521894881ff06dc16085af000e10c442a80ff147e168c03a8003037212bc27d87910f5604dc2b8818107420eac282413783720bb403285a1128a0f144a640ff947e0f942d780070862019403a82c3000606e40db895b02b6257c09b82c110d624ac1ec8963095e13ec4b082ed01fe16844a141378b660406268852b0971019603280750586001c2d781b7026e0404158842d0a561ed42ce823885630404032820588de2e3a080c075020201942d982b100ca001c2d7842d040a14d41d84239849e23cc11c8f41231e3d6211cc3311faa08e46864331846208bc6904205826e01d4161895f000e01942d7842d12c608142d981b712b60f647818f53066212e40789010866314c42e18b372001076612788f2826f019400385af03b20cc409b842c8663076403a810100ca16cc158c55d097211bc30b41d98202222c42185b300ea157400184af10460ac20e1c65f0af506fe24b87c6826f01d4080855d0b6612e455687fd111601940db8421072606fc3da859d026e20542a1824f04722a6a0dfc0750b6612e455687fd036e1344160833126ad04de03a81b70f6a167440a8543049e4d52080c065108601d416180070b5e10bc0df89671116040403a81b713761a0c4dc8a8106ae23fc0e1893a8203210c03a82c3037e259c0ec831f00ca04dc9a28101135a03ec7e984e91d1a16bc00384310e9e211c2c541d980ea0b0c0df8967111601942d78007085e10c442181b91de63b9c39688ff150226e434189bb0c16246c23d825f1acd06fe03a82c31086019407d85af000e10bc21881b70b6a1e8437982570c1625bc340896d150223cc0df8ed7045e08c42e18ced1e12115c78041bf837206dc2a4924d1eae3e7c3a89077037e0762379c7a100ca03ec2da85af000e10c44218075058606e448586f30a923e7c12f847b1b19211e23d92be8de71e8403a82c3121604dc4b1806501f616d49a2810103723c1c77384e904be39743798d668f43019407d85b50b5e001c2178431108601d40dc888b0d0e1a1418f8ee70e5a1e84305847b1ace097c4918a8111d51e8603a89c115022412396c075045e08c42a1877b102916d64218ef30a923f4a09bc5af000e0194295874e8203019407d884300ea0b0c78187fd202215244b340fb8b66001c2d7872d097901964218075058616cc032813701f621cc08088a50b6a3c0c5068fce8b6b16cc25d852714750406032887301f604dc42180750586220c4b387fd08e6210c07d888300ca21cc08083ad00ea0b0c4b3886500061e44158c5c30f41040609b8075058621cc4b382050ff903ee09b807501f6157c080413780ca01d42d98003026e22941d6855f10ca12ec293838b092a0f4415885c320050ac603285b300ea04dc45283ad0006157c25d8527071612541e8886509c2118c42183e10f0a1e648b681bd8b863c0209bc84300ea0b0c2b080fb026e28340788fd2826f01d42b0884301f6219403284631e0e45e478685c10cda3c2a07dc0750ac20b0c78280fb0b6a259a080c075058616cc0dc8f9d201e03ec9208a6b1d420bb481082d9128503ee4218f05063e3f42032c87310ca170c032884300ea0b0c780900310fa3f32032c075036e01947aa855f10dd01964348885108601d416182b10ac2220c4328967132a01944d683e90ffa0f644bd8409081a0e2a032c843110621fc42c80651276040407d889503020eac1d4835921da23fc0de88e281f701d416181b901f621c409b8117264a052c1868ee703da238a080c93b0b66267c32680ff02022814458884680cb000c32480648563210c03a85b3000606dc41184d3058221cc43284bd10b20ac443b893b12621a1420c893f125e1b1c228874c8663222c4218a03063e21d4198488b80ea06dc50f8f40910b210c03a82c31906326c651887d8abe2832434c86910e621bc43e8858910715142a58f0690fb21a4439886f01c621f40738f0690ff21644218075036e) (ReplayFast.packedGroup 6 0x2e6027887300fe019403a85b30b46126c24b80b901b607dc51d8b7d0296058445282390561052e001803900ea0b0c0038457156605160ad895b003e20b206dc04f093203662d7860e817301fc027849b0006125c01c8499037206dc0d083a3074a14fa03fc04f0b5e01fc95f92010172051424c860e80ff01fc05cc04f08de2e1203fc0d9009e01d416185b30006001c439807f01b62e644b3890b034e15f41b880b91ad635c40c78b7b0a8a14f43978d99114a05440a283ad1ad2120424d849912b61ddc416896b07e2030205cc07f00ea0b0c06d804f02fe02e206dc04f01b201d400181b7028a125c24a83d10f560fdc027807501b201fc0a2849b092e12540a584ab030621cc032831b062e036c48d88a7121e15940758738829701d400183d10f56052c4398d65078a230448d8085107d052e2e18a1e81b70c6c12f8d7080ff0364027814b02a205140c180750ffa013c303860b10e616cc00185af0936125c24a818110660f444c388b5131a1f5c4c487ab00fe0d9c2be80db14363bfc791806d046249720c1c06500ea06e49349360830301d42198003009e125c1e887ab09021ff4305825708c601940c0818305a6115c09284e10fd207a45704183915a25644a9908d034e0d9c2be86e10d0e15941f691b28303013c24b817315c10546239814480ff019403a85b3036e0c6c34386851daa0f144e084bb229e01fc4a0414b8372013c30380750c16295443982c30006001c2d781b71732259c4b7896b0afa0dcc0a5818108661594246815102fe20b4036911f0d021f944b687a70d96110c0268522830301d41618181009d052e03a82c3009e001c0018b99029606064ae84950289052e03a82c3009e05fc0a5882c82ff126c0a2414b80ea0b0c0dc8a55009e181c4b5815110e6259c2b284330c1625bc1b9857d20ea03642d9814b071e229425d8a3b075a256c3e8806d07da1a0478e896d0aea19b4253415180ea176c2f086cb12d9052e03a82c310e6259c0db89ce828b0e2c23f852d0a6e0f9a09dc5c30f5503fe03a80070b5e157498740d981de019203fc2ab1b81013e027807f01fe019403a80d902760c6418e8ff31b0e119c3ee8aed028904ee06c8075009e157c03f80ff00ca16cc0a5838f07320e2c0a8831b1ae204ec7914151809e01fc07f80751aca3be409dc4670ffa0f9488a840305e641d409d414b80fe019403a8330828b2f4c1c540d980ea013c2af807f132a036408ac3930789036603a804f0abe04544ca807f01fe01942d981b9097612f41c7838b028a3bfc6b88ef104be24443ed80ff00ea013c2af83990b6612f403f86690af603642848456828b01d400180070d0e1a144cd89990cd2453c41782a1126104564ca804f00fe03fc032831902a20f141cc88b6809f16bc003843101fe013c0a5408980ca01d416185b3037219ac09284570112253c12c834711790226032807509d213c442483191ff1013e2d78007086210b403f80ff00ea06e40db85a30892127c2508447093a1574127854307ca1ff42778a5520ea480430681830af60e1426584df217614240d48a8d009e1ae203fc0ff00ea0b0c00385af036e257c08a842d086201fc485814502961124223808903b1052e03a85b309ee1572044c22507d2001c2d7842d036e11242508447093a02240d44145836e2bec29687b508921284127882d11e60226044817e80ff16bc0038115086210b403a82c312be03fc0dc81b714aa2afc47981450c1a01fc24f8afa828b001c03a82c3000648045cc85b3036e0e142ae8341071e20b42ce87b5010e05fa03fc0750586258c0038003022a48045cc81a7036e06e452a8abf11e601942d9896f02961b841b989430cd6049408986510dae062c7448e791026089c164807e822b01d42af80ff031204540a2852d15b20e2a0a2c0750385045607f81890a5a01d4161896712be001c00181151732161c4b7876706e641d40a589430302204439b81450271060603a82c312ce01942d981b90daa42ac340864f05aa25b477484a70975051608181b914aa0dcc03a82c3031a05140c04189822a16cc25e8189024a06740a58766833b06742d984bd022a06243308124833b03fc08a85b3097a06240928303037228dc17483810ecd04560ce8075058621cc4b380ff07320f1495f896f12be16cc08b811507d2258c335894302a61944282841920d641ba282cd6f08ce3c8220cca0d0a92419a1ccc5b3033a045c25e40ff8b5e03fc0fb8613037216bc0508a5683ef01d495f811f0cd204720a5c1b90b5e295483a87730c1903fe07f80750586000c003839903ee056c0a5855f12cd052e0038075058606740018b9912be052c485808b0832361c6b2854b1b05106603a82c312be001c0ce80031732052c485808b0b6614ec25e85050a8e250c0838419141a356a2a3c0750b6612f42d789728a0b257c485808b00ea16bc6b1810712e6250a0a5c53b000e01d4161819d00062e640dc8a5509f6250c083814b083301940dc8e6304b2354c2338a6b1cc1052e0a581818302221a13cc0751d22396c2a58e9a83ef0e640ce80ff00ca01d40fb853b08ae09e427d80d926c20b4c4a488ad02a23be46b28eff08ce1a1c3fe895914d615ea06cc5b30a7612f425d852700ca01d40dc831906363c8c6b88ef105a625244568419010e251c06c882a89f7))) (q (q (ReplayFast.packedGroup 6 0xdc08387bf004201d42978a3f0f6204542ae84ad11c621c400e883e820f0084032807515723214640407f8066013c139802100ca01d40db807f020e0e2c3ed8bd30dbe1ff433085cb0cda197c09b82a1148d041e03f8033009e09cc2e380fb80ea16bc30680df8ce21b7a03fc3050066013c139826b004201d400180070b5e06dc19d807f0136037c1c5862715c23ea424e87ab167a148c2dd881481bf00cc0278273037214ac338853905d2077a03fc033009e09cc0dc80070156036c1c581ab00fd036e2528ae080ff00cc05f802100ca14ac3388539146e08e422b40338b5e00cc3088065004201fc02780750b66036c43988a50976149c51440db88f6013a05fc02100ca4d8418c8182817314e4044c671022101fe07981148067171c010804f00ea06e40038333006602c423d847d0c06037c3fe838b0a5614e4044811f0ce20bb2019c04f0666008403a80030b5e0e2c29885390a6a00f487787ab0066184c04e87bf0b862aba019c52b00ea08ec5224021809e01d4161800700fe02e40108333071600cc4b5860301621c9c281823a806701d416185b301f6013c0108333071614c428c89431216019400180070b5e185413e861108f621cc4b384bb05620b4c0eb88d7017e20b404e8299173215f41828032817f01d416180fb1286019402780210b5e1854308847b0b6601fc05c8333071614c443984bb05620b4c4b386e512c21b743278007016606b424993750a36140c4b1402180ca01d416180fb1286013c135807f01721b7406d830506760cd405f860512d61b940848107013620b40d68083021e235c17a8775059e4d8411d838b0b5e06dc96a80c10fca1f9c010871303e6256c898849d009a08bc29181d8821f119487640bf80ea0b0c0278109013620b403f80b901b608ec1c581070c16257c4b1857f0c0a25ac24380830f5e02fc031810e821301d416180b90c16257c06d89630afe03ec4a1804f0106000c0038b9906da044c0c887350f5e018c4ad853516520e2a06dc0b90cbe01fa05cc075058603ec4a1807f0c9e013c2d98003000e16bc4b7866b0dc2036c1b78305121609ac139833b066a02e404d819f014e20b40ad895f0c1a42b42e388d702ea0bdc40982850ef102e607d85b300fe19ac295804f000e16bc05c4107809e01d41618605013625ac144882c81f701fc03a82c301f619844b740fb858e01fc33186cf009e01d42d980070b5e03ec25e84b90abe14c4238842d01ff0e2c24f860c81f7013c8c080750586258c06d86cf0372001c2d7855d12ce098c0a98ee903ba1d043b080fb071611dc27186ef12be128c1ec895a81f701fc0328075058614c43378961095a15cc15140db80fe013c12b833304a901fe03a82c300fe036c07d894281b701d4161807f148a16bc06d890b0c1e03fc0eb85c711ad03fe03a807f148a16bc06d8613009e11ec19980df0561036e03f80db01f70c143e040db80ea0b0c03f804f014e257c04d8a4512de020c0038943168a036c1c5928112b614ac4b186d7241a018a06dc075058601fc522896f06de013c053895f013620b424481ad0b0a16bc30686e10106001c251849f12b610b44ae887312ce159424186b50a4a258c08b886080ff01d4161807f12de15ec03a82c300fe25bc00380031732013c03281b9121602c4054832908f6180c1c58873256a1b7c4b5851912ce250c1d183a504fa15f4019856f020e0d1c2968860806701d4161894312160dc4027808300ca000c00381b703221ccc39a871b0ebe099416481d711ae00cc87889c902b501fe03a82c3009e06e403f80db12860bb407d832907162e3c2c540fb80ea0b0c0dc807f01b6250c1be830505d1036e003807505861b3c02785af0ca2258c29580b989c60e2a03fc00700ea0b0c0018b9906e61624027808300ca42ac408873701d60d7a027c07f009e081405c407f81b602e403f804f00ca01d416185b3000607d407f80fb09723ebc0df83d102962574084895b078603bc72f414b81b6115c0758064822b019403a884906320c747fd41098006001c084815a81ff02e407f838b0ce20452097c5310cde13044b0411580ea157408a807f03ea036c03282c303720bb408d845712ce250c4b1825905520a1c16a85491da5046e54c81eb10d904569a280b881b701fc427804f0236013c03f8115023a06841d283a3075a036c00181b721e204bc01c4115809e0eb405c807f00062e3c24d849901fe00e428485cd060243b41d28a6c81b702e403f804f037241d423780a103420e2c08f811d0a060ba205cc07f0172480406d8151023d036e027887300fe036c24b8003093600e405c81b703721ee43df817f2402019427d814b022a138411c417f80ea0b0c0dc9361193231fc5068c9482a341d40dc80a1023a198c1744115809e02e406d8473092e126c12b887300fe118c0328075058613ec0a582d3128645943fe40db971e013c2c7847e817301fc02780b9022a0ac406d884f08f211fa08ac04f00ea16cc4528b1508fd036e05c804f10e6019403a82c3022a0b4c0bf8151075a11fc1c584f906c6036a0a8c0750586013c05c811500ca0b4c0bf88730b6606e44528393078a05444a9417f8372250c0a8c15105d904264b181091731054623f810b0b1d045643980750586115c485896704f2097c6ad8d530a96358a06dc11512a5) (ReplayFast.packedGroup 6 0x61403d859b0279013e1828a610a720e2c24a84990b5e06dc2fd804f0bca092a027c5af0a7201741c58499092a17ec112810b0bb6008400f8117000e04540b6853b0936120408c800310ba0c14231804d027a006c0428831106e210441988290ca6148409c83c1009e095c32d8fcc810b06b4042860b02820a2430d9133018505064d189bf12fa23144c486e10b121e92042c32302722314042891e822b14e402e838b0932007c08b802100ea16bc1a7815d0656296c1bd860e80bb14e41c5801f140a14e4182802100ea16cc00181b9000e06dc24c849509360f4401d811500ba45641c6910b220e061408883a1069e040c02989f90c9a19b426c82e9097a055c0924053905223b4029892e820701d40db8cff1a42274466b82ab1255017608a8003140a126c01d84950932120400f801b0206008409f80750b5e176c19e85fb02160d748cb86c902f601343368361032a28dc092838100ba04e44d789bf12fa231448f88410a3a1b842c08085090a1c4209cc39b0c361f9438987a7018620c441b87c9106504560018a05093600ec24a8499000e16bc0db8079022a0cf42fd835b0ffd045600f8003000e125424d807907a212640108075037216bc0db824f00aa044c36583a106a205940b58193160e29543074113836e093c088871c8127061c0c980931981042e24a849900ea16bc19e864526d50366464816c813f0e941d5832a813b27ec1d2832a80cb01d41a5832a803f28c400f404f887e0f043d1401f803e14e400f804f00ca0e8c001838b175242ea032c539026a137c1c5404f803e2e1400f830d0b4604e200fc01f0936027c027837b0215013e04f804f003e126c04e838b00ca2c940834065809e06e41828065036e007c14c8219013a000c3fd8106813f06e41828065036e007c14c8219093602741c581150ce20bb404f811301b1041e0dc867105da046c00181b70a6219d487782c10281036614c81b9034642bc13a8106813f06e417683a1022a007c24d838b060a01940db809d009e000c2e385310cea43bc15e80d9013e2cec08d814186861304564899d129a19444d44115803e126c1c581b9060a01940db82990432027402783e7004201d400180070c161a5c0b68165243a0f4408583a1070219c408d81130a6219d48ae82bd09821eec1a1899d129a0a9c564410b80ea095436f401f860a0274032802100ea000c003803900fe43b41d283ab0656007c12a833308de068c320401f860a0194001803921da0e9403a83ab065606e4350829b04ee289c03f809d009e1b7c0858171003d042e0018039000e045405f810b028a000c01c80bf02ea0a8419b81410b06086c9b08fd31fb22e2c746414193022ba44bc411582ea24244a2885f128620ac4aa849105f60d9419b90a6803f000c01c8929125a216c414801f017d044e01080750006001c3fd847b0c81027604e8065009e01d400180070b5e0c142e382ad092a126c01c90ed144e0eac2fd807b021f1b2c06fc111194e03ac63b409d809e16cc25e80210aa601940f483e700ea000c0dc80070b5e06dc00d807f060a171c15690ed144e125424d874b074a0eac35085fb00f61b2c088809d0cda0af4199810f022a044c6af8ebf1d723a1419c8e94813b01d42d786df0c1d0196032809d01be013c0a08305055a05641be8328828302740dc80df02960082032c09d00ca06e406f8021028244640a5c197060a0b9a0a0c0df00ea11ec2ac409d809e037c0a0809d0236027c24d8083000600f41f381b904aa052c08482ad00460aa414382a701e63aa2011c8e110da008c4bc414b823606e46398c6d087206e46368c6f004204fc05f8c7b11aa24244a788ad09da0bf412e87170a3d0506001803d009e1efc2e684990b6606dc301815081bf037c30385cc81bf000c01e80df0f7e013c03a81b9000e173424c814b02a6046c6388c6f18fa31b4623831b0872097c371814105ee243441286b318f6149424882850d7a19b463c41538b6606dc50a8151871619ac33a80bf058220720a5c5cd093206e412a82ec822b16cc3358a150235037e03a85af0936202c06e915b074a0e2c06f860e809f2e3c567842b009d044e40484e511d904462d785fb082a4d92087cd2101d6338a027c325009e000c01080750372001c0db852b0716125424d80390f720a0403d830521e20e941d581a3065648ca083c021000e05941c481068217243442b801f10490426553885e817f06e421e80bf1925041e0be833a817f06e421e8ac118d90196032837502b101fe0dc81b7051a0c1410c406580ea0e8c1d4832a809f14ac51440338b864002010c075000606e4032804f004202fc019825700fe118c04f810f08ae0b4c088810909c245943fe85a708ea042c29682ed007220ac4a2885f003e041a084c111017e0194010810f08ae0b4c027803300fe027c053846304ae01d42d983e70ffa45942748115114a12e4238853302121fcc08d4111817e0194010810f08ae0b4c019804f00fe118c12b807507d6423423e87fc821f00cc027807f014e118c12b80bf004201d408783eb075a049408f82c70a6e42342d387fc821f013c019807f013e118c0878257017e008403a800314a61ff408884e10fd207a40f6803b020d0446027803300fe027c0538007023e14e40f8410f8042019403a81b71e9e0acc50d41098006)) (q (ReplayFast.packedGroup 6 0x3044188835003a20ea010c0030046104400d8481003e25f44cb89af003b018c3c6806a800f008c24f800300ba007c0dc85af000e008c24f8064800f49bc13a40038046189c00f85af0c2201fc01180db00a6001c001801f0b5e184401a802316761efc24e809e800706e400f85af0c1a18441c280070d2a295401a8023004201d400185cd093a442c2fd810e800f008c00f80070b5e00742f5842c803b026c00f80070046050c03a85af0c2218342bd8385000606dc05887bf093a19b47d4830506762cf4202824f0d8e0074088864b00aa20241aa89f9125d02c601185cd093a008c0a18075003e16bc308860d0af60e1401a8003000e06dc336830506762cf4202824f0d8e037a04dc0230286020c00f85af0c22239440f80c1103e239401185af036e1efc24e88db0a9a007404d85db0a9e148a04dc003000e06dc3d640858046007c32b4053826a00d60118627006a007c03a85af0c1a18442bd80530cbe048a00ec85310420074466405380ea2df201ac023003e000c2d78053010a04c401a849d093e128401d860d0c220e14265403580a6021404a80070046026c5948035013f007c0108075000606e400385af0c1a184452a838506561a540b2910b0309026e00f80230bbe12a2042c085012b189c0114085810a007c2d7860d00ea070c308408580a6008c2d181b080a7008c2d18053010a0ebc09e408988ce4252042c01f004206540c98023037209d456c4053804206540c9805280bb008c06a8003042a2ef2029c01f0046008403a8003037216bc1c882290c22295413a8695051a137c24e840b221617ec0c286cb00aa044a027c1330715008e5c2804f003e008400181b90b5e06dc18280fd00ba008c2e380530432172c96d8085151227ec1c585f90a5614c433a80950ce225c40818ba108c215ac08889f90e6241c2042c05d0046171c2798065803e13ba029c075013d008e02e80fd009e007c0038b2f071614ac298805300ca02c4338802280cb014c001803d004201d41bb8a5b00ca05740424053800600f4010807502aa058c4f0808480470e2c295805d060a15ac09185310206000c597803d003e0f940dc8b250236014c3df802302120374154828f087205c4376405d813601741c58021000e05b400f8075000616bc29a803d0ce2171c522860c80bb0e2c0108007013605b40b580fd009e16cc29584bd01120c140db937b000614d429890ef003e0f9429580750b6606e40db864d0ce229141768b5901720a54454813700ba0fbc1169008817306e4176800321de007c1f2893310b61cc49ab8127098102262958021000e05b4182808881370c145c780bf071602e401080bf02ae0e2c07e804f013502162d981b9036e19342b880d3010a37e40f68de48137007c03a85af0136184c3388a448137000c2988535060a007c0dc81b71676026c2bb803904321efc06986750581034e2d9864d0ae2318a05fcb8f023e0c1405f8159023603f403a838b0a6a14c4081810b0dbe041a05fc021003e02fc3528385171e047c1c585350a62040c08340bf874a2e3c08f801f000616bc05f8381070a0e2c08d85350c22171c874803d01a60402085c0030a6a14c487780750cde04bc7688e9706363a9a05fc3a5171e047c00f85af017e0df430685c70b66000c335811b0b8a43a401e87bf00a503f630b81b7000603f42df85c11bb62cbc87740fd8c76013c0db82c10c2e03f44d3863f126503f631d8617020606dc16084c7098a0abc07e81038b662e3c25c40fd8716007c00185350a560f948779357206903ee0739026818703cc4ff40bf803e1d9a04ec5c32011024e1d08184810b06dc160801f07d2234c55b829480bb007c0dc81b7026e4d5c54e87650c8e1682029c01f07ca02fc09b8c72809f1fb400f802100ea16cc00385af0d921b1c1d0835d06a205ac1c5852b0a6212e42ac842d0bde03ea00fc02100ea06e400f83051462013c02e8053071614ac0428971023e048c36486c714aa1f043308a8280a70274518804f0006014c0db805d06ae0c1403a81b90b5e126424a849b012617ec01c80550d8e1b2c32283ab0ae208643df8c34813b28c4027800300ba01d42f8835b0d9202141c5849b007203f2042c01f037214ac337867880bb28c40278305003e017404e833d01090276518804f060a007c0db824f010a024e0298003000e1254515405d81260cf402e40939462013c182801f010b0e2c2958089023d01760298a31009e0c1400f8463004201d400181b90932125424d910b00720154088932f13a234546848579012643b408f811d074a198c536405380ba28c4027800300a614ac1c5849b007212642b6405d9462013c00180530a560e2c24d8039092a1264003818501fa01ea029ca31009e0c1400f8021000e16bc08f812302ae1f04029930f04a9014e1828a31009e007c010811f02461f04330897107ce11fc24c86ee809f14e400f802100ea000c00385af00ba045c1c58499092a126c027807902ca014c19e85fb06a20272029c007003e017408b8021009e059c0b285390716125424d8a09073e015400180070716125424d807909322174089404f8a7201741c5849b092a126400f8117004216cc00180070b5e04540b6804f02fa0d641ae83550222057c2fd864d020627e4029404f8a720e2c24d8495060a000c00381b7009e) (q (ReplayFast.packedGroup 6 0x19240e2412f825e406a158c17300b90abe24a847e855b16ec6c74289802218e42c98acd10450a0e2e18d42850306bc25c42779c6638d408c8e3084cf170470542298b8636ba113c5d50db20f242cb41f58b823aca0efc5bd01fa3ac20ecc0fd2039075e0718e1083634c8480041a18b72363a0c1c60f02b2184a0bfc5b9202505be2de901c825f039c709411b8b7a046a093c5c120c9046e2e0906c813f18d404f40d58b82412a04bc12701aa04bc13b809702de046c2068b1c825f025c0b780d50bb206c408dcf6304ce3b7c8f4885081ab05bc04b80d5025e0eec1338edf0aae05040758e7481ab05bc04b82671dbe3f94231804b0aae04bc06a8d7904be046c7c282d505121faa0a3c5bf1ec504be04b816f1ead035604b816f1e91025e0b780d5012e155c8df91e9089a3f941ff8264812f170c06a85571fca46fc1ff8097025e05bc1dd81410b7a03ac3b140d5812e2cc40fa816f01aa04be04b876f012e2cc40fa816f1e0d025e097809702de07d40978147237e47a42268264828f170c2ec81b11e2104be0b785c3025e3f948df855707fe051c6c9844b0341051e0b785c3025e155c7f291bf07fe051c694844b0915051e0b785c3025e051c2ab8fe5237e0ffc02583bb02fe112c0f585bd02f632d20bfc1bd0451051e2ab8fe5237e0ffc7ef844b044d04be3a3816f03ea170c0bf81830bb20eec6778d6d045e04bc79482d5028d060e78386390aa212f425d859f0a4e000478081d7085105fe0fa85c302de060c06a81610c72154425e859f02fe3bd20c1c1f51de505fe27e81de82df0a0c3b78281030605fc14191bf089a3f9423181d91e8635dc7a8825f02de046c7b4428183060b340bf8283030646fc22681d905023d820ecc0f302fe0a0c0c191e90f85060e0bf82830ede46fc22691e90776044c2e181d901e6362464f8183200d01c6083807102790a9e2e181d8853f170c7ee417f82fe03cc142429b9afa35da142c0e71bb105fe141828502fd0a3e2de8fe8850b155c02489d9032609e607980e701da36b20dec5d907761a320bfc0e701e605fc2ec81bd05063f948df85570096118c22582790c520a6c1024283850a036a0dec0e701e605fc14781bd0506046c2ab804b1fca118c14dc25f13b2386c0c390b7184d0a3e0798a06837b03cc14281bc8507170c6c4417f81e60a1c0bf82830ed2422a141d1bf08960a3c0d4417f8e560a1c142817f0506000459342838bb20a0c217828f96022cda141c5d905060e2c28083fb07c610841e68af30a66212a143c0f3050d0a260c389d8850f170c8c642858956099a140cb010b4909f62dc8f5a84f318d4085426783ea4caa132c5c304cd07d60fa80450b3e07d413280f101c6170c06e8e2284ef01142ec84710b3a10b2133c5bd208509960fa80f10b8617640d88097239509762e182598b7a401a12ac5c32009093e2e182288477170c2de904c847316ec70b41f583ea03c4024859f032108b62de8e088453170482242278b7a3fd20fac1f5043703bc0718d40840b16f46c741f583ea081410d80ef01c6333a10dc1eb01de038c62b80e301de1c9422582198b7a385a102c5c301de07de0718e0e83eb03bc0718dfe83e717047fb41d7888a075a0f5c1ed101d077e00087cc83b316f47f041d78e9a4a9a0e1c5c11fc506fe07e8ca6831303c40c441b981fa385a0dbc5c30b8236520d8c015089a48ec54f83a707a106b62e085bd20bd06ae2c681c4834f170c0d341a98b7a404a0d3c5bd206d06862de8d9c81d303bc07180e91b59067e2e1903a833b170c2e09038832303bc0c4418f8b82409a0c5c5bd204906260718e14830707b43e9418181e63baa0bfc0e71b8d05ee008800a817f02fc770417581e603520b8c40907e505a631085f882c303ac0a88da482bf099c8eb415d81ca37120adc0fd1e110566313847e80471424011415381be10241f98ad282a303840728e5c8007000c283414b800644720a2c0030be5050e0018aa48283000c477413d80062c8a09cc0030acd04de00181688253000c094405f8006017a09ac003225504be00190ca824f000c929411b800649b208cc00309ad045e001907e822b000c9454113800645ca088c0030bcd043e001829e8217000c85c410980061952083c0032225040600187f081bb000c3ac400b8006002a04ac09501b7039c0798dc2812b02e404a80dd01b60edc319810082070394627410181fa16f42668dcc81fb000c91340df8abe0f2a06ec5c11b9e039478540db9e0e03560728dca81a7000c1db9226817f16e477140b99dae03946de40b180060edc8ba409f8006109a04ac095235e02547888ed900060ef42e085bd1e2a142c78940958b86025204dcaeb0af629ba04cd2b5150502563e293030b86000c76f83bd0c66489c3e7406588660192042c5bb1e1101fe3338a8280eb1bf4886406b80064aca032c2250ced018e2738baa80bb0e7496140558006477a029c0030772003c005800f04264b6c3ad86a9080e02645d14023800618dc1de82e500de008c3354035800616da011c55f0d3616da010cf0501ca372200fc00307764cb200ec7b30071001e2578c1c8007000c01180070006008c00f8095003a1044254401d803e02542d786110c1a0e1400184690045001e2088085003600d42d18481003e16bc24f84a1000e020c30681610042) (ReplayFast.packedGroup 6 0x17da1a2c6210b2d05a62e88fc30d7e0e5c0b442018d862d9a0d5c2710b3d02b60568525035606449a1824e835702b429282010092064453c81ab0a4a155c2e08e4501c63c9a100c1912686046a06dc4bf038a0d12056c0f10a4a036c05681910776166c8f4806b0b821672056c19101b6149499c80190b4a0e5402485d90aae150c2b585a1032e081c1008635076602b435545a5877617042cd806b0b3916862a1856b0b3f064c8d2459d8b863c522cdd34301a9036e07881910bb20eec9a7819101b601240bd92190ad60bfa2c9c2ef1fa5163e18d916a8b0b09c417fc58503260bfa2c2c1e7174e0dfc17fc0470d4a02a417f81e289ff13fc04a44a781e2370a0c8c585094e06422c2c33d094f129c98c858184f21612253c271040e4ab40348581094d16161a88ea301ca36d22c0c193008e01a42ac917d0b02059c0be85848b1b03140068c308b1703140068036894f2b9c253406980d24ce22c3ca7f0b9901a6024847b04e201a403944d589aa0f321a8c0e101d6385215cc2b90c9902b61a886f080d302b403481e28b0b2d1c195458382da44240b345818326011c49e917c885f174c217457f95be15f66ee80e51ea5129e2ac84a689df13bc8b3457b8b7e2f722bbc3bd0aed159627e85648adf154c40d450387de3232268c1330a0625c2230c187011d01c6038856e806314241728fbb006215221f1c633074b134457e434f87c61184736413d877a45f409e834f06560e8c1d282e106ee43c40f2457981d603bc72b45778092002a2b9c3bd02810eae1de83aa846b35d40728d3c846708cc11a40318062048a2b8c76d097915be1de8553028115b629c8f5488e3154c05ccab5017101c61de855300e2108489c84fd08e115ae7f280a70a85159e09281330a19150e025855713b10b3616685428acb0e2c59483cd0aa3128454391828a9f14ec037c50900dd15365698f7a8a930b942848b188a8f1e2c3cf83da8a8739d40708de08a7f42d4048453d9efe1b8c7be453981ca377a29ac705211e1e143cb83da8a6703cc7a44531834a14be2258a5f24ea000421541a589e6112c08281a507162b3420683cc8a4f0c6c89345258a420a161428f568a4303940798de08a3f03946ea451d9eb6146e2dc8f588a3303946f4450b81ca1232283c04b02f5141607280ef1b7914060728dd689f7154c35744f99f1616e47c744f78b723d32279c44b1542200c90444efa166460a276c6211c9513960599182894f011c8be84a689c703cc177445b81ca37d221cc45b0ced0bbe56f843905dd137e23e8d4889970464723443995be132c35380eb01ca10e46da44d781ca390a267c10919a9132e2e184ca899b2b7c1b344c78c86014c26684c7231a170c14244c795be131c80244cd8c8603cc02984cd15be03942e18de0899b03cc265cadf23ed131e2e18f568927124c80144c58b7e170c7bd41f783ee3c02261c7c31ea113062e18f30895b16ec7cc44ab81de0082254c2250d75082e10586ba894f0bac0cb816c87ff0ffc7e644a5940e3d02251c5bf0b863d32125c5f706b6092a236c2a713a50fde1fb85bf26450f961c5846d093a0f9224fd01f08ca407224cc5bf1d81124e2df901e892316e480e42ab855637ca247c5b91f5912366f285b91bc5122e83d912c890f3534242c5b91a95120e2dc8e2488d34bfc23444819c4a16e471344798b762bba23ac621091d11ce0e8920503a511a680485b9200d119631980fc88c303846ec423b8476186222bc62f1bb511263759096888f0b3c6ba444581c602520fac4450b8607d2222ce770b7e39ba14dc09d108906de0db829a81ab1cec22280d51ec911162df85c31f1103a60748dc288873a9c0708e1887f70fec746443f9f3210f60728dee88732c0451d442d802e2c9a215c4cf0f990d161df8344820b112c08244298aa61f820a8c0e302a1109e07880da8843154c402441b877a206220cc3bd0295105614686ac8817126c5b244099e763cca1e0c3d907810fc61f88e8a880f27c479844059f3216ec7d044039f223daa1ffc5bf1fad0fee0708dfe87ef3f8c2dc8fe087e739ec0708dea87e303846fe43ed8b863eb21f4cf6b0b763e321f3c0ef01290f8e07580e51b4d0f6607580e51b510f2e74e80e11c1d0f2607e825c878b28ec35343c19cfa03846f643ad8b82348a1d5c55502810ea65948002874f011c0bd439d89a608aa1cdc5bb20050e66079824e872716f444d4391a31a40121a2cb57068a130c813438981ca0e221c7c0dd02810e262e08e3c86e70dc42e180e11d390dc62e18e0e86cb1d1c1b2436981d603946d5436586ca0a1c1db85c1022a030a1b3c0e518bd0d9614383b706ca170408a902686cb0edc2e085bd0373039c70c863103710d7e7e980e71bfd000e0c98002850f0a1c1af8363850e09521afc5c323ed0d761448e3a8323064404a43578f6e107a1a3c9df1a41070e2e181c286870054593434194de452433b433d81e2025219bc5bd1b6d0cd63a38e3886670394701433181ca3882194c0e51c010c9637f87148647170c700431d8b8232a218bc30503150bd62de82f4860b16f4394430386d2404217ec5bb1f990bde0768ea485eb170481642f381ce386a032c4670c42097c8fd87510f2e087c032841a813b170404e42cf8b8236420bdc3b702f50b260738866857b16f42e08ffc8567))))) (q (q (q (ReplayFast.packedGroup 6 0x15c01286cd00a103de6528cad0dd232aa06bc3511d45015e012808f0312015c27d85bd0836407202bc189011e009402881b7025d01460478316804b054c08d808f006606240c78187063a0b0423383d70b9e034c1018fbf0212170470c8fd71a4618848f181bd016a0cec06b80250002205c29a84b108c206ba012c0b5045e01440e080f901ee015c37b802480a32804509805111420d342fb90f702d5080e2e0844282a7063c0478152837b09a403f8202831f023c0c7808f0591061e04782f48237023c0c485c105ea407c16f8104811f16f4047811b030e106c0728d4a830f023c07280f31a91023e08d8033011e061c36685bd0b86039420d8e24830f046c04786330312061c19e841b0725061e2de84fb01ca106c71d408f8236062401981c3037a03cc2e180eb01ca388c23380551c92317c6da810919aa163c05a87510eae1e0c847879d07b6023c20f8fbf0002061c12741bd8386046c0c480e501e606f42de85c31c4603cc072863b1c7203cc072813f00960864724831b1c861fbc53c853b19aa08bc2c780b50eae1d5437f87f700ae1f8c34541bd81e6039408d81bd1c71070e07280f31c0d06de0259209089611bc1c5840d09a9046e08d85c101ca353208dc189053200cc08d85c10b7a170c0db81c301ca389c2338e531c960c6c0848cd9065a13b421985cf0cee476c12541c38b7a170407286651c9506de2e0815e827b36ec0a18db682370e240c4811b068a06dc2a9813d0ef6035209ec1c30da217042e180d5196234b409e85d3045e1d5c192923c868b046c1cc413da09e163c696411b8312046c36881050279046e0c480f3068a041408d43458096155c53c811a843303940798c5e8313025410d834507ce00cc0c4821906e2038c3668e1284330f9c1a2818901c608642de85c306e50866279821886e7106c803418987ce06221b8c0e306e10d161f380e310cd0cf61dd83378bae00d2197c5d7083105d60778174820703bc081416181de0582177c4191b9d00ce01982ef0af90c1603f81e685f32f4c21c42ef8066027a0d4c41b00b900ce177803305f212cc20d81a885ff16fc80a42f980660c0c177c2ef006617042de80e51c66106c71842ef806609b2138c6330ae21a3a0a3c44d0aa610843ec8a72820b1884082403389c60bbc27180330686170c04ecadf072100ce2e184e303f609c40198adf013a051c1a88ea316020f12127c53b01b10276127814501da16f417c90031a323a7412e809d0a8a08bc8f191db1f7e18842e7833b0d8a17dc219841d0e02464a17cc0e70d4e384c66782791c2e118c2a2822f065e196c12b809903cd0bbe56f828f96163632138c4e3051d093e263816f81ce315a0a2c0e71c3902063108522806700cc0408f53013f2b7c29240338102027c0198081013e16f480983b700d612ca04fc081013e05149a48204828b027c9a4808104ba027c9a48adf0102093c321814502de2c9c353801508c60c14652902516e6347a04fc081053609c4040809f05e909c6040829b010211d417a408189c602041384201841201749a041ad802a21e20d3c4db21d5049e2e882008103020407984e3034e199417c408181e6049c271824f01ca38b4040866504d902061db87470d6e0202093c4e3024e148407786d11db5049e271812701e617641dd84e301de06b4225852f237e3c6a16fc44b237d0a7e21b843519fd093e1278fcf049e0a3e56f835e835b1a340d6424f849e3d1456f853284e303cc3a38f6e849f09c414f83b70b82093c7f5427195be03cc2c9426d81ca09960798e2e849f01ac147424981d603946d841ab8b763462018c1ab049e02b4033803104920dca12ac5bb01fa3d62127c0ad00ce00c4124863701a60d3c2de85c10cda40b2124c1ab015a019c01880eb01ca050c19b4031806215dc0118031021d081e2e08db88357019c98c834e80cf02b43a3806682a7199417a40698b9e034c333860e80cf09c49568099040e019c9568271013206ac0348417015a09740a982f4840f06ac0348f591ebe3d042dd8f512432092467b809505be152c8b141ab87ce019e13892ad0132092403380d482bf0394705413d8b7a17040728e4a80cf02b41388207254a4ab40af8047021e0bfc0d580670b060e7c1ba8ae7027a0cea034c0ad00d21994034827101324ab209ec0ad077a045c0208633032604f40be816505020d2c4444165832605920a5c3bd029602720f9c5d3083106761de880723fe15540c983ab09fa0e3c5af4069833a01a42de83930492111471d419d80d215b20c8c0e51c4905a621288010715051e1779004824f4d0c0ce40ad84da02b47ab819104aa01540c740ad84da02b47a4884d1e92064402a81f2815b051c0c8826d015a04a41328345032102b60a3826d015a170c0c88127067a411c063904302d2093a093c191207a01540934147832209c413680ad028e1b640948a83072b19b406a41479eee06447c280c71f0205a47c18147067b09241f342998b82030a040d05b0102415a136c0ad032203cc1ca834502d20a6c19e8249a4320e9c2c2416984e2081c8af92ad032218c407e8169001209b40d580a9053209241da43978b7640021cac0f3060a1492136c271040e457c95685d10c6a09b42cb86d907290d161388344872b189438c83b30f9509262e88a830c424a9434885f90492) (ReplayFast.packedGroup 6 0x39462a406380c6007a080c0e31de5036e07280ef1b81018e2dd8063266a16fc20c8fd680c703942df8e0903e6382a00fc01f00c60d9c6524063803e009e079816e803f007c03183ef004e036c07285bf01c6347c06b812f204e1c7c7838437246e1df40808d8c81b702fc1f783d719aa385471c8db50b7603bc21b92371c86372c3be8d4908c62bac27786d90b4614340d94027847603940718f070b76009c06d9024847738542dd80ef1c86372c01384bf038a4a1a031c3ef003e018c13c80f301ce04bc2138ccf25d210dc2dd92370efa385c6a0810188c618848c184ef09420402031c0f301ce109c01385bb01b6385a013c3ef1fca46fc231843318661cf41e3401f846a018c11d8d1f194a0fbc12785bb204a007c80d8437246e1df46c68463008e299c06b81930ab2036200fcd1f194a16ec81285bf204e093c05f801f027e0fbc6068c090136118c23d8c331b1a009c3c5423b80c608d407280ef1b9608ec72485bf0b76030c721801f1c8e1b8c12e8d4880c703cc11a80e7199e387462b83ef01da4ba46d68063094e384c21b85bb01ea48dc3be8e170f3e350423186eb0682098627784a12305018e6678c5701e2018c6a085bb1c2e007c12ec47b0135096e213824b8496093e70a80e31e0d092e07280ef1b9508ee66a8c5f1c720fbc2dd843701d6390c91b877d1b6a3524231819314ce15640d2406387de03b45c98b97004e1e2c03185bf1c3604e470c423583860d7a0e7c1cf2556452c01b40af8c2600d43088a4513ba02ba01ac3bd0069018612f806084670894310927c841b1b7432c4205848e081496f4209863e152c84f42058b9e188437e420384be45ba100ca7f258507f611e81ce83ef09cc0cc80a883df090c106827483cf29bc220847e82a7151c3a286eb02a6113a0f1d0650b72418a0aec15d20250706248901e836f16e478441af8dd6151a0d2c04701b1068e65181eb1a39064683c858e831f0df4121418d83a6341c23982d102d5061e2eb83d482bb16e480a41538f1246d20a6c1d31a0e08940f486e6828b005c3fc410b823607da084c5a30aa104062e8930881ef07f4012408f82c2023a05fc0ed06a102b6025856e806300c4012406780ce0092048c0ad0049005600a8234811b065419d4027816a097c37c87090e8a1bac0138091011a47648da827f03de0db4119818c8173097c8964015802a148400a8284810328c49614061986602d429f4015802a15fa01ac63700690056040801500c2175c2828153069d020600a85d700c2042c3a386331eb6041428d401580c2009404080150c6e034c05c8f7901d639cc2dc85090a9902e631b80d30d9a142a00ac0b10172005407b80bf0d9a13e437190be802b02e47978f351e723cfc233831b012633d400a8879239102e628f80b1017203de29e8f46817301942804081804a018404080b91e8e02fe7a586cd09ed02e60408f311eaa119c7ac812119ee06b413e40819e623d540328f4080c301847a180810c66128a040c46d077a176c07e8f4a80c30094040839500c102060a180618e8e018404084c304761b8c1f4408193d601861de80610c7203f2030c5cf08320a6c20484030dc625d2022c47f013500ce2de85c11c9500a61588098804b00940148033008a4bd420d87c28067009401480bf006635d40228f510e8e01847aa8c8b08ce02e47a0810919ee02d45b98f5901a60c14040825708661c0a05fc025005201147a8832f1eb6146c2988045804a1492014c029004a08d2014c025028a02fc07b8045006603bc04a85190a26140418d80e50052493c08081431bbe119c14f85952125040607b924f063602fc0228033004a16ec08092a504124d0412b81a908ce424c3908cfe80531404072802908ce04062dd84c508363de2014c31b020216fc1e183dd0f021e143c386f50ea61fd43b0822304421a2412b826104b6078c0f381e9058e0a8c19f8c5100520bec15a83148203040420d8456820316fc26285030ef902062e78081060902fe01285d701ee02fc02285130096154c13880e5256d02fe01280452252175c07b84190af501160308044812710ec9304045808a00541db810107cd011602281450066009404980e51bbe375c23385cf01a637a418d8621060a095c0a6852281270114019802501ca14e42338dd71bc633245b98c50808b0edc0498015008a002a049c5d701ee024c05f81538096154c91e930f149a12dc1c540bf81ee00940a281a5065e03bc05f409381ee054c2eb804b0aa648f421487930126068a0a9c0250af105163a380f78a42009607b8145004a106c0c340f782a603dc1b14153828a00940ae83bd0836054a0c4c411165d061e9a08209258608040a9866125962baa0aec5c301ee05420a9c0fd26821974100415181e647da0a2c0f7028a09720a5c46721e5051607b85c30b7a064208dc0ef02b903de030802481d3474c68f40d784f2035a047c15101d101460258ad4804b0144047802501ee106c16740f7811e00941024051811e0a3c012c08f004a01442e7814b0b860094047839080af174c0a54051804a023c12e40258066023c0c4802500ae014436683b700aa173c08c803501ee046c70a80e11d463efc0848d1f1fa602d41178621037a478c19d86c50bee10cc0a4870100b1046e1db811900aa0bcc374814481f305bc65240518066)) (q (ReplayFast.packedGroup 6 0x7c1018069076e026c0a980450385026e003803500d2007c00282032022011622081430089023e80f901502a63642034c01f000a080c1db818700d2041c0db80e30b72385a034c3b70106070c134808f0016050c5028069014a026a034c6210b9e01a2134c3b70106043c0e14203a0020e44085900920060ef408385b91b12079e0329006800b007c00b900107220f2c0859009200616e4803800500ca3622051c6370a120a0201ac007003e0394077803504060edc05184c9020e02bc0b081e70b7238ea0f3c153090905862dc8e308147039407980a302c2079c6a881531c81079e0f38e391a8e050c12ec6e31c7d079e0a98d490286353c16a848b04ae079a0b0ce2f1a8a38dc37181431c6902be71e8d4d02a638ca051c3b701de0394079825d049605846e9800b0b9e050c6e882d50916095c502862100d301a405780a3023909761db8106849f041c6e7420381ca03cc08d8e2119a2387c7118e2b077a041c6a1825f017202d423385e2806b03ac07280f3000e007c00b811b1c4e388c6d784831c56173c01a8203000b0014502806301f907be5378a6703de0ebc13a41879c32041c0718f0a80e711ec130807280c7064c4b8811d096a01fc1be81a4800f001c56f801f00c604e6216839080c72b7c02ac0f301ca10b4711400780c6001c00b8879046a052c02a81388297005c1db83030386097c0a9812f01d20edc00b81c3016a061c07384270296385a0c3c24b204a052e02591870866061a09cc01710f20edc07980e504da092c72481071a921b8c0a98e47027238e2003c063003e07540a5810b049e401c1c883cb0da2001c801424f80c2053a0a5c063003e0754085814b200e0e441e58007065e400a003c3bd1f9a34641248007020d09267e687230f523622003c0010c6615cc0c9853b0502458c003831302ca4b748cb82b8829703cc07280eb029e38947158cd11c3e36bc71185270eae1bfc3ce814b1c4208ee2a9807100de080e6a186e31c51052e21d90f30296462423184e51a8506e60009265087643cc12b929d2311018e03181b9002e0edc43c82350606070c0418153025e014412d41c38386039c21381071a81070e12581071b1906e6031801f037e0e42030c0eb01ca03cc08d8e1f1b5e388c2aa83ab0da2201c0378d431c4213840308e2880c7007c031814f838603947008103802e21e2031c1bf00c501ae0838d4880c7007c13680f301ca388c12583b7002e041c6a4805102a638e200fc063003e01ac65080bf98ae2b7c0738ca480d7007c031806b01e61332035c0e518b5018e00f806300d602fc1dc85bf0b7606e456f90270ac6409205fce1101ce1d1c808406b80c601ac05f40f583260ee4200847d075101ae0798adf077203942dd8e430b7e01ac06140bf80c6007c3a3826c80c7007c03180bf199e346c56f80e71a3d02fe05f8adf01e62fc205fc0e519a5018e081801f077e018c05f820315be04bc21b814f1c2a387407a85bb0b7e1e5470b8e190df619b45e9809b087211f411291931a81053e56f812f086e0efc07385bb204a16fc813866d15be2f4c04d843908c611f4112814f1b19080e70885bf202a039c2dd9011202606fe1de8464817f02fc0798adf01ca39242dd8e43077216fc06181190996026c37184de817f09b407280ef049238dc6e385bb1c620efc0a18e3505aa1b8c2458d4504ae459c023819308ee02a498f843880c702fc0df8adf01ae018c073824b0b76080c812406395be035c70a8427160216ec0318e16837f384407390110b76404c2e9841905fd02fe0df80e515be02fc079824b1b6a16ec72182039602018a0dfc26d01ca38dc0758db101de371c2a9807100de35140d9c6e31c69040e00f823515be0ccc7e7406387ca16a2030c2d50405007e0308747003d018600f8061077a018c2dd85bf195218cc0df406381ca0ef42df85bb18c611946304061803e018403140ad81ca03bc6634063877a018c2dd85bf1a4211946914063877a03942dd8cd70b7e119466c406180c2007c1de85bb00c602b408185bf04b9040e2df823a815b03942dd83ef01de00840568dcc80c716ec08183ef00c2007c1de81b3049e16fc0708269086e48dc3be846300c618cc07e8ea51b1e041c8b3918304ae09ac05989dd0d3a4cbc14e4063877e018c2344269877a127a127ce13015a385a0d9c5bb07de0ef407280eb0b7e06cc21b92370efa118c127863304d209c607e8e4e84d30ef407e8db71a96064c8b3828104ae142424582d51c99093e2df80631c9506ce1de8e3d08ca38ea081c061003e0ef408187bd0b7e11947eb410387de16ec0728e051c1202b621b877d08c6018e0a1809a80c3018c030801f015a16fc2dd8ca903e6329a056c1030aa603940758c67189a01c40378c450dc63192030c063003e01840568ccf0b7e348c5b484170096154c5b58270815b039407780eb198e16fc2dd80ac80c3018c00f83bd0b7606cc03085bf049e09760718f0b0c66056a127ce1903e6385a10dc21b1acd01862dd804b0aa616fc12780e100c2175c13840618b7e4bfc75385d300e21f546c8846300c1093e70c8e170ba609c211dc3bd1c32119470b41b38b760ef42df80e501de03ac0568dcf08ca3732056c0ad0bae10647298db90dc601c46a640ad8aa606cc20c80ad1ca106ce2d585d3097a39342848db682df) (ReplayFast.packedGroup 6 0x820a6c0131c2604bc07183bd0042010c0898be682934b7c1628307057e0d2c1aa8041092603ac0a480ef0042059424c41499d5a059425540fb81ca03cc71c40c3803e071c047c069011e030c07981e28187023c034801f002603bc0888020811f0704034c069003e03ec04781c7015f039406180f30b7e388a047c0fb011e007c03480fb002605240a6815d164e0584057415d81ca03ea0a6c3b702a601820a4c01f002601a407d83b701060186079806081f701a400f80fb058a084c0a4414b808235520a4d2df058a0c1c15f801302922edc021825a82934b7c1628307057e0d2c1aa804101ae059412d40fb80d2052407d85b901ce4092047c0e5016501a63a3801f040a007c04780e50166039456f801301ba01a40a984868293385c2dc8e18811f023c23441459b12041c085408f95be057456f801f0026054c0a285b901ba023a0a2c0dd1b1d04f62638004803f007c002413981ca04ba094c0590009048623381208203004c0fe40458426163402240c79c1602fe2df8e00815b02b470f407380e6157413140b388f21202056c5bf1c6501d611285cf0c4201d204dc0fd1c4902061bb806b867608f41054007800a003c003803580be096a003c00301d2001402c800306060014003839101ae04bc21b806b01ce109c70d85bb036a385c01a8d4080d70e4409780d7049616ec8128065006a3632030c0e500a901160078213016e4cf495581cf22960c2460f4035816e08fc007821325564cf4087819325ba00d434f82bf06120472001c061008a0efc00180e5029e42f2030c00503920112029c00f00bd0116001804507ee014c2dd814e80a703947044051808e02a40c98c30808b000c02283290b7e000c0df815e808b000c11a4035808e003c10980b7267a47cc9558243032e48cc1938559220e059a001c00500a600d40018005001e0144022814d02e901660e4800f042602dc20792ab229600ea022c0510006001407980e50089014601a8003000a0144072805902ea03bc1db800f0042054c144839d1a7637342dc824e80b303bc6e34051800a003c001803501ca014407983a700b20e74057806102a616e41ae40619a8e04a41448d4f018e352a02cc3b7001e01540a9806080a338b41368129051238d40638e30806b000c002803501e60394077824b073a000c00281c9099100d6001800501e6039401a8045874e003c20b805100c20e7406d4035800e03940018005001e00d4022815304ba3902022c1b31c6d00d607280f300060edc002800f00aa0e7400f400780d60012001c00500a6001400180e501e64cf40078747003e01ac723806105661c1a001c003008a0ef4002800f01ca02b466e8107196e1b8c0358cda800701141de8005001e000c07280eb021600d470f8e2b1b5e041c710831b1a86097c37180890a9e38a2001c3bd000a003c07280ef0102000c0038dd300be39042dd80651c9d000e18d85bb01de039400280eb016e4cf411282a504421d543b082a305aa000c00f806b065e38fa001c0b7044a08843ab879d0dfe084c1de800f086e4d8c0a4908500b204f429d8463016601bc01d8dd11a9e1044001408181de03941de8e371b8e043c2dd8d450dc616fc13b4045808a0542035c66d003d0186125805f1c710116002800f01d603cc072824b04da36d42dd805f1c8638e410980b7003e19b403292ab056e4b0c02a8d4904864b740c9837525a2049200fc00f04264cf4955830b057d00160028045017e0014022801f004e1d1c652401f800a0114650801f193e005c1db8c571936009c65280e310f2320c0838c4b02a6328c08280da808b00140b78061000a007c0358045002e21e40a6801715be039407780eb18b631746278c4d02a60674622404595be0112030c00502de007c0028061002e0edc0358adf01ca03bc43c8c5b189e05140838c5d02a63112035c005043101860728c5880ab01ac125400781de03946e981071aa1001600f800515be04e40028adf003e0152002c007000a018404d801702020534040814b0469040600281010136018400280b102ff005c1db812f0606054c0e1409b80c20014003801f1c1e346404d900301ce4014368810a81373f3480081d50136362412481e68137042c1c8819d079501860028007003e011400b8061029a020407980e50136030a0a6c42b24e9020622585ed034d018600f8005008a018407980e5010204063a3823481030cd400b808102a61d1c6a440818e8e38ba030c01f000a011400b83b701e6041c3a3824a808b03940308e00800b001c00f8005028a02040828045046a37fc06d8100808b011400b814b01b6086c0a6835324a207a4373909b102a08dc4ed40db802e012c06d408183aa0e4468c83cb021601c43918d89016a11a402585530ba610c4231859903d202020a2c01f006a03bc07281050992007c01a801700bd036e2a9818d06a6441c0a2816a813716e4721406982c238ca022c017026900d607580e501e6046c7008e231c5608ec6d74005800e007c0028235077a00d47e68dff002e038c7798107008a431201ac3bd01ca036c7008e0b002e041c2dc80451c110016003801f006a00141018069011e026c0e0817f02a6068204dc007006a01a400f80050406026c022812e8137001c01a8069003e0014101809b014b38440a98d408137039c0038035000a))) (q (q (ReplayFast.packedGroup 6 0x40c31983bd01ba03946a185bb0e92352a06ec3bd020618cc6c485bb02e9036e58f8d4101c2355a06bcd4d01ca364206ac5530096040c53c814701b5034e69f80e51afd025e001809681970c647cb40c9897e071416540c796360092061d1951f7e0cec16e80c2811f0b7404740c39f7e07e40f240b9875601140ce40b1804a4c6403340a58026467430e8100813f43e42ba409d8b16025e1b2801480e7177431a8072811f0b84121408593c60242039c5dd03fe18c495e820080830314020819303e101a6001850080cb1b8c013406380c603bc0c040639dce03c47cf405f871a01ea02cc5bd07d90126001846c804f01242e1802680af132c7214027804e02740024027800a0d0c002864300b2015c024800515be039c074802703d6350202cc08300ae001456f83b90386109c06b800101e9015e0028adf00ae0d0c68f4057800a2b7c1eb80c30092001456f81ed101e0ff46c640498006027c002c0050b860124002800300ae0ef4319825480af000c292404980064bd4002402ba2d200ac2708743230500160018005002a012402c83910b7a015c8034059800a01246c48003002a400480185bd03cd012602c830300b2017c0018005002a01240d6839d1a3607ac650405f80b2000c00284b3002901660248003000a00542de805900be174c3f780630832096c074850703d603e2031c00300b2001400a85bd00be0d94082405f9c2e039c07190251e1213ec17a40598006001400a804900b2017c0318065025d018e36681ad073a068a02fc0050092016400180150b82019480f4059800600542de901d1c2e039c0a682f4809300146a0804901ce3632024c3b70092363c2328003088d012600180078b7a0052002c00500b20e44003813700920d942f4847b00e648240c585bd05ed001e06b80dd076e0d94003825a80b3000c0028524800f15640a04005800a0ef4003863300b2000c1e48f5080b30cbc0018ad309c221e40d68633077a016404a805f06ca037c07e83eb03ae0f7c3c0878501c61bec3a987991c26333c0dc8e1680bf000c5514059835a2b4c31980210a56145201ac0470c6600d2022c3bd022e01043198193050213f41c580c903e100d60c983a50716032c0f8401f871614540848800800f000c14d8007003e000c04b810505e9007e001847104c5001e1de8003000e0d9400f8035074e045c04a83ad045e1c9421985c12066082480f4035800e0d9400182f50b82386407080591d4d007e1de80fd003d001e05880031bb2011407080351cda001c02cca0500c61112022c0031bb20e9c2224035877a03f40034021874e011c2b98193050212bc2b24005877a0084002811904b2000c7a840058c6e0ef407e8005004318dc069866d003f0bd4003c0030a39001606a8003800e14440038005001e00d400f800303e6001a001c003004208e4002802100060164707402181ca001c002800f0252008402f80e301090086002800f011e001e0038021048e007c57292de800f04f400180450042007c6ff85cf0832001a010c045004201a4710804500424a62034c0450042384c00f810301f500860228069014a04440a28e311c12031c00f86330e8e00847278d4b02b602e2088c13900d2011409a8139008a044409c8069008a048409c80a500d201140a485bb1c0105262dd83bd003e045400f8633077a38ac18d91b11a8611240b0414595be031a09cc0a500262c9c0528069008a04e41328013077e0edc00f806102a6053a09cc01f014a004c43c413595be04862dd80f31c4504462dd8e1e818f03cc72140a5800601a60228e171416005c5938045026a38546ff8017076e029407881071b850116034813d008901a60228adf00d101160638045028a04e2063c0e5008a04e4022901d0736031c090404581ca01140908303003e0ef4319811101fa404a088c01f002621e41cb40458242052408880b7048e05743de80b7048e004c02280e7204a363421a815e808b004c00f91f30089057605b82470f7a007c0108633077a02dc112816f236a056e375816082230524090811101ce007c2dd902525be091c57241118292048400f83bd0c66044464d83ef004236043c780fd1fa9044600f8633077a052409080e3004203f400f8633077a004c0ae83ef055a1e3c088815a82bb07546258ca709ea10d40ae417581fa363a0b7c11304350526090814902dd011605b823d048e010402280c503ed05be1c880130222042a0a4c1210292031e00980c682c3119c3c5879f06ae43820aec46702b905260bf8234824304840a480e5060505260a28129024203940d8412181ca04847e881292006007c00383bd0c6616ec0ec412181ca039c09081450291057e233825f02bb0ce43c48452828b06fc00f412181ca039c0948005001e05740718121204a3f544ef8f09021e363c233833904be07a42548452824304a40ae80050242001c11a4121801e051409082fc828b0ef42dd814482bb06ac690414da04a1b346c74149800e3f4a09ac017018f21e400f40c3a022131c652401f803e1444002800f026a4cf410980b7255618f4129408f80be042a010c3bd2361007e00f8021018e039400f802107fd007e010801f038e42f4072801f038e00848624069a21e096a010c01f002601a4061808f25be0b1412389c3060e0afc1aa8149029a084c5f380ef0086) (ReplayFast.packedGroup 6 0x181406089b0811b0dbc85682d7080d022e00e8063211209cc13585ad025a04cc098833b0e1e03fc031801d211204b40988133001203140558a6923062914386838b04e609ac19d86c10e1e0ef41db85b1077612742ad84d9269a2b7420a864c80fb0e042b3808a80c7003403180cf042a062401d406380c600741de80850b5a01f4308838504e901f603e8627009e01f41de83b9011a048c0318a4500fa022c1de808505d24a7c086809c811b018c03e808b077a021408e811f05d219a410b809c81170e1c1c0811c806f00e42e48036810f0ef4042800d070a09d4067886280fb018c02083bd010a034c00e83b90a2e0aa450a8993117e022c0438919107a0e14067827480c701041de8085003a16b4309860d14aa0a448d1827506ee0e8c1de808501a600541dc83bb0576018c28b82a9132625444b28939054204d42338f9a80c70e0c1de83b90ace028200ec041077a021400e806280db3ba44b487ab0196130202fc3b900120eec006847f09361254596401d87720eec082801d00da01041de80850b620ee4004804d0036017c04180a9234e065c08882e701e20ef41dc8517055220f44a8827b01760dac3ae870a80bf01b41de80090776017c03e837b0db6083203ec3b9077616b403cc1590c1d017e1dc83bb15c6003402f8a2500ef00ec186803880bf0ee41dd8ae30b5a003402f824108aa01f202fc3b9077611fc004800d092a125c028c05f007500761dc800907760034053812700ee05b40b5817d00a22b8c23f92cb092a00ec01c801d00f60c34149808c80a3029c004807702d605f4036816d024e209c02083bd010a0edc006804d010611dc0cb838b201a2454165807900f6044419d829300a101e61db85b1077611642ed921f1242143c3129305067501de093813f00da0ef41db80090776003402680c908ee02a42ac81570cfe220403b807908b2176c2fa817912490326093806d00820ef404283b7077200241dd800d15c643dc965803b09b2156402f80c91229049e1dc83bb0209029e1dc83bb020a01b40068127077200242d683bb01522b8c053817d027601ec09e860f06f6289401d8039061a0fe209ec0091822180c541824c82770ee41dd800901520aba053c009014e059a093c13f077200242d683bb009a102c1bc816302aa209c03b8079123a22041a684950ad20cac23f8083024e183c490869324ae0d244924127876e16c42d683bb0c06143c35140a78772002403c80a921ed01b61de8085001a01b41dc800907760e0c20580a70d2a28bc23f406d87720eec036810581a2031423f406d8c0e182c02083bd010a0edc1dc80090b5a0eec006810515c64b2c52a847f007600e400e8495061a0a340b9812509b2017c19d92d30bb617dc1b0866d05961b2445d8839134a26ac33f858900d9041609d860b077a0eec23b826b04e604f42ac810502220cea082c5b1024e041209ec00902da069408883b2827700341dd800907720ef40428041076e04ec13986070b5a07c42ad928f2336403409e8077116217e209ec3bd0b620eec2fa8241268e16449828ee9025504ee52a847f092a491a094cee9025104e68c5813788b63e7a09ac2ab1f3904ae1de83b7059613744d0412981a62dd40cd88c28247048c07dc52b0a1901060208027076e1292020c3e7025604a407d84d1008104ae09480c501f60ef4042812d026204cc095812f077a064c12d412f877a0ee42868124825b03141de80850b162a249688123021a04ae07082e882530ef400a83b7050d04860a8839082330ef41db84d8821b04c4180812281f703ec339810c82230c3c188858a821b0ef404283b90a2e0bb40868119021a0ef404282ed076e2e1c1de83b90a2e0edc094410d876e29641de808505da0ee428b8121021a405c7ba82d302222542090c3bd076e0b6a07dc3bd076e03ec090812b01da0b6a086c3b709d22544169810c82570edc52c4121877a03ec04282ed0772145c1db8119024204a60948b891ce104a61db84e712a20b540964121877a0edc5c34119877a0edc1dc82d912a213c4275832082230ef41db811102560edc1dc84e9033d04461db8a34820b0edc1dd84590e1d03ee1de80850b620ee400480fb020a044400a80c5211202a40cb82e701e305dc36c8009001a08440784111820a03ec1de80850b620ee4004800d06ca044406290890152065c173821102ee03c607884770c060edc2d683bb06761634149838b22fe11642fc866f0d9104461b28105077a021400483bb02220b9c1ba837f0c8104461b28105077a16c41dc8009052e044410880d8822f0ef400483bb02fa15640b34111877a16c41dc829706ca041400483bb0c820dec0bb410581f6044400a8097020904461de85b1077200240628b71015203843938176820b0eec1de8561012a0b0c088810512d104461db813a81f70ef4166836509fe03d607a80fa820b0ef41db83bb138d03ee1de8085001a03ec13a80cf051a30c207dc3bd0b620ee41be86dd02ed03d61de80090776003413582730ab20cec078c17d13ea052a074c35502950386004837d06fe02a206ec245048606142fe81e10706150491940db804a07fc06d406180c2070a06dc0dd1f76036a06ec0e101ba173c01285dd037a4b0c95e8a7f04861dc419d40e181ba09bc0f082e3013103762e780730049001e2dc80d7000e)) (q (ReplayFast.packedGroup 6 0xef407e8419011601dc02281ff13c647f422f915f0ee2095c304860101ee08941ad92fb05720fac25f8035011203942dd8e3b18c2335c7188d4b016a10dc2338a1881131ef410f87570efe0f1c2dd8346806b007401a8331200500d61de8115003a004c045807703fe1dc41ac804522be478c8fe854104ae17fc00089e30c6603f456f803502d614ec0468e011c1e387c7158d4306360222046c01d011a0394803408d803a039464f8d891f9a1ea468c408b8006007421f83bd0c6603f42dd8003129501167df80a4806b00740854019803a0ef40838045006a0062009c08b011a0d3c0018013078102360dd801d011a03ac01385c300623e62046c633003a0ef42e181de811718cc1de80fd01160074236408b80060fcc009c63315be19b400984b90cea1452009d1e103fe106c95e8649255207440e682eb00260e84128406380c63cba043c5c10b86387c56f801d1c6502162e080d681030b74170833a80170edc00b800a80fb03947cf407b843a009a03cc04702c901de06180b080e7000c006406d9bfa03947d34069803a382a031c00300d23d02019c0330919017e1d183af04ea2a2a02dc57521fa4b0c18783f480a3007401d404f8ba20144027805b231501460398062809f1d1c028804f00b617440398f9e80a3013c2e8807300b6017a027c05b00c6017c031805100b6013c4f8405b8006016a002c003000a3d02035c0f3004d017e03580f30072017c22d406b809e10f2033cb6d25f5018e332809080bf174420c404f809e016e1b280518e8e1492027c6651636000c09c4041800601040018dec808316ec6f7804101e637d2020c0030043007401e401f803a00dc8618f930e8e007c219801d1f4e005c1db85cf0042041c7738233041100863a3801f08a22b7c7cd801701a62b3440b401f803a00dc00b841721d60f442dc8fa1038e027a00ec10300b60144010801d009e3e7200ec04100a22b4c00f867f003a108c06f401d8042016c020843315a606b41ce86af0a7610743ca86fb00be13f41c58451021200540318d051926034c00e919280c7016c56f80271f9e1b346c0405f87f6009c1e0405b89a608ac08181ad00b60da402d804100a22b4c00f867f09fa1abc1c58a870abe1144130801501ca08b202dc04108660144569801f0cfe0c6c02d84fd0d5e0e2c543853b0abe1144130801501ca1a6484f80cc80b7007c18d8041086601441a780e501d61abc6d98cc50a764a0a020c04115a5013e0138fd08083134c0b883cc803f007c08180218cda019a00fc747003e18cc2698adf076e3edc6fe80410d5e12e40d681030a7613f46858f3f009e003436680d3004203f4778805b1f91013e26981690831010600f874707e1007e3a38adf003e406456f801f01ca38da00fc04f035a134c020878b003e2b4c36983cc803f007c33a84510715007e31984d300821e2c02884b909c20f7c1f583cd08ba168c31984d300821e2c028866d15be12e427083df07c20fac06f801f0b7a19ea028c633076e0cda027c63309a601043c584bb0a761e7c00183b7097213841ef83eb066e0f348f68f7e8083000c1ce866d0082013c28c874503da2dbc0728e54809f03946334041804e3f6a01fc5bf091d00f62dc80368077170401b40398b7e00de6fc80e51f450076681823113e500260048112801b3e740728df280130074004830b041d00261db83bd010a00740018009007e02dc12380ed0ed63eaa004c01d007a00242d68037001a06541c1838700be184a006c009077a0ee403e8039001a0ef400483b9007603ec092403b874216b41e78612807300340688009006e0ee41dd847e801b002401b83b90b5a0eec006812506fa0e0403c85ad0c250036004800d007604cc294803880770ef41dc850c806f03140cc80e1024a04bc296811c8013002401b80c503ee0074006823d00d603a40e94037803a00dc01d803d8426040201dc3b90b5a0eec36e8182806f00dc00e8003077a021400483bb14aa00f40358383042200ea01ec01d077a021452a8080806f00dc1dc85ad07761b64113847f0c2500de1de8085003a003452a806b01422e1406887df226900761de8085076e16c400485ad07760034020801d00c601b404180370c261834148827523460e0c1bb866b0a5600f45c6850f0b8a0e2c068862300a100f61de83bb0ab20eec1de8009007705b4774866d025500de036808300c601041de80850dba1b6401b80cf0ce60cec01e803700760344027403d942a045c1de83bb012a1584094403b80c600ec33682c08077018c006803b007a00740368083002a01041de8085076e0ee41dd84130cda04641658935131e0a542338134807716b400e803b0b8e184201bc5ad003a00ec308800d00ee01ec01b40778b5a007401d861100c61b741db8009077600348a6807706762cf4313862108b101ee2d6801d0076184429b880c8077018c36e806d01060ef40428009001a09d4146828b010e033c01d807b0a6e0ec2036c063003a01041de808501a60314045918300da16b400e860d018a00348a0406d877602541de83b70db20b0c2ae806c811700748448273001203140558063077a02142d883b902220b9c0bb86d901ea1c9a031c01d00820ef404283b70772013400d806301060314844808b16ea145c17682a91326254441e8489017a1c2c86d808d136e) (q (ReplayFast.packedGroup 6 0x7b416a84cf0322076a008c001002a0484004800101ca03cc00b8083076e004402a4017801e002400b83b700220014004800d0002002c00380f301ca01840328e48802f001c005801500020034004801701e641240328d92802f0054000800f000e002c0359046802b170c001401380060004143400f800600042e1812100060024000800f01ca16f42e0864f076e015c722400f81e60022006c3650005002600380270015001e00480310376000e00380150006003400440078002005400b801913c6007c003801b0b760074007802109ae0092007c1ff05c2004c316800e804b000401090248047000410c80f8803700741728001015e07fc02e8468800f000400b801f002a006400d800707a617fa003c0010b76006c0038e43000203948124007809a001a00dc02100360ee4871800783f647f4003818f05f1008607980e70471007e00a92a9002d007600085808037000412d400f80ce003a00cc0010241005e00a80170032000c8c540198002000c6fa401780060004073807c802b0004292400f83fe4af412192e10399002e00082348013462c0008136800f000495e8090800b0bc4000c0010b7a00040028009001e0074153800b000d003e003800500163ff2004c5c10001001e00c8005003d000600c8001002a000c00d8019000200540018023003a000400a8019000600dc2dc80190006001a000c00f0012000400180170b763d0c00e84f6802f00040028003001e002c7a5400f800a0024007801d0579003e002800900920002004c00b00030004002801900123ce402c80050032000400480511e71002600c8021000200648de4001800200140078017003a00641de80251bee038c0838008804b006401e401f8002007a007c00f003300648af81ff006100660638001004a006400284688047001401f401f9f420084256400f800a1012004c0051dfa009c7764007800a00047d040058002002400780050062007c0ff86210286001a00fc009001e106c002cadf000a3cc47cc85bf003700dc00cc633067a00d2009c08f0ee20202007c009001e00040138a06801f06ec0188009000227c2005c001004d0026007801d00160004004803a801f002c0dd80308017002c006cb1b0061002e2988adf00160004002400b801a000400f8f308013009c99b4007a57a161a000c0070002002407580e5163636bc2df80131b71001e000800900060f62000c0190012000c0728adf077a001c6f890e30016000400b800f1c3e478c0ff801b07c616ec1c58e3101ba18ac0e6806725c1006e56f80e5000e002400580170159002e004800301ca2b7c00385ff1be1001e00d80090016000401480190016011c004800301ca008c06980db000e352a011c0e50032002c02180090006008c665846700360004023803500562b7c3a3806d0636024c4a5814303de017c571867c8057000c2ff8dea805317fc0394023801600042ff80088017006c00480e5006a008c705800b017d008e00d8009005a00ac01683bf01ca0064011801b001200d44f1854901660ef48718077006a1554014402d81ca006401185550036002401a853b077a00b403b90e30016278c2a48e270b723894014c5cf0e9209140e5861f232e01e4014402d80060394039806d006e37bc18d8017020e034c233841f0f361e7c3fb86eb0d62088403a894a8047006c00c80090006039456f83bd00de008c03980411296013c0158def002e040c0bd810701a6016c40b402b800600d401c40238012006c01a800900160064072806f0e8e3efc06c81930051006e00c8553003601bc03886d10012035400180e5004637bc19e8633005302cc01492a88047006400480d501ca16fc011832f0165008e02985530096000c56f81f3085e00dc31080668037006400480d501d603946d785bf0b7636e40f98db680330064004800301ca03bc6df8b1b023616ec6e685bf0ba60bba00cc0ef01ca03ac6d28009000636fc01181ff25522c6c08d85bb03523732004c0ef012a039456f8009010e3772004c0e50062002403185c300d1002601880e5077a00246ea85c1006e007431980fd00b10026004825f04ae03ac072801b00560074022809700320a0a015c0330056043c1d381f523521884017802d0b9900ae04280148037002412b80e5003600541a780970172064c01980a3140a026456b401b84ae03ac07283bd0b8616f400d801d0c66026a00dc5bd0b820d9472580d71b72281407e807f15ad0026072801b001231442e085c318c6007462c400981160394015801d0112002404b832306ca007407285c31c563344117807b0119025e00c8014811b00742e1866d1c51022607580e5008b08a46d3402b81d6039401582071b4d00ae072802b04ce375a015c00901160394044810f0756011418d82230ea21e0c83b81dd058e00ac56b408981ca005404b85c30b82011471380d70636141c0089097035e38f200dc08b01ca006c23583650e7e1d4c2e180690112088a034c5c100d2380200dc03100c6005400d80e5069e064c05c80a30112379c16a907c811700c40728dd50062039402889ec8113022c18d808900da00c4072927f0bfe005c715408b863603941de8633011616ec138408b803a38aa044c31b01ca000c0228633003a38ac1de85c30b7603f47c640458006394c2e08de8806b004c319801d15be) (ReplayFast.packedGroup 0 0x68011001e000400380090016000c07980e51c92004c011800504b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32962 : (runProg 6 (evenMask 217) (s32962,get4 s32962 0) p32962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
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
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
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
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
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
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h67 h74 h85 h89 h110 h111 h115 h116 h119 h124
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u112 (R u96 Z3309 96) 112) 124)
  have good : Claims4 f s32962 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R Z7688 u89 89),(R u65 Z20 65)⟩,⟨Z1021,Z4800,Z1021,Z1021⟩,⟨(R u116 Z1850 116),(R Z6466 u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u119 Z2817 119),(R (R Z7228 u74 74) u85 85),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z299,Z4136,Z299,Z299⟩,⟨(R u32 Z1215 32),Z5092,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,(R Z6781 u85 85),Z2030,Z2030⟩,⟨Z3108,Z7323,Z3108,Z3108⟩⟩,⟨⟨Z478,Z4354,Z478,Z478⟩,⟨(R u96 Z1444 96),Z5303,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2224,Z6956,Z2224,Z2224⟩,⟨Z3380,(R Z7434 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4586,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1605 96),(R Z6126 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),(R (R Z7107 u85 85) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3642,Z7547,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z160,Z3990,(R Z7710 u89 89),Z160⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4907,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1899,Z6569,Z1899,Z1899⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7249 u74 74),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z340,Z4192,Z340,Z340⟩,⟨Z1255,Z5163,Z1255,Z1255⟩,⟨(R u112 Z2071 112),(R Z6830 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3151,(R Z7345 u89 89),Z3151,Z3151⟩⟩,⟨⟨(R Z561 u73 73),Z4408,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1489,Z5459,Z1489,Z1489⟩,⟨(R u48 Z2253 48),(R Z6987 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3439,Z7466,Z3439,Z3439⟩⟩,⟨⟨(R Z774 u111 111),Z4656,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u96 Z1643 96),(R Z6202 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),Z7157,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3672,(R Z7583 u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4034,Z7747,(R u65 Z221 65)⟩,⟨Z1137,Z4930,Z1137,Z1137⟩,⟨Z1946,Z6726,Z1946,Z1946⟩,⟨Z2965,(R Z7271 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z378,Z4234,Z378,Z378⟩,⟨(R (R Z1357 u74 74) u89 89),Z5211,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2144,Z6896,Z2144,Z2144⟩,⟨Z3191,Z7374,Z3191,Z3191⟩⟩,⟨⟨(R u9 Z619 9),Z4466,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1531 32),Z5745,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2306,(R (R Z7042 u74 74) u89 89),Z2306,Z2306⟩,⟨Z3503,(R (R Z7501 u85 85) u89 89),Z3503,Z3503⟩⟩,⟨⟨(R u50 Z898 50),Z4730,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1723,Z6298,Z1723,Z1723⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7190 u74 74) u85 85),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3735,Z7613,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z277,Z4078,Z7790,Z277⟩,⟨Z1162,Z5057,Z1162,Z1162⟩,⟨(R Z1976 u110 110),(R Z6759 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u124 Z3032 124),Z7298,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4290,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1403,Z5253,Z1403,Z1403⟩,⟨Z2189,Z6925,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7406,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z659,Z4526,Z659,Z659⟩,⟨Z1572,(R Z6035 u74 74),Z1572,Z1572⟩,⟨(R Z2346 u110 110),Z7066,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3559,Z7522,Z3559,Z3559⟩⟩,⟨⟨(R Z984 u115 115),Z4760,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6389,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2748,(R Z7208 u74 74),Z2748,Z2748⟩,⟨Z3829,(R Z7647 u85 85),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R Z7694 u89 89),(R u65 Z30 65)⟩,⟨(R u116 Z1025 116),Z4805,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1856 116),(R Z6505 u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u119 Z2829 119),(R (R Z7233 u74 74) u85 85),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z310,Z4148,Z310,Z310⟩,⟨(R u32 Z1221 32),Z5122,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R Z6794 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7330,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z519,Z4374,Z519,Z519⟩,⟨(R u96 Z1451 96),Z5323,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2231,Z6966,Z2231,Z2231⟩,⟨Z3390,(R Z7439 u89 89),Z3390,Z3390⟩⟩,⟨⟨Z735,Z4606,Z735,Z735⟩,⟨Z1624,(R Z6170 u74 74),Z1624,Z1624⟩,⟨(R u48 Z2411 48),(R Z7118 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3649,Z7558,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3998,(R Z7716 u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z1098,Z4912,Z1098,Z1098⟩,⟨Z1918,Z6634,Z1918,Z1918⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7255 u74 74),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R Z347 u67 67),Z4200,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1312,Z5183,Z1312,Z1312⟩,⟨Z2079,(R Z6836 u89 89),Z2079,Z2079⟩,⟨Z3155,(R Z7351 u89 89),Z3155,Z3155⟩⟩,⟨⟨Z579,Z4422,Z579,Z579⟩,⟨(R (R Z1513 u85 85) u89 89),Z5469,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z6994,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3455,Z7472,Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4670,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),(R Z6221 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R Z7175 u74 74),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩,⟨Z3679,Z7589,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4052,Z7753,(R u65 Z233 65)⟩,⟨Z1141,Z4935,Z1141,Z1141⟩,⟨Z1954,Z6735,Z1954,Z1954⟩,⟨(R u124 Z2988 124),(R Z7277 u74 74),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z383,Z4248,Z383,Z383⟩,⟨Z1362,Z5216,Z1362,Z1362⟩,⟨Z2158,(R Z6903 u74 74),Z2158,Z2158⟩,⟨(R (R Z3207 u110 110) u128 128),Z7381,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u9 Z625 9),Z4482,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1535 32),(R Z5907 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,(R Z7046 u74 74),Z2314,Z2314⟩,⟨Z3510,(R Z7505 u85 85),Z3510,Z3510⟩⟩,⟨⟨Z926,Z4736,Z926,Z926⟩,⟨Z1749,Z6350,Z1749,Z1749⟩,⟨(R u116 Z2673 116),(R Z7194 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3756,Z7626,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z286,Z4090,Z7811,Z286⟩,⟨(R u119 Z1181 119),Z5062,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2001 u55 55),Z6764,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3044,Z7306,Z3044,Z3044⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4310,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R Z1408 u89 89),Z5261,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2204,Z6933,Z2204,Z2204⟩,⟨Z3322,Z7415,Z3322,Z3322⟩⟩,⟨⟨(R Z667 u73 73),Z4536,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1576 32),(R Z6058 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),Z7073,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3591,Z7529,Z3591,Z3591⟩⟩,⟨⟨Z989,Z4770,Z989,Z989⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6402 u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2754,(R Z7214 u74 74),Z2754,Z2754⟩,⟨Z3852,(R Z7655 u85 85),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3885,(R Z7698 u89 89),(R u65 Z65 65)⟩,⟨(R u116 Z1030 116),Z4818,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1863 116),(R Z6522 u89 89),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7239 u74 74) u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4162,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z5142,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z6805,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3134,(R Z7335 u85 85),Z3134,Z3134⟩⟩,⟨⟨(R u9 Z528 9),Z4390,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u124 (R u96 Z1458 96) 124),Z5434,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R Z2238 u111 111),(R Z6973 u85 85),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3395,Z7446,Z3395,Z3395⟩⟩,⟨⟨Z749,Z4626,Z749,Z749⟩,⟨(R u32 Z1632 32),(R (R Z6185 u74 74) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2459 48),(R Z7125 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3658,Z7565,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z181,Z4010,(R Z7730 u89 89),Z181⟩,⟨Z1102,Z4921,Z1102,Z1102⟩,⟨Z1923,Z6686,Z1923,Z1923⟩,⟨(R u113 Z2924 113),(R Z7260 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4212,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1327,Z5197,Z1327,Z1327⟩,⟨Z2112,Z6845,Z2112,Z2112⟩,⟨Z3163,Z7357,Z3163,Z3163⟩⟩,⟨⟨Z599,Z4438,Z599,Z599⟩,⟨(R (R Z1517 u85 85) u89 89),Z5551,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z7011,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3462,(R Z7490 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4680,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),(R Z6250 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2518 113),(R Z7179 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3707,Z7595,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z262,Z4060,Z7769,Z262⟩,⟨(R Z1145 u85 85),Z4957,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1962,(R Z6750 u74 74),Z1962,Z1962⟩,⟨Z3018,(R Z7290 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z392,Z4260,Z392,Z392⟩,⟨Z1373,Z5222,Z1373,Z1373⟩,⟨Z2165,(R Z6907 u74 74),Z2165,Z2165⟩,⟨(R Z3233 u55 55),Z7396,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z634,Z4492,Z634,Z634⟩,⟨(R u96 Z1549 96),(R Z5963 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,(R Z7052 u74 74),Z2338,Z2338⟩,⟨Z3519,(R Z7512 u89 89),Z3519,Z3519⟩⟩,⟨⟨(R Z933 u114 114),Z4743,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R Z1761 u114 114),Z6361,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2712 113),(R Z7200 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3761,(R (R Z7635 u85 85) u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z291,Z4102,Z7846,Z291⟩,⟨(R u119 Z1193 119),Z5067,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2007,(R Z6768 u89 89),Z2007,Z2007⟩,⟨(R u124 (R u116 Z3086 116) 124),Z7311,(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4322,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1413,Z5266,Z1413,Z1413⟩,⟨Z2209,Z6941,Z2209,Z2209⟩,⟨Z3337,Z7422,Z3337,Z3337⟩⟩,⟨⟨Z679,Z4554,Z679,Z679⟩,⟨(R u32 Z1580 32),Z6066,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),Z7081,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3615,Z7534,Z3615,Z3615⟩⟩,⟨⟨Z1010,Z4777,Z1010,Z1010⟩,⟨Z1827,Z6411,Z1827,Z1827⟩,⟨Z2775,(R Z7218 u74 74),Z2775,Z2775⟩,⟨Z3866,(R Z7662 u85 85),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3978,(R Z7704 u89 89),(R Z87 u74 74)⟩,⟨Z1036,Z4868,Z1036,Z1036⟩,⟨Z1873,Z6542,Z1873,Z1873⟩,⟨(R (R Z2862 u52 52) u55 55),(R (R Z7245 u74 74) u89 89),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z330,Z4174,Z330,Z330⟩,⟨(R u96 Z1244 96),Z5148,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z6817,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3141,(R Z7341 u85 85),Z3141,Z3141⟩⟩,⟨⟨Z548,Z4400,Z548,Z548⟩,⟨Z1483,Z5438,Z1483,Z1483⟩,⟨Z2242,(R Z6982 u89 89),Z2242,Z2242⟩,⟨Z3433,Z7453,Z3433,Z3433⟩⟩,⟨⟨Z767,Z4642,Z767,Z767⟩,⟨(R u32 Z1637 32),(R Z6193 u74 74),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2464 48),Z7145,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3665,(R Z7578 u89 89),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4024,Z7738,(R Z189 u67 67)⟩,⟨Z1114,Z4926,Z1114,Z1114⟩,⟨Z1933,Z6718,Z1933,Z1933⟩,⟨(R u113 Z2936 113),(R Z7265 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z372,Z4226,Z372,Z372⟩,⟨Z1351,Z5203,Z1351,Z1351⟩,⟨(R Z2133 u73 73),Z6887,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3181,Z7365,Z3181,Z3181⟩⟩,⟨⟨(R Z614 u74 74),Z4448,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1521 32),Z5720,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z7037 u74 74),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3467,Z7496,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4702,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6285,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7185 u74 74),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3716,Z7605,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4068,Z7779,(R (R Z270 u2 2) u5 5)⟩,⟨Z1149,Z4961,Z1149,Z1149⟩,⟨(R Z1971 u110 110),(R Z6754 u74 74),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u124 Z3026 124),Z7294,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z401,Z4274,Z401,Z401⟩,⟨Z1380,Z5239,Z1380,Z1380⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6914 u74 74),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u119 Z3248 119),Z7401,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z652,Z4510,Z652,Z652⟩,⟨(R u96 Z1559 96),(R Z5986 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2342 u110 110) u111 111),Z7059,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3525,(R Z7517 u89 89),Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4752,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z6370,Z1770,Z1770⟩,⟨(R u113 Z2724 113),(R (R Z7204 u74 74) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3823,(R (R Z7641 u85 85) u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z295,Z4124,Z295,Z295⟩,⟨(R u32 Z1203 32),Z5072,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2015 119),Z6776,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u124 Z3094 124),Z7318,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u9 Z465 9),Z4338,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1424 32),Z5280,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,Z6949,Z2217,Z2217⟩,⟨Z3359,(R Z7426 u85 85),Z3359,Z3359⟩⟩,⟨⟨Z695,Z4566,Z695,Z695⟩,⟨(R u96 Z1601 96),Z6110,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),Z7088,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3619,Z7541,Z3619,Z3619⟩⟩,⟨⟨Z1016,Z4784,Z1016,Z1016⟩,⟨Z1845,(R (R Z6449 u85 85) u89 89),Z1845,Z1845⟩,⟨(R Z2782 u114 114),(R Z7224 u74 74),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3873,(R Z7671 u85 85),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R Z7689 u89 89),(R u65 Z22 65)⟩,⟨(R u116 Z1022 116),Z4802,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1851,(R Z6494 u89 89),Z1851,Z1851⟩,⟨(R u119 Z2821 119),(R (R Z7229 u74 74) u85 85),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,⟨(R u32 Z1216 32),Z5097,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),(R Z6782 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3109,Z7325,Z3109,Z3109⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨(R u96 Z1445 96),Z5305,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2225,(R Z6959 u85 85),Z2225,Z2225⟩,⟨Z3384,(R Z7435 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R Z721 u110 110),Z4590,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1606 96),Z6138,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R Z7110 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3644,Z7549,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z161,Z3992,(R Z7711 u89 89),Z161⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4908,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1901,Z6570,Z1901,Z1901⟩,⟨(R u119 Z2869 119),(R Z7250 u74 74),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z341,Z4194,Z341,Z341⟩,⟨(R (R Z1276 u17 17) u57 57),Z5173,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2073 112),(R Z6831 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3152,(R Z7346 u89 89),Z3152,Z3152⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4414,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1490,Z5460,Z1490,Z1490⟩,⟨(R u48 Z2255 48),(R Z6989 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3451,Z7467,Z3451,Z3451⟩⟩,⟨⟨(R Z775 u111 111),Z4658,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u96 Z1644 96),(R Z6205 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2481 112),Z7166,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3674,(R Z7585 u89 89),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4042,Z7749,(R u65 Z225 65)⟩,⟨Z1138,Z4931,Z1138,Z1138⟩,⟨Z1950,Z6729,Z1950,Z1950⟩,⟨Z2978,(R Z7273 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z379,Z4236,Z379,Z379⟩,⟨(R (R Z1358 u74 74) u89 89),Z5212,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2145,Z6899,Z2145,Z2145⟩,⟨Z3193,Z7376,Z3193,Z3193⟩⟩,⟨⟨Z621,Z4470,Z621,Z621⟩,⟨(R u32 Z1532 32),Z5746,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,(R Z7043 u74 74),Z2311,Z2311⟩,⟨Z3505,(R Z7502 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R u50 Z901 50),Z4733,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u50 Z1724 50),(R Z6306 u89 89),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z7191 u74 74) u89 89),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3737,Z7615,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z281,Z4080,Z7798,Z281⟩,⟨Z1165,Z5058,Z1165,Z1165⟩,⟨Z1977,(R Z6761 u74 74),Z1977,Z1977⟩,⟨(R u124 Z3035 124),Z7299,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4294,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1404,Z5258,Z1404,Z1404⟩,⟨Z2198,Z6927,Z2198,Z2198⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7408,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z660,Z4530,Z660,Z660⟩,⟨(R u32 Z1573 32),Z6045,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),Z7067,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3564,Z7524,Z3564,Z3564⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4763,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1812 u115 115),Z6390,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2749,(R Z7210 u74 74),Z2749,Z2749⟩,⟨Z3830,(R Z7649 u85 85),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3882,(R Z7695 u89 89),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1027,Z4808,Z1027,Z1027⟩,⟨Z1857,(R Z6506 u89 89),Z1857,Z1857⟩,⟨(R u119 Z2833 119),(R (R Z7235 u74 74) u85 85),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z320,Z4150,Z320,Z320⟩,⟨(R u96 Z1229 96),Z5127,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),(R Z6795 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7331,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z522,Z4378,Z522,Z522⟩,⟨(R u124 (R u96 Z1452 96) 124),Z5368,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨Z2235,Z6970,Z2235,Z2235⟩,⟨Z3392,(R Z7441 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z745,Z4614,Z745,Z745⟩,⟨(R u32 Z1628 32),(R Z6174 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2456 48),(R Z7119 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3651,Z7559,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z178,Z4002,(R Z7717 u89 89),Z178⟩,⟨Z1099,Z4913,Z1099,Z1099⟩,⟨Z1919,Z6641,Z1919,Z1919⟩,⟨(R u116 Z2878 116),(R Z7256 u74 74),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R Z348 u67 67),Z4202,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1315,Z5185,Z1315,Z1315⟩,⟨Z2083,(R Z6837 u89 89),Z2083,Z2083⟩,⟨Z3156,Z7353,Z3156,Z3156⟩⟩,⟨⟨Z588,Z4426,Z588,Z588⟩,⟨(R (R Z1514 u85 85) u89 89),Z5483,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6996,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3456,Z7473,Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4672,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),(R Z6230 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2515 113),(R (R Z7176 u74 74) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3680,Z7590,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4054,Z7760,(R u65 Z238 65)⟩,⟨(R Z1142 u85 85),Z4936,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1956,(R Z6737 u89 89),Z1956,Z1956⟩,⟨Z2991,(R Z7284 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z386,Z4250,Z386,Z386⟩,⟨Z1364,Z5217,Z1364,Z1364⟩,⟨Z2159,(R Z6904 u74 74),Z2159,Z2159⟩,⟨(R (R Z3208 u110 110) u128 128),Z7382,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z628,Z4484,Z628,Z628⟩,⟨(R u96 Z1546 96),Z5951,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,(R Z7048 u74 74),Z2315,Z2315⟩,⟨Z3512,(R Z7507 u85 85),Z3512,Z3512⟩⟩,⟨⟨Z930,Z4737,Z930,Z930⟩,⟨Z1756,(R Z6354 u85 85),Z1756,Z1756⟩,⟨(R u124 (R u116 Z2674 116) 124),(R Z7195 u74 74),(R u124 (R u116 Z2674 116) 124),(R u124 (R u116 Z2674 116) 124)⟩,⟨Z3758,Z7630,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z287,Z4094,Z7817,Z287⟩,⟨(R u119 Z1184 119),Z5063,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2002 u55 55),Z6765,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z3051 u115 115),Z7307,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4314,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R Z1409 u89 89),Z5262,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2205,(R Z6934 u85 85),Z2205,Z2205⟩,⟨Z3328,Z7416,Z3328,Z3328⟩⟩,⟨⟨(R Z669 u73 73),Z4538,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1577 32),Z6061,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2359 48),Z7074,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3595,Z7530,Z3595,Z3595⟩⟩,⟨⟨Z990,Z4771,Z990,Z990⟩,⟨Z1818,(R Z6406 u89 89),Z1818,Z1818⟩,⟨Z2768,(R (R Z7215 u74 74) u85 85),Z2768,Z2768⟩,⟨Z3854,(R Z7657 u85 85),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3886,(R Z7700 u89 89),(R u65 Z67 65)⟩,⟨(R u116 Z1031 116),Z4830,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1864 116),(R Z6525 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7240 u74 74) u89 89),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4166,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z5143,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),(R Z6807 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3135,(R Z7336 u85 85),Z3135,Z3135⟩⟩,⟨⟨Z531,Z4394,Z531,Z531⟩,⟨Z1466,Z5435,Z1466,Z1466⟩,⟨Z2239,(R Z6974 u85 85),Z2239,Z2239⟩,⟨Z3397,Z7448,Z3397,Z3397⟩⟩,⟨⟨Z761,Z4628,Z761,Z761⟩,⟨(R u32 Z1633 32),(R (R Z6189 u74 74) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2460 48),Z7130,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3660,(R (R Z7567 u85 85) u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z184,Z4014,(R Z7731 u89 89),Z184⟩,⟨Z1103,Z4922,Z1103,Z1103⟩,⟨Z1924,Z6706,Z1924,Z1924⟩,⟨(R u113 Z2927 113),(R Z7262 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z353,Z4214,Z353,Z353⟩,⟨Z1330,Z5198,Z1330,Z1330⟩,⟨Z2115,Z6854,Z2115,Z2115⟩,⟨Z3167,Z7359,Z3167,Z3167⟩⟩,⟨⟨Z600,Z4442,Z600,Z600⟩,⟨(R (R Z1518 u85 85) u89 89),Z5603,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),Z7017,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3463,Z7491,Z3463,Z3463⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4686,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z6262,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2519 113),(R Z7180 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3708,Z7598,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z263,Z4062,Z7773,Z263⟩,⟨(R Z1146 u85 85),Z4958,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1963,(R Z6751 u74 74),Z1963,Z1963⟩,⟨(R (R (R Z3020 u51 51) u57 57) u60 60),(R Z7291 u74 74),(R (R (R Z3020 u51 51) u57 57) u60 60),(R (R (R Z3020 u51 51) u57 57) u60 60)⟩⟩,⟨⟨Z395,Z4262,Z395,Z395⟩,⟨Z1374,Z5230,Z1374,Z1374⟩,⟨Z2170,(R Z6908 u74 74),Z2170,Z2170⟩,⟨Z3234,Z7397,Z3234,Z3234⟩⟩,⟨⟨Z646,Z4494,Z646,Z646⟩,⟨(R u96 Z1556 96),Z5974,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,Z7053,Z2339,Z2339⟩,⟨Z3521,(R Z7513 u89 89),Z3521,Z3521⟩⟩,⟨⟨(R Z934 u114 114),Z4746,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R Z1762 u114 114),Z6362,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u113 Z2713 113),(R Z7201 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3762,(R (R Z7636 u85 85) u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z292,Z4106,Z292,Z292⟩,⟨(R u119 Z1194 119),Z5068,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2009 119),Z6770,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u124 (R u116 Z3087 116) 124),Z7312,(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4326,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1414 32),Z5267,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2211,Z6945,Z2211,Z2211⟩,⟨Z3339,(R (R Z7423 u85 85) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z680,Z4556,Z680,Z680⟩,⟨(R u32 Z1582 32),Z6081,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),(R Z7083 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3616,Z7536,Z3616,Z3616⟩⟩,⟨⟨(R Z1011 u52 52),Z4778,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1840,Z6414,Z1840,Z1840⟩,⟨Z2776,(R Z7219 u74 74),Z2776,Z2776⟩,⟨Z3868,(R Z7666 u85 85),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3982,(R Z7705 u89 89),Z141⟩,⟨Z1044,Z4904,Z1044,Z1044⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6557,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2864 u55 55),(R (R Z7246 u74 74) u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z334,Z4182,Z334,Z334⟩,⟨(R u96 Z1245 96),Z5152,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),(R (R Z6818 u85 85) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3145,(R Z7342 u85 85),Z3145,Z3145⟩⟩,⟨⟨Z557,Z4402,Z557,Z557⟩,⟨Z1484,Z5439,Z1484,Z1484⟩,⟨(R u48 Z2243 48),(R Z6983 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3434,Z7454,Z3434,Z3434⟩⟩,⟨⟨Z771,Z4646,Z771,Z771⟩,⟨(R u32 Z1638 32),(R Z6194 u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2466 48),Z7151,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3666,(R Z7579 u89 89),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4026,Z7739,(R Z190 u67 67)⟩,⟨Z1121,Z4927,Z1121,Z1121⟩,⟨Z1934,(R Z6719 u85 85),Z1934,Z1934⟩,⟨Z2946,(R Z7267 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z374,Z4228,Z374,Z374⟩,⟨(R (R Z1354 u74 74) u89 89),Z5206,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2134 u73 73),Z6888,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3182,Z7368,Z3182,Z3182⟩⟩,⟨⟨Z616,Z4450,Z616,Z616⟩,⟨(R u32 Z1522 32),Z5733,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z7038 u74 74),Z2295,Z2295⟩,⟨Z3498,Z7498,Z3498,Z3498⟩⟩,⟨⟨Z883,Z4706,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6287,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7186 u74 74),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3719,Z7607,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4070,Z7780,(R (R Z272 u2 2) u5 5)⟩,⟨Z1151,Z4971,Z1151,Z1151⟩,⟨(R Z1972 u110 110),(R Z6755 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u124 Z3028 124),(R Z7295 u85 85),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z403,Z4278,Z403,Z403⟩,⟨Z1383,Z5241,Z1383,Z1383⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6915 u74 74),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u119 Z3252 119),Z7402,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z653,Z4514,Z653,Z653⟩,⟨(R u96 Z1560 96),Z5998,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2343 u110 110) u111 111),Z7060,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3528,(R Z7519 u89 89),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4754,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6373,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2734,(R Z7205 u74 74),Z2734,Z2734⟩,⟨Z3826,(R (R Z7642 u85 85) u89 89),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z296,Z4126,Z296,Z296⟩,⟨(R u32 Z1209 32),Z5083,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2019 119),Z6777,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u124 (R u116 Z3098 116) 124),(R Z7320 u85 85),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨Z471,Z4342,Z471,Z471⟩,⟨(R u32 Z1425 32),Z5287,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,Z6950,Z2218,Z2218⟩,⟨Z3372,(R Z7427 u85 85),Z3372,Z3372⟩⟩,⟨⟨Z697,Z4570,Z697,Z697⟩,⟨(R u96 Z1602 96),Z6111,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),Z7090,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3620,Z7543,Z3620,Z3620⟩⟩,⟨⟨Z1017,Z4785,Z1017,Z1017⟩,⟨Z1846,(R (R Z6450 u85 85) u89 89),Z1846,Z1846⟩,⟨(R Z2783 u114 114),(R Z7225 u74 74),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3874,(R Z7672 u85 85),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R Z7690 u89 89),(R u65 Z23 65)⟩,⟨Z1023,Z4803,Z1023,Z1023⟩,⟨(R u116 Z1852 116),(R Z6498 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u119 Z2822 119),(R (R Z7230 u74 74) u85 85),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z308,Z4142,Z308,Z308⟩,⟨(R u32 Z1218 32),Z5107,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z6792,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3115,Z7327,Z3115,Z3115⟩⟩,⟨⟨(R u9 Z513 9),Z4366,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u124 (R u96 Z1446 96) 124),Z5306,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨Z2229,(R Z6960 u89 89),Z2229,Z2229⟩,⟨Z3385,(R Z7436 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4594,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1607 96),Z6142,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R Z7113 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3645,Z7550,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3994,(R Z7713 u89 89),(R (R Z162 u2 2) u3 3)⟩,⟨Z1095,Z4910,Z1095,Z1095⟩,⟨Z1905,Z6581,Z1905,Z1905⟩,⟨(R u119 Z2870 119),(R Z7252 u74 74),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z342,Z4196,Z342,Z342⟩,⟨Z1307,Z5176,Z1307,Z1307⟩,⟨(R u112 Z2074 112),(R Z6832 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3153,(R Z7348 u89 89),Z3153,Z3153⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4416,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1502,Z5464,Z1502,Z1502⟩,⟨(R u48 Z2260 48),(R Z6990 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3452,Z7469,Z3452,Z3452⟩⟩,⟨⟨Z777,Z4660,Z777,Z777⟩,⟨(R u96 Z1645 96),(R Z6206 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2483 112),(R Z7173 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3675,(R Z7586 u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4046,Z7751,(R u65 Z227 65)⟩,⟨Z1139,Z4932,Z1139,Z1139⟩,⟨Z1951,(R Z6731 u74 74),Z1951,Z1951⟩,⟨(R u124 Z2984 124),(R Z7275 u74 74),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z380,Z4238,Z380,Z380⟩,⟨(R Z1359 u74 74),Z5213,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2146,(R Z6901 u74 74),Z2146,Z2146⟩,⟨Z3202,Z7378,Z3202,Z3202⟩⟩,⟨⟨Z622,Z4474,Z622,Z622⟩,⟨(R u32 Z1533 32),Z5800,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,(R Z7044 u74 74),Z2312,Z2312⟩,⟨Z3506,(R Z7503 u85 85),Z3506,Z3506⟩⟩,⟨⟨Z920,Z4734,Z920,Z920⟩,⟨(R u50 Z1726 50),Z6313,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u124 (R u116 Z2671 116) 124),(R Z7192 u74 74),(R u124 (R u116 Z2671 116) 124),(R u124 (R u116 Z2671 116) 124)⟩,⟨Z3739,Z7616,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z283,Z4082,Z7800,Z283⟩,⟨(R Z1173 u55 55),Z5059,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1988,(R Z6762 u74 74),Z1988,Z1988⟩,⟨Z3037,Z7300,Z3037,Z3037⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4298,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1406,Z5259,Z1406,Z1406⟩,⟨Z2199,Z6930,Z2199,Z2199⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7410,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z665 u73 73),Z4532,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1574 32),Z6050,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),(R Z7070 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3575,Z7526,Z3575,Z3575⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4768,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6397,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2750,(R Z7212 u74 74),Z2750,Z2750⟩,⟨Z3831,(R Z7651 u85 85),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3883,(R Z7696 u89 89),(R u65 Z62 65)⟩,⟨(R u116 Z1028 116),Z4809,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1858 116),(R Z6507 u89 89),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7236 u74 74) u85 85),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4154,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z5133,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z6803,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3132,(R (R Z7332 u85 85) u89 89),Z3132,Z3132⟩⟩,⟨⟨(R u9 Z524 9),Z4382,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1456 96),Z5432,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2236 u111 111),(R (R Z6971 u85 85) u89 89),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3393,(R Z7442 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z747,Z4618,Z747,Z747⟩,⟨(R u32 Z1629 32),(R Z6175 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),(R Z7121 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3654,Z7560,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z179,Z4006,(R Z7724 u89 89),Z179⟩,⟨Z1100,Z4915,Z1100,Z1100⟩,⟨Z1920,Z6642,Z1920,Z1920⟩,⟨(R u116 Z2879 116),(R Z7257 u74 74),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R Z349 u67 67),Z4206,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1316,Z5186,Z1316,Z1316⟩,⟨Z2084,(R Z6838 u89 89),Z2084,Z2084⟩,⟨Z3157,Z7354,Z3157,Z3157⟩⟩,⟨⟨Z590,Z4430,Z590,Z590⟩,⟨(R Z1515 u89 89),Z5499,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2275 112),Z6998,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3458,Z7482,Z3458,Z3458⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4674,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z6237,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2516 113),(R (R Z7177 u74 74) u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3683,Z7592,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z247,Z4056,Z7761,Z247⟩,⟨(R Z1143 u85 85),Z4953,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1957,(R Z6748 u74 74),Z1957,Z1957⟩,⟨(R Z2997 u114 114),(R Z7285 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z389,Z4254,Z389,Z389⟩,⟨Z1369,Z5218,Z1369,Z1369⟩,⟨Z2162,(R (R Z6905 u74 74) u85 85),Z2162,Z2162⟩,⟨(R (R Z3210 u110 110) u128 128),Z7390,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u9 Z630 9),Z4486,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1547 96),Z5954,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2318,(R Z7050 u74 74),Z2318,Z2318⟩,⟨Z3514,(R Z7509 u85 85),Z3514,Z3514⟩⟩,⟨⟨(R Z931 u114 114),Z4738,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1759 u114 114),(R Z6357 u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7197 u74 74),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3759,(R (R Z7633 u85 85) u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z288,Z4098,Z7824,Z288⟩,⟨Z1191,Z5065,Z1191,Z1191⟩,⟨Z2004,Z6766,Z2004,Z2004⟩,⟨(R u124 (R u116 Z3080 116) 124),(R Z7309 u89 89),(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4318,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R Z1410 u89 89),Z5263,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2206,(R Z6935 u89 89),Z2206,Z2206⟩,⟨Z3331,Z7418,Z3331,Z3331⟩⟩,⟨⟨(R Z670 u73 73),Z4546,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1578 32),Z6063,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),Z7075,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3613,Z7531,Z3613,Z3613⟩⟩,⟨⟨Z992,Z4773,Z992,Z992⟩,⟨Z1820,Z6409,Z1820,Z1820⟩,⟨Z2770,(R (R Z7216 u74 74) u89 89),Z2770,Z2770⟩,⟨Z3855,(R Z7659 u85 85),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3974,(R Z7702 u89 89),(R u65 Z68 65)⟩,⟨(R u116 Z1034 116),Z4854,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1866,(R Z6530 u89 89),Z1866,Z1866⟩,⟨Z2840,(R (R Z7241 u74 74) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z328,Z4170,Z328,Z328⟩,⟨(R u96 Z1241 96),Z5146,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z6810,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3138,(R Z7338 u85 85),Z3138,Z3138⟩⟩,⟨⟨Z544,Z4396,Z544,Z544⟩,⟨Z1476,Z5436,Z1476,Z1476⟩,⟨(R Z2240 u111 111),(R Z6977 u85 85),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3399,Z7450,Z3399,Z3399⟩⟩,⟨⟨Z762,Z4630,Z762,Z762⟩,⟨(R u32 Z1634 32),(R (R Z6190 u74 74) u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2461 48),Z7134,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3661,(R Z7573 u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z185,Z4018,Z7734,Z185⟩,⟨Z1104,Z4923,Z1104,Z1104⟩,⟨Z1930,(R Z6714 u74 74),Z1930,Z1930⟩,⟨(R u113 Z2930 113),(R Z7263 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z354,Z4218,Z354,Z354⟩,⟨Z1333,Z5200,Z1333,Z1333⟩,⟨Z2121,Z6864,Z2121,Z2121⟩,⟨Z3179,Z7360,Z3179,Z3179⟩⟩,⟨⟨(R Z612 u74 74),Z4444,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1519,Z5658,Z1519,Z1519⟩,⟨(R u124 (R u112 Z2285 112) 124),Z7029,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3464,Z7493,Z3464,Z3464⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4690,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6274,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u113 Z2520 113),(R Z7181 u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3710,Z7603,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z267,Z4064,Z7775,Z267⟩,⟨Z1147,Z4959,Z1147,Z1147⟩,⟨Z1966,(R (R Z6752 u74 74) u85 85),Z1966,Z1966⟩,⟨(R (R (R Z3023 u51 51) u57 57) u60 60),(R Z7292 u74 74),(R (R (R Z3023 u51 51) u57 57) u60 60),(R (R (R Z3023 u51 51) u57 57) u60 60)⟩⟩,⟨⟨Z398,Z4266,Z398,Z398⟩,⟨Z1375,Z5236,Z1375,Z1375⟩,⟨Z2176,(R Z6910 u74 74),Z2176,Z2176⟩,⟨(R Z3235 u55 55),(R Z7399 u85 85),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z647,Z4498,Z647,Z647⟩,⟨(R u96 Z1557 96),Z5978,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,(R Z7056 u85 85),Z2340,Z2340⟩,⟨Z3522,(R Z7514 u89 89),Z3522,Z3522⟩⟩,⟨⟨Z936,Z4749,Z936,Z936⟩,⟨(R Z1763 u114 114),Z6365,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7202 u74 74),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3763,(R (R Z7638 u85 85) u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z293,Z4114,Z293,Z293⟩,⟨(R Z1195 u85 85),Z5069,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2010,Z6771,Z2010,Z2010⟩,⟨(R u124 (R u116 Z3092 116) 124),Z7313,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R u9 Z460 9),Z4330,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1418 32),Z5272,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2212,Z6946,Z2212,Z2212⟩,⟨Z3351,(R Z7424 u85 85),Z3351,Z3351⟩⟩,⟨⟨Z692,Z4558,Z692,Z692⟩,⟨(R u96 Z1599 96),(R Z6102 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),(R Z7084 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3617,Z7537,Z3617,Z3617⟩⟩,⟨⟨(R Z1014 u52 52),Z4779,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1843 u52 52),Z6418,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2780,(R Z7220 u74 74),Z2780,Z2780⟩,⟨Z3869,(R Z7668 u85 85),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3984,(R Z7707 u89 89),Z158⟩,⟨(R (R Z1064 u17 17) u53 53),Z4905,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6558,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R Z7247 u74 74) u89 89),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z335,Z4186,Z335,Z335⟩,⟨(R u96 Z1247 96),Z5158,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R Z6828 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3147,(R Z7343 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4404,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1485,Z5442,Z1485,Z1485⟩,⟨(R u48 Z2247 48),(R Z6984 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3436,Z7456,Z3436,Z3436⟩⟩,⟨⟨(R Z772 u111 111),Z4650,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u32 Z1639 32),(R Z6197 u74 74),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2467 48),Z7153,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3668,(R Z7580 u89 89),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4028,Z7741,(R Z191 u67 67)⟩,⟨Z1133,Z4928,Z1133,Z1133⟩,⟨Z1943,(R Z6720 u89 89),Z1943,Z1943⟩,⟨(R u50 Z2963 50),(R Z7269 u74 74),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z375,Z4230,Z375,Z375⟩,⟨(R Z1355 u89 89),Z5208,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2135 u73 73),(R Z6889 u85 85),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3184,Z7370,Z3184,Z3184⟩⟩,⟨⟨(R Z617 u74 74),Z4454,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1523 32),Z5738,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2303,(R Z7039 u74 74),Z2303,Z2303⟩,⟨Z3500,Z7499,Z3500,Z3500⟩⟩,⟨⟨Z894,Z4714,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6290,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7188 u74 74),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3724,Z7609,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z275,Z4072,Z7781,Z275⟩,⟨Z1159,Z4996,Z1159,Z1159⟩,⟨(R Z1974 u110 110),(R Z6756 u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u124 Z3029 124),(R Z7296 u89 89),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z404,Z4282,Z404,Z404⟩,⟨Z1394,Z5242,Z1394,Z1394⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6916 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u119 Z3255 119),Z7403,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z654,Z4518,Z654,Z654⟩,⟨(R u96 Z1561 96),Z6026,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7061,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3536,(R Z7520 u89 89),Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4757,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6374,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2745 50),(R Z7206 u74 74),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3827,(R Z7643 u85 85),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z297,Z4130,Z297,Z297⟩,⟨(R u32 Z1210 32),Z5088,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2022 119),Z6778,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7321 u89 89),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z472,Z4346,Z472,Z472⟩,⟨(R u32 Z1430 32),Z5293,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2219,Z6951,Z2219,Z2219⟩,⟨Z3373,(R Z7429 u85 85),Z3373,Z3373⟩⟩,⟨⟨Z705,Z4574,Z705,Z705⟩,⟨(R u96 Z1603 96),Z6114,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),Z7092,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3632,Z7544,Z3632,Z3632⟩⟩,⟨⟨Z1018,Z4794,Z1018,Z1018⟩,⟨(R u116 Z1847 116),(R Z6458 u85 85),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2785 u114 114),(R Z7226 u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3875,(R Z7679 u85 85),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7692 u89 89),(R u65 Z29 65)⟩,⟨(R u116 Z1024 116),Z4804,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1854 116),(R Z6502 u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u119 Z2823 119),(R (R Z7231 u74 74) u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z309,Z4146,Z309,Z309⟩,⟨(R u32 Z1219 32),Z5116,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z6793,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3121,Z7329,Z3121,Z3121⟩⟩,⟨⟨Z518,Z4370,Z518,Z518⟩,⟨(R u96 Z1450 96),Z5314,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2230,Z6963,Z2230,Z2230⟩,⟨Z3388,(R Z7437 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z724,Z4602,Z724,Z724⟩,⟨(R u96 Z1608 96),Z6149,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R Z7117 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3647,Z7551,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3996,(R Z7715 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨Z1096,Z4911,Z1096,Z1096⟩,⟨Z1906,Z6618,Z1906,Z1906⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7254 u74 74),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z346,Z4198,Z346,Z346⟩,⟨Z1309,Z5178,Z1309,Z1309⟩,⟨(R u112 Z2076 112),(R Z6834 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3154,(R Z7350 u89 89),Z3154,Z3154⟩⟩,⟨⟨Z567,Z4418,Z567,Z567⟩,⟨Z1508,Z5468,Z1508,Z1508⟩,⟨(R u112 Z2269 112),(R Z6991 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3454,Z7471,Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4666,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),(R Z6214 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2485 112),(R Z7174 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3677,(R Z7587 u89 89),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4050,Z7752,(R u65 Z231 65)⟩,⟨Z1140,Z4933,Z1140,Z1140⟩,⟨Z1953,Z6732,Z1953,Z1953⟩,⟨(R u124 Z2985 124),(R Z7276 u74 74),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z382,Z4246,Z382,Z382⟩,⟨Z1360,Z5214,Z1360,Z1360⟩,⟨Z2156,(R Z6902 u74 74),Z2156,Z2156⟩,⟨(R (R Z3205 u110 110) u128 128),Z7380,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u9 Z624 9),Z4478,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1534 32),Z5883,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,(R Z7045 u74 74),Z2313,Z2313⟩,⟨Z3509,(R Z7504 u85 85),Z3509,Z3509⟩⟩,⟨⟨Z921,Z4735,Z921,Z921⟩,⟨(R (R Z1734 u2 2) u33 33),Z6314,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u124 (R u116 Z2672 116) 124),(R Z7193 u74 74),(R u124 (R u116 Z2672 116) 124),(R u124 (R u116 Z2672 116) 124)⟩,⟨Z3741,Z7617,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z284,Z4086,Z7801,Z284⟩,⟨Z1180,Z5060,Z1180,Z1180⟩,⟨Z1990,(R Z6763 u74 74),Z1990,Z1990⟩,⟨Z3038,Z7305,Z3038,Z3038⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4306,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R Z1407 u89 89),Z5260,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2203,Z6932,Z2203,Z2203⟩,⟨Z3320,(R Z7412 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z666 u73 73),Z4534,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1575 32),(R Z6054 u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),(R Z7071 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3589,Z7528,Z3589,Z3589⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4769,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6398,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u50 Z2753 50),(R Z7213 u74 74),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3832,(R Z7653 u85 85),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3884,(R Z7697 u89 89),(R u65 Z64 65)⟩,⟨Z1029,Z4816,Z1029,Z1029⟩,⟨(R u116 Z1860 116),(R Z6514 u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7238 u74 74) u89 89),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4158,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z5141,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6804,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3133,(R Z7334 u85 85),Z3133,Z3133⟩⟩,⟨⟨(R u9 Z525 9),Z4386,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u124 (R u96 Z1457 96) 124),Z5433,(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨(R Z2237 u111 111),(R Z6972 u85 85),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3394,(R Z7443 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z748,Z4624,Z748,Z748⟩,⟨(R u32 Z1630 32),(R Z6177 u74 74),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2458 48),(R Z7123 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3656,Z7564,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z180,Z4008,(R Z7726 u89 89),Z180⟩,⟨Z1101,Z4916,Z1101,Z1101⟩,⟨Z1922,Z6650,Z1922,Z1922⟩,⟨(R u113 Z2921 113),(R Z7258 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4210,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1317,Z5194,Z1317,Z1317⟩,⟨Z2110,Z6841,Z2110,Z2110⟩,⟨Z3158,Z7355,Z3158,Z3158⟩⟩,⟨⟨Z591,Z4434,Z591,Z591⟩,⟨(R Z1516 u85 85),Z5501,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2279 112),Z7004,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3460,(R Z7489 u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4678,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),(R Z6246 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2517 113),(R Z7178 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3684,Z7594,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z261,Z4058,Z7767,Z261⟩,⟨(R Z1144 u85 85),Z4956,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1960,(R Z6749 u74 74),Z1960,Z1960⟩,⟨Z2999,(R Z7286 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z391,Z4258,Z391,Z391⟩,⟨Z1371,Z5220,Z1371,Z1371⟩,⟨Z2164,(R (R Z6906 u74 74) u89 89),Z2164,Z2164⟩,⟨Z3211,Z7395,Z3211,Z3211⟩⟩,⟨⟨(R u9 Z631 9),Z4490,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1548 96),Z5955,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2319,(R Z7051 u74 74),Z2319,Z2319⟩,⟨Z3515,(R Z7511 u85 85),Z3515,Z3515⟩⟩,⟨⟨(R Z932 u114 114),Z4740,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1760,(R Z6358 u89 89),Z1760,Z1760⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7199 u74 74),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3760,(R (R Z7634 u85 85) u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z289,Z4100,Z7832,Z289⟩,⟨(R u119 Z1192 119),Z5066,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2006 119),(R Z6767 u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u124 Z3081 124),Z7310,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4320,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R Z1412 u89 89),Z5264,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2208,Z6939,Z2208,Z2208⟩,⟨Z3335,Z7421,Z3335,Z3335⟩⟩,⟨⟨Z676,Z4550,Z676,Z676⟩,⟨(R u32 Z1579 32),Z6065,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),Z7080,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3614,Z7532,Z3614,Z3614⟩⟩,⟨⟨Z997,Z4776,Z997,Z997⟩,⟨Z1822,Z6410,Z1822,Z1822⟩,⟨Z2774,(R Z7217 u74 74),Z2774,Z2774⟩,⟨Z3861,(R Z7660 u85 85),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3976,(R Z7703 u89 89),(R u65 Z71 65)⟩,⟨(R u116 Z1035 116),Z4859,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1871,Z6541,Z1871,Z1871⟩,⟨(R (R Z2861 u52 52) u55 55),(R (R Z7243 u74 74) u89 89),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z329,Z4172,Z329,Z329⟩,⟨(R u96 Z1242 96),Z5147,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),Z6816,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3139,(R Z7340 u85 85),Z3139,Z3139⟩⟩,⟨⟨Z545,Z4398,Z545,Z545⟩,⟨Z1477,Z5437,Z1477,Z1477⟩,⟨(R Z2241 u111 111),(R Z6981 u85 85),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3432,Z7452,Z3432,Z3432⟩⟩,⟨⟨Z764,Z4634,Z764,Z764⟩,⟨(R u32 Z1636 32),(R (R Z6191 u74 74) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2462 48),Z7138,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3663,(R Z7577 u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4022,Z7736,(R Z188 u67 67)⟩,⟨Z1105,Z4924,Z1105,Z1105⟩,⟨Z1931,Z6717,Z1931,Z1931⟩,⟨(R u113 Z2933 113),(R Z7264 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z366,Z4222,Z366,Z366⟩,⟨Z1348,Z5202,Z1348,Z1348⟩,⟨(R Z2131 u73 73),(R Z6884 u74 74),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3180,Z7363,Z3180,Z3180⟩⟩,⟨⟨(R Z613 u74 74),Z4446,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1520 32),Z5712,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z7030,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3465,Z7494,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4692,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6282,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7183 u74 74),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3715,Z7604,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4066,Z7777,(R (R Z268 u2 2) u5 5)⟩,⟨Z1148,Z4960,Z1148,Z1148⟩,⟨Z1969,(R (R Z6753 u74 74) u89 89),Z1969,Z1969⟩,⟨(R (R Z3025 u51 51) u57 57),Z7293,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z400,Z4270,Z400,Z400⟩,⟨Z1376,Z5237,Z1376,Z1376⟩,⟨(R Z2183 u110 110),(R Z6912 u74 74),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3236 u55 55),(R Z7400 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z648,Z4506,Z648,Z648⟩,⟨(R u96 Z1558 96),(R Z5982 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,(R Z7057 u89 89),Z2341,Z2341⟩,⟨Z3524,(R Z7515 u89 89),Z3524,Z3524⟩⟩,⟨⟨Z941,Z4751,Z941,Z941⟩,⟨Z1765,Z6366,Z1765,Z1765⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7203 u74 74) u85 85),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3764,(R (R Z7640 u85 85) u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z294,Z4122,Z294,Z294⟩,⟨Z1201,Z5071,Z1201,Z1201⟩,⟨(R u119 Z2013 119),Z6774,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u124 (R u116 Z3093 116) 124),Z7317,(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨(R u9 Z462 9),Z4334,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u32 Z1419 32),Z5277,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2214,(R Z6948 u89 89),Z2214,Z2214⟩,⟨Z3352,(R Z7425 u85 85),Z3352,Z3352⟩⟩,⟨⟨Z694,Z4562,Z694,Z694⟩,⟨(R u96 Z1600 96),Z6106,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),Z7085,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3618,Z7539,Z3618,Z3618⟩⟩,⟨⟨(R Z1015 u52 52),Z4782,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1844 u52 52),Z6429,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2781 u114 114),(R Z7222 u74 74),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3870,(R Z7670 u85 85),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3986,(R Z7709 u89 89),Z159⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4906,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6566,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2866 u52 52),(R Z7248 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z336,Z4190,Z336,Z336⟩,⟨Z1250,Z5160,Z1250,Z1250⟩,⟨(R u112 Z2070 112),(R Z6829 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3150,(R Z7344 u89 89),Z3150,Z3150⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4406,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1486,Z5454,Z1486,Z1486⟩,⟨(R u48 Z2249 48),(R Z6985 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3437,Z7460,Z3437,Z3437⟩⟩,⟨⟨(R Z773 u111 111),Z4654,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u32 Z1642 32),(R Z6198 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2469 48),Z7155,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3670,(R Z7581 u89 89),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4030,Z7743,(R Z192 u67 67)⟩,⟨Z1134,Z4929,Z1134,Z1134⟩,⟨Z1945,Z6723,Z1945,Z1945⟩,⟨(R u50 Z2964 50),(R Z7270 u74 74),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z377,Z4232,Z377,Z377⟩,⟨(R (R Z1356 u74 74) u89 89),Z5209,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2136,(R Z6890 u89 89),Z2136,Z2136⟩,⟨Z3189,Z7372,Z3189,Z3189⟩⟩,⟨⟨Z618,Z4462,Z618,Z618⟩,⟨(R u32 Z1530 32),Z5743,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2305,(R Z7040 u74 74),Z2305,Z2305⟩,⟨Z3501,Z7500,Z3501,Z3501⟩⟩,⟨⟨(R u50 Z896 50),Z4718,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1712,Z6293,Z1712,Z1712⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7189 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3733,Z7611,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z276,Z4074,Z7788,Z276⟩,⟨Z1160,Z5007,Z1160,Z1160⟩,⟨(R Z1975 u110 110),(R Z6757 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u124 Z3031 124),Z7297,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z405,Z4286,Z405,Z405⟩,⟨Z1395,Z5247,Z1395,Z1395⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6921 u89 89),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7404,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z658,Z4522,Z658,Z658⟩,⟨Z1570,(R Z6034 u74 74),Z1570,Z1570⟩,⟨(R (R Z2345 u110 110) u111 111),Z7063,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3540,(R Z7521 u89 89),Z3540,Z3540⟩⟩,⟨⟨Z967,Z4758,Z967,Z967⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6381,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2746 50),(R Z7207 u74 74),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3828,(R Z7645 u85 85),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z298,Z4134,Z298,Z298⟩,⟨(R u32 Z1212 32),Z5089,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2025 u111 111),Z6780,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3105,Z7322,Z3105,Z3105⟩⟩,⟨⟨Z475,Z4350,Z475,Z475⟩,⟨(R u96 Z1440 96),Z5298,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,Z6954,Z2223,Z2223⟩,⟨Z3378,(R Z7433 u85 85),Z3378,Z3378⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4582,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1604 96),(R Z6122 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),(R Z7096 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3639,Z7545,Z3639,Z3639⟩⟩,⟨⟨(R u116 Z1019 116),Z4799,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1848,(R Z6462 u85 85),Z1848,Z1848⟩,⟨(R Z2786 u114 114),(R (R (R Z7227 u74 74) u85 85) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3876,(R Z7681 u85 85),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32962 ok32962)
