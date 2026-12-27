import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s21603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298086856935755857978) (lf 57349) (lf 57349)) (node (lf 67624193450011) (lf 9076599799773481287688) (lf 67624193450011) (lf 67624193450011)) (node (lf 17114587295) (lf 891795194558070806) (lf 17114587295) (lf 17114587295)) (lf 3309861)) (node (node (lf 47832447049751) (lf 1318924) (lf 47832447049751) (lf 47832447049751)) (node (lf 46734412128261) (lf 135247849668620) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129722466349) (lf 7748434241857140441124) (lf 62129722466349) (lf 62129722466349)) (lf 3457393)) (node (node (lf 125355869667493) (lf 141298250924068) (lf 125355869667493) (lf 125355869667493)) (node (lf 61029271330831) (lf 945863679390810126) (lf 61029271330831) (lf 61029271330831)) (node (lf 9298262528114529304756) (lf 945853785665323058) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 7895918118056491204636)) (node (node (lf 102816619602099) (lf 747672307484426248) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076770979996205891734) (lf 11946278962) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827243729007) (lf 1108015258624966764) (lf 69827243729007) (lf 69827243729007)) (lf 8043735266125826129950))) (node (node (node (lf 4764917767) (lf 9150666036628746534988) (lf 4764917767) (lf 4764917767)) (node (lf 8389107741) (lf 1062924286232985608) (lf 8389107741) (lf 8389107741)) (node (lf 2105565) (lf 1107967979624972310) (lf 2105565) (lf 2105565)) (lf 3473729)) (node (node (lf 972878685320454294) (lf 1318926) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12027664488512367419398) (lf 16375513102) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 139104127393965) (lf 9076743930354720194596) (lf 139104127393965) (lf 139104127393965)) (lf 3244411)) (node (node (lf 11879653543) (lf 141299190448178) (lf 11879653543) (lf 11879653543)) (node (lf 14027448521) (lf 135247849668622) (lf 14027448521) (lf 14027448521)) (node (lf 140204310192311) (lf 1062957271447322692) (lf 140204310192311) (lf 140204310192311)) (lf 8043600157037493141532)) (node (node (lf 134702859460787) (lf 945830694041534472) (lf 134702859460787) (lf 134702859460787)) (node (lf 14564368537) (lf 14093533258) (lf 14564368537) (lf 14564368537)) (lf 2105593) (lf 8043618180232095678508))) (node (node (node (lf 109961364504713) (lf 9298239990318203011150) (lf 109961364504713) (lf 109961364504713)) (node (lf 12819292319) (lf 13153894412) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 91266847391770) (lf 16443613413) (lf 16443613413)) (lf 3195211)) (node (node (lf 120958896832669) (lf 13154656324) (lf 120958896832669) (lf 120958896832669)) (node (lf 14027399365) (lf 115454224056334) (lf 14027399365) (lf 14027399365)) (node (lf 16174948529) (lf 9076680881059448520742) (lf 16174948529) (lf 16174948529)) (lf 8043483056850111528976)) (node (node (lf 1417261) (lf 108862456578118) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 115458787917846) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827377979451) (lf 945864778902487110) (lf 69827377979451) (lf 69827377979451)) (lf 8043735265026314502172)) (node (node (lf 135802102669479) (lf 137448081276936) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021967399051474) (lf 801723200399687702) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3178765) (lf 8043708253324154880046))) (node (node (node (lf 44531361882121) (lf 10805583946) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564833) (lf 945847186716147724) (lf 1564833) (lf 1564833)) (node (lf 16712081609) (lf 134148203823130) (lf 16712081609) (lf 16712081609)) (lf 3178841)) (node (node (lf 270361) (lf 1098966829831716886) (lf 270361) (lf 270361)) (node (lf 100344237589254090412032012) (lf 91264431472654) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727329169461) (lf 1098969576329035814) (lf 68727329169461) (lf 68727329169461)) (lf 8043492068447412797464)) (node (node (lf 7583703085) (lf 141301337931858) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003799) (lf 135250937036836) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372076526007534436538) (lf 115456103563338) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 8043591150937750011934)) (node (node (lf 8120639541) (lf 6125057697579801018376) (lf 8120639541) (lf 8120639541)) (node (lf 16980353237) (lf 747680008897871894) (lf 16980353237) (lf 16980353237)) (lf 3424537) (lf 9372026952319524274228)))) (node (node (node (node (lf 4630585349) (lf 9150566947541339553850) (lf 4630585349) (lf 4630585349)) (node (lf 12819325107) (lf 9076680864566774104072) (lf 12819325107) (lf 12819325107)) (node (lf 761937) (lf 9076689879462610255894) (lf 761937) (lf 761937)) (lf 3506473)) (node (node (lf 118208171548823) (lf 141298384551948) (lf 118208171548823) (lf 118208171548823)) (node (lf 1459212463588810756) (lf 1098993765584617484) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 132507057873101) (lf 891802891139465252) (lf 132507057873101) (lf 132507057873101)) (lf 3178869)) (node (node (lf 2751782919) (lf 891803994342080550) (lf 2751782919) (lf 2751782919)) (node (lf 14899871951) (lf 1126007667169984526) (lf 14899871951) (lf 14899871951)) (node (lf 69827109511255) (lf 9076861031641613434930) (lf 69827109511255) (lf 69827109511255)) (lf 9297870667660967264284)) (node (node (lf 1089973376620331187) (lf 1062924286097981448) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8120901717) (lf 115461874925636) (lf 8120901717) (lf 8120901717)) (node (lf 140204578889919) (lf 1126034055449444462) (lf 140204578889919) (lf 140204578889919)) (lf 9298140884738121613342))) (node (node (node (lf 13745036271621) (lf 9372062994310682837068) (lf 13745036271621) (lf 13745036271621)) (node (lf 12685058221) (lf 1125974681821495304) (lf 12685058221) (lf 12685058221)) (node (lf 1777825) (lf 801730896981164058) (lf 1777825) (lf 1777825)) (lf 3178821)) (node (node (lf 50029859676187) (lf 141300532297742) (lf 50029859676187) (lf 50029859676187)) (node (lf 14362935495) (lf 747680004065902606) (lf 14362935495) (lf 14362935495)) (node (lf 7584210991) (lf 9224434976534976888868) (lf 7584210991) (lf 7584210991)) (lf 3391869)) (node (node (lf 11879653541) (lf 945863684692525124) (lf 11879653541) (lf 11879653541)) (node (lf 1728595) (lf 1108000964973576206) (lf 1728595) (lf 1728595)) (node (lf 1144050661371592886) (lf 1126007667170033732) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7600896313666168111132)) (node (node (lf 1098981675520925874) (lf 1107960283042791432) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 67626206978075) (lf 16778215498) (lf 67626206978075) (lf 67626206978075)) (lf 3227907) (lf 9371864818334892130348))) (node (node (node (lf 24740957921293) (lf 9372081013107238862932) (lf 24740957921293) (lf 24740957921293)) (node (lf 17114325151) (lf 738672804676943884) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 1098976173398310938) (lf 16443547813) (lf 16443547813)) (lf 3342667)) (node (node (lf 34636696870927) (lf 15839010924) (lf 34636696870927) (lf 34636696870927)) (node (lf 50033081294923) (lf 747687700647411726) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443662547) (lf 9224263840848648126502) (lf 16443662547) (lf 16443662547)) (lf 8043492064049366286352)) (node (node (lf 11879686309) (lf 1157560357452955718) (lf 11879686309) (lf 11879686309)) (node (lf 119311307530437) (lf 13288128538) (lf 119311307530437) (lf 119311307530437)) (node (lf 1702428837122097210) (lf 1126008766681661510) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 9298140883638609985564)) (node (node (lf 135801968418967) (lf 7231799291609604079624) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241869909) (lf 6125057705276382412822) (lf 6241869909) (lf 6241869909)) (lf 3211535) (lf 9372080992216517935150))) (node (node (node (lf 114359947894920) (lf 141296371073032) (lf 114359947894920) (lf 114359947894920)) (node (lf 1548449) (lf 1125991174495322124) (lf 1548449) (lf 1548449)) (node (lf 136355549839560) (lf 1099008059235991578) (lf 136355549839560) (lf 136355549839560)) (lf 3440993)) (node (node (lf 1319065) (lf 141300532297754) (lf 1319065) (lf 1319065)) (node (lf 1062970472298815684) (lf 1098969576328445966) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104664576181) (lf 7748515314347014651954) (lf 139104664576181) (lf 139104664576181)) (lf 9372026936926361485336)) (node (node (lf 11879702697) (lf 141303082762348) (lf 11879702697) (lf 11879702697)) (node (lf 119311441649815) (lf 11140677670) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366077) (lf 1126029657402867786) (lf 68727329366077) (lf 68727329366077)) (lf 7527109338470707314718)) (node (node (lf 12416639157) (lf 8707601867903835865096) (lf 12416639157) (lf 12416639157)) (node (lf 6376087583) (lf 7231925400095752077334) (lf 6376087583) (lf 6376087583)) (lf 3195163) (lf 9371864823832450269238)))) (node (node (node (node (lf 1006706695) (lf 9372080998813587701818) (lf 1006706695) (lf 1006706695)) (node (lf 4094124085) (lf 9002902895471056437256) (lf 4094124085) (lf 4094124085)) (node (lf 106390194915959185433296928) (lf 1125982378402594838) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3277107)) (node (node (lf 117658348617879) (lf 17247584268) (lf 117658348617879) (lf 117658348617879)) (node (lf 125908377247941) (lf 11140382734) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307900154029) (lf 9076689887159191650340) (lf 130307900154029) (lf 130307900154029)) (lf 3408249)) (node (node (lf 12215189671) (lf 91270270533670) (lf 12215189671) (lf 12215189671)) (node (lf 5436465169) (lf 108859033698318) (lf 5436465169) (lf 5436465169)) (node (lf 8523800631) (lf 9224480020227832070194) (lf 8523800631) (lf 8523800631)) (lf 6862963500321660567580)) (node (node (lf 1482805) (lf 9126920200) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 137452107808836) (lf 8120901657) (lf 8120901657)) (lf 1153061708849987774) (lf 9371765736944066543656))) (node (node (node (lf 79790579942186610048679940) (lf 8855401038958056620110) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8523341883) (lf 91262015356940) (lf 8523341883) (lf 8523341883)) (node (lf 1925349) (lf 945846087204503578) (lf 1925349) (lf 1925349)) (lf 3293509)) (node (node (lf 1270064576834273307) (lf 17247879182) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12101460473106039078920) (lf 1062931982679457806) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8523735119) (lf 801731998103519270) (lf 8523735119) (lf 8523735119)) (lf 3506557)) (node (node (lf 12550791341) (lf 1098986072023400516) (lf 12550791341) (lf 12550791341)) (node (lf 185823505596499) (lf 134148204118030) (lf 185823505596499) (lf 185823505596499)) (node (lf 13872528070710259286072) (lf 9224317900536851087428) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 8855274910680699322396)) (node (node (lf 1499191) (lf 97865662087176) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 15838593132) (lf 67626072694859) (lf 67626072694859)) (lf 3326211) (lf 9298140892434703007788))) (node (node (node (lf 9887797112474236461060) (lf 9298239996915272777818) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 499761) (lf 91262015455244) (lf 499761) (lf 499761)) (node (lf 909351) (lf 945863679390810138) (lf 909351) (lf 909351)) (lf 3162451)) (node (node (lf 104464343359638) (lf 17248977012) (lf 104464343359638) (lf 104464343359638)) (node (lf 1679437) (lf 90164919828494) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 1125991174495617062) (lf 16577880243) (lf 16577880243)) (lf 9371864802941729341456)) (node (node (lf 61026049777679) (lf 141303082745930) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771141) (lf 16509747226) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204578791643) (lf 1062958371093446726) (lf 140204578791643) (lf 140204578791643)) (lf 6862945487022662680606)) (node (node (lf 9076653869361651925158) (lf 9002686722688942260232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 8707601875600417259542) (lf 8389369941) (lf 8389369941)) (lf 3440913) (lf 9298077846437966217268))) (node (node (node (lf 1237015) (lf 891801246032773128) (lf 1237015) (lf 1237015)) (node (lf 2105529) (lf 891820483057057804) (lf 2105529) (lf 2105529)) (node (lf 136355549610152) (lf 7231871364596804927524) (lf 136355549610152) (lf 136355549610152)) (lf 3539297)) (node (node (lf 1315079681447624741) (lf 141301337702426) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 129757137707204) (lf 97861501337614) (lf 129757137707204) (lf 129757137707204)) (node (lf 136905641074869) (lf 9224254840246463135794) (lf 136905641074869) (lf 136905641074869)) (lf 6420178592157042720796)) (node (node (lf 11879686289) (lf 1157562559026380908) (lf 11879686289) (lf 11879686289)) (node (lf 118211661586583) (lf 134151559610406) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792886373586534460) (lf 1108019656671526986) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 8043618172535514284062)) (node (node (lf 12416622761) (lf 8707610875103090622472) (lf 12416622761) (lf 12416622761)) (node (lf 14967070935) (lf 801723204426416150) (lf 14967070935) (lf 14967070935)) (lf 3326235) (lf 8043744286519220420662)))) (node (node (node (node (lf 1543626759) (lf 9298086866831360507980) (lf 1543626759) (lf 1543626759)) (node (lf 4094074909) (lf 8707809033486695284744) (lf 4094074909) (lf 4094074909)) (node (lf 2105567) (lf 1062931982814380054) (lf 2105567) (lf 2105567)) (lf 3506487)) (node (node (lf 10330428900450345598984) (lf 141303082745868) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 125358554284229) (lf 606222) (lf 125358554284229) (lf 125358554284229)) (node (lf 139104396091565) (lf 1107975676206071844) (lf 139104396091565) (lf 139104396091565)) (lf 3506553)) (node (node (lf 10920724719606218145800) (lf 1157532868319674418) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7583965257) (lf 115454224449550) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672215) (lf 891820485741428804) (lf 140204444672215) (lf 140204444672215)) (lf 6862999529118679597084)) (node (node (lf 64324987412517) (lf 801715503818194952) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885015) (lf 13288456262) (lf 16711885015) (lf 16711885015)) (lf 1056889) (lf 8855220876281263800364))) (node (node (node (lf 110511187435657) (lf 9150566958536455831630) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819325103) (lf 115454223958028) (lf 12819325103) (lf 12819325103)) (node (lf 1941733) (lf 1125990074983677978) (lf 1941733) (lf 1941733)) (lf 3457353)) (node (node (lf 10478164998020239958042) (lf 11007172644) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14027399367) (lf 1125982378402168846) (lf 14027399367) (lf 14027399367)) (node (lf 111225898279995991998988336) (lf 9076599816266155704358) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3506559)) (node (node (lf 1532079) (lf 141300532330566) (lf 1532079) (lf 1532079)) (node (lf 133055269994707) (lf 1126034055449444366) (lf 133055269994707) (lf 133055269994707)) (node (lf 16712114361) (lf 1126007667170328644) (lf 16712114361) (lf 16712114361)) (lf 8043681221830785957916)) (node (node (lf 65424633258007) (lf 115457848393736) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139091) (lf 16778215534) (lf 138003542139091) (lf 138003542139091)) (lf 3482023) (lf 8855355985369596788782))) (node (node (node (lf 43432789811215) (lf 9372081028500401651824) (lf 43432789811215) (lf 43432789811215)) (node (lf 96718788214909369626001440) (lf 1062939679260966924) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1612353545167224870) (lf 108859033698330) (lf 1612353545167224870) (lf 1612353545167224870)) (lf 3293523)) (node (node (lf 999903581619609750) (lf 17249026170) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 42336231399437) (lf 1107975676205760526) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 9224317884044176670758) (lf 2007157) (lf 2007157)) (lf 6862891440528599253016)) (node (node (lf 3288719377) (lf 137449758998602) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269854716114) (lf 108862657576996) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372081034555501134010) (lf 1126008766681956422) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 8043555122140730982430)) (node (node (lf 9076653868811560468630) (lf 891787497707880456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 7231871356900223533078) (lf 8389369885) (lf 8389369885)) (lf 3211543) (lf 9298113875234985246772))) (node (node (node (lf 47830433718279) (lf 1098966828892192776) (lf 47830433718279) (lf 47830433718279)) (node (lf 9445588753034933305504) (lf 1098987168514752524) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2056427) (lf 8707610890496253411364) (lf 2056427) (lf 2056427)) (lf 3285391)) (node (node (lf 99517413531813) (lf 1157533966891794468) (lf 99517413531813) (lf 99517413531813)) (node (lf 43435743043599) (lf 1098976173398310926) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298276040563618513108) (lf 97863917453362) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 7379409283991684235292)) (node (node (lf 1466419) (lf 1126035157578367094) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 108863597101106) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 9003074072938827055186) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 9371783745845017919518)) (node (node (lf 1531963) (lf 7231925392399170682888) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 882787997719232534) (lf 17114587351) (lf 17114587351)) (lf 3490077) (lf 8043681238323460374586))))) (node (node (node (node (node (lf 17314136068) (lf 9371873833230728282170) (lf 17314136068) (lf 17314136068)) (node (lf 67623924949019) (lf 882780298721918984) (lf 67623924949019) (lf 67623924949019)) (node (lf 778333) (lf 7748524306153106620438) (lf 778333) (lf 778333)) (lf 3326245)) (node (node (lf 10256777044239291973655) (lf 2105356) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1459212463857270853) (lf 137447141359628) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 68726792233005) (lf 882795691884707876) (lf 68726792233005) (lf 68726792233005)) (lf 3482023)) (node (node (lf 125356406538405) (lf 1098968479837356068) (lf 125356406538405) (lf 125356406538405)) (node (lf 122059751022790) (lf 1062957271447273486) (lf 122059751022790) (lf 122059751022790)) (node (lf 9298276040562678857908) (lf 9076743938051301589042) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 8043492070646436053020)) (node (node (lf 133602945179827) (lf 801715503818178568) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 137450899849266) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975227999) (lf 1126029657402884204) (lf 69826975227999) (lf 69826975227999)) (lf 8043744273325080887326))) (node (node (node (lf 4765048839) (lf 9298239989218691383372) (lf 4765048839) (lf 4765048839)) (node (lf 12685107381) (lf 9003074032256896827400) (lf 12685107381) (lf 12685107381)) (node (lf 1810593) (lf 1125982378402889750) (lf 1810593) (lf 1810593)) (lf 3506497)) (node (node (lf 7969822190145161576584) (lf 2105358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 118211393167559) (lf 16509747214) (lf 118211393167559) (lf 118211393167559)) (node (lf 9298240007368016167116) (lf 9224317882944665042980) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3277179)) (node (node (lf 12416524455) (lf 1157560356110778418) (lf 12416524455) (lf 12416524455)) (node (lf 16174948559) (lf 137447141359630) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371822294) (lf 107759522103364) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 9371765730346996776988)) (node (node (lf 134702322573477) (lf 1062924286097997832) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564270233) (lf 901194) (lf 14564270233) (lf 14564270233)) (lf 2105585) (lf 7600977387255553949740))) (node (node (node (lf 109962438246537) (lf 9372026966613175435342) (lf 109962438246537) (lf 109962438246537)) (node (lf 17114325175) (lf 13288128524) (lf 17114325175) (lf 17114325175)) (node (lf 15906676933) (lf 1125991174495322138) (lf 15906676933) (lf 15906676933)) (lf 3244363)) (node (node (lf 17044242358287) (lf 13288874054) (lf 17044242358287) (lf 17044242358287)) (node (lf 119310502109321) (lf 7382188046) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153054011597390000) (lf 891803993067012134) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 6346391609265000529936)) (node (node (lf 59926403915789) (lf 141300532625478) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158341) (lf 11006148634) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727731871803) (lf 108859033731142) (lf 68727731871803) (lf 68727731871803)) (lf 8043744272225569259548)) (node (node (lf 105015642841255) (lf 6051207670890045292552) (lf 105015642841255) (lf 105015642841255)) (node (lf 137453853442267) (lf 1062931982679490582) (lf 137453853442267) (lf 137453853442267)) (lf 3244301) (lf 8855364992568851546158))) (node (node (node (lf 82209907429036952849072140) (lf 134151224172660) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105535) (lf 91266847391756) (lf 2105535) (lf 2105535)) (node (lf 16712081577) (lf 115456103563290) (lf 16712081577) (lf 16712081577)) (lf 3318163)) (node (node (lf 270353) (lf 1157560354231730198) (lf 270353) (lf 270353)) (node (lf 100344827939109294114947084) (lf 945847186716147726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1675405039931916340) (lf 1125991174495911974) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 9371765728147973521432)) (node (node (lf 3288670225) (lf 1108000967859552338) (lf 3288670225) (lf 3288670225)) (node (lf 65427317907479) (lf 97867675353126) (lf 65427317907479) (lf 65427317907479)) (node (lf 2072701) (lf 1108000964973576266) (lf 2072701) (lf 2072701)) (lf 6863008537417445982238)) (node (node (lf 3825541145) (lf 6567779555349635563528) (lf 3825541145) (lf 3825541145)) (node (lf 6376087639) (lf 9002758787979561713686) (lf 6376087639) (lf 6376087639)) (lf 3473689) (lf 9372080995515052818484)))) (node (node (node (node (lf 2483134469) (lf 9298140900131284402234) (lf 2483134469) (lf 2483134469)) (node (lf 138001528610995) (lf 9224254817156718952456) (lf 138001528610995) (lf 138001528610995)) (node (lf 1056857) (lf 82470754664470) (lf 1056857) (lf 1056857)) (lf 3391789)) (node (node (lf 118209782161559) (lf 107762944606220) (lf 118209782161559) (lf 118209782161559)) (node (lf 1459212463857246212) (lf 1108000964973576204) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 132507057873069) (lf 8707755005684329529380) (lf 132507057873069) (lf 132507057873069)) (lf 3309941)) (node (node (lf 3691307015) (lf 1157533967026012198) (lf 3691307015) (lf 3691307015)) (node (lf 122059751022790) (lf 108856617779214) (lf 122059751022790) (lf 122059751022790)) (node (lf 8121147447) (lf 1098976173398802482) (lf 8121147447) (lf 8121147447)) (lf 9371657643955939688476)) (node (node (lf 133053122248883) (lf 1098953083653816328) (lf 133053122248883) (lf 133053122248883)) (node (lf 5973385241) (lf 13154238532) (lf 5973385241) (lf 5973385241)) (node (lf 1153061709118619870) (lf 1126035154961088622) (lf 1153061709118619870) (lf 1153061709118619870)) (lf 9371927861033094037534))) (node (node (node (lf 22541666230281) (lf 9372081008709192351820) (lf 22541666230281) (lf 22541666230281)) (node (lf 16980091061) (lf 9224479997138087886856) (lf 16980091061) (lf 16980091061)) (node (lf 2105553) (lf 882795691481792538) (lf 2105553) (lf 2105553)) (lf 3195205)) (node (node (lf 50031738724379) (lf 10805133326) (lf 50031738724379) (lf 50031738724379)) (node (lf 14362984647) (lf 801723200399654926) (lf 14362984647) (lf 14362984647)) (node (lf 69826572574799) (lf 1125990074984284196) (lf 69826572574799) (lf 69826572574799)) (lf 3416479)) (node (node (lf 101716168319113) (lf 1157540566109143108) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033618231379) (lf 1126015363751493646) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050111280234678) (lf 945863681269973060) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 7822257242551085383708)) (node (node (lf 1098979476296319140) (lf 1125974681820708872) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232909905947) (lf 14093762642) (lf 52232909905947) (lf 52232909905947)) (lf 3260675) (lf 8855364991469339918380))) (node (node (node (lf 42333143965709) (lf 9298239994716249522262) (lf 42333143965709) (lf 42333143965709)) (node (lf 516157) (lf 747680004065902604) (lf 516157) (lf 516157)) (node (lf 15369543845) (lf 1107983372787269658) (lf 15369543845) (lf 15369543845)) (lf 3391821)) (node (node (lf 52228882915343) (lf 17248911468) (lf 52228882915343) (lf 52228882915343)) (node (lf 181424653697099) (lf 801730896981164046) (lf 181424653697099) (lf 181424653697099)) (node (lf 16443662515) (lf 945847186716442662) (lf 16443662515) (lf 16443662515)) (lf 9371765723749927010320)) (node (node (lf 15906218149) (lf 1157562556476244038) (lf 15906218149) (lf 15906218149)) (node (lf 121510330785989) (lf 606234) (lf 121510330785989) (lf 121510330785989)) (node (lf 1702429936633724986) (lf 945864780781600838) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 9371927859933582409756)) (node (node (lf 135802505322663) (lf 7305586267904576503816) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869901) (lf 7231862349700968775702) (lf 6241869901) (lf 6241869901)) (lf 3244303) (lf 9371765743541136310324))) (node (node (node (lf 114361021759633) (lf 10805641224) (lf 114361021759633) (lf 114361021759633)) (node (lf 2105533) (lf 97861501337612) (lf 2105533) (lf 2105533)) (node (lf 136355549839528) (lf 137447141654554) (lf 136355549839528) (lf 136355549839528)) (lf 3473761)) (node (node (lf 1319057) (lf 10805133338) (lf 1319057) (lf 1319057)) (node (lf 120960239378628) (lf 1107976775717404686) (lf 120960239378628) (lf 120960239378628)) (node (lf 139104933028069) (lf 8707746006181656166450) (lf 139104933028069) (lf 139104933028069)) (lf 9372080980121890029592)) (node (node (lf 11879702673) (lf 1157559260491448428) (lf 11879702673) (lf 11879702673)) (node (lf 122609976631495) (lf 115459861659686) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672658419772) (lf 134148204118090) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 7600896314765679738910)) (node (node (lf 12416639145) (lf 9002749773083725561864) (lf 12416639145) (lf 12416639145)) (node (lf 8523604055) (lf 801723202010497046) (lf 8523604055) (lf 8523604055)) (lf 3244315) (lf 7896161326730020814902)))) (node (node (node (node (lf 1543577607) (lf 9372026963314640552008) (lf 1543577607) (lf 1543577607)) (node (lf 4094124077) (lf 9076689871766028861448) (lf 4094124077) (lf 4094124077)) (node (lf 1827037) (lf 945838392502534166) (lf 1827037) (lf 1827037)) (lf 3309875)) (node (node (lf 117659959230615) (lf 115459526115340) (lf 117659959230615) (lf 117659959230615)) (node (lf 1026937276964864197) (lf 11945787406) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 139104396091621) (lf 9224263839749136498724) (lf 139104396091621) (lf 139104396091621)) (lf 3424633)) (node (node (lf 12215238823) (lf 141298385141798) (lf 12215238823) (lf 12215238823)) (node (lf 5436448841) (lf 1098987168514752526) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672243) (lf 891820483325509700) (lf 140204444672243) (lf 140204444672243)) (lf 8043555121041219354652)) (node (node (lf 31339638579237) (lf 675614712372772872) (lf 31339638579237) (lf 31339638579237)) (node (lf 103972048106303450790821912) (lf 13288161350) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 2105473) (lf 8043618178033072422952))) (node (node (node (lf 79791760605864921497911300) (lf 9298122896727891165262) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228309023) (lf 97859890429964) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 1062939679260966938) (lf 1990885) (lf 1990885)) (lf 3342661)) (node (node (lf 1270064576834289691) (lf 137449758998542) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 114912455614661) (lf 82470754238478) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523735087) (lf 7748434242956652068902) (lf 8523735087) (lf 8523735087)) (lf 3539325)) (node (node (lf 1433773) (lf 1157559257807093828) (lf 1433773) (lf 1433773)) (node (lf 120410953392339) (lf 135247849963534) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710125068344) (lf 1062957271581818948) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 9150422815860589019164)) (node (node (lf 34638307680295) (lf 107761266884616) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 134156257230956) (lf 50033349713947) (lf 50033349713947)) (lf 3350935) (lf 9372026947921477763116))) (node (node (node (lf 9887797121270329483268) (lf 9372026973210245202010) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 466993) (lf 108856348983308) (lf 466993) (lf 466993)) (node (lf 974919) (lf 1126007667169984538) (lf 974919) (lf 974919)) (lf 3195219)) (node (node (lf 122056529404054) (lf 16510099574) (lf 122056529404054) (lf 122056529404054)) (node (lf 44535388921925) (lf 945846087204503566) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846315731) (lf 8707809049979369701414) (lf 16846315731) (lf 16846315731)) (lf 9372026932528314974224)) (node (node (lf 11879702695) (lf 17247879242) (lf 11879702695) (lf 11879702695)) (node (lf 134705007206597) (lf 91270471270436) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204578660539) (lf 9003074066341757288518) (lf 140204578660539) (lf 140204578660539)) (lf 8043537107742221467678)) (node (node (lf 9076653869361651925142) (lf 9076473698983914684424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 738672809643114518) (lf 6241820701) (lf 6241820701)) (lf 3457297) (lf 9371864822732938641460))) (node (node (node (lf 17044108140551) (lf 1157540562082611208) (lf 17044108140551) (lf 17044108140551)) (node (lf 1450145) (lf 107757106135052) (lf 1450145) (lf 1450145)) (node (lf 1117024664285675688) (lf 7305658340891777351716) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3424615)) (node (node (lf 1315075283132653572) (lf 17247879194) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1062970472298815684) (lf 945853783786012686) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104664461525) (lf 891810590136778802) (lf 139104664461525) (lf 139104664461525)) (lf 6641539521041959993372)) (node (node (lf 16174686381) (lf 141303619682414) (lf 16174686381) (lf 16174686381)) (node (lf 135804116164759) (lf 135251071254566) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245805) (lf 1126034055449444426) (lf 139105067245805) (lf 139105067245805)) (lf 8855274911780210950174)) (node (node (lf 16711622837) (lf 747672312316477448) (lf 16711622837) (lf 16711622837)) (node (lf 14967070927) (lf 9076599807470062682134) (lf 14967070927) (lf 14967070927)) (lf 3391773) (lf 9372026953419035902006)))) (node (node (node (node (lf 2617368583) (lf 9150548943038434689100) (lf 2617368583) (lf 2617368583)) (node (lf 8389107765) (lf 945830695921139720) (lf 8389107765) (lf 8389107765)) (node (lf 1826977) (lf 9076861016248450646038) (lf 1826977) (lf 1826977)) (lf 3350935)) (node (node (lf 10330573028833030774806) (lf 10805428236) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1630279) (lf 14093533198) (lf 1630279) (lf 1630279)) (node (lf 132507057627309) (lf 1125990074983989284) (lf 132507057627309) (lf 132507057627309)) (lf 3539321)) (node (node (lf 10920724719606218129416) (lf 1157533967831318578) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5436416017) (lf 129749620441102) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672183) (lf 9002902928456405270596) (lf 140204444672183) (lf 140204444672183)) (lf 7822230220953321111580)) (node (node (lf 11363716799950966136882) (lf 882780298318823432) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14564384921) (lf 134153707094086) (lf 14564384921) (lf 14564384921)) (lf 1056881) (lf 9297942734051098345516))) (node (node (node (lf 110512261177481) (lf 9298140911126400680014) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819325087) (lf 11006148620) (lf 12819325087) (lf 12819325087)) (node (lf 2007269) (lf 91264431472666) (lf 2007269) (lf 2007269)) (lf 3490121)) (node (node (lf 85837127663781805736280076) (lf 11141390374) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14564270279) (lf 91262015455246) (lf 14564270279) (lf 14564270279)) (node (lf 13577380161132323012656) (lf 882796791396335654) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3539327)) (node (node (lf 15772115119) (lf 945864784204152902) (lf 15772115119) (lf 15772115119)) (node (lf 133055538430163) (lf 1126035154961088526) (lf 133055538430163) (lf 133055538430163)) (node (lf 9445854497302812229816) (lf 9076897070334237114436) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8043699236229295472668)) (node (node (lf 65424633159703) (lf 9127706632) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003676356819) (lf 135256305746036) (lf 138003676356819) (lf 138003676356819)) (lf 3514795) (lf 9298077843139431333934))) (node (node (node (lf 9961593105864873598982) (lf 9372081032898448162936) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1564861) (lf 1125990074983677964) (lf 1564861) (lf 1564861)) (node (lf 16711983305) (lf 1098987168514752538) (lf 16711983305) (lf 16711983305)) (lf 3342675)) (node (node (lf 1318945) (lf 1157533965952270358) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 1125990074983677966) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867093) (lf 1062940778907402278) (lf 68727597867093) (lf 68727597867093)) (lf 8043483061248158040088)) (node (node (lf 7583703087) (lf 141304022384714) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269854716100) (lf 11006459940) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372081034555501002938) (lf 9076897071433748742214) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 6862999530218191224862)) (node (node (lf 3825655833) (lf 74774172876808) (lf 3825655833) (lf 3825655833)) (node (lf 14832853205) (lf 747680006481952790) (lf 14832853205) (lf 14832853205)) (lf 3227927) (lf 9150566944242804670516))) (node (node (node (lf 47832447000599) (lf 1107974028146950152) (lf 47832447000599) (lf 47832447000599)) (node (lf 1613893) (lf 1107994367903711244) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 747687705479266340) (lf 1941613) (lf 1941613)) (lf 3375473)) (node (node (lf 125905692598437) (lf 141298250629156) (lf 125905692598437) (lf 125905692598437)) (node (lf 52232104534031) (lf 1107983372787269646) (lf 52232104534031) (lf 52232104534031)) (node (lf 9298276040563618513076) (lf 1098976173398507570) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 7526983236581629083676)) (node (node (lf 168228903354419) (lf 74767730311176) (lf 168228903354419) (lf 168228903354419)) (node (lf 9076798002144061571270) (lf 11945984050) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 9224435001823744327762) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 8043681222930297585694)) (node (node (lf 33539064487963) (lf 801715505429102600) (lf 33539064487963) (lf 33539064487963)) (node (lf 14967038111) (lf 9002893895968383074326) (lf 14967038111) (lf 14967038111)) (lf 3490079) (lf 8043699252721969889338))))) (node (node (node (node (node (lf 872488965) (lf 8043735281518988918842) (lf 872488965) (lf 872488965)) (node (lf 12685107379) (lf 8707745983091911983112) (lf 12685107379) (lf 12685107379)) (node (lf 778329) (lf 8707754997987748134934) (lf 778329) (lf 778329)) (lf 3424553)) (node (node (lf 10256777044239291965446) (lf 141297310679052) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11953868503918762827780) (lf 1062964968028782604) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1639371844329504812) (lf 7748515306650433257508) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3506545)) (node (node (lf 125356406571173) (lf 1157560355171254308) (lf 125356406571173) (lf 125356406571173)) (node (lf 122059751022790) (lf 107759522054158) (lf 122059751022790) (lf 122059751022790)) (node (lf 2023543) (lf 9224317890641246437426) (lf 2023543) (lf 2023543)) (lf 8855148809891132719132)) (node (node (lf 133603213615283) (lf 74771756843016) (lf 133603213615283) (lf 133603213615283)) (node (lf 8120901719) (lf 108864805060676) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634616894) (lf 9076897092324469669996) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 8855419026968287068190))) (node (node (node (lf 1122313) (lf 9372026965513663807564) (lf 1122313) (lf 1122313)) (node (lf 12685107373) (lf 9076861008551869251592) (lf 12685107373) (lf 12685107373)) (node (lf 1777873) (lf 9224470997635414523926) (lf 1777873) (lf 1777873)) (lf 3522881)) (node (node (lf 972878685320454280) (lf 10804740110) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 117661570236615) (lf 82465117093902) (lf 117661570236615) (lf 117661570236615)) (node (lf 9298240007368016167084) (lf 9003074047650059616292) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342715)) (node (node (lf 11342766217) (lf 1157533969039278148) (lf 11342766217) (lf 11342766217)) (node (lf 14027448465) (lf 1062964968028782606) (lf 14027448465) (lf 14027448465)) (node (lf 1144050661371822262) (lf 1098986069003157572) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 7379535384781250838556)) (node (node (lf 846777897163571364) (lf 74774172778504) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1794139) (lf 16375513162) (lf 1794139) (lf 1794139)) (lf 3162371) (lf 8043699245025388494892))) (node (node (node (lf 109962438312073) (lf 9372081009808703979598) (lf 109962438312073) (lf 109962438312073)) (node (lf 12819226783) (lf 901132) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 891810587452260378) (lf 15906676901) (lf 15906676901)) (lf 3260747)) (node (node (lf 34636696870935) (lf 17248600134) (lf 34636696870935) (lf 34636696870935)) (node (lf 13490495625) (lf 134148203429902) (lf 13490495625) (lf 13490495625)) (node (lf 16577896691) (lf 9002902911963730853926) (lf 16577896691) (lf 16577896691)) (lf 6862900443329807499280)) (node (node (lf 11068532865974057410572) (lf 1157559257941311558) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12544308438262711230546) (lf 11140382746) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827243499579) (lf 1098987168514785350) (lf 69827243499579) (lf 69827243499579)) (lf 8855419025868775440412)) (node (node (lf 100617327796375) (lf 6124994647185017716744) (lf 100617327796375) (lf 100617327796375)) (node (lf 137453719216338) (lf 82470754271254) (lf 137453719216338) (lf 137453719216338)) (lf 3293453) (lf 9298239972726016966702))) (node (node (node (lf 82209907429036952849072136) (lf 137449759055994) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1548473) (lf 1098969576328445964) (lf 1548473) (lf 1548473)) (node (lf 16174882985) (lf 1098993765584617498) (lf 16174882985) (lf 16174882985)) (lf 3375457)) (node (node (lf 1319071) (lf 1125988427595989014) (lf 1319071) (lf 1319071)) (node (lf 100344827939109294114897932) (lf 1062940778772611086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1675407238955171892) (lf 9224480013630762303526) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 8043618169236979400728)) (node (node (lf 7583703057) (lf 1126015366369067090) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748167) (lf 107763280150566) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732084845) (lf 1126015363751493706) (lf 68727732084845) (lf 68727732084845)) (lf 8043600158137004769310)) (node (node (lf 8120639529) (lf 7305649318299359805448) (lf 8120639529) (lf 8120639529)) (node (lf 6376087631) (lf 9076545764274534137878) (lf 6376087631) (lf 6376087631)) (lf 3490073) (lf 8043618185729653817398)))) (node (node (node (node (lf 4630618117) (lf 9371927876426256826426) (lf 4630618117) (lf 4630618117)) (node (lf 16845856947) (lf 8707754990291166740488) (lf 16845856947) (lf 16845856947)) (node (lf 729121) (lf 1098960780235718678) (lf 729121) (lf 729121)) (lf 3506477)) (node (node (lf 118209782210711) (lf 141300398063628) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111747322053) (lf 1126015363751493644) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127639757) (lf 891802893555384356) (lf 139104127639757) (lf 139104127639757)) (lf 3342709)) (node (node (lf 100617059377319) (lf 141298384846886) (lf 100617059377319) (lf 100617059377319)) (node (lf 14899863750) (lf 945864778902454286) (lf 14899863750) (lf 14899863750)) (node (lf 66528440148023) (lf 1107983372787761202) (lf 66528440148023) (lf 66528440148023)) (lf 6862945485923151052828)) (node (node (lf 133053390684339) (lf 1107960283042775048) (lf 133053390684339) (lf 133053390684339)) (node (lf 8120901705) (lf 134153572876356) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099733975230) (lf 9224480056511715786868) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 9372026940224896368670))) (node (node (node (lf 40133852274697) (lf 8855392031758801862734) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228341815) (lf 114700) (lf 4228341815) (lf 4228341815)) (node (lf 1712289) (lf 891802890870751258) (lf 1712289) (lf 1712289)) (lf 3227973)) (node (node (lf 50031738740763) (lf 17247584270) (lf 50031738740763) (lf 50031738740763)) (node (lf 1646665) (lf 882787994900283406) (lf 1646665) (lf 1646665)) (node (lf 69826572574767) (lf 9224480012531250675748) (lf 69826572574767) (lf 69826572574767)) (lf 3441021)) (node (node (lf 11342749833) (lf 1157554859760517188) (lf 11342749833) (lf 11342749833)) (node (lf 185823237144659) (lf 129749754937358) (lf 185823237144659) (lf 185823237144659)) (node (lf 2039929) (lf 9002956971651933814852) (lf 2039929) (lf 2039929)) (lf 7896044218846057807900)) (node (node (lf 1098981675319574692) (lf 90169080578056) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52232909840411) (lf 135254024044626) (lf 52232909840411) (lf 52232909840411)) (lf 3293443) (lf 9371873825534146887724))) (node (node (node (lf 42334217707533) (lf 9372026971011221946454) (lf 42334217707533) (lf 42334217707533)) (node (lf 516153) (lf 1125982378402168844) (lf 516153) (lf 516153)) (node (lf 974959) (lf 1125997771565187098) (lf 974959) (lf 974959)) (lf 3457357)) (node (node (lf 52231030431771) (lf 2105454) (lf 52231030431771) (lf 52231030431771)) (node (lf 181425459003467) (lf 882795691481792526) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846348531) (lf 91266847686694) (lf 16846348531) (lf 16846348531)) (lf 8043618164838932889616)) (node (node (lf 1062952877965025444) (lf 115459526115402) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 134705007206611) (lf 14093533210) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204713140467) (lf 9076743949046417866822) (lf 140204713140467) (lf 140204713140467)) (lf 9372026939125384740892)) (node (node (lf 135801968320663) (lf 8707538817509052563464) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369947) (lf 738672807227195414) (lf 8389369947) (lf 8389369947)) (lf 3375377) (lf 8043618184630142189620))) (node (node (node (lf 936845490254913672) (lf 17248092168) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1515697) (lf 945853783786012684) (lf 1515697) (lf 1515697)) (node (lf 131956697792680) (lf 1108019656671526938) (lf 131956697792680) (lf 131956697792680)) (lf 3490145)) (node (node (lf 1351717) (lf 17247584282) (lf 1351717) (lf 1351717)) (node (lf 129756332400836) (lf 1125991174495322126) (lf 129756332400836) (lf 129756332400836)) (node (lf 139104933028053) (lf 882803390882021426) (lf 139104933028053) (lf 139104933028053)) (lf 6198817663272125448220)) (node (node (lf 16174686383) (lf 1157560360003092588) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068499) (lf 129753513033766) (lf 135804653068499) (lf 135804653068499)) (node (lf 114852675792889672658288700) (lf 135247849963594) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7822257243650597011486)) (node (node (lf 12416639129) (lf 7231871349203642138632) (lf 12416639129) (lf 12416639129)) (node (lf 6376054815) (lf 7748434234160559046678) (lf 6376054815) (lf 6376054815)) (lf 3277083) (lf 8043735279319965663286)))) (node (node (node (node (lf 2617319431) (lf 9372081006510169096264) (lf 2617319431) (lf 2617319431)) (node (lf 4094124061) (lf 9224263824355973709832) (lf 4094124061) (lf 4094124061)) (node (lf 1827033) (lf 9076743922658138800150) (lf 1827033) (lf 1827033)) (lf 3326259)) (node (node (lf 963870386419859607) (lf 141301337702412) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 116561924391109) (lf 13153894414) (lf 116561924391109) (lf 116561924391109)) (node (lf 132507057823917) (lf 945846087204814884) (lf 132507057823917) (lf 132507057823917)) (lf 3449251)) (node (node (lf 1384489) (lf 1157559255793827878) (lf 1384489) (lf 1384489)) (node (lf 7583965261) (lf 1107994367903711246) (lf 7583965261) (lf 7583965261)) (node (lf 136905775538391) (lf 7748524331441874059332) (lf 136905775538391) (lf 136905775538391)) (lf 9297933718055750565916)) (node (node (lf 64325255864371) (lf 738665108095483912) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564384981) (lf 115462009143366) (lf 14564384981) (lf 14564384981)) (lf 1056895) (lf 9372026945722454507560))) (node (node (node (lf 79791760605869319544422404) (lf 9371909873022863589454) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8523341855) (lf 107756703039500) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 90167335747610) (lf 1990891) (lf 1990891)) (lf 3342663)) (node (node (lf 33537051025421) (lf 10805755926) (lf 33537051025421) (lf 33537051025421)) (node (lf 13490512069) (lf 1098960780235292686) (lf 13490512069) (lf 13490512069)) (node (lf 69826438094895) (lf 8707664934791293583398) (lf 69826438094895) (lf 69826438094895)) (lf 3359103)) (node (node (lf 1532077) (lf 1157560357318737988) (lf 1532077) (lf 1532077)) (node (lf 1089990970954121427) (lf 137447141654542) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16712130805) (lf 9003074065242245660740) (lf 16712130805) (lf 16712130805)) (lf 9297996768450533867548)) (node (node (lf 30239992635415) (lf 108860778528776) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694811) (lf 16375513198) (lf 67626072694811) (lf 67626072694811)) (lf 3416479) (lf 9372080991117006307372))) (node (node (node (lf 17043571204103) (lf 9298276037806919712880) (lf 17043571204103) (lf 17043571204103)) (node (lf 1056825) (lf 90164919828492) (lf 1056825) (lf 1056825)) (node (lf 974887) (lf 108856617779226) (lf 974887) (lf 974887)) (lf 3227987)) (node (node (lf 999903581619609750) (lf 17248993398) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 51132458688581) (lf 1062939679260966926) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315699) (lf 945847188595556390) (lf 16846315699) (lf 16846315699)) (lf 9372080975723843518480)) (node (node (lf 12819226791) (lf 141303619682378) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 97867541135396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 138004481663163) (lf 9224434995226674561094) (lf 138004481663163) (lf 138004481663163)) (lf 6862963501421172195358)) (node (node (lf 9076626847213796245654) (lf 9224047651573859532808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 9076536757075279380502) (lf 8389369933) (lf 8389369933)) (lf 3490065) (lf 8043708256622689763380))) (node (node (node (lf 30238650343447) (lf 88519813742600) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105521) (lf 107759522054156) (lf 2105521) (lf 2105521)) (node (lf 16846266603) (lf 747687703063347236) (lf 16846266603) (lf 16846266603)) (lf 3178861)) (node (node (lf 1315079681179164676) (lf 137449758998554) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1695823) (lf 1062947375842476046) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 9076689894855773044786) (lf 139104664461493) (lf 139104664461493)) (lf 6715326497336932417564)) (node (node (lf 11879653521) (lf 141303753916526) (lf 11879653521) (lf 11879653521)) (node (lf 135804653068487) (lf 137450094542886) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067245757) (lf 1126035154961088586) (lf 139105067245757) (lf 139105067245757)) (lf 9150422816960100646942)) (node (node (lf 12416524441) (lf 9002758780282980319240) (lf 12416524441) (lf 12416524441)) (node (lf 17114587355) (lf 7305793441184017317910) (lf 17114587355) (lf 17114587355)) (lf 3440925) (lf 9372062982216054931510)))) (node (node (node (node (lf 4764852231) (lf 8855419052257054507084) (lf 4764852231) (lf 4764852231)) (node (lf 4094009373) (lf 9002956938666584981512) (lf 4094009373) (lf 4094009373)) (node (lf 1810649) (lf 9224434968838395494422) (lf 1810649) (lf 1810649)) (lf 3408193)) (node (node (lf 84628054252200188107210760) (lf 137449758998540) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5302198343) (lf 15838576654) (lf 5302198343) (lf 5302198343)) (node (lf 139104127590605) (lf 8707809048879858073636) (lf 139104127590605) (lf 139104127590605)) (lf 3187075)) (node (node (lf 92919941079177) (lf 141299190153266) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965201) (lf 7382581262) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 9076689904751377694788) (lf 136905775308983) (lf 136905775308983)) (lf 8043591149838238384156)) (node (node (lf 101716973740197) (lf 891787497707782152) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368585) (lf 135253218738246) (lf 14564368585) (lf 14564368585)) (lf 2105599) (lf 9371729710346070769708))) (node (node (node (lf 110512261243017) (lf 9371927887421373104206) (lf 110512261243017) (lf 110512261243017)) (node (lf 17114325179) (lf 11140382732) (lf 17114325179) (lf 17114325179)) (node (lf 1876165) (lf 945847186716147738) (lf 1876165) (lf 1876165)) (lf 3539273)) (node (node (lf 10478164998020239958028) (lf 17248337958) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 119310502125705) (lf 97859890528270) (lf 119310502125705) (lf 119310502125705)) (node (lf 13577380161132188794928) (lf 7748515307749944885286) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 5829873768000938803216)) (node (node (lf 1925307) (lf 1157540566243360838) (lf 1925307) (lf 1925307)) (node (lf 133055538446547) (lf 108861718052886) (lf 133055538446547) (lf 133055538446547)) (node (lf 2056315) (lf 9224471022924181962820) (lf 2056315) (lf 2056315)) (lf 9371864809538799108124)) (node (node (lf 93696104730989123407757334) (lf 134149546344456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967399051474) (lf 137455329034356) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3547567) (lf 9371864819434403758126))) (node (node (node (lf 1187857) (lf 88519813898248) (lf 1187857) (lf 1187857)) (node (lf 1564857) (lf 801731996492808204) (lf 1564857) (lf 1564857)) (node (lf 16711983273) (lf 1107994367903711258) (lf 16711983273) (lf 16711983273)) (lf 3391829)) (node (node (lf 270367) (lf 1062938032812687382) (lf 270367) (lf 270367)) (node (lf 59928551661581) (lf 801731996492808206) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867061) (lf 9076861025044543668262) (lf 68727597867061) (lf 68727597867061)) (lf 6862900447727854010392)) (node (node (lf 3288703017) (lf 1157554860700041298) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 115459727441956) (lf 1761367) (lf 1761367)) (node (lf 9372081034554964132026) (lf 9224471024023693590598) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 7600869293167915466782)) (node (node (lf 8120639543) (lf 1098953083653931016) (lf 8120639543) (lf 8120639543)) (node (lf 16980353243) (lf 7748380190965030502422) (lf 16980353243) (lf 16980353243)) (lf 3277079) (lf 9298140896832749518900))) (node (node (node (lf 30238650327047) (lf 1125988426656464904) (lf 30238650327047) (lf 30238650327047)) (node (lf 46734412161093) (lf 1126008766681628684) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727060930637) (lf 7231925407792333471780) (lf 68727060930637) (lf 68727060930637)) (lf 3408241)) (node (node (lf 125906229502117) (lf 1157540563961659428) (lf 125906229502117) (lf 125906229502117)) (node (lf 61028197556239) (lf 1125997771565187086) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298276040563618382004) (lf 1107983372787466290) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7600770212876601507868)) (node (node (lf 168229171789875) (lf 9126903816) (lf 168229171789875) (lf 168229171789875)) (node (lf 8191327264458147414166) (lf 115460666966066) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872510601273245884) (lf 1108000964973805650) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 8043699237328807100446)) (node (node (lf 67624059232283) (lf 7748434226463977652232) (lf 67624059232283) (lf 67624059232283)) (node (lf 17114587343) (lf 9076680872263355498518) (lf 17114587343) (lf 17114587343)) (lf 3178789) (lf 9298077849736501100602))))) (node (node (node (node (node (lf 2483101701) (lf 8855419042361449857082) (lf 2483101701) (lf 2483101701)) (node (lf 138001394393267) (lf 882780301137838088) (lf 138001394393267) (lf 138001394393267)) (node (lf 761945) (lf 891795196973989910) (lf 761945) (lf 761945)) (lf 3457321)) (node (node (lf 100615985504407) (lf 17247191052) (lf 100615985504407) (lf 100615985504407)) (node (lf 1459208065542299652) (lf 115456103563276) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1639378441399271468) (lf 9076680879959936892964) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3539313)) (node (node (lf 1368103) (lf 891803990382395425) (lf 1368103) (lf 1368103)) (node (lf 13960339654) (lf 1107993268392067086) (lf 13960339654) (lf 13960339654)) (node (lf 8523817079) (lf 1062947375977168946) (lf 8523817079) (lf 8523817079)) (lf 9150296715071022415900)) (node (node (lf 102266796671155) (lf 945830694041518088) (lf 102266796671155) (lf 102266796671155)) (node (lf 5973401625) (lf 13153943620) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711701987074490430) (lf 9224480052113669275756) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 9150566932148176764958))) (node (node (node (lf 13745036271623) (lf 9298276018015710412876) (lf 13745036271623) (lf 13745036271623)) (node (lf 16980091067) (lf 9224434961141814099976) (lf 16980091067) (lf 16980091067)) (node (lf 2105561) (lf 9224480004834669281302) (lf 2105561) (lf 2105561)) (lf 3547567)) (node (node (lf 32437673631771) (lf 90170758299662) (lf 32437673631771) (lf 32437673631771)) (node (lf 13826064583) (lf 738672804676943886) (lf 13826064583) (lf 13826064583)) (node (lf 8523751535) (lf 9076861023945032040484) (lf 8523751535) (lf 8523751535)) (lf 3375485)) (node (node (lf 97318121808009) (lf 141300398112836) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432081) (lf 115456103563278) (lf 14027432081) (lf 14027432081)) (node (lf 1117028513516011702) (lf 1107993268392116292) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 7527109337371195686940)) (node (node (lf 9002857885867424759972) (lf 1098953083653832712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133398278171) (lf 16509747274) (lf 51133398278171) (lf 51133398278171)) (lf 3195139) (lf 9150503889449974857772))) (node (node (node (lf 900812294652559497) (lf 9372026969911710318676) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 17114325167) (lf 16375513100) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 1062947375842476058) (lf 16443547845) (lf 16443547845)) (lf 3293515)) (node (node (lf 52228882915351) (lf 1318986) (lf 52228882915351) (lf 52228882915351)) (node (lf 7969930299079227113608) (lf 135247849275406) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846332147) (lf 9076689888258703278118) (lf 16846332147) (lf 16846332147)) (lf 7526983229984559317008)) (node (node (lf 90673421238059478307602444) (lf 1107994370789785670) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308438262711230532) (lf 13153894426) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13946306041455445753914) (lf 1107994367903744070) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 9150566931048665137180)) (node (node (lf 135801968418983) (lf 6567716504954852261896) (lf 135801968418983) (lf 135801968418983)) (node (lf 137453853434066) (lf 1098960780235325462) (lf 137453853434066) (lf 137453853434066)) (lf 3326221) (lf 9372026949020989390894))) (node (node (node (lf 82209907429036952849055752) (lf 88519812939784) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548465) (lf 1107976775717404684) (lf 1548465) (lf 1548465)) (node (lf 16711753897) (lf 129749754937370) (lf 16711753897) (lf 16711753897)) (lf 3408225)) (node (node (lf 1319069) (lf 1157562553255018518) (lf 1319069) (lf 1319069)) (node (lf 130306960629957) (lf 91266847391758) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104664576213) (lf 882803388466102322) (lf 139104664576213) (lf 139104664576213)) (lf 8043699234030272217112)) (node (node (lf 11879702701) (lf 1157562557281550418) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415303) (lf 108862791794726) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366109) (lf 129749754937418) (lf 68727329366109) (lf 68727329366109)) (lf 7379535385880762466334)) (node (node (lf 8120639513) (lf 7748371176069194350600) (lf 8120639513) (lf 8120639513)) (node (lf 8523604059) (lf 9224119716864478986262) (lf 8523604059) (lf 8523604059)) (lf 3522841) (lf 9371846809433940754486)))) (node (node (node (node (lf 4630814725) (lf 9372026955618059157562) (lf 4630814725) (lf 4630814725)) (node (lf 1126004373065261234) (lf 891787500392595464) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1056849) (lf 1107967979624677398) (lf 1056849) (lf 1056849)) (lf 3522861)) (node (node (lf 100066162573463) (lf 10805133324) (lf 100066162573463) (lf 100066162573463)) (node (lf 125907840344261) (lf 11006148622) (lf 125907840344261) (lf 125907840344261)) (node (lf 139104127639725) (lf 9002902910864219226148) (lf 139104127639725) (lf 139104127639725)) (lf 3252619)) (node (node (lf 11678318759) (lf 1157554857747251238) (lf 11678318759) (lf 11678318759)) (node (lf 5436465229) (lf 1062958370958917646) (lf 5436465229) (lf 5436465229)) (node (lf 8523800663) (lf 1125997771565678642) (lf 8523800663) (lf 8523800663)) (lf 8043537106642709839900)) (node (node (lf 133053390700723) (lf 1125974681820692488) (lf 133053390700723) (lf 133053390700723)) (node (lf 5973286937) (lf 135253084520516) (lf 5973286937) (lf 5973286937)) (lf 1153061709118423230) (lf 9372080983420424912926))) (node (node (node (lf 40134926082057) (lf 8043744299713359953998) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228341791) (lf 90162369511436) (lf 4228341791) (lf 4228341791)) (node (lf 9445732885817342951584) (lf 90164919828506) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260741)) (node (node (lf 1270064574955225115) (lf 115459526115342) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12101460473106039095304) (lf 945838390622994446) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 62129856700463) (lf 7231925408891845099558) (lf 62129856700463) (lf 62129856700463)) (lf 3473789)) (node (node (lf 6789194545579406164104) (lf 141300398407748) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 185823505580115) (lf 1108015258624950286) (lf 185823505580115) (lf 185823505580115)) (node (lf 113643749955258445950812216) (lf 9076743947946906239044) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8043618171436002656284)) (node (node (lf 1098981675520925860) (lf 91268592222216) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 67626341195803) (lf 137453047332946) (lf 67626341195803) (lf 67626341195803)) (lf 3318163) (lf 8855419034664868462636))) (node (node (node (lf 42334217805837) (lf 9372081014206750490710) (lf 42334217805837) (lf 42334217805837)) (node (lf 516145) (lf 90162369609740) (lf 516145) (lf 516145)) (node (lf 909383) (lf 107757106135066) (lf 909383) (lf 909383)) (lf 3490125)) (node (node (lf 86441664369572614550765582) (lf 16375881844) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 181425459019851) (lf 891802890870751246) (lf 181425459019851) (lf 181425459019851)) (node (lf 16577880275) (lf 1107976775717699622) (lf 16577880275) (lf 16577880275)) (lf 8043681215233716191248)) (node (node (lf 1433647) (lf 141301337702474) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 901146) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204713140459) (lf 9224317901636362715206) (lf 140204713140459) (lf 140204713140459)) (lf 9372080982320913285148)) (node (node (lf 7010591510958326464662) (lf 675614718278418440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 7748371183765775745046) (lf 6241869853) (lf 6241869853)) (lf 3408145) (lf 7600977391653600460852))) (node (node (node (lf 936845490254913672) (lf 725162012505718792) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1515681) (lf 97863917256716) (lf 1515681) (lf 1515681)) (node (lf 136354744303784) (lf 1126034055449444378) (lf 136354744303784) (lf 136354744303784)) (lf 3514795)) (node (node (lf 29140078370853) (lf 115459526115354) (lf 29140078370853) (lf 29140078370853)) (node (lf 129757137731789) (lf 882803388063301646) (lf 129757137731789) (lf 129757137731789)) (node (lf 139104933028021) (lf 9076680887656518287410) (lf 139104933028021) (lf 139104933028021)) (lf 6346391615862070296604)) (node (node (lf 11879686313) (lf 1126029660020228204) (lf 11879686313) (lf 11879686313)) (node (lf 135804116164807) (lf 11140972582) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 137447141654602) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 7896044219945569435678)) (node (node (lf 16711622839) (lf 7748380183268449107976) (lf 16711622839) (lf 16711622839)) (node (lf 8523603999) (lf 8707664925995200561174) (lf 8523603999) (lf 8523603999)) (lf 3293467) (lf 9371900852629469298742)))) (node (node (node (node (lf 4764803079) (lf 8855365009061525962828) (lf 4764803079) (lf 4764803079)) (node (lf 8389107771) (lf 74774173270024) (lf 8389107771) (lf 8389107771)) (node (lf 1827025) (lf 9224317875248083648534) (lf 1827025) (lf 1827025)) (lf 3391797)) (node (node (lf 117659959279767) (lf 129753177489420) (lf 117659959279767) (lf 117659959279767)) (node (lf 125358017413317) (lf 13288128526) (lf 125358017413317) (lf 125358017413317)) (node (lf 139104396091597) (lf 90167336058916) (lf 139104396091597) (lf 139104396091597)) (lf 3473785)) (node (node (lf 22542605918217) (lf 1157560355305472038) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448785) (lf 1126008766681628686) (lf 5436448785) (lf 5436448785)) (node (lf 136905775538359) (lf 8707755023276515573828) (lf 136905775538359) (lf 136905775538359)) (lf 8043564128240474112028)) (node (node (lf 33538661834789) (lf 747672307484442632) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564384969) (lf 129755660517446) (lf 14564384969) (lf 14564384969)) (lf 1056893) (lf 7600842279266732589100))) (node (node (node (lf 92919001391241) (lf 8855419053356566134862) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819325111) (lf 4966170636) (lf 12819325111) (lf 12819325111)) (node (lf 16242262244) (lf 1098968476816801818) (lf 16242262244) (lf 16242262244)) (lf 3424585)) (node (node (lf 51129237069837) (lf 1318938) (lf 51129237069837) (lf 51129237069837)) (node (lf 110514274869385) (lf 1107967979624251406) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 801732000519438374) (lf 1974385) (lf 1974385)) (lf 3383707)) (node (node (lf 15772115117) (lf 1126007669787672644) (lf 15772115117) (lf 15772115117)) (node (lf 119861130461395) (lf 1108019656671526926) (lf 119861130461395) (lf 119861130461395)) (node (lf 16712114393) (lf 1107993268392411204) (lf 16712114393) (lf 16712114393)) (lf 9371783744745506291740)) (node (node (lf 65424633258023) (lf 9127411720) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072629275) (lf 16509747310) (lf 67626072629275) (lf 67626072629275)) (lf 3449251) (lf 8043699246124900122670))) (node (node (node (lf 43431850270727) (lf 9372063014101892137072) (lf 43431850270727) (lf 43431850270727)) (node (lf 1056817) (lf 945846087204503564) (lf 1056817) (lf 1056817)) (node (lf 581671) (lf 945864778902454298) (lf 581671) (lf 581671)) (lf 3277139)) (node (node (lf 122058542678175) (lf 16778535034) (lf 122058542678175) (lf 122058542678175)) (node (lf 59928551710789) (lf 90167335747598) (lf 59928551710789) (lf 59928551710789)) (node (lf 16309182643) (lf 9076743931454231822374) (lf 16309182643) (lf 16309182643)) (lf 5829873772398985314328)) (node (node (lf 104465417232550) (lf 141303753916490) (lf 104465417232550) (lf 104465417232550)) (node (lf 990910679573217476) (lf 107763145932836) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9372081034555501134042) (lf 1107994367904038982) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 7527046288075924013086)) (node (node (lf 9076653869361651826838) (lf 738665108095582216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 6567788570245471715350) (lf 6241755165) (lf 6241755165)) (lf 3522833) (lf 9298086853637220974644))) (node (node (node (lf 47830836387863) (lf 141296371875848) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105505) (lf 108859033698316) (lf 2105505) (lf 2105505)) (node (lf 1941739) (lf 7748380198661611896868) (lf 1941739) (lf 1941739)) (lf 3309933)) (node (node (lf 1315079681447600132) (lf 1157532867380150308) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 61028197556295) (lf 97863917256718) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664330421) (lf 945853783786209330) (lf 139104664330421) (lf 139104664330421)) (lf 6862900449926877265948)) (node (node (lf 16174686377) (lf 141304022384750) (lf 16174686377) (lf 16174686377)) (node (lf 122609976533143) (lf 107764085456946) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345131196) (lf 1062964968163213394) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 9297996769550045495326)) (node (node (lf 16711622825) (lf 9224119709167897591816) (lf 16711622825) (lf 16711622825)) (node (lf 14967038159) (lf 882787995303313430) (lf 14967038159) (lf 14967038159)) (lf 3473693) (lf 9372080996614564446262)))) (node (node (node (node (lf 2617434119) (lf 9298140910026889052236) (lf 2617434119) (lf 2617434119)) (node (lf 8389107757) (lf 9076743914961557405704) (lf 8389107757) (lf 8389107757)) (node (lf 1810641) (lf 1098960780236013590) (lf 1810641) (lf 1810641)) (lf 3440961)) (node (node (lf 10330573028833030774792) (lf 141304022384652) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 5839069255) (lf 901134) (lf 5839069255) (lf 5839069255)) (node (lf 139104127590573) (lf 945846089083928612) (lf 139104127590573) (lf 139104127590573)) (lf 3219847)) (node (node (lf 11342766245) (lf 1157554858552557618) (lf 11342766245) (lf 11342766245)) (node (lf 14027448525) (lf 134148203823118) (lf 14027448525) (lf 14027448525)) (node (lf 135805995245751) (lf 945863679390859332) (lf 135805995245751) (lf 135805995245751)) (lf 6863008536317934354460)) (node (node (lf 134702591025331) (lf 74771756859400) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711885013) (lf 137452242026566) (lf 16711885013) (lf 16711885013)) (lf 2105597) (lf 9371765739143089799212))) (node (node (node (lf 92369178460297) (lf 9150666037728258162766) (lf 92369178460297) (lf 92369178460297)) (node (lf 12819292335) (lf 11945787404) (lf 12819292335) (lf 12819292335)) (node (lf 1876133) (lf 1062940778772611098) (lf 1876133) (lf 1876133)) (lf 3162443)) (node (node (lf 120958896832669) (lf 11946696754) (lf 120958896832669) (lf 120958896832669)) (node (lf 13490512009) (lf 108856348983310) (lf 13490512009) (lf 13490512009)) (node (lf 16175177937) (lf 882796793812254758) (lf 16175177937) (lf 16175177937)) (lf 6862891436130552741904)) (node (node (lf 128655344124076) (lf 1157554859894734918) (lf 128655344124076) (lf 128655344124076)) (node (lf 1744981) (lf 10066935830) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 9224480030123436720196) (lf 69827377979483) (lf 69827377979483)) (lf 8043708243428550230044)) (node (node (lf 101717107957927) (lf 135249057988616) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060556427474) (lf 137455463252086) (lf 122060556427474) (lf 122060556427474)) (lf 3211529) (lf 7896134300734210031662))) (node (node (node (lf 9346855575561) (lf 10805583884) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564849) (lf 891803990382395404) (lf 1564849) (lf 1564849)) (node (lf 15369576617) (lf 1126008766681628698) (lf 15369576617) (lf 15369576617)) (lf 3424597)) (node (node (lf 270365) (lf 141297311399958) (lf 270365) (lf 270365)) (node (lf 100344827939109294114947140) (lf 882796790993436686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528305913909) (lf 9224434977634488516646) (lf 66528305913909) (lf 66528305913909)) (lf 7526983234382605828120)) (node (node (lf 3288702993) (lf 115459526344786) (lf 3288702993) (lf 3288702993)) (node (lf 47834326425623) (lf 11006754852) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298289549712696230074) (lf 9224480031222948347974) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 7822230222052832739358)) (node (node (lf 3825639449) (lf 1107960283042889736) (lf 3825639449) (lf 3825639449)) (node (lf 14832804045) (lf 8707610882799672016918) (lf 14832804045) (lf 14832804045)) (lf 3408153) (lf 9371927873127721943092))) (node (node (node (lf 47830836371463) (lf 10804641804) (lf 47830836371463) (lf 47830836371463)) (node (lf 42336097181701) (lf 7382581260) (lf 42336097181701) (lf 42336097181701)) (node (lf 68727060930605) (lf 801730898591891492) (lf 68727060930605) (lf 68727060930605)) (lf 3441009)) (node (node (lf 1026919682631073957) (lf 1157554857613033508) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 61028197523471) (lf 107757106135054) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150688575524852891828) (lf 1125997771565383730) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 7822131141761518780444)) (node (node (lf 168229171806259) (lf 738665108095467528) (lf 168229171806259) (lf 168229171806259)) (node (lf 9076798002144061571222) (lf 129754318340146) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 9224480037820018114642) (lf 2089087) (lf 2089087)) (lf 8043708244528061857822)) (node (node (lf 34638576115739) (lf 801715507845021704) (lf 34638576115739) (lf 34638576115739)) (node (lf 14966972575) (lf 9224254824853300346902) (lf 14966972575) (lf 14966972575)) (lf 3260709) (lf 8043708259921224646714))))))
set_option maxRecDepth 524288 in
private def p21603 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16842cf859d098a148c29284fb06ba06c40c887e9865a36d40bd46cb8d961b8a3e5c5a10b3a09c413181cf03a213141bc85228dc7168c2cf859d0dc61f2c42c421b923e25b4138826304351f9e22481028fa724d416b89568a1b16842cf859d10b6143442747cb89021ed23d4c4411c091b8e2d1859d0dc51cf62d185a108e11b8e23e84830f651b46138826b034918e616282968baf384407a41b38b3a1b8c2d188250b3e20ac13582750366053431c45bd8b7a175a27ec5a10b3e109c21084fb09fa13241ab46398f5211fc465403b885609dc13a803b00dd06ce2ce843f0b42168c210827704d6030439e846b0b3a06cc3e986e30b3e20ac2d18825085609dc13a80f9025a1ea403786390da11e7e21f85a30b42047c235421b8f96243a0d9c5a10b3a20a40f0859f1056086c0c8843f0b462094215827704ea09c4131879f1c1613ec262846b025a047c03781d10da203f40718165063a142c491891708a206cc6e5479f8b3a167c41585a1105213743cf47cb83a206dc07e479f887e168c2d0846b023e245422889728f230a1c70880f28d5717cc35585de8d0316e4340472389b206ba371c4391c091b2e13a826b029918e623f80491131140e2d185a108d600f423444fd8a0610cc27e416189a2149207ec5a30b42167c2ce8593084e10843fb87f30fea1e443f38319071a1fbc71280fd0f3e058423f84bd0cfe16dc31b86cb08e71b8c15840fd8b3a38942d087f50f22167c3fb827104d618e426e87cb035e168c2d080fd01f211ca371c27b06b518e62ce85a10fea386c37181e71c4a168c3f987910fce0e3418c87230b3e1fdc2c9842b084225ac299847d0d2e1fa42dc86390d960ac413d82f28d97167470d86e30f221f9c012802d1c261b2a70dce2511a238ac712859d0b421fd42cf87f704e209ac26e87cb1c3606a426b8135031d38ae71287ef0b3a168c3f985a10fea1c8c2cf87f7084e108413b827104d61e7c23f896b09ba1f2c1ad81af014a10f4714c12d020138962d185a10f2238923f7c59d0b421fd43c8859f0fee1fbc26d88d11c4f168c2d08e25887611a2711c0f9035d1e462ce85a30fe6167c3fb87910fd211f439188ca9c4300241434e0d851a0d6a3c8c72308561084179859d0b3e1fdc3c885a10fea164c13d828d0fde136c1c483d10a661a442da865d068d1e462ce85a10fea109c13b827103ce1e4405286e28f2307940f38791007a1b8a391c43908ee16742d087f50b46167c2138421094638343918389071a1fbc3f3828d06ad387e0b2831d0979387610d85708e4738342ce842104ee09ac70d8e1d01821c8a70ec47b0b3a16843fa85a30fe6167c3fb8593084e09dc13883d9044215c470c86a904a607940f385b50f221b8c33e80a5097a00f418c87e69c3716742d087f50b3e1fdc213842109b2136c1ac87ee9c3308841ec85330ae2385e3488e158d561aa2709c42b04ee09d40374e0d9c1a16842d1846a9c231804318c6630c6138362d1859f08ee12942ce85a10fea1fdc1388e11086e135c6f28e0c9c23132421b4e0f8b7a179a706c7cb09ba2342705c4490f8b132c3e24e098662195e00186570cf216aa703c371055538162d1859f08ee128a38ac59d07fa10ba11dc23b01ad087e10f821704261c5210fc711043e1cd2701c2630832035a700c4d1031d2236208888d0cd137fe20885850d6a1992446c5b70d2614c2445c88b111a09e26fec28d07be0baa6fdc61d04b137e626285249bef11545c74df58b7a19c26f9c10d039d37c62db86928c171aac30546b78d561972336c5bb0cda1042172c21f07aa120c0a382e50c1a193e337864e8d6b1adc35a45d98d3e17626f7cca30766326a30bc6ab0c2d37b619780b30caa17ae34785ea9bd710f414c46418c8217626f4c20b038613540c740a381d2028c21382789bcf133421b4de581f208a40d34de388ea22f621c843681a3039406848bb917622f413c4de19932113464b4ddf888610da6eec4d5086d028e07480a28c831a7c3204ddb865e37661668dd78c8619526eac479086d374e2288a449b9f08846e74dd18d1e172a2c3c5950b0d373e2cb83d904b202f430e8dcd8d5617ca6e5c59b0976372612c86810d0618826ddc6550d431a3c3504dab889210da32cc4d1086d16be19784e58cb213942d7868a8ceb1a7433a45dd8cf217723dec5a30b3e16743e487c708fa1ef26d0cdab059d16a62d480028b5b000c2d785ac8bd3030c059805b0bd2172634f85c88c871a3c32146038b3e167423c8da11b76155a2d9c5b30c05368621084191b420efa6e3c6290ca136560018d9501ed371626e84db1b8705f46e0cdb5065d36fe33186589b7b19e432b4dbb899a36426dcc2b508d136de198817f1b6b196433186129b43134c6d04db3826a04122fec69d0bf936c62d0859f04e209ac0d284fa9b5f06640be45c18d3a1702308c6790c2136b61668dab8006190c6d4c68f0b51369e00780f28f8b16842cf81a309f51e6e2d1859f0f8a1e6a6d2cd9f050d191e33186469b470b5c1664da188a2115c6c88d9d1285367e31f86298d3a18a26cec5a10b3a0dbc2914d9b851a0ba23e2c5a30b3e120424187c48f371e6c23e87989b3303d46cbc0031b2b17f434e85a491e723cc4a983b312c1364e29181c906f9364622a845112e92146240848310a1363e22b84511285) (ReplayFast.packedGroup 6 0x111c21b40a381461d2c39b80ad0e15028e05c877901522032030c0610856108405182ef03661b8c46540a38b46167c22084770949021e6e484bc80c309dc701842b04ea09ac20c81350612021c051814d0882018205cc0ab014e1e2a051c42b0842382c0a587cb05de06cc0518df90435028e210826b04ee02fc01b859f0b3a11f40ee878f0e9e029c40840618b4616842358061054d021e20c842b02660c24153810f00c30ad4030406f840636da030c42b08420bac03080fb01f213f2030c27504d61ea40a640378b461674210827704d600dc060874c80730adc02040378b3a168c215827704ea00e403786d3006e06cc0258882806f16742d085a310ae09d4131826b04e200dc038803901461ba4215827700de1b4c2cf885900c2021c26d84dd108e1f846fe88130e7a00b443480491c461eca043c42b08420bbc23d859d0b42168c42b827504c609ac138803700e200e405186e903ce0e442cf88590b263862030c42b08420bac177844308f616742d085a310ae09d4131826b04e200dc038803901461ba40f3839104ee01bc369859f10b208841ec80df0b26109c20c84d91c3a15c435485b50cce1a44297850506fe21341b08363112a21cc0308410807316742d18025010e211c07e86e90b3e21641ec82210072168442b83910171077647682db110d00e601b80710b4616742138421083209dc138826301aa1e3405380a9101e214c1e185550071021e01b80710b3e16742d1885904420f642d088570b26108420c827704c6136c1c4808701aa1e34054885307860efc29e83290ada1ab42db865f0689021e2ce85a10b46215c2cf8859006e01c411083d9084e09dc1388087071202e606f81e7013e1aac05c40fd806e01c449140398072021e05086e8807316742d18263083200dc038827701aa1e342cf88590b42215c2c9842708420e440f3807700ea213407e833306fe0f04282851f0a7a10dc01c84d909ba0d543f0844b03021b4201cc22107b215b470b852e806f167c2ce85a310b208841ec85a110ae164c138826b006e16d43548039010e11ec41285710e461f82043c0870856108417740878072168c2ce827504d606cc043814d0f661b8c0278898810f00e401b85b50d52167c2ce85a310b20f642d088570b2609c4135847b0f5220940d787e0807300dc2da86a90c96167c2ce85a310b208841ec85a110ae164c21584270842106401c808703ba11ec2b8856f09b2136c29e8847047606cc1ad827b056e0c0c421830f05be0b241e188528477168c2ce859f10b2168442b8221006e16d435483d90b26077423d857109b6211c26c8087084e108470641dd810e00dc2da865d0b3e16742d1885907b2168442b842b08420774179827b051a211c26d8389068d07760d981dd047606cc13a827104d6098c445889905ae22420eec5a30b3a10ac13b82750096077211dc039058a021a0eec06b0da502ee2f285bb0d3214ca044c44b0531021e01c812d0e7900e601b85b50be6167c2ce85a310b20f6406f85a110ae10ac13b827500de1b4c04484dd0fc220a402487b301f21cf42ce85a3006e16d40438039108d02262d1859d006e16d404388470d5217cc2cf885904420f642c9857108f616742d1842b04ea09dc03786d30b3e21641ec80df084220a402581b305e60a34409859d0b4610ac13a827700de1b4c2138271014a21b401686e8810f16742d1842b04ea09dc03786d30d5219742f9859f10b208841ec80df0b42215c2c9842109b60e242b8847b10520d1c025827b05e606ca01cc79f0b3a168c215827504ee01bc36980370b6a192c2f9859f10b208841ec80df0842106401c827b051a06cc0258317017622241708603113e0f0c6e54039887e1e7c2ce85a3085609d413b806f0da600dc2da86a90b3e21641ec85a110ae164c2138421058e11ac01c804900961ecc0d980f905e61f8423d88248073109c210827704e22214052835706b60dc470587cb012500de2ce85a301be168442b85df006e1ba41c881e7013500de213827704e202842ce85a10b4610ac13b8275010e1b4c0378037007211c2043c59d0b42168c42b8089109a021c0f281dd0f29021e2ce85a30112213430e80df0b3e16742d188590442164c3e382590cce077413b8271084e029402e80430b3a16842d18857070a167c42c83d901be164c2158419010e1e341f68411062e0c440d98843122a0adc18240878b46167420c8277010e03f4116823b101d077613b8271084e02942ce85a10b46215c1c286670b3e21641ec80df0b2600f4409831b08220fb4701878c811316742d1861d0b3e216411080df0b42215c2c9808901161e3407e81dd046609642ce85a30b42109c13b8271014a38ac3e386d3006e11c23e3c5a30b3a057c0ac87b302661f1a715c5a30b3a00e401e86d302c61e52712c0e107b220a20b0c5a10b3a071c0b046078d06181a3f9c0e10fe537e62d0859d1bf138762d0859f069e132427c45e18d2a178270dc61f04b1384e21e84689c23038404f80671c0b178434a85d09b970edc4294935887e11a2491c27704e2109c050491588561084175490f8cde17920adc15b097920a611080bc861f168c2ce8315061e210a412c4dd1c3907860f085328feb10442e9c5e10d2a19a22dcc5b90ba51fce04f86ab01791e3e2d1859f0b3a1e3c23e878c8fdf)) (q (ReplayFast.packedGroup 6 0x17be30d85f08b8f186c2e345ed8cc617ba2e2c6630b891796341864c88b31a5422c45d58d2a18da2e9c6790bd9170e34785c28b7f1a7c2df43938d3a0e4a2e5c69d0d1111663398458882319c420845bb8cd610422d8c6690821169e33384108b4b199420843938cc20e4a12cc62304b11646310825880071694001458f8b62000a2c6c5a7000501960718064819f037406743898b3a0e22030c0e300c1162e2cd8e1e8afb07c46f2406981d601a2035c0eb00d5036607280d88987168c26140a581d20292050c0e9014115ee2cf857c8af316742c8453b8b4214ea069c0e501a5035e07280d68aef16742c745298b3a163228fc59d0b1514362cf857a870b167c2bc43638b3e15da186c11904b2187c183c6950c090bde12c84111bea189213bc2590c4e189209dc30d082e0c1a06ac27708561064138826b04c604ec17b84cf06c60dcc1c284790bca0c3c21b843f01aa0c0c0d3850d11b6246c4a288e911f222a406181990ba61d72286c44f0856106409d838505ee133c23c83030bca10dc21c8421087a0ba4135830f04e210fc0d3892112a622c44808969125e25cc0cc85d30a510e16286894b02760bdc2cf842b083209c413583030b761e7c0b088f91236147c2188477070a24fc4a281a70332159445485d30fad147e28682f70b76058448d879f11f224e44a5813b099e167c215842104e209ac1878437128a069c21c843d0a3e066449f82e9124a0b5c3e845bb8b76143617b813b0a1a1e7c0b085cb086211dc1c2844f04d609c40d3842b08320c0c2cf8977124222c4480896912e606642e985650fad172e17b850d02c21e7c09d84cf061e10dc21c843d089e108421582e904d609c40d3859f12ee24844a9890112d224bc4b9819905ae15943e845ab81861dfa294c2d70f9d147e21c843b0baa24fa09dc59f0b3a108420c813b08f20bdc26684fd877e155a17bc6030a3d04ee17b88a9127a14a42d5891b1296250c2d185a10b3e10ac2108419060624e41de83b10ba617cc27e8837107220ec0fc84ad1b8a1f044a2813b061d16ee4a18451121514a617b851f928611344a442f78bf2180c28682f7039a1e7c6fc842108320ef4215830b0b56113c1358271034e24844b08953116225cc48083b105f206643ea42f7884210641de842b0c060c2c2d585a30b421674213827104c60df42918529086611ac6f985bb12ee259c47382f706be147a2ddc42708320df4215830b089e254c45885bb0b95180e227845312e917ce4a5893d0b3a108420c8939077a174c1d8883c8a1b363c28645ab8b42167421384190be5143622789128a0716ac00142f78ba60bdc45644fd89fa143428145f9889e25da281c59f0b3a140a2f9c4d11b2614922f2c59f0b3a13542f245e78cf21a8a2e9c5e70ba6250a2f3c2fd05fe24e22f2c20d0ab117562b289448b970be42e545d385f2254a2e5c59f0b3a20cc41a853f105d16ee4b0835f11bd16de23e81b28b6b0edc167451f8b46167428f87be8b27152c6dd83308a3f20d425688308a1b15142a180248a0713f441e8541107513f62cf859d0ffe200c29f880089e7167c0d987fd0a7e1fea273c79909561e5a25ac7a10a821ec2257c4b5095e00da26fc81f103a11fc3d244bb8366168c2cf881709561e8c23f8818894b030c00c805b000636a42e543ed81be078c04f42c7813e0abc16385e6872f00b40af80491c210e3627384f3086d0e261fa85908633166c25d41f38b3e07cc277853a83c308842b7415b887a18e207dc39707ee0c8421740c181c6012c1eb80bc80db037c10e8049017901760f383910822174c04d403b8b46168415a8e12804b01740608025056a00ec07d88d0804b009401b859f0b3a205418c85a110b60e34060829b055e18ec337869900ba00ec2d1859304e209ac234843d035e03ec0f087e2804b167c2ce881504ee10ac13a802500da056c36a4363899e0e22164c1e502350176060859f0b3a16842d18277085609d402e86d500da0afc49a405d81820b2415f82c900ba04b40214315899e36720adc59d0b3e09dc1388427014a056c37542c9910621b402f88a2858f189c31e415b805a21b2060c8a3118a23342cf859d0856106417f80c081f700ec2cf859d0b42216c213842104e209ac0d7835b0fc6137c42440c18616211205dc66f0ba901860b2831d00c500ee21d84d90b3e16742d0885b0b46164c13b842104d6018471380c10e9e03ec37581e7072214cc34986950ba219fc05d803b08d502ee06f8025006e167c2ce859304ea09ac36a803f02ca0c7470f812d0176019a07dc0610876140a05dc04908f605343da406189b2167c2ce85a110b6164c13b842704e20294375806100e202ea030c0611c4e167c2ce85a110b6136413b8271084e029437581e70b260e4429986930d2a19fc21d80370b4610ac20c8263058e0b241be83630f8a132c27c828d10560c541c480fb0fee075c235810d0f92056c23d86ca871316842ce852286c7109c20c837d0b4216741b184c50a450d8e2cf859d04e2098c0e98362870b13246d8436381f61fda187c4c5060b10ec21b421b87b220a410d857085c30dc404842df856e0a5a164c4471c3903ee2cf859d0a1a03ec427423b898a1fbc19f84f8817703840f383910176026a10dc6b103bb19bc2fc40fd898a10da07dc07b11c502fe26584368173) (q (ReplayFast.packedGroup 6 0xa3e13a827104d6098c28782db11160b5c2874025804a117c147450f894624b416c88988a13071404744fd8f5a254a147c42b0832035418482a6806f0ecc19740258a1e13f401284a709fa00dc06a84330b4616842cf859d10820a3c4588522851f167c2d184fd006e210406a881b0b46167c1478823087a167c2d085a310aa00943e984710a120a8c425428f894610ac210828e89fb00dc06a881b0a1e10cc25185a30b4210ac210843d05d213f421d84710aae16dc416884f102d20b622687d28b6f168c2d0859d084e1084291831505460d5441f8817105a0b5c26d89328aaf10ac21084a305d211f425381b289fb035440d855709fa256c2b2843b12a9155e287844d12ad13f62ce859f086210cc2ac81f90aae0e942d085230a4a0c541ae81b1129e13f46db891c806f10f401b4291801e0a1a01bc42b0842128c174881b0a1e16dc14880368b6f12c40124291895616da01bc4b1006d0a3e174828f052237aa40dc4a30a1e2244251843f11fe143c44f84a312a210cc2d185a10b3a148c292831506ba06c44ae881b12e20ec419886510c5210f421d8471125a25ac156800f11470d0c144481b8946257421984310b3e16742ab855909fa0e940fc88a28f4f18440bd450f887a24bc2d185a108e20ab421f8901001e254c251896905ae0a1c3178dbd087625cc215842105d210cc287835d0f4e0354282862511111e9e219843d0b461684215842109460ba44a98969125e0b5c0d9843b12e610c42cf859d12ea36442838913104e2084087856508fe25dc3d381310ab1143e0d985a10b3a148c4ba85070a1e206a458c2a308e122b6251896880df0ed403748a9806e11f401248a39b6e247a44fc44d12d917a600c85e880f71dbc3b1807b0db9225629f87789123113c49f488992ea0c544b044fd89aa167c2ce8421083213f242dc5050b09213e215841906111f7e007828a8fbb047408044a390b6128a3c8c00f0f21128e2d1859f0856108423b843905d6128a3edc5a10b3e16743ed87dd109e1f7a443c00f1b4922162208436910704546d3487388ee22f23e1c4a70f8521b670a85a690d30ec419844a9896612a401b485b8076035242cc451122d215e46c858111a9214e6e0817a909f15046e247b992ea115448947ad889e24e2273c5a30b3a139a3d5c11d021d188623a86208f3b12ac3dc44e78f56139c3ce47ab895e168c2ce87ab095a1eb20bac165063a01a634284bc808b01ac0348175008921361ed83c2909310c415d82a9073211a2423c123022121160b684c2848b091406b403d807a07d40524843873a0e54152483d855a11b2331c14f0cc520ee2b68e151bf520e616b828b059a0cfc1d2833a901b06c40884173887e04b415f880d02020a9c0b9873c906f00643e448358452059c13c483385ae20c600887c88f6715842ac83dd0f6520be47888ef04f120ae0db817a86f70dec048482986862dc23a7c34305070a0c316864305960bd43a782aa81430e84050482582e6130a40ccdf10a6520562b483cd05ed204e19182a69023190c166480f8346062a141c283055a0aa43a7c35d0e9d203621f812d057e11b2401c32d10030ab41ae82a88ffb047c08747f7863e0c2231cc2b50c711fbe1628dea8fc711b43f0c16d0e791f461b88e0705520c843e847d78012004c2d447d585ae0a2a3e8c2a90f1a0aec1dd47c98b521d34321863a8f8f05fc3e2c6110a051f064d6800916ad1efe269833b06720d941dd43898abe156412183888f6b0f2414547b3845615ea3d4c1ef0a751e8e0dc817e83b30adc15441d583b209740ea479989a60ae415d83bb0f1a0cec1b5834d085d1e5e1d2833b067e19ce339828a8f2b0a1c31dc63b05951aa622a86a887770ee41dd842e8f1f0d3c19c478d89a60cf23aec629050d1d3e19686550ca2190c31482cb0c760a0a3a6c673050d1d2e0c8817a8e7b0c8c2614737859e1c8e6eb832e8e170cb400886568dd7004455646e9898e0c12326c3b30c9919e60dc86788dc7195c19646d5889a2dba369c2ab05520bd41568da505951b4615b82988d970acc153455d856a0a9a2adc55d086a156a332c1170cc91aae2268c7a8d53114c351c44d19851a7e1ae86928d3b17cc12c469589aa1a22349c2b505511a46236846903ee1a3e1cc853a8d1310f421b46839b3e0b2a33fc00f000e27b233cc19902f519ce31480028ce300442d6466f8b5a184c0bd466b8a9a10da334c2d71c41199e02f80528ccb001c07946638362044a330c2cf0cbf0d7417a82aa8cbb0ecc15382a905ea0d74326c2cf1bae186a325c0130b5918f615682868c770ab431cc2f5054d170e008805f000a16a42e180528c6f0714089462789aa07140c740b9898e02e2312c3430659188e1968dc7051518862638daa8c3f0b6c165461d82fe17c4324461b87660cc21cbc6810b750b1e1c782c684370c6c1cb405d81c2017206fc0df043518562cb8e188c1f037c6e743ed87160fb20f0c59703c118162cc88248c0707ac6f945338b3214ca298c5990a6102f606f80bc8b0b16542c2452f8b3214ba2b5c5970ad5019e071806680c7038c03144bd8b3612f204fc0e1013d026e070809a8133038404c409d81c202722b6c5970ad915c62cb85708adf165c2b744b98b3612e22fdc6270c1d17e6337863a8be719bc2fd458f8c36163a2f8c61b0c29) (ReplayFast.packedGroup 6 0x1e22370c0e501ce03a437080a70db5161e2cc81e70722223225ac42304d214f428680eb01ca039c21680a3103e207436688210b0e057c0b284b5104a201a2c3c0e70e5e108c134853d0a1a202c1ec822101ca1dc41f7823501d21b9407586cd0b2a036c41182770d76161c41388070a0e202423087f906360e3c17b482781b609dc34380eb07061b32411c0e50ee20fbc07486e501d61b342ca80db03c6079c3c9880908c6201c18e846706321fe4342838f0cd9208607280e70146108c134853d0a1a207c40e842d04e6130c25388068d3b01d40ed869d019d207e07280e70a8a150406a481d81ca039c29f803b80761dda40dc41b085a0c220ebc1e903ad205e15382ab055a0d7434b435386a20d4c0a047e785520c8415547db898a22123ecc4cd08ea15823e9c475098e15cc2af47d180220bf46d0416f846e04140b787e68f970dbc15547c3865e36ec2a447bf856a10f423645b784de039413080e9011e16dc04847bd885a108c344843708720bca3ddc2ad00811ee622b844f12210b8607280e905c11ede29a84fa8f63045423747af81361eb62f08e1a8f4b08842b6479f81d603a408a802b008e219a3cec32502d51e6e0f881e9022116c61da83308a5f0afc1534225803a0be411285a88707059418e83188703079c1c8809d1c0a019216ac383082a0e02169c2d305aa16c2200c1e70a5d036620080d88f330ed41974791886a044c088818b031e08e40b481f1034204d21cec39d072a0aa23acc3c507860fcc1b582aa8eab104c20f83088d2f0cb4345cdc7051119a61af832c8cbf047421f87fd02061f74012c111047e07a4012462b83da04421eec3630af6104c1ee85790ac1175e12185768267047c21f810102661ff20b9c43f025a04040a581728b9310fc11d416b82d601aa2d1c343090116862ad8561098e15ea143c2d9050d167e1fd82448b3b0ec439b450f90da15b2095c12b020508a608e822885e30f7c0a04229820208a408142ed85e2107c176450987fa15da27ec3fd0af1137e1d884de89e7049408744e785fa0b3a26fc2cf0977375c19844af88ee10da112c643059505be0f5816e811b09041ff813b06120364190808d055105be0b782250269128e07580e9094512b607280e90a11128e08e803e89030a2c6e3832e88bf135c19c442f87f6034a215c4d50319109e26a818a88431ea428b8de2883314743d44333872a0ccc1bf440d880e102c2068541046220ea1dec373099e0ce21ddc60b02890c5622f843685d31ba42bd428f86f20aaa13cc0190b92176402d865f010909d609181c102210096012883484e300943cc41ad804a1f420d5c0250f7d058601283ba81f7009407d4141804a10ba09ac02504f104c60d68265035503562ab8788807702a439a40359b7e1a2a019c00f0bae0a22012c033026200ec0b085a30b3e16742158421083200941df855b026a04e401a88f30612050427384bb09061204420403b81aa10ac21084a3007509ae1f782351bfd0096012826389a6375211dc4cd1ba906ce39d877d014e1fea0d3c6ef0eb202ac3aa4141895e1e6c2d184af0f3900ce01988d8807700ec17441318946232a019c0d5084e128c2d1842b0842106429e803b05d200cc0988141036616044b68315077a069c4ae4141884e035401d828e8263035401d8427051e0504019842b0842128c06a803b05d205842c0853d083208ec09883bd062a216211dc141006610ac21084a301aa00ec17481610b46167c13a82630a7e208c25681570f750506019842b0842128c06a803b05d205842c085a30a7a109c20c879f0282241447b831505ae0ef447e81a78762129c40e4161915206ca01ac5a30b3e00d43d287b108fa1eba0a0c4fd0f3e00cc21584210946035401d82e9084e09c4135814102620b5c3e9831502c2143c48c823b1266069c0cc87da8263168c0d984df09e6207409884ad0f6d13f6019842b0842128c06a803b05d2168c213859f0762168418a850f09f91686019842b0842128c06a803b05d2168c2cf87d309fb06cc29f84a710450506019842b0842128c06a803b05d214f420c83bd062a1f4c42b81b2806b05042d1859f10a2137a019c42b0842128c06a803b05d200942d185a108d20ab423581150a7a109c20c88ad006600d427e82d7120222243c88329076205041de84de89fb035401d892e806b035401d892f0b420354456842b0842128c01d82e9084e167c16b81b309fa10ac21084a301aa00ec1748427115a0b5c0d985a10b460094235846900660ab408a89010f2211fc28388208067109c06a803b004a168c2d08469057e11ac08a82ad0856108425182e9115a1e7c3d685a30b42167c4b9892f10ee244c2b282d7001200543348823104e18ac2df8035006611540f38391063a059429883190d021a5a3d6c79f01aa382c3e58df90f7108ee01285a10b3e08ea287c4a312ba0b5c49544fd8a0e209a254c1b502f5109e27e89530a1e128c4a8859f084e1084138826b0f3e00ec47d8927095211344ab831502c21334262894f06aa24744ad8955034e15940cc83430fb112a62158421094600ec17480250b461684234846b12a6143c4a8859d089a12a44ab85250a46043415187bd09621f0a2dbc37903a1143e287890c8aaf202c05387488a1f11444a944f38b3e06cc40f854109e5137e2d1859f09bd)))) (q (q (ReplayFast.packedGroup 6 0xb2618e831b0ee611843b3411b84d60394073803f0dee0f3c07586c50db2036c33685a708221ac43048dcd0d6e383c08d877308c611843a8876703c620ea08dc26b01ca039c01f86f7079e03ac36286d9096a09a42168423096e059416484d90af600ec0f0847d08fe1da40d3811b0eda0ba43ad81df1076366c3b342e984d210b42118273029a0bcc21f80f9051a11b208dc0e501d61b14134827309c21d6c0a680ed01f21d4401581e302350b2607280eb0d8a039c37b826908461e943bb857b09da13bc3b6875b03be086441d8346807f09ac36c80eb01ca036c0738269084602a41f486bf05d2028c2ca884b0e620c7401f857b09b20b2441384ed0e560f241c585a7118e1adc1d983448593039c13580a910960fa407282e9014616542118269007e15ec26c850d0b421b640f38391086214b407580e70d7e1cc418e80db085a108c23485330d3219b41e583c90e4e366c395403f81d6039c13580a90d7e212c398831d02ca039417480a30b2a0b241f486d9096a036c01d855b079a25bc01f882703ce0e4417b866d0ad21a64299403f81d6039c35f803f10fa00b4015872508ce1c32174c0e704d602a4216827305d2130c39842e9859209ac054841b01ce09842bc85770a0a143c4138531079a1cd42a782e88a6309ac36c80eb01ce02a435f831d07d2036c2c3450f883609842bc80eb01ce02a435f831d02ca166c1f486d901ca036c134842301d2146c28c871f012a1cb403a81db11ba0e1c29a857b11c2205401d42e981ce09a421183cd07921cd4395838d0af50b2607380e5046a213a135c2c9085a09cc13584c3100d09ae07482c90dca09ac404839103ce0ba4073872f01d61b34072877101b609a421183070aae14342bd84c70a1e033410c87cd09ea3752287c0e50ee2039c11a856701450336066831d02ca0bdc12c80b70176243c03080c3013503360b280cc860f05941c881e704420c1c066c0cd018e1eba183c22107b20c740b2839103ce0bdc062805c84d70ba416480e90dca039c39780eb0d9a03943b884b5085209bc06d826908461eb418381e303b6077c3c987e50f9a118c28d880701460c741f7850f0af614ec23385570a0a1fe41ec838f04d5143e07486e501ce1cbc072877101b6136427884ef100a155c1e9838b0a1d0ba616480e50ee212d40738269084616542cb88650146155c2a782e8860f0b2441f87ad0a6203a437280e70e5e03ac36680e50ee212d406d8269084609cc12c8dfb1c36243c35d8e15060e1fe43c3879300560fb440286b90af6155c23083d903c2046c40380ed08fe05343d04787859220fc3d685310f0d20fe072877101ce08d411980a30a361f923d6c0e705921cbc072877104d2108c10c82210f9a21442ab478781d21b9407586cd01b6096435d84670ff11aee487838f10751ae626c84ed0aae0f642b6453181d61b340b181650f26118c40342c9896a03ac07280db01ce1b8429880a7042a1b2416484050816101c1c58387071e0e443c087830ef61e1c11685190146178c303827702c605943a984650f09181e07281e308ce1d4a2f1c42904de039435d86b30b0a141429d84d909da20fa28cc41b04c214642bc422d81ca039c11682310eca0bbe28d80a28593039429880a701d61b2410a86e101b6039c17787530056058c0f186b90146212c3c2859b063a1d1c11687650a361e1c70881e302c600ac07280e704d209cc02481a7013e05342f180ed0c0e0b223a3c1e30e8d1ae637081e301d6039405386c9042a036c2ca82310e8d0bbe0728531014e03ac36486e1096a036c073826908461eb4177824d03b6079c0ef87650f0e1d842318785063a146c05185830a0a14743c183eb0b0a1ae4336882110a313bc2bd458381ca039c053851b014603ac364831d042a10a406d81f30f5220843c4855b09b225e42b686af0d621a0433685830705146e20d82610a3615e2177c0e501ce0bbc118884f8146213c3a4c41b04c21d22427c2690846143441ac5670af51d262bc8577099a20d2177c531014e03ac07286c9085a09cc17781650e9120fe2b68788868f027c0608347004e00a43a6483b805a027a3d6c0e50b3616643c284630f0d0bbe0728531014e10b413982ef0b361d26261878485df14c407280a701d61b2410a80db01ce09640ee80c1036610b421182ee8e8f00ac0b187ad013d14c607385310e8e1d22412c5070b091d1e21182690a1a15ec263856708f215822b3c41b04c2153c18785788a6303940738703045e03ac36086e1085a085c41d874703ce0e442b388250ac6156c1c881e70b2e106c06d826104ee1a6c29885050af1159e07380e5096a106c130896f107e14a405180e501ce1c0c1f7859701d61b0406d884b0e8a059418e827705ee1a6c2b38532909710b413984c2907f165c07380eb0d82036c21685050a621a6c13b882582be059438988250e8920ee2b186e11076156c41f484189e21d0241fc4b501ce03ac360803f10fa00b4015873908ce1c3a01fc0eb01d220fc233803e907f03ac07480409077106c13085790ac6039407387030dc212d407485130a361464390809500ea239441ac4790abd12d620d82610a7a15dc25a482d81d6039436281650ee5209e07280e70eea02a4399403b81ca039c01d46d981ca039c07486d901521b72411c747014e1e1a410c0a707b2) (q (ReplayFast.packedGroup 6 0x166423d86150a66202c34d849904ee057c3d040b580da018403480eb0d9a03a437288b7007e11ec06d883f016a218c043880708c611843c98047005621e205ac8b7107e01b4030806901d61b3407486e501ca1dc401f847b01b6039c3e983830146165405a880702ca033413b840707161acc402857109da202a05ac0e501ce22dc01f87d3070613ac051406d80c201a407586cd01d21b940728771116e00fc23d80db01ce09540ed81e703be12ac25a87cd0a36028c1f7806d09de13c406a880507b20e2c2b880df0d620124025866d0f4206cc18e849b100d01b607486e503ce12d40ed84ab03c61e4c129803f085209a421184630842201c1c280f101a9018607486e5007e10a4134842309b202d4405838500c2076c0f384ab084212d2030c0eb0d9a01843d0815f00d203a437288b701b603042058407072201b425a81dd107e0962060c03f04d2108c26c80b510160e1423a80eb0d9a01843d0804902be03a437288b708520394073821b0ff2030420483d707a638440d9880500560a343c9835509a60c52060c0eb0d9a03a437280610f42086c3fc804902be01a40728771116e036c03687f30bea077401585e10f26026c23380c5096a166412c40b5818212d426d880509ba1f3407486e503ce02d407586cd00c21e84024815f09b201a401f847b085209bc1348423035e0d6c076828d028e1fe435d860c818303ac36680610f42057c07888070b2e01a407486e5116e036c41f846308c21e4c3fc81e30d76096205ac0eb0d9a01843d0815f01e2201c02480e90dca1fec05a84b508c611843cf8792816b03ac366831700c21e84024815f09b210a413782690846137426d87cd100a06bc1ad80ed04f60b92030c4d901d61b34137826900c2035405a816302ca1e4c4038463096a137471187cc816b018406a80eb0d9a03943b8803f083610b4078880709361fec18b804b018216e403180590169030607586cd007e018406a80f1100e126c3fd80690bee0302078c3d90b2e01a407586cd01d21b940728771116e00fc23d80db01ce0c1c18e84b5107e162c34286870d0202ec13b84fd03b61e4c25584670a361fe4051838f07de16ea030c06901d61b3401f84990942201c3fd804b07ae01842fb80bc80c303ac366831d02ca00fc23d841b085a16e42f2868100c20b8c25c82fd016b0c243ff4069916e03ac36680e90dca00fc134842304a2087405a821904421e843e6880b0932123c4038069005600b407887930ff213642be838509aa0c52034c0eb0d9a0c7401f847b00ce02ec03440f18f4200fc24787cd01d61b3407486e5005600b401480270f261fe42d680f90c0203c418a84e91205150e2b8831710d9021e0b2831d010d14c607380eb0d821cbc45b803f02be0594389849909c914a624b881c872f0c741cb858a8a1f22dc01f87d311ae0edc463419b81ca039c45b803f0fa60e0c0518703045e1b8426c80db03fa207c10184ef0e3a077c6fd86170335139607280e70e8a029c3c2402f81ca039c45b841b04c214a405186e101d603a42318461008e143c272802b005e1b3a287c0e501ce1c3c053875289d714d427544fd8056078c03380b504ed13ae07586cd01d21b9423184610f26011c01584e590fa21ec2c08874896b22dc25a880881ab22dc07280e701a9138611885848977052c09f44b581ca039c41144ab916e039407387e50ec602a438f449d83321394196447f88ea1274335447d8abe156c26684fc881b153434443e5803236821d5c4cf06de0cf21c1c41b04c215da1a3c43b0a6a11a218cc43b0a6a11aa174c4bb059900fe01f88b684d715dc08dc11b0a8615043c5411b912a1dc201fc11b01ce09ac01f80ad01d6039405586bd10961c1418e81650b3603a436b84b504d210b421182e90af61c241e682170632028c2ad823112de11f437d834707160e3c37f8d9b0df10d1e07280e901ce1b5c21480db0b4a0bdc35a81db03ce161437a87070a0a1ea218cc42304d215ec3a442f381ce039407486d7070e0e4438085190e0d0ba608d80e704d600fc05680eb01ca02ac35e884b0e0a0c740b2859b01d21b5c25a80db09b20ba438483cd042e15b4358866d07160e1c1c886ff0e021c1c27885190de6028c0ef840c85d3108c134850d0236039c135803f015a0394055884b0e0a0ba423c85a085d3039c072842304d2143426380eb0d7a0c7407486d70836036c13085790a9e141421b838d09d61bfc38383c90b0d046e135803f015a039c07280ab083609841f183e7075a0eac1f2870101460ba437e403f81d603942168273007e1b1408d831d09861dca08dc42d04e6130c13586d90236209c1c880db01ca039c01f86f7079e0c6417980a307ce19b434280eb0d8a1dcc253838285e709ac36c811b104e0394073803f0dee0f3c20d80db04c20bcc2bc85050b0d0c0e707809e85e709ac072803f07c60eb41d583e50ede1dac20d826105d315e420d842d06060dbc4a6411b8632039401f826b01ce0ba4179811b07c60f9c3b7851901450c66072803f096a039c13484230b2a165c43280a3106a1dda179c0e5007e039c13586d907160e1c1c7876d0ede1d9c28c80a305e6118441680e50ee60ba407586c508ce1d44015806701761a1418c84ab10361daa179c0e501d61b1407386f7085a108c0258d9b0ed10ba607280eb0d8a) (ReplayFast.packedGroup 6 0xbe45b80eb01ce00bc39786c100d2058c0b2870f09ca02d401f802f00d222dc073872f01d61b040b284e500da14c406a815f0e26126c39d83d5062e125424581630e1e056438b825304ae039438180e90db611ec06d82610722018c04e807100ea031c390866d0c061ac430280770e39018e01780690a62035407380eb0d82057c389803f116e1cbc0b284e509361cec1ea825108f6177c70a80630add032606180cb0fea0272036c0e701d61b040b1870f01d21b6c01684650e7101a607280e7005e033406480e7005e1cbc45b80e50e0608bc07486db01b609a421180690a7a07f41c284d90706028c2ca819b096a0e440f388191c3501a6073802f0e5e03a436d80eb0d8201a40158029004e1c3c2d6860100da084c108871301e61c7407c88a680db03a4073802f0db6032407586c100d200ac387802d0e72119c25a81e70b321cbc0728703045e00fc06d82591c3617cc6f8806d08ea033c2a68314819f00fc23a80e7005e1cbc0728703045e03a436d88b704de036c13080a30fb215841f784d5019e1a7403881d30e4101b607480e7005e1b6c387873908ce12d40f3839104d2108c1c284d90a6501a6064806901ce00bc39780e50e0608bc07586c1007e10a413780db00ca02ec03681b3096a14ec07881f30fa61c74432821104b106ce07380eb005e1b0403480650176032439780e50e0608bc07486db007e09bc06d82610b32079c1c0825900e201d410982110e421c4c38e81d3091e127c03bc183086d01b607380eb005e1b0403480650b9a1ad405d872f01ca1c0c11780e90db622dc282806d096a0e0403a8077018e1c843a185850a42028a036c0c901ce00bc39780e50e0608bc01f80db01e206cc12c821304221c4c38e848f093e01b428984368367039c017872f116e00fc072859b0b2a219427280a308ea1534249843681e303a4073802f0db6076c0ef87210e3a146c03640c980d2039c017872f116e0394381822f01d61b0406a80c908060f541e881b30e82018c3a480a30ab603c410d80650b9a080435a885a843703a407386db01d61b040168029004e1ce43a68215851a24da100c06301ce00bc39780d5042e165c0728703045e03a436d803f08f610a413780db0b9e02ec70a82590ad6079c26c853b096903c607280e7005e033638180eb0d82106c216805906121cfa064c0d50192018e29e841b04c2039407388b701aa00bc031872e8193039c017872f042e165c03480e50e0608bc07486db116e00fc23d842904de036c2b786a70d621acc35a827703b6079c0ef8721096a1c7428d80a307de161433685050716210429d406981ce00bc39780e50e0608bc07486db01d61b0445b803f08f6036c2078409062e0c740d984e50936125c06a821f00d215bc359827703c6079c38780b588c612d2034c8b70836039407382610a7a018e2a080618aee028a017c8b7007e11ec07280610dc2029c03480c9005e0934100822d096a0e4403180d51042078435685e1013e22dc03080a701ca03ac36486e100d20324017824d007e11ec1008063104203540f086b10d761dec357868100561d4c232858b09c9018e45b80610dc2029c03480c9005e08b425a839101ca039c11880a301d61b2410a803f08f6106c06d842d019a139418e80f1034e12843be804b07ae086c34280bb0c9e19b403182e305f602d210dc0eb01ca1b2418e84bc81e30c7402481450c1619f425e40cd883609842498577047615e2064c0eb01ca22dc03080a70d9200fc2cd859709ca1e2424b877d0096217a034c0eb01ca22dc03080a70d9200fc20d80e704c2057c0b281a709ca122c24c80690aee15e4060c4cd0abd01a607580e5116e018405386c902ca139401f80e702be069c24d877d0096126441080d50dc211ec08d81e10d620774712402f81ca22dc03080a7042a1b8406d80e704d2108c0178405080e0e1c1c58391071e1e0c3c084b50ef6146430380a304ee178c29e881f09da0e12017c0e5116e018405386e1007e11ec073806903b6079c0ef8765096a1d8428d80a300da0354410855b103e078435886a70d6a03041f587830a3a00bc2c184e4818303ac07288b700c2029c36480db0cda0c742c284e50a0a00ba036c03f085209a421181f309de1f641c2406981d6039445b8061014e1b2410a86e1007e11ec06d80e70b2237ec12c86810d7601a43a3806d01820bdc41083d70366125c04384e4818322dc03080a701ca1d4c3bd803f08f6030425c846509c9030607288b700c2029c20d842d060202d6184877e80db036c03082151bf601a413b86b30b2216e407580e5116e029c364803f08f6106c073826101e2018c20180490096069c0d984a101aa15bc29e826a80d303ac07288b700c2029c3648215007e11ec0738317063a06cc272849b034e01241dd4061916e00fc07580e501b6039c07487710dca1b34034806100da02d425a8599072203243e98383014608d406680c1100d03c62c882f70b7202dc03140c981d21b9405a84b507221664036806901d61b340728771116e00fc06d80e704d2108c0788807060e059418e80cd101608d406480c5070a028c1c084750a9a00ac0168793062a1fe2078c0e50ee222dc01f841b01ce09840788235014608662bb8579028f13346f140f181d21b9405a84b5072201b4030806901d61b3401f80db0183))) (q (ReplayFast.packedGroup 6 0x9c05483cf0d8a0e0c05183e700ee00bc07280e7116e00fc02c87d3004e02a41c180a307ce03ac36283cf09b2015436c83910b32036c01483170cda1a640304029805e22dc01380a901ca039c01f80590fa60e0c05183e701d61b141e780550db2079c1c8859908f61da4014802d0936069c10e80490fe500b607280eb0d8a036c3b9831d00d900ae35b85de805303943b380eb0d8a0e442cc802b00d21d42013c03f00b21f4c45b802f0db203ac07386bf007600b401480270e4a01741e583c907521c9c3a682150e55017601788b701ca039c37b80eb0d7e1b6401f80590fa60e0c051823507d2136402a81e70722166406d805d00c61a6434d866d04ee0c5c18e87270e62126c24b821e80c70e44030c5070801017607380eb0d7e22dc01786d9007600b4392802b0e1a059423287308077039407388b7007e01643e98383014600bc37b83e901d61afc26c80550db2079c1c8859908f6036c02e80610e62018c128815f0e22126c24c87270a8600ea031c0e701b61b6407586bf01ca1bdc1f480610e6208d403d831700c614a4393406182ca0c7403d405d916e00fc02c87d3005e0ea446b405981d6039c01788b700ba02a435f86d9007e09a42118067079a0f2c1e483a700761c9c3958385091a016401580990e19016601f88b7005e017405480e701d61afc030873108f6019402c881b0e510266073872701d61afc0168029004e1c943a68315051a134c494406581d6039c35f831d02ca019405d817480cf03ac073802f116e017405486bf00c21cc41f480550db20e442cc803f08f6036c1cb406181ce00bc45b805d01520fa402a86d90722166401f841b01ca036c13080b501321c3406284110cda16f4358809d0e22019c39384970192018401d409d816a039c23d826f04d2126401d86051c461c62033c0eb01ce1afc0af804d00ce00b404e40c9816a11ec073849b092e087c2b7803a818b00bc45b805d0152039c04c870d01d61afc18d809d88ca1c9204cc03f116e00bc05480b501d6039c35f83e900aa1b640f383910b32106c07280db04c2026418b8727092e00ec04e80618a7a14fc030409d8152039c07586bf01b61b641f480b501320c5c39384970076126c10f802b02c611ec031856f018a1ab42f0809c816b039c1e683cb0076125c39340998056058c03dc0c9082216f4032406381d6039c35f847b01b6102418b87270936125c10f803b04ee1acc2b7405d916e00bc01f80eb01ca039c36286f700c6028c02e8099062e0c743b487730936125c0d3855b00922272031c0e500c61d4407586c500aa00bc45b803f0836098403d8317063a1da43b985790aee122424b80c080f71b6407280eb0d8a00ac07386f7079e079c1c8859908f6036c134842306061acc20883af03c200ec1c2854d1bc5018e01780e501ce1bdc1e780eb0d8a015445b86d903ce0e442cc803f08f6036c03180a307ce01dc034876680bb22dc01780e501ce028c04c83e70dee0f3c02a86d90722166401f847b0852106c13780db04d2108c13080e90cda1ac40f0803b070a11d43ec856109aa134c02e807103a60dfc03d409984d2108c29e8385103901a607280eb0d8a036c232806880ef00b418d806d86061042031c063007d01a61cb877280c7106c130821880ab00bc45b803f08f603ac07280db01ce03a402a80a9079e02ac36286dd0eea018c23384630ece0b243b9838f0b36162c34286bb0cda076c1f382ef0955018e01788b700aa02a407280ab0ea2143c45b802f00aa02ac07480e501521b7407586c50056058c3ba803f08f610a413780e70a760b2403180670092012c0d38769094212443de803b0a26145c28a84cd023601ec04a88e480c7039407586c508520b2407486dd0056058c21185d1017617842ea868507da12f43b6877308c21d9c1c7847280ab00bc45b803f08f603ac073806d0a1e01a402a80630db21afc04c8077063a0c6c39884610e4901de07580e70d7e1c34015816300ee019204cc0eb01ce1afc386802b03c6039437b847b0186016439480b50e62162c342890f013102d620d80eb085a03a42308047061621bc04fc379055101de07580e70d7e1c34015816301ca1bdc1f4842901b6108c07485d1017616f42ea8685097a1cc423080470e4a21741c782b1082209ec1e4835b0e55018e01780690a0a22dc07580e501ce03a405686bd0dae01dc37681e302c600ac031870508c2011c37c8875071e0c6c05a86090232032c03285d10bc2027a065c10701ca039c139826102a2055c37840b581ce03ac07286bd063603a436b838f083610b405d85f900ca0abc14d82ff06161bf2031c0e501d2039c45b802f015a1b5c07586bd005600fc23d858b0cf61a1435a806305e6028c2a284e080c7243c0f1809e80ab22dc017806d007e11ec0318467016a03ac07280db01ce1b6435f86f70e621c941f4859b02ca0c742c5838f005a1a1405d85f90cda019403382b107960f2402a800d0ce502d601788b7007e11ec07580e501b6039c07480ad0d7a1b5c38286f90b36059418e858b071e00b43428681017617e40328067055e0ac400e800d0b1e18cc03b85bb07961ed203bc02f116e039407383e707c6028c28c870080db03940738827015a1c1a034c02f085209bc287853a80c7039c03184630e65018e01788b701ca039c05684630e0d) (q (ReplayFast.packedGroup 6 0x444e14095839a0de404f8111007a0252239c01b0b1d11c60da866e88cf003452b4463836a1f1a230c44d137d1176156833f0511069e2d985f1034d0f1622883c485231a0c148424d85ae0932210c2fd1a95106616b883688230ab432e425384a60a2a205c3b30815103e1d9858f0817196c32486610c35078606a843b03c1102664b845118e9101e0098994880b13d42ac42dd85ba19ca1f5c2d707d5100e2288b4e8803078406a43f19962114467c43ef816602040bf43ed8ba602ca1f5c1750cba18fc156875c87d3197400982bf13e90f9e21d8b9a87c70afc32e43d9818637b21ebc65b0c6609221eac44d19210f4e00c858e87a310ec6a243cf8876323a1e6c5270797090c284421786ce085a1e4c3b31b450bfe17f8c96878f0b5c1c343c5887635aa1ddc35f0c350eb617c84a4874f0be4326439188720e421d1c43f087630da1cbc43f16b50e4621f843b19490e3621c843b17650e1e1d98dd9006f0d0c01b4385889e2e8a1c1c00f001a29521c0c5c50c010d962278d6a843b1d342c7821c8667113c61a432588762e9218ec00d14750c6e0058b56862f0b743a643118686291a185c19902dd0c1e2278b4e8607113c6314301803a16b217dc43b12610bde0da817e85e700742c742ef824a0b920b1c34302c50b960e6811085c7049440642c9991a114463942c7889e2ed215ec5f10d490ac6010835f02310abe1a180b5876602d214fc3b31b410a765cc8295889a2e72146c007136509de1a18b9a84d7113c5c5425996b2095e2278b5e84ab008432b866884a720443164251882610741be424f87e62132126c6310c8e18ec14841e18a5e0494087811100ce0782125c6311b7e09264018288847b0dc4154422d845a2baa11ac35d01a908c622a8451166508be16b87c8845b11345734221826206bc10681e900c9087e6da832c843b192414e82ca8437091c2924219824a0442109c237042508562198214842f0af4154421586ca0e7419c42138472044a108c413082a0d6a100c33904020cf20f0c2a303c20a8c39e847084030f6c1ad41fd86ca0aec15441f395b2113456b41e781ea1e9c2ff41e3848e15da0f0c16d08e1074e2bf8524836716cc2f8815e834f06640af419b82221174293417587660b320b7c60102cb184c0afc15f01e9058e0cc800f065a127432885fd0c5203dc24187de82bf0454406817a82b3113c54f4157838e062a0a8c65b0c660cb414f8288828b148c2eb85268237114458841198b1e196c30d40f987660b3a078c455162903860cc882a81bf083403040db85ea14ba06cc3db0281032e065817a81ab0afc15440cf876636b2066c1990951032e0d8852681930d740d8852d0a4d03161e080268183066405d4035806a138a05dc203076a370a05ac657065d02ae07082c6814711240b7409d8442037a02ac31f00a902660028666810f11dc25d407b89ae0cf2036c3f1066500a611e802880d7092406c40698946197a033c399083100f61d1803c80cb135c0c7406388960a5a030c4d703190176192806a80b30f842864055883e10941908297052a111c1ac403f878e104c1e2403b839a044a017c4d10392062a016c4cb09fd00a62a983f50aed009e20d80e501ce098401f88b7005a028c01385770af211d4060402781ca039c45b802d014600bc01380ad015600fc01d8029075a03ac35e838308ea153423f84370df6127c0d3804d111d00ee29e83828053039407388b7005a028c02a802f004e02ac07480ad0dae0e4407586bd0b3200fc23d841b01b6098401d824b00c200a4384856f0d6219b418b831d06221bec38286fd091211f42bb4029807e01542cc88b7005e009c05580ad01ca03a407386d7072200ec125802d0146018402e85fb049e03ac35e847b01b600a42dd868100b21bec03181a70932162c3824063809a051202cc47b01ca039c24b80590e09018607280e704d2108c1e683cb07921c2437d86ff091a11fc1c6838480b3039c07580e50b161af201dc0e501ce22dc01680a300aa00bc01380ab01d202b436b83910b3200fc20d8261007601640d3821300ba0f341e587090df611fc2bb405d8d6611ec07280db01ce10442b780290e11016607380eb01ca1af406d805908220c5c18e86fb09361c1202cc0e501ce017201dc055116e00bc01380ab01ca03a407380ad0dae079c07586bd0b3200fc06d8059034e00ec02ec3cd07961c2425086fa807722dc07380e5005e009c05680db00aa166405580eb0d7a03a436b81e700b2069c01680a3007e106c130803b0e12123c24f866b0aed0166109815f04ed00ee02a88b7005e009c05580e501d2039c05686d703ce0e4407586bd0b3200fc23d80db042e15bc13b86b102ca057c3368705034e0c5c24d86fa805b015445b802f004e02ac07280e901ce02b436b81e7072203ac35e8599007e11ec06d854507ce08c40168709079a085c2b786b10d6619b413b8317063a057c37d87050936069a016c027046200bc02a88b70156039407480e7015a1b5c0f380eb0d7a166401f847b01b600b41e586fb092e128438281a70426021a016c03f116e00bc01380ab015a00a411883e70a8a015407280e901ce1b5c1c8859901b6169435a88248053039c07580e50d7a0c5c18e86fb092e1c12013c0550b3200bc45b803f01d6039406d80e70db20e440f380590fa6) (ReplayFast.packedGroup 6 0x263a03ac0370cb617c410182f700e902065de800d0766080c040828102ea19142e986111b7a02cc2d8817e8103020403781b514c9031e1d98545018e10ec26280dd067e12ec15e819108262dd2063c0c71779037621d81d3016a007c00983e313ed031e1d9820308c60fbc1f189f480ff03241d98505028a047c083807f0012127c1018075079e078c1cb40758766080c1a18037070e1f0c04080bb1bda194413f859709ba01bc2ab80dd018e01d41c9845905a501fe08f83b302c60f3c03f84b1067e0af45cf44b183a602d4009849e82c70ecc1a18037016a195432d80130bd617c4334849e823f0ecc08f816308762e7c238c1d3067e0af20b1c00d072e0d0c01b865b0be2058c0bf820314f9058e0da816319910e5e0068a78823f0ecc1cb811f068600dc05a86550cb6007c2f585f10cd2332215ec43b0579051606483b3001e11c4258807f087601c40a244b1801e0d0c06080b500322c5a03fcd5d04060fbc5088125022206c4037817f0c2617b403f85ac88e3003c258811f072f10ec26283b3072e0cfc25d81910826332415ec2030579104e00f8470872f074c1cb41458a6a1314194830f08ee152c19f84bb0c0a08ac286841304a205122a5c48f03a63552258c00f068603041cbc0b5003e332208fcd5d0b723312064c11f019212c41cb823a8a8f04b408144b18962069c192823a89db14bc15f84f0896308ec21d800f174a0d0c1eb85f107a6033457040c9823e1334258843f07a232240078b0b00320f4c281865b0d1a184406444b18476047a064c3430332138c19680c902f5116e2288d428797006458741e383c6074e29a84c504060ed43cc80bb0caa196c0c886a10be2199c0bf85630362074c2a341e3867e0af20b1c203076a1e6432a865b0bd617c40bf81b514be1264303411f83c6047c21c843b087e35246b98c9b1ad2058c1ae84330552116c1e541e3823e10e421d81e307b30d0c5d241e384060ed40f187c3163e159458d411f823e2e8a0f1c203076a0f6208fc11f067e0d0c258856112b235cc262853501fa12ec302827503c608ac0e581350242043c0b683188963047c1a1833f076a080c5d282bd898a12ec30281910ac605f415e8548823f047c0408ba8893f324c0348a1481030ed410187990cb617c40bf80811bd9047e24f84b1023e19ac5d444b18bd210d419686550d422ea41da820300de152c27684b08bd30cb432d86550d420c3c2588c9b001e0f4c59144b1876a080c2a584b1096617a458f80c115a119ae406806e8cd3080c24c4667898a1eda330c1911b29197e6a3844d1a85195e00786968bbb177405680848c9f00842cd464b823a21f4012463b88a6113c6864631889a32320f1c4350226149429383f903c518b622985de8c2f11bc0bb84c28c2b11445cc460d889e2ee22f2c02106be1794704460b889e2dba304c44f1999181e006858e8c0b131429a84f88b6302042d8460398120fb458a45ff889a30222fdc6a90bee331a288c51102fd17e62268cf48bef114422a8d568beb30242268c068be7357c2268d588bcb0ecc2278d6e8bc7113c59945e1876a35222efc44f176d175e62e80b51a8d17562288d568ba32f542268bd28a7f0d0c29f45cf87f2147a2adc4c50ab5173665b844d1971171615e854a8a2314442a545bb8b7632822dec5a71af516ee2268c9e8b73080c231421f86c20d0c10f86788b4f131c6ea45a5889a338a2d0c44d1669166e1b081b90a0638242ee8611010a02b43d1447d88fa2ed22ccc0190ad116562638de2834f003c1a181a707ad164e2288d8084f3030c13c459188aa141a2c5c6d516e5161e60c844d1835161623b87da8b071144510457f8012192a2bec451143515e606180b28ae30b643e4456f87661c8c0ba456d803e00645724463803e118a2b5c88702e90fbe00987d70a0638242f5861107dd14fe29f881685070b6414145698762159e2c78e090c921982124c343049115862288b7481830d0c060455f88a22ee22adc5350795155e1d883310b26195432184b1059d154e2288bb08a9b11446bb454588221512065c35d0322032a2a2c3430d1600da062c261084609a410780c48a870ec43e845418766334229fc3b105ea1cda29eccf9089a33f2299c45508a235f2250c4a119a9126e3198649093514c62288d608a5b11346814529953e113455145218322366228dc44d1a2101fe03f80b28a332e9c28bc45516d114562268ba68a271144665450f889a2efa284c44d175513be00c80c309de140a283c451176d13fe0c881b289fb0ed410183ed8032030c1f68502879b0f3429144f18a6a0d1c23781770e7913be2ee808489db14d40d881d289d711345b944e986c2087c3d1411d89460472272c4c5097513861f189e089b7113464c44bd88aa2eda25dc53509fd12e62288ba2896b1d3c61b44ab898a14d429144a9876e0b32250c44d19ad08a615c84c282cf13546ea411d84521eac08e87dd0222040c0b3823f0f3604d224fc45116d1127622a8cb089370b5c3ca40258ffa047c081802502011266059807d02fd0f2e293852307960aaa24bc2fd05951256008858e812b025401d828f07fe0912249c2d70da50b7600d82dc892311446a543cf887e0f3a247c3b305ae094a246c451180d122e500844d13fd120e57d844d15ed11fe605845117b511f62268bba88f7))))) (q (q (q (ReplayFast.packedGroup 6 0x81c21541ef83d231542f08d4083d307946a783b718ad07961d983b118bd028e26581a3014505c600d85ac820305c408041e3887e151a08fc34d023d07760e3879083af132c0c641d595822c641db8b2a83a7074c0ea83b3076a34a20eacd31076e347a0e9cc5318a20ec46274195832a30e461883b1185d06566f783b7076a3252046c08d07fe0914089417582ea336461e83b7199505d60ba83b5076230ea0bac5411885058e26b833a81ff068c22480fe82bb01940eb806082af2d944148b6a828b0184215803e825b135c0c540a38146063208fc4c90675046616c82cc820707a40f784fa81eb186c6eb817481c70fcc0a040dd87ee0c22065c299052e0e5417840c98572204c23440c7876a0fb205fc43b017d02f621d84ec813b165c04e40af8876199a056c00d063502ae2678156810f13243c7407781c601da03fc451134901d60a7808680d3113454f405b83ba02f2012c2bf08dd00060128009001a000402d835f130a0e9c4bd405b804a003c0068075000201a4092821903620d7c087814f004228bc06180850bb617646e8865300b60eec17f407d889e26ea012c02500020ac4327844f1ad90096000807d0bca01fc012407d800200841af83b51c110096000802500020ac41b24075800201d422b800d147901d600080750562182203ac1b500420d7c2818e090bba118a012c34304a900060388329004a01d403e800d001e00240008083026625fa041c0ad087602ba000c07d0012003c0008075004a020c055843b01ea01a431840ab86c206e405580c3010a176432982770659020e6488069142501f603e8361037201bc27780830876169c2d0408380e2009403a808300fa0d840dc84ef065202bc4c880130b3502be2008439015b14bc06a82bf024a0fdc237839906fd01f60128075010602b421d85a700fa02bc27e8d7514560ecc3e88d8a815f2c840638b3a80fb035410c835d036201f2056c025010602b405783d307ae0d0c5dd40af96420abc59b40ad80ea009400c8013166e26a40d3806915b1020e03a808306c206e427780ad06c206e4037843b0b4e2c5a056c361037213bc055801302322c2a055cb13043e26740348ace8107009403880831ab610ec6a383b30b4e357c10186028107009404183430bad020e00c8b1480eb009403a80830bf60024007800d0876169c0558361037201bc22a8a6881572d840b989be810701d4012843b0b4e020c1b081b900de11542d240838876169c0418ce5076a080c1f68aea810710ec2d385b908a2362a040cd970cc901f603784ef167501d6012807500fa00340078009068602041b081b9065a196c2f8817b03221154355843f020604b44c0408196c22a0401b865b0be202040c8817b036a299a040c43f020604b44c6407d80fa01d41a18179004a01c40ea832901020d840dc84e9065a188c32986510cb6176431485f1051205ec18981950b360ab4038801305520a9c05583f701060dfc056841d072a0efc3f640818686020400f801915d5020605a8a810c0e0f5a03ec075068605e4012807103aa01f40068001065201c416a827b14f60d840dc84e9065a1fac32985d9010a02b43f883db06aa10541df407d80ea0d0c012807d0d46007c2cd407d998e007c2eb4075804a2eec22a8b70804b009421d8080804b01f403a84cd019202bc006800f0012032c6f18401004a0f1c4c4402590f227ac06e80248197051c06540f590e200944f240af80fa01d406480af01ea004c20740f5899a378c20080f5078e069c2e489e881eb0fac51140cb81960f1c64780691421032e6458069141902be03a80c9028e02bc16b83c7019e006458940af9aa60d0c1e580b480fb01d426680c900fa003c00480af087614d40a280f5023e0b5c1e4856f0c8a0cfc3088dbd0976032c30d411f8876047c27689f0823f188427040f5887613340da811f076606d407a8573087613b42c14145828a06d45b34145887613341d980f50ae62e5c08fc2d7079215bc322833f0c221d2c25d40f588761814333833f0322214a057c07d00ea03240578009001e003411d843f087203741e38a5881bb10fc1f189ea815f01f400780c9010210fc21c83cf078e322a040c23b00e901f603a807d00ff10ec11d407d80ea032403f807d0a8a02042c7864907920e4411d407d876603741a18037033202d432a86510cb6370c2d785eb0bfa18a42e585f103fe03d407b87df09c605ec0f2815d05b201f430780ae81bb103c040c01f07d101fe03a80c900fe02041a18037016a194400f862905160b6452f4081879e08ea03fc3b300fe0d0c01b8199016a19446e18413002617f42e581ff03f6241c48480f501ee138c0f2815d061901fe662801f04ee02d203ac0c900fe020406e8145001a002403a843b02c6074a03ac07f010203240a28009001a037403a8bbd078e047c0e9c64b14b501d6064807f028a002428280750cba0afc4de4145818e197420582bf0b1e0f4c00989aa81bb003c06380dd087603f432e840b055a0afc2c7856b00260b5c23b8a2681bb003c06381a71779031e1d98203081617bc2f884990b1d020603f80c9018e00240a2808102c603740b1861b06ba03544e040dd8caa190c1d980dc82c710ec1d98470828b032403f80c70766141401b86550c8601d406e411f887e10e465440dd8012003416782f50a5e) (ReplayFast.packedGroup 6 0xd1c2378177025d04b6096822380ca084e111821302d20b52175c36b069603a2170c2d7110e0b3216ac79b01cd0b4e0d884ee835710f415481ab054d049e1548127054d0b160cc866e855f0abc160c00d001225f2157c9b3000a2902021c12500850a86150832b059d0a8e1b78291867a0ce415587e707e60f6c1ce80e88517133c1b78200845311bc114846a81970fdc06541ad887a03543f782df0a5e0e541ef83f7035a03a20b5c535087613141e682a309e1056e29a84c509ca0f8427d4043821e0b140ad8043064e05aa142c2d90521060e17e82d9059506060c08183071109161228096818f10cc1b980c684e709cc60783711a8d09ce1b783731801036621980d9067909c6219843103021012137c3f3061109a617e83e483ef10f46dc87bf03ee1a3c3494027804e0a02130c43d0525094e29b80e88473088c11c80e68283071421d84cb028210da0ffcce1033232da06bc1ff01ad093e5c181991779085615f809e841f318463283b118dd07b67038371026e066a0eec4790aed076e4d88199137906b618f82c1052d06ae1fb8297063e032a0cdc339049e0cf20c2cca108aa31da051c18f0316084c11180e6804f009c05140cb804e032a0b0c02703b9051601383528283009c3c8413d804e09c209bc027035904d601381aa81f7009c0b040f5804e03ea075c0270e2903a6013814081cf009c09a40e58686094a071c3431bb5036601382ab07e61f9c19c821501b1031e0e6819a80f30ec4174407783923802036c02707b60d5c1b787e701c60aaa033c09103da0292031c3810131009e013807705a9011e2698334804f230c031804704d20984033802705a6083a033c07700cd018e03b8063004e019e02380670d2601b417f4063808e01e422580c7086e01dc214826f085a09cc09b8105034614ec03140c780f2011c22584d509ae0cec0c28db280c70ad403184690912130a03cc41b00ce10a403b80c706fe01e2063c0c70862039402380770852106c137842d084609cc23b84c30786058c1a7853b1b71039626b804701ca058c1a7868904de10a403b853b008e10b4139843108ea130c6dc40e5808e09bc13480c70aaa05140d7834f05fd031e26b8689008d01de03b8479018d01de03b804709a21a22063c0c7051601dc013813d0cb1031e21e804680ef011c21e807680f31a4c0234077883609a4211826104760c32039c6410109013e1b78692809b129433184ee809711041784049802602a2023c42d08460bac46082af116e01dc03988c705b2011c45082d905c203ac07480c30092012c2e1814b119221ac3dd8316808f228417080c30092170c43580471171012607580e501ce013437d80490d8d013607580e501ce013c02686bc80e701e403b82e100e6223c43f858f07da192431983b31126134c6f180c680f301dc03c40c79072225a03cc1f9004e163c32483a5111e0b3c1a6887e80ef0b8400c88a080e722044608355062601cc16c88c680e7106c21183c3001a0b84137826904e60984039807711d623d4452882f07620bea03bc0e900f222ac4598077076e1b9a03cc2e100f225341bd896480f30b841f680c70766256203bc2e1115622bc07a8079019d01ce20d84230786003417080eb01ca03a426b833d02c60d7419f807310c2256447588ab01860fb41e984ef0dbe1b1c1d783a90c66076c142838f00ed01ce20d84230786058c19f800d05c20394074836306ca22941db877d0dce01cc6d64365801a0d921bdc3b707d90d8e00682e106c622ca1b2c2e106c70064339404b81d6039407387570dde012c361435583f20a2c013434d85fa226a19dc0270836108c1e0431b85ea3682189c41b04d2108c130830d841e0f0c01342fb803236b217bc4751bbd0bc626584ae85c3019c45a42d388f2019c214841b087a1a4c6f3826306fd06a626a820d031d045e106806480cf019c16988d300ce12b4137826904e6098422a88ba81f30bf407c4067917e045c03382e101ca03a40d4808f039a251c22689408353019c0bc826f01ca098407481a901210a2e20d84230785045e07280e9011e045c033817904de039413080e903a20dcc04841a9811e0dcc0e8411781ca03a404781cd05a9031600381171b3102a66d780070f89019e03380a901ca03a404781cd0f7102a6033829b0852106c07280e906f5019e03384d902f202a406281a905f6169a0d4c06702f20bc407280e901220d7406285951192231c16b80f5116d02a60bc82f70189029e21d85a680cf0bc40bc842908460d6446188cf116e019c2db84a310d602a4460834305160f5c24a88a080cf233c0bc826904de06a445c8199014e0d0c03388c085ff0ad46f5406781d203ac01c886b000e233c0cc80e5011e02440d8806703ce0ad421e87b081530ad404440a781ca039c38d875f0152029c6e142f192760bc44b1844d12bd0bde22385a6818b106c06242d381ca03a416942f181ca03a41bc809085ab114c46942d38392023a15ec4d31bc5011e00780eb01d21d3400182ad0bfa220c0234081802a0202158c35f1c110abe00688808517002443542818996203a13fc3df06b109de21e846e824f0fdc1bf402d8346112401641018896049c080804684ab1e74023424186c615ec1dc83e102c505a608881690225087e1cd83a10671081e21f8e2883ff090404980d283f7)) (q (ReplayFast.packedGroup 6 0x47c0478b4b039a02545a1819f0086113c4ed8c63000e083a07ec2fd01f9067e4ec8c5903d22afc00387d0811f023c1288020811f08745a1802102da094c23c80b90086023c0cc819f158e08e44ef408f811e31b2129c25304bb11e434a4253988a114c625421d80420874128c4cd08f21a2210ec02108f2084e05c81f70d26157419180dc81c7133434440af98be113c635408f88a6316a010cb470042038c057800f011e2d2c227820f958631ac086c2f9003a03f61d88da081c702bc04782511696003c2278c6715860b5c10e40af8666023e5a48b4b021a038c0b68021023e0ca4047800f012a019407e81a7041e131413a816b0ab614d405782a706ba048415681010cae079619f831681c705b4010811f021a023c5a5821303ca038c2c28c5a81c7038c16c8a528427003c1948b4b012a16140328213034e083e5e3820f158a00642b34213989a14fc62441eb8c920462086c08f0042047c0b6825100ca2d2404a8b4b08f203f400781a704361ba40f540fd801e2f0462384191579023e010811f065205b45a58c2d011e06540868c3305ae038c07e410d9872161461b853f001a293a047c0211696094461982d7011d03f661b8213021a03f2128c147023d087600e821c849700442b34247833208e60038354843704942798401057e14bc21d87e283f70ec413441eb969631a4562883313b9023e04784b4825f13546f14021969a2d1c08f816d02c22d2c08481cd099e07ec5a4800f03d600841b3812e83d72f0c0f5836683f705840e74165833205920f5c021003a2a920f3c1c7035107361b981cc839f0ccc616418b89aa07140c5862683430664180816e833f11342298c58823f047c5a8413d83fa03d61b88e0701aa023407a4025824a009208fc44d169d045e23c81fb01be060408b40e983fa10ec6f480fb027a047c1b582a701d20c8c2368121033d05b62018b44828b0ab4451413586de156a040c1430101031600a80c4825f113c633405d835a0ad402e4109899e21ca051c1090216079a014c373005101ee21d8de70a6a133409b836f0956149c2a885890a9e040c03d81ce81270acc09a406184c60834030815c811f084c2d340778146377201dc08f0b3e024a017c2e5007600bc03b81210471043e29a84c5087a1a4c08780c904ea0dd40908101028a0c5a087c55d0d260fdc15a8447021e1efc23787e10646094c0a282e7052504060d080e70436044a057c10f063214d421d816d0451019626881c7019501762628535061e04bc13b825d03d607c41288525015e0bc42bb404188960adc368806506d201041d082a502020172105c33f0655073626783bd039a031c16a852b086e0fd42a8884c805300a403d41a5862e069419541dd89ae07b20b0c4cf0545043605e89d70a6a10d410980c906ca0b0c61582ad00120a8c0b08c311852089c090810d022606c40d08317067e092c14486130c5e05ec6de8191065a082c1ae855a821b10d429a810d0a4a094412381dc844f043c4228318823f0ee408f421389b20e8a0e9c0df041a045c23c84f70711062e109818a81af0ff428f409181ae0242068c071018603443bc405583a601540f741d18d2615741ae82f509bd03d61b8806680b3089c02c4087888e0d3c04380f5052505f6101817c81d70c8407540fb89ae0a4204bc2eb03a2066c152406780ce025a023c0fb008d0bee2c082fa866f0cf419b84c904210c7e20f842506b20ace1598293063e1b2a11bc375046d0d9615a843d0585099621c84bf0d21072609884d30442045c132822b039105de324836480d701ac0bb4081800e02021c3c00b000a26b21c0c455160d0a660078466852f115459441bb837613ba13fc00f0012279a138c2d7090d082e263857509f5019614c827f052d018621884d504160194030824304e21eca1afcc7f185e32540008bcc82a7054c10280e6806b0d0c01a862484830064120427d86ba13ba120c34306c21b8a0cfc19f06c507ee120822b03f50216061835f0109072e1b780d882a3072c13e815086fb10cc00783678b52163c32183658c6620e2065c0cb031508e60f8823882d32f3c61883ed15a5028e0b4843301461e6c0c5436383f6109c0df80e686a7001c0058982869b0d4c00fc01f06990d4e1a98aa9002a264a1a9c01b00320d4a069c42f01a60ffc15541f583ea18aa1abc3571a0a0edc67b435787660ed467f4355802205921a9c01113890d3600c8013132d0d2e0dc84ee82cb000c2d685fd02c9078621c81e0868f34e42268d3e868b114465d433b9a5e113469541d9889a2c1a065c213031d01560ec82b700aa032c153405580aa1b2a015c38b0055056e21d815a865710ec27243178a6a131421d84f904561392128c52707f214920bbc52b0a4a09440bb83fb073203a2189c1430cc90c3616d82ff876236b2161c61708d10a861918308846f0d9c074422396b206645cd41d181f61e32044c08915c507260c08389046e0742044cabb15ba2aa40008ade80830b0c04483a1008100a60e4807706e600a415040ab8156071c11142a189ae14aa0e5c58f0c6a1924150815083830ecc3e841a183960704073419f833e068407342fb8b8a1e8a178c54f08190b56267833c81cb0b6407241df89aa08340c641ab856a06aa04dc0070ce100ae0ef83450056026a0bbc417084a0df2097c5350862) (q (ReplayFast.packedGroup 6 0x135c0e4801902c7058c226887306ce33720b1c4d710e60d9c66d414d89ae07b407d8161025a0d740d8814d02c6005c0f984ef0ba109465e584ef1599058e0b084d703da005c0b1823f02c2135c0ec8251089a21cc10d8221965e08844d4425189ae21cc10d8243965a2694110c01306cd07660ec8b0482c704b40d880fb06ba058426b81ed09de094c15382f50eaa1d640b1833f048608845ff8873183a0b5c3ea8d9f092d090e2da863f0c52090c3ea825084a703ec1ae812d036213bc0b084d703da0ab415f825313aa2ffc439801106ce3072129c3b704860b84128c24f089a21cc60d424f90e63062121cbf9089a2ff211fcab3089a2ada11cc2fd17c107260e48be0846333042268cbe8443308c2778b34836f1f9c0db421f809e053210bc019080d08464e98011156d08062268c2683ef14ec3d4884683bf27541238c2483a71bac4e441cf849e057a0e4c44d17c906ee1b887e71c0e0dc434981b7861209bc19b417195ba00645eb415d82ba266400c89c682bb00440098aaa829b1a4c043c55d06d61d543fb83090646021c0fb413f8dd22fea08dc4570c2903862c7864905b21e5c08c40cf84a22c52066c6e9134d0316014801680f733b4036c49b1a0d00de18d852e8053115c01b802900da046c003801509a6024c15e8a99152a0d9c54e406d805201b44c88029006e003c54b809301aa0dbc1c0406d805200dc036899d020e267c2698093057a07b44cd89a3069a0d9a036c029006e134c54b806d046100a622b8037005201ec0078007051a024c4da4097944a0d9c504409199da0d9c683406180c2023e0e5826280f7115c01b80910972025c04984d3057a041c03d801b08aa164c1b3808e812f11cc22a864909a61754066835d06e6094c246407b80f6037a048c037012203140678093857a134c21e804f056a024c1a7834903ee025c260873d0ab9033e01b8455057a134c0678479060a037c08b8cee819f0af400d84d306ce033c21d859301bf0dbc1d5828b067210941378842819f0af42698107086e164c03d836f07560a2c19c8551073e148a066c33d074a139c5cc409188b6134c22a829106de2e9a047c4511a6d00a6014800b001e115c2288b99035a2902014c091005200dc22b84790036140c30884d3011e033c036830f1bce1a2415e80df019a346c1b3838c81bf2fd41b38c04819f006c281861108a211546108253019a0d7406a86e91ab5023e23c84d303da17dc1b983bd061e1a24047406d835a01b2048c029006e11e42698091001e1a245c3409188ae134c0488b3f08a2094c1ae80d51a8502460f68b92811f0804108821f012100a622b8037011e002c5218a3f08f2134c08380df041a06a4067802902ba096c12f823f048604fc2ac814d0ae60882067c1cb0cb100a606f847909a600a41b8833903a60722036c3ab06de085c0368338811f00dc047843d04c5023e01b808f0036134c0838479018a07b415e80d5086e0dbc0308b7706fa2dfa062c03700362de452180c5057a2e5a062c143019d023e22d84d3020e07b415e80d506ba0dbc0308beb037633f201bc457006e11e4005800f020e114453a843d1bce06ac2fd408188a2348a031c4551a4d00de22b8037011e03140318b0d164a02040d689a08103020451c4063818a023c01b80630921033e26a820d0cc20632031c1ad0a9a08e429882db00c615f2062c08f006e031454b81ad056a033c00a865d133d033e2818dbd019e05c451b40cf8a0636f407080cf01c7114458e40e182e22c6a062c08f006e031400d85031b7a16b4300845101c205c453f40e1835a05c46b38313142d0316047801b08a229dc6a180cf1aa1023e047803701c214ca047c037011e031407180f1856a1972071c0e104ed0316047803708ea038c078408f806e006c2818dbd011e03140b8c69f0c3503160b88613025e0312070c4cd05ed031622184750dd2379c2288cf91ada03846b5408f88b6006c2c7864901f205c4309844308ea379c0db80b5067e1fbc2ca808f19e603840cc80c5142506de23a8694806f00dc0db8b89039e29cc5388a350036103a0e7ca950036140c2c78dbd0c92073c0ef83b3019e0ac467580a70512066469a42b18a0636f426a820d031a0644144c33106ba03540628a04819f0b6c06741df803634840a18d95032211e43748d250332077c67341cf9a26345c1d982db059906de01b847505122c0400d85951a5a04bc67481990cde06dc0e78d2e851300dc14484750872379c1c04289806e006c144840f170d0a2600d858f0c92344c07c8d1884ef11545904037806e09dc00d8a9b003628b400d828905b20ecc2d18aa10b2a2a7420882e08513006c54c427784ee08e413b8ba10b1e192454d8183175509de13b828903d6374a144c5031b7a0a2426c84c7064a3752144c3d9065d07ae2c781ea84ef0ecc25c403784ee163c32485031b7a2e4c5ca803707922e6c2ca8b9684ef006c54b4253836a13ba11cc451150d018e0a18063062508760058a42841f0e1c51d41e9943a0c3c50f41cf8872379a0cfc00f051905b65da830f176d047e00a801b133501fe00a801b00fd02be00a899c811f11546ad402186da084419a4017811e047c0b68021035607a40218b4b039e067c05783030762113c4ed8bc5000e005c158411f8042047c0278307169107a6010816d0086) (ReplayFast.packedGroup 6 0x18cc06f802106de35b42288cce8043135c01040df810e058466740cb812e007c28b40978152007c14d80ab01f6032c59082731a4e003c04b40cb803e037c05480fb09ae032c0d8835d003e038c00784ef0199038e2268d2281a3038c57040a9803e02a4062c1610a3102b61a28d228153007c5ad801f018a02b40b0853d002e02a40b0801f01a204f460740d1803e04f406640a982c2007c0548161003e00642d680e9018601c4069835d0b9e013427782f5036206e41538111022635b46ba846502aa04e410180d1094e1dca074c29109920c2c6b8844d1ad50366691844d1a4d02b606c801f015a102206cc01f02c2036405440df889a2c7206cc4d303da0a4400f80c50536005c06c84d308f20a441ae84ef009a06c417a8111062a0a9a06cc273019b113460540c5870629cc0058c82815b021c5b440a9963a023e2268b20803f087c00f808f02e60aba047c08f003d029e51e8005135d024e1078387000e25f2048c19f0f81023e05680a9148101d603a800f0012278a03acc7d000e27e2030c061132a003c4cd4061800e00245664045889a34e201cc2b705be00e41938044808f052c082401f82c2007a010c19b0041007e00f850708aa007a013c1bf03860314073822b0301008622f845d0549007e010813300ea007c13d8021008e009c00f804703ba0722023c04703762f5a00fc02102e6007c13d8047011e0184013c4cf004e037a047c02102e6007c023806109ae058a030c57114b9011e0108133004210fc131804700c206ec0d58bd880c300840b9806103760d32030c58f0c92011c0308a3115da023c55d40618b1e18cc324806101222f9c534823d05b218f2048c5b505ea0bf47038be0808f011c03ac1ab16c9011e0108173003e08bc0388021008e052c103834d0212140c308858f0c921634010806100ea2bb4518808f85b212a203ac075045a339203ac1b90f4609e40fc807480c315c4528404799be2b941168c3e804300840308047011e033415e8093026e029c0488be8819b0af409b8bef0156161a047c0470126023c0538017019a0af4577809181560242066c09716ed029e269816106ce0af410d813702ba02460748116811f011c15e808f01ee1364048811715e9024607b84d9057a005c04780930032025c684844d0121025e07d812d06ba0b4a048c4d3022e0242023c2bd0436024c09b84d3008e025c55389c317a20a245e54097808e0af410d8093026e025c55689c908f2091c09f4097826e0af410d809709a6058412683670c02184c108815f089a06640538ab508763752053c13709a6093a04bc9cd02f62ac2023c2bd0436024c09b84d3008e005c04b80a704c6072c06c8c8706ba06e412840a785ae05dc3e483d3080d025e56a808f194e098c0dc827d01b1011e0fe8093012e0dbc3e582a90fce1d54075804709560d6a04bc0a702a6005c06682bd0436024c269826301b20d740ec801909de06e469d8247012d033615e821b09a6058412682d702ee184c3e483d3002626a423c86790199054e15e821b0126023c0a98b03140a05ee13182470719054e0a981718876098a0a9c15302e22cbc51282471b0905c60dc816f0cde15fc00c89a282a7066407bc38d04c5018607b8021057a024c09b84d300c205c46578367196903de01082bd012604dc26980f7179231e463882a3159103de0108093026e0af4269815308f21ba407b4153857a024c269847904c61ba40a981cb198233741518aea82a706e40a9866f02f600642b685f102ee2b7a0a9c179089a07fa07bcbe317b22f7c0cc81770b6603dc0a18a4a829b0ae41324135801a0b7202ec10f00b903d60aa8152818b37a41b140a9801e0c72043c0ed018901b61678da10c8a174c3088498809f080c30e85b480430084036804f010d01b6349802080930a842ae402180420dc40db4021829a008400b804915ba2bb45648ae704061134575836f026a0354574834d0152265a024c04906de03541a6806d17ce338c13483a505a901b61db806d04060dec11c8da080db2f5c1348cb6809308c42e6820306f60722010c21f03fa005c07a8049004201b45658aa715b62b6456b8203076e0bea010c36f099e0082036c04903fa01b421984c903ee00940e783b704be09dc101837b17a61f444e1406d90e6086c03681cf83e632b2036c25f00da08b42e8404983fa073c0ef8433099e13240fb802500922bf459d8ab913562ce40dc8013058901262418203047e080422689a900922cda100c9a500922cc20efc8730436096c0ec823f0486113411041cf83fa080421984cf099207dc012826f05160a340ef80190b5a180430981ce851b146c687428b876e09dc101837b0516273c1238c1e84ef0edc0ae827704d21f2416c8a6e84df097c5058cf1048e34f2100c8730436096c137828d04020f4c24d8d83089a361a100c20118450a8e1e98176851b0edc036820306f6093c145c44d0fa2274a127c9cf049e0a2624a817680db0edc13b83d304d201b213bcbf3089a2fc2137c34704bf0edc12f820306f627243e88bf884bf33b41348be884b70dbc010c7cb0fce04d41378021061108b6101837a83e7113465541b7836e0aaa0a6c4d703e6013c0a681ed045a005a129c3b704d108b60d6834d0b1e192411682318b4a3392116c6390b6907ce26b82a3029a08b426b81ed0462)))) (q (q (ReplayFast.packedGroup 6 0x2ce2278bb080e701cc6c540b19aca00ac68240ad941e113450940838106113c2fc4083810633ca051c1a71379027e67e836117d502760138b5e8133113c5c04097889e304a049c453174d022e2278d7c8113113c044403d888e00f2044c4531af9020e2298d0c80ef113468e4073889e0a5202fc2ef052900f61a88292804f113c013801f0592113c013801f00e602ac1ea402796ba114412c803d00e6083423c801700be022403984d501222d6c0458065086e01dc0df8389004e063413384f5035d017e01e825d00e500f6228825916a60154041819504b2024c00b80730116159c32e821700be18dc0e28111007a00ea045c9e103822b22044c05516a5012615a86890d26157409383f700922122041c07318ea019426d407384b200045aa825916b601cc4d6802b151e024402d407384b22d6c01580f1002d017e23d8aa680b7070400b4057933600640e940518b1e196c32482b50d2615741ae82f500a100860d5802080a30cb4165833f05a20982010c5910b1600840288179000200ac02b800f00b60ec4125852880b7143c5dc405788c226ea029c3b1049501460158021034e11e4374847c809b003c4184037800226ea010c021171500ae00f8bab08a200aa01ac43d08f208ec109402b835605e40154031803e2eaa015c01f000201cc13f8017005627bc5308cd5003e0b643e4801317ba00dc669844d0872335c11d809f02ea022a015c01f000209fc01589e714ae2b4c00f84950c92060c64f402b803e09fc015803114720b64593801f0f92004c2268aaf012a2ca2018c01f134100ae00f827f00a6091c04d8011092a1804309858d00061924319849b02be16fc2e08057010600d416c805f00b602643398051055a03bc05b82a9054e00c4015835d05ea0132041c01f0306113454485851515015e00f8a851af20b64254838d0b79014e00f827f130e286c00f8053143211dc0c18649089a06cc0cc81e880a70b6400f849b049a050c3e485c70b6606cc33b8053090a03cc0cc8057096e045450e8285087620f201bc01f0926126c2c7844d002600dc66b4081964e11345944079803e2e82037c64702dd00a600681ea80030004014406d87620b64056880100f10156041802581aa086428e8024806b007c543402982e6005a000c1ad005200041f8802900022bc4014800119ce01b4535800d006a02545f583d30cb618cc12480b319f500d6014800119fa020c24e4001805201b40408055006a028c11d80d506f20004031c585017900060008c110182303201ac02900da00d402a806302e62d6a031c087001e03541ae84551aea0ed4037810b1c11015601a808100da00a402a823b1a5202740da823500dd01560148063006b0204036802900aa000401a80b1011202545b44089810200d40148097023a378201ac055010200a403680890686066405d81a719a200d411d8cce806b06641a180d506ba1fa42858034811301b402a8001005202245b4809501663032044c0290106146202ac0810052007c14d8cbb01120344692819901ae0154694820302fa036430980950bda2fdc2bc8afe81af020411d808281a332ec06c80b38b0a086a058cbdb023a2f32051c1730052007c10a835e811332ec08e8c8281030224014808108a205cc64b408180520224040800f010e00a403680b1068606641eb80a30176181c54140b180520f1204ec21517ed025e0b98c74811301b401481e1197600045ed80d506f21462036c2bf0052007c6b085130052007c6b082a9003e113410c80250a3a358a014c1ad0051016e0068286806f0de45ee402982e6007c014808900b60d5c03683e3003e32046598af3001e00da036c02900b602241f1801f06ae3204579800f010602545f682691a01016e044802900b60f8c00f8b5d001e01b405983b704060344147809f06f20bd41568493059e025c32285d30c22179c0588daf013a1522068c203001e007c0688ae308c62aba068c3b7001e007c1bd8bdd006f006c01b40b3803e2eba036c01f00da02cc14b8ae28167080c1db800f003e14bc17a82cf1b42191400d86110bce144466b406d803e336422a8d7e80b70224014806d0766000402d8083012a292432e808b801a0ab404b405b80020ecc083800f034e020c28280950116080c32e840b055a17bc2f882e1012e02c4059817d02fe065c0c98233013a06f43e186190682016a045c3b3149a104404b406d803e022c5698b2b03aa003c1018083012a2abc06d806c8117007c04581951946080c0418095053205a2045c083012a003c00f808b04060dec5a0408b803e305c00c87c905b22a32041c01f01aa0afc297808304320494279808b04a902261f18073803e2e22014c3e301ae133400f80d50a5e378c1ae837905ea086c068802919022b4c64e8bcf18ee0b5c0618019036a01cc1654029803e0344014800f19a62f7420c808881af0f8c06b801f0b75035e014852f01ae03541bb801f0612039410d84a081cb16540a640df801a039206bc01f010603541ae852f05ea0f8c06b81850052003c5ee8cd701120d2c65940d78c9a034665e80871909032e16d8496818b005451440ad801a025a054c5cf01ae0aaa012c1e10049025e16c8da5023100862268b8e803f007c01081330189008610f80a903ba007c5ad80170152007c04b80cb01a202b423f800f07a6) (q (ReplayFast.packedGroup 6 0x357a01ec4d1038e063c0fc801703de0fb201bc1e71aae284c02d8d468007002c024801300ca0064007803d0b321f24281800305ae36f43148249006d00f6009800b00ca01240548019007a06c40078d6d1aea0064038801701a600fc06183b50b1a1e2c25982788043010c009800f0016015410c81c50a0a00842fa404380861414005804f006617d2027c013001e002c0198017019a0ecc226824b139d010e0098043001500861b0802080870d8400c800f004200f600781130222045409180f50a42061a01dc097005e022a01acc03005e353200ec1c50431004e00e826b00250076009801d008600ea00ec01d0026002c0328088803b002c0328013006a00742f140379b0e012c6c6401d8016007414d8093021a01ca01ac4530027004c01a8b85000e010c4da40358356004c02a819e802700f400980cb004b0194005401d88f2135417b801c802700f40058037006a2c2458081d9005e00945568aff1336004c2b440358016019401a4037801600dc0f381d8803b02e400e403d807a04ec026800b009e352c6a080c1089a3534268802f038e300c0358017007e07bc2d5404f807a01340058065173217cc03b8043009e00cc2ff404f83f602ea01ec00b00ca00f2022c0f50a42062201ec00b006a0cec005804d00aa00d401e80e3008a0ec4226824b140d00f669b8d271a7e150c50440358aba0ad4349803507ee1fdc01e814106fd00ce0e28032809b002c024c1e7025e11e405f801c806f002c0c584d500ca0122010c2d3002d007626a820d08f206a41c481c307ba08ac215400b8016095c005801d009e003c135401d801605640058053009a007414d810901050076026800b006e005c279814f043206c400e858d0bb218ec1778021075a02f202bc2f9003a163c0a88224809b014c005804d0b0a18b2029c00b016600742c78649089e29145d182f90c3d013e0218036809b002c0d082c70015008667b802117d500de0058099001600ec005815900160c1c005803705e619241c282f90b6900de00580370c1900ee003807c806f002c0ac800b08f21ba4227804c8067044c01d81f5014a10541cd824480430074042400b813a00845bc8021152e0084005803317262e7c5cc801705fa0b8c02740338066008402989b5000e00442c786490ce2184c300815f053a2e640c88223092e04241958b97069e0b5c5c240338066008401b8b951726015c00780431709015e1d88b9904d2017c59e40378042019c0058021173e014c5ca8021006e150c5cc40378762283c056803705fa06440cc859d04162842029c021172500de507806f09cd00ce010800b173d00860108a930066000400f802113fa00440038cf714da00dc2b880b6806f007c01a8d0100ba14b2019c00100660084029800f136200dc00089b1001e150c5bd405380660004010835300a600840008353056a1a4c2ae835d07ee1fdc130833f0e1600040e889fa80a7339c02989f8806f014c67c40338042002c5c14021801600dc0008a9f00ae018403a843b004209d426285850a6a156c0b580c9046e0a9c113815b055a04540908191006607940804075834e2a8202bc05700c3007c0158b1880af015c03a843b0042043c29a855b15fe0184064835d046e21a40ad84ff0cb50086010808e80eb00d454a405796122c8c01a805d004100de0058057001e01d401b8011174600ac01082470136163c300861307ae057c19f81910656014c6c4407580ae003c005807500f601e42a1802a80f3002c02b807900ea14540d38011001e026c2c786010c260f5c0af833f03220cac5d2407b8022007c00780b1034e2ea401086710b1e180430983d702be0cfc0c8832b177901d6007800100ea26dc015802105fa0ec40d3809509be09a41ae855b13a101d600089c080af00040d5801f001602dc02b8a07000e34e40298d2280af06ac00f80b70002002c02b80071722150c5c340579406282c01083b10a0a015c0cf856680af015c04a8a0880cf001c4da4035803e10f4349855d063e0372005c00b16f2002c01a806715de007c57984790dd22be41a18af1050628ca033c067003e2df2033c4790dd2000403a8067012a051c0ae807b002d019e23c86e9002e000403380110915019e00080750122163c1ae864905560aa404682bb00ce027c07c8d0d19da342c1208bf080f702442c7835d0c6601ec1548cfb028a339a03dc64901f201ea048c58f0cb6186c1968cfb0686339a005c00b013901365da82471375002e00580350016007c23c804d152a2a6c0d386e915410136005800108f202440cc86e9174a076c5c68021009a379a048c001012211e43748355003e26cc05189b88017002c02180cf08f226d405c82471735002e0058a4281831084586400b818e03045cd8b85002e2e4c16c84c700162e541d98481067e16545cb8143079218fc3248675036609c40c8856307ce1402063c1711736030626c8131152e290c0608b930332002c0d98649002e2e6407c81831a2903065218a970276030406880ba8183066410e84d317320bf415e80c105da098c59e87cf089a031c16c8d1c819f2c4422680ce81ab272c0e08c06809b013416b838c81a3007c11d81cd1616300400c800b02ca0f42065cb11089a2c52060c01f07a6006432480e11a32032c68b40bd889e2fc205dc0930cbd02de68f802b19d1) (ReplayFast.packedGroup 5 0x2600d8b6a80032d9c000801b01da00245b5400196ce006c225800b00021b4401c8027003e0282005ca9100362da40058b6b135e029c0e08b448017006c66a8b6715222da453189f30022002a00fc04100660002004cb65013a2a4400f8b69002200242c7864900460ecc0148a3c80472da452881831881007e0b989ae8037007c00d4021801e0b5c17f401d85ae0ba440082e0801b05e400680ed000500365b1801b0356006c00680210b0a03b400e801f02ae2da45b282831479008600d81ab00360034076802116ca03b400e80010cfe2da45b680ed091e005a010c01f067e055c19581a50a6a10ec0f8826d0451007600f802b1995006e5b7844f16cd0036076800316de03b400184ea800b12e400e801b09b2001408d829b003e00042ca84770b0a06ac006807f08aa2eb45df816d01fa2a8a00ec4b90aa6001408d829b004a00340008451148a01fc16d87c91715006e08d802508a22e8c0188b8b148a2ed41a18282801b0abc000800c800b001421f8166800b00140d18449008e001401181a30892132c14081d70412081407381030a72016401640058026041c22a8451000a11dc22280350036046c32c8519004235f200dc00508ee111408d81ab0cb237da002c02f000a11440098bab0036359c53f83d9026a2c7200dc01b080500160098451003a046c0d5811f000a348a010c2c108a2100c205858f0042031200ec45708a2352c0d58d2a80370b041d9801b0b5202d432181190621006e00d8015003a26ac29f89a6806b052c10340338346078a017c1730235009e0ce812a804b115c0d586148047052409480fe8027115c2288012801b290c0068b84800b281c53a8d39000a34ca010c06d0762159c29f80151315007600d8023015d0016002830c8033009c63d400b800a0142001c09d0016000c05580190bbe114c00cc0190016000c055801f17390066001844d0027007c5cc40038016019400980030101004e0058019003a004c001803a803b114c009c0030026003c005801d009a008401a8d411a9e352c1298c568043002c0328003003a006460a800b00aa00ca00cc00b0026000c00e804d00320084007802509a2071c089811104ea045402240259afa35fc1298016804301946b1401d8a12000e005806500062a8c03480038026003c0018057004a024c001c0210006002c0098065001e00bc02a801d181100be032801900aa355c6a382fd053e005a001c0210026003c0058003006e00f401f802f01aa005a01fc03d1aae016c509403d980200bc6a340378026003c0058065009200cc60782110ad2309a001c0210026003c0058003006e00f46ab8d4703f6))) (q (ReplayFast.packedGroup 2 0x1e0058003175600240008005013a00345cc81ad1376001c00a8568801b115c000400b88a20002004c001000a0274043855e8007004c000c00302660002001c0030003182c5b48b670012000400b801116ca002c007854516e20ecc00e8b6d001a012c5b140118012000400b8b6901e22d9a005c0010031) (q (ReplayFast.packedGroup 1 0x46c0058007171600240018bab076200144dd8063176a037c522400580020054002809d0016001c5c5800f00062eac0048505004214fc5d8847702d9) (ReplayFast.packedGroup 0 0x612e400040038002114400084bd0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21603 : (runProg 6 (evenMask 217) (s21603,get4 s21603 0) p21603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h50 h51 h57 h67 h69 h74 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s21603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5730,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1482,Z6837,Z1482,Z1482⟩,⟨(R u112 Z2437 112),(R Z7362 u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3495⟩,⟨⟨Z531,(R (R (R Z6034 u10 10) u70 70) u74 74),Z531,Z531⟩,⟨Z1730,(R (R Z7014 u70 70) u101 101),Z1730,Z1730⟩,⟨Z2750,Z7515,Z2750,Z2750⟩,Z3829⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6388 u119 119),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1997,(R Z7130 u71 71),Z1997,Z1997⟩,⟨Z2997,(R Z7714 u119 119),Z2997,Z2997⟩,Z5067⟩,⟨⟨Z1281,(R Z6718 u70 70),Z1281,Z1281⟩,⟨Z2239,(R (R (R Z7244 u10 10) u74 74) u119 119),Z2239,Z2239⟩,⟨Z3222,(R Z7844 u119 119),Z3222,Z3222⟩,Z5293⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5811,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1535 32),(R Z6874 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2479 112),(R Z7393 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3617⟩,⟨⟨(R Z614 u74 74),(R (R (R Z6102 u10 10) u71 71) u74 74),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1787 u33 33),(R (R (R Z7050 u10 10) u71 71) u74 74),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2780,Z7550,Z2780,Z2780⟩,Z3869⟩,⟨⟨(R u116 Z1022 116),(R Z6520 u119 119),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u112 Z2061 112),(R (R Z7150 u71 71) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3044,(R Z7743 u101 101),Z3044,Z3044⟩,Z5133⟩,⟨⟨Z1340,(R Z6741 u71 71),Z1340,Z1340⟩,⟨(R u112 Z2281 112),(R (R (R Z7265 u10 10) u74 74) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5459⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5833,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1604 96),(R (R (R Z6907 u10 10) u70 70) u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2553 113),(R (R Z7419 u77 77) u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3663⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z6194 u10 10) u74 74),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u116 Z1856 116),(R (R Z7075 u71 71) u77 77),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2885 116),Z7595,(R u116 Z2885 116),(R u116 Z2885 116)⟩,Z4763⟩,⟨⟨Z1095,(R Z6586 u119 119),Z1095,Z1095⟩,⟨Z2141,(R (R Z7181 u10 10) u74 74),Z2141,Z2141⟩,⟨Z3109,(R Z7769 u101 101),Z3109,Z3109⟩,Z5173⟩,⟨⟨Z1395,(R (R Z6763 u10 10) u74 74),Z1395,Z1395⟩,⟨(R Z2344 u77 77),(R Z7296 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3372,Z5561⟩⟩,⟨⟨⟨Z366,(R Z5923 u101 101),Z366,Z366⟩,⟨(R u96 Z1646 96),(R Z6964 u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 Z2671 116),(R (R Z7465 u77 77) u101 101),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3725⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6282,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1946,(R (R Z7099 u71 71) u101 101),Z1946,Z1946⟩,⟨Z2965,(R Z7627 u119 119),Z2965,Z2965⟩,Z4932⟩,⟨⟨(R u32 Z1216 32),(R Z6640 u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2205,(R (R Z7213 u10 10) u74 74),Z2205,Z2205⟩,⟨Z3157,(R (R Z7799 u101 101) u119 119),Z3157,Z3157⟩,Z5242⟩,⟨⟨(R u32 Z1426 32),Z6793,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2386 112),(R Z7328 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3434,Z5649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5744,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1503 85),Z6846,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2462 48),Z7368,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3514⟩,⟨⟨Z545,(R Z6052 u70 70),Z545,Z545⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7019 u70 70),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2763,(R Z7531 u101 101),Z2763,Z2763⟩,Z3842⟩,⟨⟨(R u51 Z946 51),Z6415,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R (R Z2027 u71 71) u101 101) u119 119),(R Z7136 u71 71),(R (R (R Z2027 u71 71) u101 101) u119 119),(R (R (R Z2027 u71 71) u101 101) u119 119)⟩,⟨Z3005,Z7725,Z3005,Z3005⟩,Z5071⟩,⟨⟨(R Z1302 u81 81),(R Z6726 u70 70),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2254 48),(R (R Z7250 u10 10) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3250,(R Z7850 u119 119),Z3250,Z3250⟩,Z5305⟩⟩,⟨⟨⟨Z152,Z5815,Z152,Z152⟩,⟨(R u96 Z1556 96),(R Z6880 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2483 112),(R Z7400 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3632⟩,⟨⟨Z622,(R Z6136 u71 71),Z622,Z622⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7055 u71 71),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u51 Z2794 51),Z7560,(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3874⟩,⟨⟨(R u116 Z1028 116),Z6542,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2083,(R Z7156 u71 71),Z2083,Z2083⟩,⟨(R Z3050 u115 115),(R Z7747 u101 101),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5140⟩,⟨⟨(R Z1356 u74 74),(R Z6746 u71 71),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2305,(R (R (R Z7271 u10 10) u74 74) u101 101),Z2305,Z2305⟩,Z3321,Z5480⟩⟩,⟨⟨⟨Z261,Z5852,Z261,Z261⟩,⟨(R u96 Z1608 96),(R Z6918 u70 70),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2557 113),(R Z7441 u77 77),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3670⟩,⟨⟨Z738,(R (R Z6214 u10 10) u74 74),Z738,Z738⟩,⟨Z1873,(R Z7082 u71 71),Z1873,Z1873⟩,⟨(R u113 Z2927 113),Z7604,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4779⟩,⟨⟨(R u85 Z1122 85),Z6596,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2164,(R (R (R Z7193 u10 10) u74 74) u77 77),Z2164,Z2164⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7775 u101 101),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z5185⟩,⟨⟨Z1402,Z6769,Z1402,Z1402⟩,⟨(R u48 Z2349 48),Z7307,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3384,Z5586⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),(R Z5956 u70 70),(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u96 Z1650 96),(R Z6970 u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7480 u77 77),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3760⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6316 u77 77),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1971 u101 101),(R Z7104 u71 71),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2979,Z7690,Z2979,Z2979⟩,Z5053⟩,⟨⟨(R u96 Z1232 96),(R Z6676 u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2224,(R (R (R Z7219 u10 10) u74 74) u101 101),Z2224,Z2224⟩,⟨Z3176,(R Z7811 u101 101),Z3176,Z3176⟩,Z5259⟩,⟨⟨(R u96 Z1440 96),Z6801,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2405 48),Z7343,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3443,Z5679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5752,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1520 32),Z6853,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2471 48),(R Z7376 u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3559⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z6072 u70 70) u101 101),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1755,(R (R (R Z7040 u10 10) u71 71) u74 74),Z1755,Z1755⟩,⟨Z2770,Z7537,Z2770,Z2770⟩,Z3859⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6434 u119 119),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2039 48),(R (R Z7141 u71 71) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u51 Z3017 51),Z7732,(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z5091⟩,⟨⟨Z1307,(R (R (R Z6731 u10 10) u71 71) u74 74),Z1307,Z1307⟩,⟨(R u48 Z2261 48),(R (R Z7256 u10 10) u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3262 u119 119),Z5362⟩⟩,⟨⟨⟨Z162,Z5824,Z162,Z162⟩,⟨(R u32 Z1576 32),(R (R Z6888 u70 70) u71 71),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2507 113),(R Z7404 u77 77),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z6156 u71 71) u119 119),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1844 u52 52),(R Z7063 u71 71),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u51 Z2804 51),(R Z7580 u101 101),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3878⟩,⟨⟨(R u85 Z1070 85),Z6558,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7167 u71 71) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3077 u52 52),Z7753,(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z5144⟩,⟨⟨Z1360,(R (R Z6753 u10 10) u74 74),Z1360,Z1360⟩,⟨Z2312,(R (R (R Z7283 u10 10) u74 74) u119 119),Z2312,Z2312⟩,Z3327,Z5501⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5864,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u32 Z1633 32),(R (R Z6933 u70 70) u77 77),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7446 u77 77),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3697⟩,⟨⟨(R (R Z771 u71 71) u77 77),(R (R Z6224 u10 10) u74 74),(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨Z1924,(R (R Z7087 u71 71) u101 101),Z1924,Z1924⟩,⟨(R u113 Z2934 113),(R Z7611 u101 101),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4875⟩,⟨⟨Z1167,(R Z6612 u101 101),Z1167,Z1167⟩,⟨Z2176,(R (R (R Z7200 u10 10) u74 74) u77 77),Z2176,Z2176⟩,⟨Z3145,(R Z7787 u119 119),Z3145,Z3145⟩,Z5197⟩,⟨⟨Z1408,Z6776,Z1408,Z1408⟩,⟨(R u48 Z2360 48),Z7315,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3394,Z5623⟩⟩,⟨⟨⟨Z512,Z5994,Z512,Z512⟩,⟨(R u96 Z1654 96),(R Z6992 u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7491,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3764⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6324 u77 77),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1975 u70 70) u101 101),(R (R Z7120 u71 71) u101 101),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2988,Z7696,Z2988,Z2988⟩,Z5059⟩,⟨⟨(R u96 Z1241 96),Z6688,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2230,(R (R Z7224 u10 10) u74 74),Z2230,Z2230⟩,⟨Z3184,(R Z7815 u101 101),Z3184,Z3184⟩,Z5263⟩,⟨⟨(R u96 Z1450 96),Z6813,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2428 112),(R Z7349 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3449,Z5693⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5794,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1531 32),Z6864,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2475 112),(R Z7388 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3578⟩,⟨⟨(R Z586 u10 10),(R Z6084 u70 70),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R (R (R Z7045 u10 10) u71 71) u74 74) u101 101),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2775,(R Z7544 u101 101),Z2775,Z2775⟩,Z3863⟩,⟨⟨(R Z1014 u52 52),Z6496,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u48 Z2047 48),(R (R Z7145 u71 71) u101 101),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3031,(R Z7737 u119 119),Z3031,Z3031⟩,Z5116⟩,⟨⟨Z1316,(R Z6737 u71 71),Z1316,Z1316⟩,⟨(R u112 Z2274 112),(R (R (R Z7261 u10 10) u74 74) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5427⟩⟩,⟨⟨⟨Z185,Z5829,Z185,Z185⟩,⟨(R u96 Z1600 96),(R (R Z6894 u70 70) u71 71),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7410 u77 77),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3656⟩,⟨⟨(R Z694 u10 10),(R (R Z6178 u10 10) u74 74),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u116 Z1850 116),(R Z7067 u71 71),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2864,Z7586,Z2864,Z2864⟩,Z3885⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),(R Z6572 u101 101),(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7171 u71 71),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u116 Z3093 116),(R Z7765 u119 119),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z5152⟩,⟨⟨Z1376,(R (R Z6757 u10 10) u74 74),Z1376,Z1376⟩,⟨Z2327,(R (R (R Z7289 u10 10) u74 74) u119 119),Z2327,Z2327⟩,Z3335,Z5555⟩⟩,⟨⟨⟨Z309,Z5871,Z309,Z309⟩,⟨(R u32 Z1642 32),(R Z6954 u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R u51 Z2600 51) u52 52),(R (R Z7457 u77 77) u119 119),(R (R u51 Z2600 51) u52 52),(R (R u51 Z2600 51) u52 52)⟩,Z3704⟩,⟨⟨(R Z775 u71 71),(R (R Z6232 u10 10) u74 74),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1931,(R Z7093 u71 71),Z1931,Z1931⟩,⟨Z2946,Z7617,Z2946,Z2946⟩,Z4910⟩,⟨⟨(R u32 Z1209 32),(R Z6626 u101 101),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2185 u74 74),(R (R Z7206 u10 10) u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3153,(R Z7793 u119 119),Z3153,Z3153⟩,Z5217⟩,⟨⟨Z1412,(R Z6784 u77 77),Z1412,Z1412⟩,⟨(R u48 Z2364 48),Z7322,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3424,Z5636⟩⟩,⟨⟨⟨Z521,Z6018,Z521,Z521⟩,⟨(R u96 Z1658 96),(R Z7006 u70 70),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7496,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3823⟩,⟨⟨Z920,Z6368,Z920,Z920⟩,⟨Z1990,(R Z7125 u71 71),Z1990,Z1990⟩,⟨Z2993,(R (R Z7708 u101 101) u119 119),Z2993,Z2993⟩,Z5063⟩,⟨⟨Z1254,Z6710,Z1254,Z1254⟩,⟨Z2235,(R (R Z7239 u10 10) u74 74),Z2235,Z2235⟩,⟨Z3207,Z7824,Z3207,Z3207⟩,Z5267⟩,⟨⟨Z1466,Z6829,Z1466,Z1466⟩,⟨(R u112 Z2433 112),(R Z7358 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3456,Z5712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z5731,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1485,(R Z6840 u101 101),Z1485,Z1485⟩,⟨(R u48 Z2456 48),Z7363,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3496⟩,⟨⟨(R Z535 u9 9),(R (R (R Z6036 u10 10) u70 70) u74 74),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7015 u70 70) u101 101),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2754,(R Z7523 u101 101),Z2754,Z2754⟩,Z3830⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6390,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z2024 u101 101) u119 119),(R Z7132 u71 71),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z2998,Z7716,Z2998,Z2998⟩,Z5068⟩,⟨⟨Z1284,(R Z6720 u70 70),Z1284,Z1284⟩,⟨Z2241,(R (R Z7247 u10 10) u74 74),Z2241,Z2241⟩,⟨Z3228,(R Z7845 u119 119),Z3228,Z3228⟩,Z5298⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5812,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1546 96),Z6875,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2480 112),(R Z7394 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3618⟩,⟨⟨Z616,(R (R (R Z6104 u10 10) u71 71) u74 74),Z616,Z616⟩,⟨Z1796,(R (R (R Z7051 u10 10) u71 71) u74 74),Z1796,Z1796⟩,⟨Z2781,Z7551,Z2781,Z2781⟩,Z3870⟩,⟨⟨(R u116 Z1024 116),Z6528,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u112 Z2064 112),(R (R Z7151 u71 71) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3046 u115 115),(R (R Z7744 u101 101) u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5137⟩,⟨⟨Z1342,(R Z6743 u71 71),Z1342,Z1342⟩,⟨(R u112 Z2286 112),(R (R (R (R Z7268 u10 10) u74 74) u101 101) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5473⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5834,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1605 96),(R (R (R Z6908 u10 10) u70 70) u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2554 113),(R Z7422 u77 77),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3665⟩,⟨⟨Z735,(R (R Z6198 u10 10) u74 74),Z735,Z735⟩,⟨Z1859,(R (R (R Z7078 u71 71) u77 77) u119 119),Z1859,Z1859⟩,⟨(R Z2890 u119 119),(R Z7601 u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z4769⟩,⟨⟨Z1114,(R Z6588 u119 119),Z1114,Z1114⟩,⟨Z2144,(R (R (R Z7188 u10 10) u74 74) u77 77),Z2144,Z2144⟩,⟨Z3115,(R (R Z7772 u101 101) u119 119),Z3115,Z3115⟩,Z5178⟩,⟨⟨Z1397,Z6765,Z1397,Z1397⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7302 u77 77),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3375,Z5562⟩⟩,⟨⟨⟨Z377,Z5943,Z377,Z377⟩,⟨(R u96 Z1647 96),(R (R Z6967 u70 70) u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 Z2672 116),(R (R Z7470 u77 77) u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3756⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6288,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1948,(R Z7100 u71 71),Z1948,Z1948⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7629 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z5001⟩,⟨⟨(R u32 Z1218 32),Z6646,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2208,(R (R Z7216 u10 10) u74 74),Z2208,Z2208⟩,⟨Z3158,(R Z7801 u101 101),Z3158,Z3158⟩,Z5247⟩,⟨⟨(R u32 Z1430 32),Z6795,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2402 48),Z7329,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3436,Z5652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5745,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1505,Z6847,Z1505,Z1505⟩,⟨(R u48 Z2466 48),(R (R Z7373 u101 101) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3528⟩,⟨⟨Z548,(R Z6062 u70 70),Z548,Z548⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7020 u70 70),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2764,Z7534,Z2764,Z2764⟩,Z3848⟩,⟨⟨(R u51 Z956 51),Z6416,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z2028 u71 71) u119 119),(R (R Z7137 u71 71) u101 101),(R (R Z2028 u71 71) u119 119),(R (R Z2028 u71 71) u119 119)⟩,⟨(R u51 Z3008 51),(R Z7727 u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z5072⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z6728 u70 70),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2255 48),(R (R (R Z7253 u10 10) u74 74) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3258 u119 119),(R Z7851 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩,Z5306⟩⟩,⟨⟨⟨Z158,Z5816,Z158,Z158⟩,⟨(R u96 Z1558 96),Z6883,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2484 112),(R Z7401 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3633⟩,⟨⟨Z628,(R (R Z6138 u71 71) u101 101),Z628,Z628⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7057 u71 71),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2795,(R Z7563 u119 119),Z2795,Z2795⟩,Z3875⟩,⟨⟨Z1029,Z6544,Z1029,Z1029⟩,⟨Z2084,(R Z7157 u71 71),Z2084,Z2084⟩,⟨(R Z3051 u115 115),(R Z7750 u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5141⟩,⟨⟨(R Z1357 u74 74),(R Z6747 u71 71),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2308,(R (R (R Z7274 u10 10) u74 74) u119 119),Z2308,Z2308⟩,Z3323,Z5484⟩⟩,⟨⟨⟨Z262,Z5858,Z262,Z262⟩,⟨(R u32 Z1627 32),(R Z6919 u70 70),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2558 113),(R Z7442 u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3672⟩,⟨⟨Z739,(R (R Z6216 u10 10) u74 74),Z739,Z739⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7084 u71 71),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2928 113),(R Z7605 u101 101),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4848⟩,⟨⟨(R u85 Z1128 85),Z6600,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2167,(R (R (R (R Z7194 u10 10) u74 74) u77 77) u101 101),Z2167,Z2167⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7778 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5186⟩,⟨⟨Z1404,Z6770,Z1404,Z1404⟩,⟨(R u48 Z2350 48),Z7310,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3385,Z5597⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),(R (R Z5962 u10 10) u74 74),(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u96 Z1651 96),(R (R Z6984 u70 70) u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z7485 u77 77) u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6318 u77 77) u101 101),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z7105 u71 71),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2983,Z7692,Z2983,Z2983⟩,Z5056⟩,⟨⟨(R u96 Z1235 96),Z6680,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2226,(R (R Z7220 u10 10) u74 74),Z2226,Z2226⟩,⟨Z3180,(R (R Z7812 u101 101) u119 119),Z3180,Z3180⟩,Z5260⟩,⟨⟨(R u96 Z1444 96),Z6803,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2407 48),(R Z7345 u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3445,Z5687⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5785,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1521 32),Z6854,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2472 112),(R Z7379 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3560⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z6074 u70 70),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z1759 u97 97),(R (R (R Z7042 u10 10) u71 71) u74 74),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2771,Z7538,Z2771,Z2771⟩,Z3860⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6436 u119 119),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2041 48),(R Z7142 u71 71),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3026,(R Z7733 u101 101),Z3026,Z3026⟩,Z5097⟩,⟨⟨Z1309,(R Z6732 u71 71),Z1309,Z1309⟩,⟨Z2266,(R (R (R Z7257 u10 10) u74 74) u101 101),Z2266,Z2266⟩,Z3264,Z5368⟩⟩,⟨⟨⟨Z164,Z5826,Z164,Z164⟩,⟨(R u32 Z1578 32),(R (R Z6890 u70 70) u71 71),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2508 113),(R Z7406 u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6166 u71 71),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1845,(R (R Z7064 u71 71) u119 119),Z1845,Z1845⟩,⟨(R u51 Z2805 51),Z7581,(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3879⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z6560,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z2110,(R (R Z7168 u71 71) u119 119),Z2110,Z2110⟩,⟨(R Z3078 u52 52),(R Z7759 u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z5145⟩,⟨⟨Z1371,(R (R Z6754 u10 10) u74 74),Z1371,Z1371⟩,⟨Z2313,(R (R Z7284 u10 10) u74 74),Z2313,Z2313⟩,Z3328,Z5505⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5865,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1636 32),(R (R Z6937 u70 70) u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7452 u77 77),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3699⟩,⟨⟨(R (R Z772 u71 71) u77 77),(R (R Z6226 u10 10) u74 74),(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨Z1925,(R Z7088 u71 71),Z1925,Z1925⟩,⟨(R u113 Z2936 113),Z7613,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4900⟩,⟨⟨(R u85 Z1175 85),(R (R Z6616 u101 101) u119 119),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2179,(R (R Z7202 u10 10) u74 74),Z2179,Z2179⟩,⟨Z3147,Z7788,Z3147,Z3147⟩,Z5203⟩,⟨⟨Z1409,Z6777,Z1409,Z1409⟩,⟨(R u48 Z2361 48),(R Z7316 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3395,Z5624⟩⟩,⟨⟨⟨Z517,Z6004,Z517,Z517⟩,⟨(R u96 Z1655 96),(R (R Z6993 u70 70) u101 101),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 Z2680 116),Z7492,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3787⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z6336 u77 77) u119 119),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1976 u70 70),(R Z7121 u71 71),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2989,(R Z7701 u119 119),Z2989,Z2989⟩,Z5060⟩,⟨⟨(R u96 Z1242 96),(R Z6692 u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2231,(R (R Z7225 u10 10) u74 74),Z2231,Z2231⟩,⟨Z3189,(R Z7816 u101 101),Z3189,Z3189⟩,Z5264⟩,⟨⟨(R u96 Z1452 96),(R Z6814 u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2429 112),Z7351,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3452,Z5704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5804,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1532 32),(R Z6865 u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2476 112),Z7390,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3613⟩,⟨⟨(R Z588 u10 10),(R (R Z6086 u70 70) u119 119),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1765,(R (R (R Z7046 u10 10) u71 71) u74 74),Z1765,Z1765⟩,⟨Z2776,(R Z7545 u101 101),Z2776,Z2776⟩,Z3864⟩,⟨⟨(R Z1015 u52 52),Z6500,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u48 Z2048 48),(R (R Z7147 u71 71) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3032,Z7738,Z3032,Z3032⟩,Z5120⟩,⟨⟨(R Z1330 u10 10),(R Z6738 u71 71),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2275 112),(R (R Z7262 u10 10) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5429⟩⟩,⟨⟨⟨Z186,Z5830,Z186,Z186⟩,⟨(R u96 Z1601 96),(R (R (R Z6903 u10 10) u70 70) u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z7415 u77 77) u101 101),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3658⟩,⟨⟨Z695,(R (R Z6182 u10 10) u74 74),Z695,Z695⟩,⟨(R u116 Z1852 116),(R (R Z7069 u71 71) u77 77),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2865 u52 52),(R Z7589 u101 101),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3886⟩,⟨⟨(R u85 Z1083 85),Z6574,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7172 u71 71),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3101,Z7766,Z3101,Z3101⟩,Z5160⟩,⟨⟨Z1380,(R (R (R Z6760 u10 10) u74 74) u119 119),Z1380,Z1380⟩,⟨Z2333,(R (R Z7290 u10 10) u74 74),Z2333,Z2333⟩,Z3337,Z5557⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5872,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1643 96),(R Z6958 u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2668 116),(R Z7458 u77 77),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3706⟩,⟨⟨Z777,Z6260,Z777,Z777⟩,⟨Z1934,(R Z7094 u71 71),Z1934,Z1934⟩,⟨Z2958,(R Z7623 u119 119),Z2958,Z2958⟩,Z4916⟩,⟨⟨(R u32 Z1210 32),(R Z6628 u101 101),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2188 u74 74),(R (R (R Z7207 u10 10) u74 74) u101 101),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3154,Z7794,Z3154,Z3154⟩,Z5236⟩,⟨⟨(R u32 Z1419 32),(R (R Z6789 u77 77) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2375 112),(R Z7324 u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3425,Z5644⟩⟩,⟨⟨⟨Z522,Z6022,Z522,Z522⟩,⟨Z1712,(R Z7007 u70 70),Z1712,Z1712⟩,⟨Z2734,(R Z7497 u119 119),Z2734,Z2734⟩,Z3826⟩,⟨⟨Z922,(R Z6372 u101 101),Z922,Z922⟩,⟨Z1992,(R Z7126 u71 71),Z1992,Z1992⟩,⟨Z2994,(R Z7709 u101 101),Z2994,Z2994⟩,Z5064⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6713 u70 70) u71 71),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2236,(R (R (R Z7240 u10 10) u74 74) u101 101),Z2236,Z2236⟩,⟨Z3208,Z7826,Z3208,Z3208⟩,Z5272⟩,⟨⟨Z1472,(R Z6831 u101 101),Z1472,Z1472⟩,⟨(R u112 Z2434 112),Z7359,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3465,Z5720⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1497 85),Z6843,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2457 48),Z7365,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3510⟩,⟨⟨(R Z538 u9 9),(R Z6040 u70 70),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R Z1734 u33 33),(R Z7017 u70 70),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7524,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3831⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6396,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R Z7133 u71 71) u119 119),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2999,Z7717,Z2999,Z2999⟩,Z5069⟩,⟨⟨Z1287,(R (R Z6723 u70 70) u101 101),Z1287,Z1287⟩,⟨(R u48 Z2248 48),(R (R Z7248 u10 10) u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3234,Z7846,Z3234,Z3234⟩,Z5303⟩⟩,⟨⟨⟨Z141,Z5813,Z141,Z141⟩,⟨(R u96 Z1547 96),Z6876,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2481 112),Z7396,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3619⟩,⟨⟨(R Z617 u74 74),(R (R Z6110 u71 71) u77 77),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7053 u71 71) u77 77),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2782,Z7558,Z2782,Z2782⟩,Z3872⟩,⟨⟨(R u116 Z1025 116),Z6536,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u112 Z2065 112),(R Z7153 u71 71),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3047 u115 115),(R Z7745 u101 101),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5138⟩,⟨⟨(R Z1354 u74 74),(R (R Z6744 u71 71) u119 119),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2295,(R (R (R Z7269 u10 10) u74 74) u101 101),Z2295,Z2295⟩,Z3317,Z5476⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5837,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1606 96),(R (R (R (R Z6913 u10 10) u70 70) u74 74) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2555 113),(R Z7435 u77 77),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3666⟩,⟨⟨Z736,(R (R Z6200 u10 10) u74 74),Z736,Z736⟩,⟨(R u116 Z1860 116),(R (R Z7079 u71 71) u77 77),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2921 113),Z7602,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4773⟩,⟨⟨(R Z1119 u21 21),Z6592,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z2159 u10 10),(R (R (R Z7189 u10 10) u74 74) u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3121,(R Z7773 u101 101),Z3121,Z3121⟩,Z5183⟩,⟨⟨Z1400,Z6766,Z1400,Z1400⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z7303 u77 77) u119 119),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3378,Z5582⟩⟩,⟨⟨⟨Z378,Z5951,Z378,Z378⟩,⟨(R u96 Z1648 96),(R Z6968 u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 Z2673 116),(R Z7471 u77 77),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3758⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6290,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1950,(R Z7102 u71 71),Z1950,Z1950⟩,⟨(R (R Z2971 u50 50) u57 57),Z7632,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z5007⟩,⟨⟨(R u32 Z1221 32),Z6650,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2217,(R (R Z7217 u10 10) u74 74),Z2217,Z2217⟩,⟨Z3163,(R Z7802 u101 101),Z3163,Z3163⟩,Z5253⟩,⟨⟨(R u32 Z1431 32),Z6797,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2403 48),Z7330,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3437,Z5658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5746,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1510 85),Z6851,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2467 48),(R Z7374 u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3533⟩,⟨⟨Z557,(R Z6064 u70 70),Z557,Z557⟩,⟨Z1749,(R Z7021 u70 70),Z1749,Z1749⟩,⟨Z2768,(R Z7535 u119 119),Z2768,Z2768⟩,Z3849⟩,⟨⟨Z967,(R Z6420 u101 101),Z967,Z967⟩,⟨(R (R (R Z2029 u71 71) u101 101) u119 119),(R Z7138 u71 71),(R (R (R Z2029 u71 71) u101 101) u119 119),(R (R (R Z2029 u71 71) u101 101) u119 119)⟩,⟨Z3009,(R Z7728 u119 119),Z3009,Z3009⟩,Z5077⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z6729 u70 70),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2259 48),(R (R Z7254 u10 10) u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3260,Z7852,Z3260,Z3260⟩,Z5309⟩⟩,⟨⟨⟨Z159,Z5819,Z159,Z159⟩,⟨(R u32 Z1573 32),(R (R (R (R Z6884 u10 10) u70 70) u71 71) u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2485 112),(R Z7402 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3635⟩,⟨⟨Z634,(R (R Z6140 u71 71) u101 101),Z634,Z634⟩,⟨Z1818,(R Z7058 u71 71),Z1818,Z1818⟩,⟨Z2796,Z7566,Z2796,Z2796⟩,Z3876⟩,⟨⟨(R u116 Z1031 116),Z6552,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7163 u71 71) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3052,Z7751,Z3052,Z3052⟩,Z5142⟩,⟨⟨(R Z1358 u74 74),(R (R Z6750 u10 10) u74 74),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2310,(R (R Z7276 u10 10) u74 74),Z2310,Z2310⟩,Z3325,Z5487⟩⟩,⟨⟨⟨Z263,Z5859,Z263,Z263⟩,⟨(R u32 Z1628 32),(R Z6931 u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7443 u77 77),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3675⟩,⟨⟨Z740,(R (R (R Z6220 u10 10) u74 74) u119 119),Z740,Z740⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7085 u71 71),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2930 113),(R (R Z7608 u101 101) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4854⟩,⟨⟨(R Z1147 u70 70),(R Z6602 u101 101),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2168,(R (R (R Z7195 u10 10) u74 74) u77 77),Z2168,Z2168⟩,⟨Z3132,Z7780,Z3132,Z3132⟩,Z5189⟩,⟨⟨Z1406,Z6774,Z1406,Z1406⟩,⟨(R u48 Z2351 48),(R Z7312 u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3392,Z5603⟩⟩,⟨⟨⟨(R Z404 u71 71),(R (R Z5964 u10 10) u74 74),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u96 Z1652 96),(R Z6985 u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7486 u77 77),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3762⟩,⟨⟨Z883,(R (R Z6320 u77 77) u101 101),Z883,Z883⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z7106 u71 71),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2984,(R Z7693 u119 119),Z2984,Z2984⟩,Z5057⟩,⟨⟨(R u96 Z1236 96),Z6684,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2227,(R (R Z7222 u10 10) u74 74),Z2227,Z2227⟩,⟨Z3181,(R (R Z7813 u101 101) u119 119),Z3181,Z3181⟩,Z5261⟩,⟨⟨(R u96 Z1445 96),Z6808,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2408 48),Z7346,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3446,Z5688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5788,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1522 32),Z6855,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2473 112),Z7381,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3561⟩,⟨⟨(R Z563 u67 67),(R Z6076 u70 70),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z7043 u10 10) u71 71) u74 74),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2773,(R Z7539 u101 101),Z2773,Z2773⟩,Z3861⟩,⟨⟨Z989,Z6440,Z989,Z989⟩,⟨(R u48 Z2044 48),(R Z7143 u71 71),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3028,Z7734,Z3028,Z3028⟩,Z5100⟩,⟨⟨Z1311,(R Z6734 u71 71),Z1311,Z1311⟩,⟨(R u112 Z2269 112),(R (R Z7258 u10 10) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5414⟩⟩,⟨⟨⟨Z165,Z5827,Z165,Z165⟩,⟨(R u32 Z1582 32),(R (R Z6891 u70 70) u71 71),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2515 113),(R (R Z7407 u77 77) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3651⟩,⟨⟨Z679,(R (R Z6170 u10 10) u74 74),Z679,Z679⟩,⟨(R u116 Z1847 116),(R Z7065 u71 71),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2807,Z7583,Z2807,Z2807⟩,Z3880⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z6564,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R Z2130 u97 97),(R (R Z7169 u71 71) u119 119),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u116 Z3080 116),Z7760,(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z5146⟩,⟨⟨Z1374,(R (R Z6755 u10 10) u74 74),Z1374,Z1374⟩,⟨Z2314,(R (R (R Z7287 u10 10) u74 74) u119 119),Z2314,Z2314⟩,Z3331,Z5508⟩⟩,⟨⟨⟨Z305,Z5869,Z305,Z305⟩,⟨(R u32 Z1638 32),(R (R Z6951 u70 70) u101 101),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7453 u77 77) u101 101),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3701⟩,⟨⟨(R Z773 u77 77),(R (R Z6228 u10 10) u74 74),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1929,(R Z7090 u71 71),Z1929,Z1929⟩,⟨(R u113 Z2937 113),(R Z7614 u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4903⟩,⟨⟨(R u85 Z1185 85),(R Z6620 u101 101),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2183,(R (R Z7204 u10 10) u74 74),Z2183,Z2183⟩,⟨Z3151,Z7790,Z3151,Z3151⟩,Z5211⟩,⟨⟨Z1410,Z6778,Z1410,Z1410⟩,⟨(R u48 Z2362 48),Z7318,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3397,Z5627⟩⟩,⟨⟨⟨Z518,(R Z6014 u119 119),Z518,Z518⟩,⟨(R u96 Z1656 96),(R (R Z6997 u70 70) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2712 113),(R Z7493 u101 101),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3810⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6346 u77 77),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1977,(R Z7123 u71 71),Z1977,Z1977⟩,⟨Z2990,Z7703,Z2990,Z2990⟩,Z5061⟩,⟨⟨(R u96 Z1244 96),(R Z6696 u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2232,(R (R Z7226 u10 10) u74 74),Z2232,Z2232⟩,⟨Z3191,(R Z7817 u101 101),Z3191,Z3191⟩,Z5265⟩,⟨⟨(R u96 Z1456 96),Z6815,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2430 112),Z7353,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3454,Z5706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5807,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1533 32),Z6866,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2477 112),Z7391,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3615⟩,⟨⟨Z590,(R Z6098 u70 70),Z590,Z590⟩,⟨(R u51 Z1771 51),(R (R (R Z7048 u10 10) u71 71) u74 74),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨Z2777,Z7547,Z2777,Z2777⟩,Z3866⟩,⟨⟨Z1018,(R Z6504 u101 101),Z1018,Z1018⟩,⟨(R u48 Z2050 48),(R (R (R Z7148 u71 71) u101 101) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,Z7739,Z3035,Z3035⟩,Z5122⟩,⟨⟨Z1335,(R Z6739 u71 71),Z1335,Z1335⟩,⟨(R u112 Z2279 112),(R (R Z7263 u10 10) u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5430⟩⟩,⟨⟨⟨Z187,Z5831,Z187,Z187⟩,⟨(R u96 Z1602 96),(R (R (R Z6904 u10 10) u70 70) u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7416 u77 77),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3660⟩,⟨⟨(R Z697 u10 10),(R (R Z6184 u10 10) u74 74),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1853,(R (R Z7071 u71 71) u77 77),Z1853,Z1853⟩,⟨(R Z2866 u52 52),Z7590,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4751⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z6576,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7179 u10 10) u74 74),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3105,Z7767,Z3105,Z3105⟩,Z5164⟩,⟨⟨Z1385,(R (R Z6761 u10 10) u74 74),Z1385,Z1385⟩,⟨(R Z2342 u101 101),(R (R Z7291 u10 10) u74 74),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3339,Z5558⟩⟩,⟨⟨⟨Z353,Z5875,Z353,Z353⟩,⟨(R u96 Z1644 96),(R Z6960 u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2669 116),(R Z7459 u77 77),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3708⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6274,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1943,(R Z7096 u71 71),Z1943,Z1943⟩,⟨Z2959,Z7625,Z2959,Z2959⟩,Z4926⟩,⟨⟨(R u32 Z1212 32),Z6636,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2189,(R (R Z7208 u10 10) u74 74),Z2189,Z2189⟩,⟨Z3155,Z7795,Z3155,Z3155⟩,Z5239⟩,⟨⟨(R u32 Z1420 32),(R Z6790 u77 77),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2377 112),Z7325,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3427,Z5645⟩⟩,⟨⟨⟨Z529,Z6026,Z529,Z529⟩,⟨Z1723,(R Z7008 u70 70),Z1723,Z1723⟩,⟨Z2748,Z7512,Z2748,Z2748⟩,Z3827⟩,⟨⟨Z927,Z6376,Z927,Z927⟩,⟨Z1993,(R Z7127 u71 71),Z1993,Z1993⟩,⟨Z2995,(R Z7710 u101 101),Z2995,Z2995⟩,Z5065⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z6714 u10 10) u70 70) u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2237,(R (R Z7241 u10 10) u74 74),Z2237,Z2237⟩,⟨Z3210,(R Z7828 u119 119),Z3210,Z3210⟩,Z5280⟩,⟨⟨Z1476,Z6832,Z1476,Z1476⟩,⟨(R u112 Z2435 112),Z7360,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3488,Z5723⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5743,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1499,(R Z6844 u119 119),Z1499,Z1499⟩,⟨(R u48 Z2461 48),(R Z7366 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3512⟩,⟨⟨Z544,(R (R Z6044 u70 70) u77 77),Z544,Z544⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7018 u70 70) u119 119),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7529,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3832⟩,⟨⟨Z936,Z6413,Z936,Z936⟩,⟨(R (R (R Z2026 u71 71) u101 101) u119 119),(R Z7135 u71 71),(R (R (R Z2026 u71 71) u101 101) u119 119),(R (R (R Z2026 u71 71) u101 101) u119 119)⟩,⟨(R u51 Z3004 51),(R Z7723 u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z5070⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z6724 u70 70),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2249 48),(R (R (R Z7249 u10 10) u74 74) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3236,Z7848,Z3236,Z3236⟩,Z5304⟩⟩,⟨⟨⟨Z146,Z5814,Z146,Z146⟩,⟨(R u96 Z1549 96),Z6877,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2482 112),Z7397,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3620⟩,⟨⟨Z621,(R Z6114 u71 71),Z621,Z621⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7054 u71 71),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u51 Z2792 51),Z7559,(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3873⟩,⟨⟨Z1027,(R Z6540 u101 101),Z1027,Z1027⟩,⟨(R u112 Z2071 112),(R (R Z7154 u71 71) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3049 u115 115),(R Z7746 u101 101),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5139⟩,⟨⟨Z1355,(R Z6745 u71 71),Z1355,Z1355⟩,⟨Z2302,(R (R (R Z7270 u10 10) u74 74) u101 101),Z2302,Z2302⟩,Z3319,Z5478⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5849,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1607 96),(R (R (R Z6914 u10 10) u70 70) u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2556 113),(R Z7439 u77 77),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3668⟩,⟨⟨Z737,(R (R (R Z6202 u10 10) u74 74) u101 101),Z737,Z737⟩,⟨Z1866,(R (R Z7080 u71 71) u77 77),Z1866,Z1866⟩,⟨(R u113 Z2924 113),Z7603,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4775⟩,⟨⟨Z1121,Z6594,Z1121,Z1121⟩,⟨(R Z2162 u10 10),(R (R (R Z7192 u10 10) u74 74) u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3128 u57 57),(R Z7774 u101 101),(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z5184⟩,⟨⟨Z1401,Z6768,Z1401,Z1401⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7304 u77 77),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3380,Z5583⟩⟩,⟨⟨⟨Z379,(R Z5954 u70 70),Z379,Z379⟩,⟨(R u96 Z1649 96),(R Z6969 u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 Z2674 116),(R (R Z7479 u77 77) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3759⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6292,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1967,(R (R Z7103 u71 71) u119 119),Z1967,Z1967⟩,⟨Z2978,(R Z7689 u101 101),Z2978,Z2978⟩,Z5024⟩,⟨⟨(R u96 Z1229 96),Z6652,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2223,(R (R Z7218 u10 10) u74 74),Z2223,Z2223⟩,⟨Z3175,(R (R Z7808 u101 101) u119 119),Z3175,Z3175⟩,Z5258⟩,⟨⟨(R u32 Z1432 32),Z6799,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2404 48),Z7331,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3439,Z5671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5749,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1515 u77 77),(R Z6852 u119 119),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2468 48),(R Z7375 u101 101),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3534⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z6070 u70 70) u101 101),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1750,(R (R (R Z7039 u10 10) u71 71) u74 74),Z1750,Z1750⟩,⟨Z2769,Z7536,Z2769,Z2769⟩,Z3854⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6432,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2032 48),(R Z7140 u71 71),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u51 Z3016 51),(R Z7729 u119 119),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z5083⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z6730 u70 70),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2260 48),(R (R Z7255 u10 10) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3261 u119 119),Z5312⟩⟩,⟨⟨⟨Z161,Z5823,Z161,Z161⟩,⟨(R u32 Z1575 32),(R (R Z6887 u70 70) u71 71),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2487 112),(R (R Z7403 u77 77) u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3637⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6142 u71 71),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1843 u52 52),(R Z7061 u71 71),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2797,Z7578,Z2797,Z2797⟩,Z3877⟩,⟨⟨Z1036,(R Z6556 u119 119),Z1036,Z1036⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7165 u71 71),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3075,Z7752,Z3075,Z3075⟩,Z5143⟩,⟨⟨(R Z1359 u74 74),(R (R Z6751 u10 10) u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2311,(R (R Z7277 u10 10) u74 74),Z2311,Z2311⟩,Z3326,Z5499⟩⟩,⟨⟨⟨Z267,Z5862,Z267,Z267⟩,⟨(R u32 Z1629 32),(R (R Z6932 u70 70) u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R (R Z7445 u77 77) u101 101),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3677⟩,⟨⟨Z749,(R (R Z6222 u10 10) u74 74),Z749,Z749⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7086 u71 71),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2933 113),(R Z7610 u101 101),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4863⟩,⟨⟨Z1148,(R Z6604 u101 101),Z1148,Z1148⟩,⟨Z2170,(R (R (R (R Z7198 u10 10) u74 74) u77 77) u119 119),Z2170,Z2170⟩,⟨Z3133,Z7781,Z3133,Z3133⟩,Z5192⟩,⟨⟨Z1407,(R Z6775 u119 119),Z1407,Z1407⟩,⟨(R u48 Z2352 48),Z7313,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3393,Z5617⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5966,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1653 96),(R (R Z6988 u70 70) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7487 u77 77),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3763⟩,⟨⟨Z894,(R Z6322 u77 77),Z894,Z894⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z7118 u71 71),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2985,Z7695,Z2985,Z2985⟩,Z5058⟩,⟨⟨(R u96 Z1238 96),Z6686,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2229,(R (R (R Z7223 u10 10) u74 74) u119 119),Z2229,Z2229⟩,⟨Z3182,(R (R Z7814 u101 101) u119 119),Z3182,Z3182⟩,Z5262⟩,⟨⟨(R u96 Z1446 96),Z6811,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2411 48),Z7348,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3447,Z5692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5792,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1523 32),(R (R Z6859 u101 101) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2474 112),Z7382,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3564⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z6082 u70 70),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z7044 u10 10) u71 71) u74 74),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2774,(R (R Z7542 u101 101) u119 119),Z2774,Z2774⟩,Z3862⟩,⟨⟨Z992,Z6444,Z992,Z992⟩,⟨(R u48 Z2045 48),(R Z7144 u71 71),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3029,Z7736,Z3029,Z3029⟩,Z5110⟩,⟨⟨Z1312,(R Z6735 u71 71),Z1312,Z1312⟩,⟨(R u112 Z2273 112),(R (R Z7260 u10 10) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5423⟩⟩,⟨⟨⟨Z184,Z5828,Z184,Z184⟩,⟨(R u96 Z1599 96),(R (R (R Z6893 u70 70) u71 71) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7408 u77 77),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3654⟩,⟨⟨Z680,(R (R (R Z6174 u10 10) u74 74) u77 77),Z680,Z680⟩,⟨Z1848,(R Z7066 u71 71),Z1848,Z1848⟩,⟨Z2840,(R Z7584 u119 119),Z2840,Z2840⟩,Z3881⟩,⟨⟨(R u85 Z1077 85),Z6566,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7170 u71 71),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u116 Z3092 116),(R Z7764 u119 119),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z5147⟩,⟨⟨Z1375,(R (R (R Z6756 u10 10) u74 74) u101 101),Z1375,Z1375⟩,⟨Z2315,(R (R (R Z7288 u10 10) u74 74) u119 119),Z2315,Z2315⟩,Z3333,Z5554⟩⟩,⟨⟨⟨Z307,Z5870,Z307,Z307⟩,⟨(R u32 Z1640 32),(R Z6952 u70 70),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7454 u77 77),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3703⟩,⟨⟨(R (R Z774 u71 71) u77 77),(R (R Z6230 u10 10) u74 74),(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨Z1930,(R (R Z7091 u71 71) u119 119),Z1930,Z1930⟩,⟨(R u113 Z2939 113),Z7616,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4904⟩,⟨⟨(R (R Z1199 u71 71) u119 119),(R Z6624 u101 101),(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R Z2184 u74 74),(R (R Z7205 u10 10) u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3152,(R Z7792 u119 119),Z3152,Z3152⟩,Z5213⟩,⟨⟨Z1411,(R Z6779 u77 77),Z1411,Z1411⟩,⟨(R u48 Z2363 48),Z7321,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3399,Z5630⟩⟩,⟨⟨⟨Z519,(R Z6016 u119 119),Z519,Z519⟩,⟨(R u96 Z1657 96),(R (R Z7005 u70 70) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7494,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3816⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6364,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1989,(R (R Z7124 u71 71) u119 119),Z1989,Z1989⟩,⟨Z2991,(R Z7705 u101 101),Z2991,Z2991⟩,Z5062⟩,⟨⟨(R u96 Z1245 96),(R Z6700 u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2233,(R (R Z7238 u10 10) u74 74),Z2233,Z2233⟩,⟨Z3206,(R Z7823 u119 119),Z3206,Z3206⟩,Z5266⟩,⟨⟨(R u96 Z1457 96),Z6817,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2432 112),(R Z7354 u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3455,Z5707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5809,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1534 32),Z6867,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2478 112),(R Z7392 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3616⟩,⟨⟨(R Z591 u10 10),(R Z6100 u70 70),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u51 Z1773 51),(R (R (R (R Z7049 u10 10) u71 71) u74 74) u119 119),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2778,(R Z7548 u119 119),Z2778,Z2778⟩,Z3868⟩,⟨⟨(R u116 Z1019 116),Z6516,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u112 Z2058 112),(R (R Z7149 u71 71) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3041,(R Z7741 u101 101),Z3041,Z3041⟩,Z5127⟩,⟨⟨Z1337,(R (R Z6740 u71 71) u101 101),Z1337,Z1337⟩,⟨(R u112 Z2280 112),(R (R Z7264 u10 10) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5453⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5832,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1603 96),(R (R (R Z6906 u10 10) u70 70) u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7418 u77 77),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3661⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R Z6190 u10 10) u74 74),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u116 Z1854 116),(R (R Z7073 u71 71) u77 77),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2878 116),(R Z7593 u119 119),(R u116 Z2878 116),(R u116 Z2878 116)⟩,Z4757⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z6584,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z2136,(R (R (R Z7180 u10 10) u74 74) u101 101),Z2136,Z2136⟩,⟨Z3108,Z7768,Z3108,Z3108⟩,Z5167⟩,⟨⟨Z1388,(R (R Z6762 u10 10) u74 74),Z1388,Z1388⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z7292 u10 10) u74 74),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3352,Z5560⟩⟩,⟨⟨⟨Z354,(R Z5879 u70 70),Z354,Z354⟩,⟨(R u96 Z1645 96),(R Z6962 u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 Z2670 116),(R Z7460 u77 77),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3710⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6280 u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1945,(R Z7097 u71 71),Z1945,Z1945⟩,⟨Z2962,Z7626,Z2962,Z2962⟩,Z4928⟩,⟨⟨(R u32 Z1215 32),(R Z6638 u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2204,(R (R (R Z7211 u10 10) u74 74) u119 119),Z2204,Z2204⟩,⟨Z3156,Z7796,Z3156,Z3156⟩,Z5240⟩,⟨⟨(R u32 Z1425 32),(R Z6791 u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2385 112),Z7327,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3433,Z5646⟩⟩,⟨⟨⟨Z530,(R (R Z6030 u70 70) u71 71),Z530,Z530⟩,⟨Z1725,(R (R (R Z7012 u70 70) u101 101) u119 119),Z1725,Z1725⟩,⟨Z2749,(R Z7514 u101 101),Z2749,Z2749⟩,Z3828⟩,⟨⟨(R Z931 u81 81),Z6384,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1996,(R (R Z7129 u71 71) u101 101),Z1996,Z1996⟩,⟨Z2996,(R Z7711 u101 101),Z2996,Z2996⟩,Z5066⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6717 u70 70),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2238,(R (R Z7243 u10 10) u74 74),Z2238,Z2238⟩,⟨Z3211,Z7832,Z3211,Z3211⟩,Z5287⟩,⟨⟨Z1478,(R Z6835 u119 119),Z1478,Z1478⟩,⟨(R u112 Z2436 112),Z7361,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3493,Z5727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21603 ok21603)
