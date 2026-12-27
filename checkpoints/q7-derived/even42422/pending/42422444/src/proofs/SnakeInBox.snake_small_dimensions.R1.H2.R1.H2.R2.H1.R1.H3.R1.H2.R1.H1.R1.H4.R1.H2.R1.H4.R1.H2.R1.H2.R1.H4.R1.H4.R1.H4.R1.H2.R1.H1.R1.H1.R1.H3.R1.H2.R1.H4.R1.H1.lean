import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s36063 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 140204578889967) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 6862891440528599253016) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105535) (lf 9372026973210245202010) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 9002758786880050085908) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552966797) (lf 3326247) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 7822338307344378200092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249052440094493458444) (lf 270358) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132506789159081) (lf 7748371185964799000602) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108257235077) (lf 3162467) (lf 117108257235077) (lf 117108257235077)) (node (lf 133053390700690) (lf 9371729708147047514152) (lf 133053390700690) (lf 133053390700690)) (node (lf 8929206034056162730178) (lf 16510099574) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1974385) (lf 111061815083046) (lf 1974385) (lf 1974385))) (node (node (lf 51131384569877) (lf 878297595452440606) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325083) (lf 8043618185729653817398) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 9224317869750525509644) (lf 14564368585) (lf 14564368585)) (node (lf 1144050111280234678) (lf 137455463252086) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 13221798021) (lf 2105593) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289447) (lf 9372062965723380514840) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 765700456734605324) (lf 46734412161093) (lf 46734412161093)) (node (lf 729169) (lf 135249863294996) (lf 729169) (lf 729169))) (node (node (lf 96216999387275) (lf 3391797) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105904807) (lf 9372062967922403770396) (lf 105015105904807) (lf 105015105904807)) (node (lf 8117504253868195217548) (lf 1157562553523453978) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056427) (lf 111061009776666) (lf 2056427) (lf 2056427))) (node (node (lf 3691241495) (lf 3441009) (lf 3691241495) (lf 3691241495)) (node (lf 101716973625493) (lf 9372026945722454507560) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771155) (lf 1157562558757945448) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846315731) (lf 111062083518506) (lf 16846315731) (lf 16846315731))) (node (node (lf 34636696870935) (lf 1135017070347386952) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094009373) (lf 8043708259921224646714) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 7231871352502177021966) (lf 121510733439179) (lf 121510733439179)) (lf 9445854497302812360920))) (node (node (node (lf 9597722763) (lf 3408145) (lf 9597722763) (lf 9597722763)) (node (lf 102816082665643) (lf 9297870667660967264284) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532535098593321028) (lf 747686058359308302) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105553) (lf 882796790993436694) (lf 2105553) (lf 2105553))) (node (node (lf 10035389090458612408332) (lf 3408201) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 3288719401) (lf 8043600158137004769310) (lf 3288719401) (lf 3288719401)) (node (lf 1071978771065200782) (lf 1157536166049300518) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16175112365) (lf 7748380198661611896868) (lf 16175112365) (lf 16175112365))) (node (node (lf 32437673631771) (lf 3473785) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107989974287311014) (lf 9372080991117006307372) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9002984002601856041108) (lf 738667307118805004) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641205941) (lf 127556503011396) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8191210140627843104910) (lf 6420169578360718196752) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 9150512912042392404040) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029609626) (lf 111060204470286) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 140204713140467))) (node (node (node (lf 1207006483456327693) (lf 3277083) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 97318390292645) (lf 8043591149838238384156) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486246157188972619) (lf 141297176461332) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1876165) (lf 14093533206) (lf 1876165) (lf 1876165))) (node (node (lf 46731190542357) (lf 3227987) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879653521) (lf 9150512888952648220702) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 1157536168062566468) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574767) (lf 134151425392676) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120407194820755) (lf 3359103) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622837) (lf 9371873826633658515502) (lf 16711622837) (lf 16711622837)) (node (lf 135254830153943) (lf 8781397853597086302220) (lf 135254830153943) (lf 135254830153943)) (node (lf 1684415537923153974) (lf 135253487173706) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 160532187676709) (lf 9371729694952907980816) (lf 160532187676709) (lf 160532187676709)) (node (lf 17114325167) (lf 9298239990318203011150) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 945837291111366676) (lf 16980353243) (lf 16980353243)) (lf 68727732084797)))) (node (node (node (node (lf 1597579) (lf 140204578693311) (lf 1597579) (lf 1597579)) (node (lf 12215238823) (lf 6715326495137909162008) (lf 12215238823) (lf 12215238823)) (node (lf 2105533) (lf 9372063014101892137072) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 7453250299084138692628) (lf 14967070879) (lf 14967070879))) (node (node (lf 7527046286980976582794) (lf 3522857) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 25841409253391) (lf 8043708243428550230044) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 141301337702422) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992018976014504) (lf 91269800181786) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 117110136283269) (lf 3309923) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987297813) (lf 9371783751342576058408) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929206034056095482002) (lf 1157540566511796298) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194345) (lf 134151559610406) (lf 16175194345) (lf 16175194345))) (node (node (lf 86322065875085) (lf 954870334661230632) (lf 86322065875085) (lf 86322065875085)) (node (lf 12550758555) (lf 9371873831031705026614) (lf 12550758555) (lf 12550758555)) (node (lf 14564270233) (lf 882783596853772302) (lf 14564270233) (lf 14564270233)) (node (lf 66528440393785) (lf 9224416987425234813010) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11342585989) (lf 3350935) (lf 11342585989) (lf 11342585989)) (node (lf 11879653541) (lf 6420178592157042720796) (lf 11879653541) (lf 11879653541)) (node (lf 117111747322053) (lf 909815644810723340) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 9224281845351552991252) (lf 1827037) (lf 1827037))) (node (node (lf 113810124955787) (lf 3375425) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458746027) (lf 6862963501421172195358) (lf 131404458746027) (lf 131404458746027)) (node (lf 61029271330831) (lf 17248321572) (lf 61029271330831) (lf 61029271330831)) (node (lf 16040943819) (lf 134150754304026) (lf 16040943819) (lf 16040943819))) (node (node (lf 1253401) (lf 3539313) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 8855220876281263800364) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 1126035157578367094) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867093) (lf 134151828045866) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 52231030431771) (lf 963886881576763476) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107373) (lf 8043735281518988918842) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139035) (lf 8781397854696597929998) (lf 138003542139035) (lf 138003542139035)) (lf 9445854496202495295672))) (node (node (node (lf 10403045515) (lf 3522833) (lf 10403045515) (lf 10403045515)) (node (lf 129205167055019) (lf 6641602571436743295004) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107668906181) (lf 882794047180668942) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925349) (lf 1071947978161569814) (lf 1925349) (lf 1925349))) (node (node (lf 14026940559) (lf 3162443) (lf 14026940559) (lf 14026940559)) (node (lf 3288702993) (lf 7600896314765679738910) (lf 3288702993) (lf 3288702993)) (node (lf 7583965263) (lf 1157562554328760358) (lf 7583965263) (lf 7583965263)) (node (lf 16980418765) (lf 7453250307880231714852) (lf 16980418765) (lf 16980418765))) (node (node (lf 1270046982769180699) (lf 3219847) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 3825639465) (lf 7600896323561772761134) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254355) (lf 1098955282677153804) (lf 65426915254355) (lf 65426915254355)) (node (lf 134705544077493) (lf 137452107808836) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 270365) (lf 7895909104260166680592) (lf 270365) (lf 270365)) (node (lf 8523341879) (lf 9372026963314640552008) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 134149948997646) (lf 6241869909) (lf 6241869909)) (lf 140204578791611))) (node (node (node (lf 95117487743115) (lf 3391773) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 8043600157037493141532) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478226456770) (lf 17248190484) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15369543845) (lf 16509747222) (lf 15369543845) (lf 15369543845))) (node (node (lf 1243039680132481045) (lf 3391829) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12282405011) (lf 9371909846634584522782) (lf 12282405011) (lf 12282405011)) (node (lf 14027399313) (lf 13556596769) (lf 14027399313) (lf 14027399313)) (node (lf 13503584176538449985582) (lf 9224281854147646013476) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6862900449933387776138) (lf 1135014318145765392) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 9372062977818008420398) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 8560172032700990390284) (lf 8120901719) (lf 8120901719)) (node (lf 136905775538391) (lf 134154512400466) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99517145063557) (lf 8043618164838932889616) (lf 99517145063557) (lf 99517145063557)) (node (lf 516153) (lf 9150548947436481200212) (lf 516153) (lf 516153)) (node (lf 14832803997) (lf 6272631656766815633428) (lf 14832803997) (lf 14832803997)) (lf 14020102025499227422780)))) (node (node (node (node (lf 1220741) (lf 9445881518900173848766) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145828) (lf 7527046284777389129752) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1450145) (lf 88520216551438) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 9076563777573532024852) (lf 17114587343) (lf 17114587343))) (node (node (lf 2080514063) (lf 3260715) (lf 2080514063) (lf 2080514063)) (node (lf 61026049810447) (lf 9298113862040845713436) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738507) (lf 137449758998550) (lf 14832738507) (lf 14832738507)) (node (lf 1925227) (lf 9076545766473557393434) (lf 1925227) (lf 1925227))) (node (node (lf 7822230218758660702340) (lf 3309929) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622741) (lf 9371864816135868874792) (lf 12416622741) (lf 12416622741)) (node (lf 64327135158293) (lf 1126010968322555978) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445818464106941382832) (lf 9002920926362240368678) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 103914386137229) (lf 954870335063883822) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150619963546) (lf 9371909859828724056118) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626206978131) (lf 1107963581577740302) (lf 67626206978131) (lf 67626206978131)) (lf 136905775554793))) (node (node (node (lf 13490135185) (lf 3514795) (lf 13490135185) (lf 13490135185)) (node (lf 15637881001) (lf 7379409283991684235292) (lf 15637881001) (lf 15637881001)) (node (lf 125908377247941) (lf 1125988426924900364) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826977) (lf 747682203089190934) (lf 1826977) (lf 1826977))) (node (node (lf 927837190414786698) (lf 3506497) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 131403384938639) (lf 6862972508620426952734) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491851) (lf 1157559255659610148) (lf 131406606491851) (lf 131406606491851)) (node (lf 15772246187) (lf 8560235090792355086362) (lf 15772246187) (lf 15772246187))) (node (node (lf 84628054252200188107210772) (lf 3342709) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11437260579666835849238) (lf 9371765739143089799212) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 119311307415701) (lf 7453124193896525578252) (lf 119311307415701) (lf 119311307415701)) (node (lf 1675407239156768852) (lf 8781559999676346351658) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 86441664369572614550798350) (lf 981902379597906006) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685058205) (lf 9298140900131284402234) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356763) (lf 93468018163726) (lf 138003676356763) (lf 138003676356763)) (lf 69827377979451))) (node (node (node (lf 13624369291) (lf 3326229) (lf 13624369291) (lf 13624369291)) (node (lf 1053937981860438154) (lf 8043555121041219354652) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15638143177) (lf 909815644944941070) (lf 15638143177) (lf 15638143177)) (node (lf 1925315) (lf 945849385739436054) (lf 1925315) (lf 1925315))) (node (node (lf 10403094675) (lf 3293515) (lf 10403094675) (lf 10403094675)) (node (lf 7583703057) (lf 8855274911780210950174) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 1157536166317735978) (lf 5436448785) (lf 5436448785)) (node (lf 1135039063198040268) (lf 107763145932836) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 87421711769747) (lf 3342715) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639529) (lf 9150485876150976970798) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 6272631652368769122316) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150688575524852891828) (lf 8781596042767016542276) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1319069) (lf 6862900443329807499280) (lf 1319069) (lf 1319069)) (node (lf 12819325111) (lf 9371900864724097204300) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 9224281842053018107918) (lf 6241820749) (lf 6241820749)) (lf 9372081034555501134042))) (node (node (node (lf 112711552835723) (lf 3359007) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234445) (lf 7600896313666168111132) (lf 11611234445) (lf 11611234445)) (node (lf 8634058124478159274122) (lf 1157559254585868308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129453998121) (lf 1107996566926999574) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108257235091) (lf 3318163) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550856851) (lf 9371927861033094037534) (lf 12550856851) (lf 12550856851)) (node (lf 1522266157846528083) (lf 14094180434) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140203773485263) (lf 93469628776486) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 8043618171440365453450) (lf 878297595318222876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 67624193450011) (lf 8043618184630142189620) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 115458116829196) (lf 5973385241) (lf 5973385241)) (node (lf 136905775308983) (lf 134155988795496) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 810742502202318980) (lf 9371873810140984098832) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 466993) (lf 9372026969911710318676) (lf 466993) (lf 466993)) (node (lf 1826911) (lf 9224110708565712601108) (lf 1826911) (lf 1826911)) (lf 16980599005)))) (node (node (node (node (lf 11074117765) (lf 1056889) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335525) (lf 9371864807339775852568) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 137449759055994) (lf 1614019) (lf 1614019)) (node (lf 778329) (lf 115458653700116) (lf 778329) (lf 778329))) (node (node (lf 43433863553039) (lf 3457325) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 9150566931048665137180) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432077) (lf 17248239642) (lf 14027432077) (lf 14027432077)) (node (lf 8255266891) (lf 107762474844186) (lf 8255266891) (lf 8255266891))) (node (node (lf 30238650343447) (lf 3285391) (lf 30238650343447) (lf 30238650343447)) (node (lf 16443220149) (lf 8855392010868080934952) (lf 16443220149) (lf 16443220149)) (node (lf 102762089264516544363790356) (lf 1126015366369067090) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007283) (lf 9224317884044176670758) (lf 2007283) (lf 2007283))) (node (node (lf 8117414157133615939724) (lf 963877534855512118) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107771) (lf 9372080996614564446262) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 6125057700878335901710) (lf 50033349713947) (lf 50033349713947)) (lf 136905641238745))) (node (node (node (lf 109961364504708) (lf 3244301) (lf 109961364504708) (lf 109961364504708)) (node (lf 1342104577880981547) (lf 7895918118056491204636) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8412670170696942895236) (lf 88520215674894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810593) (lf 1071941381091704854) (lf 1810593) (lf 1810593))) (node (node (lf 10035244966473436872716) (lf 3227973) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 8781442908838841073806) (lf 7822230222052832739358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065200842) (lf 11140382753) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16980467885) (lf 6272640672762163413028) (lf 16980467885) (lf 16980467885))) (node (node (lf 14563877013) (lf 3309943) (lf 14563877013) (lf 14563877013)) (node (lf 12819292327) (lf 8855364991469339918380) (lf 12819292327) (lf 12819292327)) (node (lf 134704470204565) (lf 6272559594774731063308) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 9224443987032766529578) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 122608365592719) (lf 1144046259834699888) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980091037) (lf 9298276008120105762874) (lf 16980091037) (lf 16980091037)) (node (lf 138003407790235) (lf 9002776797980024717326) (lf 138003407790235) (lf 138003407790235)) (lf 69827243499579))) (node (node (node (lf 42333143965709) (lf 3490073) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 7600842270470639566876) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 1098966829294845966) (lf 58829979623499) (lf 58829979623499)) (node (lf 16443580645) (lf 945863679390810134) (lf 16443580645) (lf 16443580645))) (node (node (lf 14161240211) (lf 3490125) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 8043681222930297585694) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 1157562554597195818) (lf 14027448525) (lf 14027448525)) (node (lf 1135035764260307116) (lf 111061680865316) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 120407060603027) (lf 3441021) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639129) (lf 8043708253324154880046) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568621101266) (lf 91268860657676) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827109511255) (lf 115462277578826) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29140078370853) (lf 6420241635954756255760) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 9372081008709192351820) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 9224443971639603740686) (lf 6241755165) (lf 6241755165)) (lf 9298289549712696230074))) (node (node (node (lf 112711552868493) (lf 3260709) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 9150422815860589019164) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 141297579147286) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361843598065704) (lf 1126027458379579414) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 86321931657349) (lf 3473761) (lf 86321931657349) (lf 86321931657349)) (node (lf 102266796671122) (lf 7379481348182792060968) (lf 102266796671122) (lf 102266796671122)) (node (lf 120410953392339) (lf 15973228654) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144046262788374702) (lf 7748515307749944885286) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 33537051025429) (lf 927848736091652124) (lf 33537051025429) (lf 33537051025429)) (node (lf 16845873339) (lf 9150539922645040398388) (lf 16845873339) (lf 16845873339)) (node (lf 14564384981) (lf 135249326424076) (lf 14564384981) (lf 14564384981)) (node (lf 1144050661371822294) (lf 135255903092846) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1026919682631049348) (lf 9372080975723843518480) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1564861) (lf 9372026971011221946454) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 7453232284685629177876) (lf 6376087583) (lf 6376087583)) (lf 69827243729007))))) (node (node (node (node (node (lf 1204357) (lf 140204578889919) (lf 1204357) (lf 1204357)) (node (lf 100067236446375) (lf 7822122132363240767512) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548473) (lf 9298276025712291807322) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 9076545763175022510100) (lf 14967070935) (lf 14967070935))) (node (node (lf 6346382602072256233604) (lf 3408169) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 7896125283639350624284) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493409292) (lf 1318934) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136904835670185) (lf 9224110711864247484442) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136316053) (lf 3195235) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 9371765736944066543656) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 17248993398) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161132323012656) (lf 115459861659686) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 85837127663781805736280084) (lf 878304192522305566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16845889723) (lf 9371783759039157452854) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 81373390077966) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 8781596046065551425610) (lf 2039929) (lf 2039929)))) (node (node (node (lf 188431) (lf 2105585) (lf 188431) (lf 188431)) (node (lf 12416524455) (lf 9372080980121890029592) (lf 12416524455) (lf 12416524455)) (node (lf 178125984563269) (lf 882794047046451212) (lf 178125984563269) (lf 178125984563269)) (node (lf 1056857) (lf 137448886583316) (lf 1056857) (lf 1056857))) (node (node (lf 96217938927759) (lf 3424565) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218744414351) (lf 9372080982320913285148) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 882795697723179044) (lf 1695823) (lf 1695823)) (node (lf 1925323) (lf 115459056353306) (lf 1925323) (lf 1925323))) (node (node (lf 5838725143) (lf 3457393) (lf 5838725143) (lf 5838725143)) (node (lf 134702591025317) (lf 9372062974519473537064) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 1157559260625666158) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056435) (lf 115460130095146) (lf 2056435) (lf 2056435))) (node (node (lf 52228882915351) (lf 963882483530252364) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389107757) (lf 8855364999165921312826) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 91268994875406) (lf 138003542139091) (lf 138003542139091)) (lf 9445854497302812360888))) (node (node (node (lf 10403029131) (lf 3440913) (lf 10403029131) (lf 10403029131)) (node (lf 96218878664843) (lf 9371657643955939688476) (lf 96218878664843) (lf 96218878664843)) (node (lf 1477237858288402505) (lf 1157516373229092878) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 1712289) (lf 11140382742) (lf 1712289) (lf 1712289))) (node (node (lf 9731956877) (lf 3424585) (lf 9731956877) (lf 9731956877)) (node (lf 3288719377) (lf 9371765731446508404766) (lf 3288719377) (lf 3288719377)) (node (lf 1071978770998050958) (lf 945847192018108454) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980517069) (lf 8781397866791225835556) (lf 16980517069) (lf 16980517069))) (node (node (lf 50029859676187) (lf 3506553) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515577) (lf 7600869301964008489006) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 765688905285681164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641074869) (lf 130855037943876) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 999903581619609742) (lf 6862891436130552741904) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341883) (lf 9371873840927309676616) (lf 8523341883) (lf 8523341883)) (node (lf 9224362949183415074970) (lf 115458251046926) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 140204713140411))) (node (node (node (lf 1207006484530069517) (lf 3293467) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 97318390292621) (lf 6863008536317934354460) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416455883) (lf 1157509776561881108) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876133) (lf 15570108438) (lf 1876133) (lf 1876133))) (node (node (lf 46732801155093) (lf 3277139) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686377) (lf 8043735266125826129950) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 1157552660737228868) (lf 16174948557) (lf 16174948557)) (node (lf 62129856700463) (lf 135250937036836) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 120407194820747) (lf 3383707) (lf 120407194820747) (lf 120407194820747)) (node (lf 12416524441) (lf 9150666020136072118318) (lf 12416524441) (lf 12416524441)) (node (lf 135254830145746) (lf 93467883945996) (lf 135254830145746) (lf 135254830145746)) (node (lf 1684412239320891446) (lf 137452510462026) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 99517413531813) (lf 7822230214356251344912) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 9372026966613175435342) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 1098959680723664916) (lf 14832853149) (lf 14832853149)) (lf 14020102025499227619420)))) (node (node (node (node (lf 1597587) (lf 9445881521099734106302) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 6862900447727854010392) (lf 1384489) (lf 1384489)) (node (lf 1515697) (lf 9372081028500401651824) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 7748398204264028389396) (lf 14967038159) (lf 14967038159))) (node (node (lf 7527046286980775231620) (lf 3162411) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049810471) (lf 9371873816738053865500) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793849541) (lf 141302814277654) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117020815994978472) (lf 7453232287984164061210) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 6641530511650192507012) (lf 3342691) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363716799950966136852) (lf 7600959370658021179432) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1744981) (lf 1157552661139882058) (lf 1744981) (lf 1744981)) (node (lf 16175194289) (lf 135251071254566) (lf 16175194289) (lf 16175194289))) (node (node (lf 103914386186381) (lf 981891932425502760) (lf 103914386186381) (lf 103914386186381)) (node (lf 16845856939) (lf 7896161326730020814902) (lf 16845856939) (lf 16845856939)) (node (lf 16711884953) (lf 9529638926) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445950812216) (lf 9003083080138081812562) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 13490069637) (lf 3416479) (lf 13490069637) (lf 13490069637)) (node (lf 128104984289445) (lf 6641539521041959993372) (lf 128104984289445) (lf 128104984289445)) (node (lf 125907840344261) (lf 1157552656979132428) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827033) (lf 8781596016378737475604) (lf 1827033) (lf 1827033))) (node (node (lf 113811198828687) (lf 3408193) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384971407) (lf 7527046288075924013086) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405666967755) (lf 909817295487451172) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 135250265948186) (lf 16040943787) (lf 16040943787))) (node (node (lf 48929945346069) (lf 3178869) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424645268) (lf 9371729710346070769708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 6051171644292049518604) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867061) (lf 135251339690026) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 34636696838159) (lf 981901280086278228) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107357) (lf 8043744288718243676218) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 9002758783581515202574) (lf 122610245066955) (lf 122610245066955)) (lf 2056315))) (node (node (node (lf 11476787339) (lf 3178773) (lf 11476787339) (lf 11476787339)) (node (lf 129205167022219) (lf 6862963500321660567580) (lf 129205167022219) (lf 129205167022219)) (node (lf 14564270277) (lf 1157532865903755278) (lf 14564270277) (lf 14564270277)) (node (lf 1990885) (lf 1125991174495322134) (lf 1990885) (lf 1990885))) (node (node (lf 11879456909) (lf 3195211) (lf 11879456909) (lf 11879456909)) (node (lf 7583703085) (lf 7822257243650597011486) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 1157532867782803498) (lf 5436465169) (lf 5436465169)) (node (lf 16980418733) (lf 7748398213060121411620) (lf 16980418733) (lf 16980418733))) (node (node (lf 1270064574955225115) (lf 3244411) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 3825639449) (lf 8043618181331607306286) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587159) (lf 1125976880844029964) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298276040563618513108) (lf 7748542345840383574084) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 270361) (lf 8043483056850111528976) (lf 270361) (lf 270361)) (node (lf 4228243487) (lf 9372062992111659581512) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 135249460641806) (lf 6241869901) (lf 6241869901)) (lf 140204578660539))) (node (node (node (lf 112709673787531) (lf 3440925) (lf 112709673787531) (lf 112709673787531)) (node (lf 11611234469) (lf 9371765730346996776988) (lf 11611234469) (lf 11611234469)) (node (lf 8043708269824413548682) (lf 1157536164841340948) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 16778215446) (lf 1908841) (lf 1908841))) (node (node (lf 1243039680132513813) (lf 3424597) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16308953269) (lf 8855419026968287068190) (lf 16308953269) (lf 16308953269)) (node (lf 16174948497) (lf 13557309514) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735759) (lf 8781596025174830497828) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8043492070650799079562) (lf 954870333587488792) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 67624059232283) (lf 9372080992216517935150) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 8781532961585907662860) (lf 5973401625) (lf 5973401625)) (node (lf 136905775538359) (lf 135254024044626) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125906229469349) (lf 7600977371862391160848) (lf 125906229469349) (lf 125906229469349)) (node (lf 516145) (lf 9298122900026426048596) (lf 516145) (lf 516145)) (node (lf 16980353229) (lf 7231862348601457147924) (lf 16980353229) (lf 16980353229)) (lf 14020102025498824769596)))) (node (node (node (node (lf 1351813) (lf 2105473) (lf 1351813) (lf 1351813)) (node (lf 10920940896786848227366) (lf 7822194189957278826520) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 2105521) (lf 141302814277665) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 9224137730163476873236) (lf 14966972575) (lf 14966972575))) (node (node (lf 3154255887) (lf 3309867) (lf 3154255887) (lf 3154255887)) (node (lf 61026049777679) (lf 8043744272225569259548) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793849485) (lf 1157516374034399258) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255299691) (lf 9224119719063502241818) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822230220957683957892) (lf 3211631) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16443187381) (lf 8855364989270316662824) (lf 16443187381) (lf 16443187381)) (node (lf 48933972254741) (lf 1157562556744679498) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 9224281855247157641254) (lf 16577896691) (lf 16577896691))) (node (node (lf 6936696433977169445004) (lf 963877534318641198) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094124085) (lf 9371927874227233570870) (lf 4094124085) (lf 4094124085)) (node (lf 52232909840411) (lf 1125977980355657742) (lf 52232909840411) (lf 52232909840411)) (lf 136905775554777))) (node (node (node (lf 13490266257) (lf 3547567) (lf 13490266257) (lf 13490266257)) (node (lf 8560118009301034123428) (lf 7526983236581629083676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412670172896167502018) (lf 1157562552583929868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810649) (lf 882790193923571734) (lf 1810649) (lf 1810649))) (node (node (lf 927837191354318991) (lf 3522881) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 131404458745999) (lf 8043564129339985739806) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439694991) (lf 1157562554194542628) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175161549) (lf 8781596019677272358938) (lf 16175161549) (lf 16175161549))) (node (node (lf 10330573028833030774806) (lf 3211639) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416639143) (lf 8043618180232095678508) (lf 12416639143) (lf 12416639143)) (node (lf 134704738771093) (lf 7748272099076415275020) (lf 134704738771093) (lf 134704738771093)) (node (lf 1675407239156768820) (lf 9224281857446180896810) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 86441664369572614550765582) (lf 1135024766928781398) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980091061) (lf 9371927876426256826426) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 7453250295785603809294) (lf 138003407855819) (lf 138003407855819)) (lf 68727732002907))) (node (node (node (lf 13624500363) (lf 3408153) (lf 13624500363) (lf 13624500363)) (node (lf 1053944578930204810) (lf 9150359765465805717532) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1044953874766045380) (lf 945844441963970574) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1990851) (lf 1098971775351734294) (lf 1990851) (lf 1990851))) (node (node (lf 1220755) (lf 3342667) (lf 1220755) (lf 1220755)) (node (lf 11879702701) (lf 9150422816960100646942) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 1157552658992398378) (lf 7583965257) (lf 7583965257)) (node (lf 1135039063198040236) (lf 8560172045895129923620) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 87421711769739) (lf 3375485) (lf 87421711769739) (lf 87421711769739)) (node (lf 8120639513) (lf 9371846805035894243374) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 90169349013516) (lf 65427317907479) (lf 65427317907479)) (node (lf 9298262528114529304756) (lf 9224317900536851087428) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1319065) (lf 8043492064049366286352) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 9371927886321861476428) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 8560235084195285319694) (lf 8389369941) (lf 8389369941)) (lf 9372081034555501134010))) (node (node (node (lf 112709673787525) (lf 3490079) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 7822257242551085383708) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1157560354097512468) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 1126010965704917014) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516339626131) (lf 3375457) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308986039) (lf 9372026940224896368670) (lf 16308986039) (lf 16308986039)) (node (lf 185823237144659) (lf 17248698450) (lf 185823237144659) (lf 185823237144659)) (node (lf 140203773485231) (lf 7748398214159633039398) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8043618172539877081226) (lf 878301993364799516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 67623924883483) (lf 9371864822732938641460) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901705) (lf 127552744914956) (lf 8120901705) (lf 8120901705)) (node (lf 140204310421719) (lf 135255500439656) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1026919682631073957) (lf 8043744265628499492880) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1056825) (lf 9372062998708729348180) (lf 1056825) (lf 1056825)) (node (lf 6376087639) (lf 6272640663966070390804) (lf 6376087639) (lf 6376087639)) (lf 16980598973)))) (node (node (node (node (lf 13221601413) (lf 1056881) (lf 13221601413) (lf 13221601413)) (node (lf 11342766245) (lf 9371873814539030609944) (lf 11342766245) (lf 11342766245)) (node (lf 1663171) (lf 725157614727577612) (lf 1663171) (lf 1663171)) (node (lf 778321) (lf 127553281785876) (lf 778321) (lf 778321))) (node (node (lf 3154370575) (lf 3506477) (lf 3154370575) (lf 3154370575)) (node (lf 131403519221931) (lf 9298140883638609985564) (lf 131403519221931) (lf 131403519221931)) (node (lf 14832738501) (lf 1157552657918656538) (lf 14832738501) (lf 14832738501)) (node (lf 8255266859) (lf 7453367395972985421850) (lf 8255266859) (lf 8255266859))) (node (node (lf 47830836387863) (lf 3309935) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148056213) (lf 9150539916047970631720) (lf 12148056213) (lf 12148056213)) (node (lf 102762974726248130400632852) (lf 1157555961688080488) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846348531) (lf 9003083055948826001446) (lf 16846348531) (lf 16846348531))) (node (node (lf 8117414157133615890572) (lf 1144021519950659638) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094074925) (lf 8043681238323460374586) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694811) (lf 90169483231246) (lf 67626072694811) (lf 67626072694811)) (lf 136905641238713))) (node (node (node (lf 109962438246532) (lf 3293453) (lf 109962438246532) (lf 109962438246532)) (node (lf 1342130966160048171) (lf 8043492070646436053020) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8412670172895966150788) (lf 725164211931660302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1777873) (lf 765702099425329174) (lf 1777873) (lf 1777873))) (node (node (lf 10035389081661512728588) (lf 3260741) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8781505959783715651726) (lf 8043591150937750011934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 999913480378728590) (lf 11141390374) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 15772262573) (lf 7231871364596804927524) (lf 15772262573) (lf 15772262573))) (node (node (lf 14564139161) (lf 3408249) (lf 14564139161) (lf 14564139161)) (node (lf 16577454263) (lf 9371873825534146887724) (lf 16577454263) (lf 16577454263)) (node (lf 9003002018649834406084) (lf 7231790286609372577804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706483601589) (lf 9224471008630530801706) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 855771900802187406) (lf 1144050657881211000) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9298010295745849426076) (lf 9372062984415078187066) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9224371956933029675210) (lf 9076563774274997141518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 13946306041455445885018))) (node (node (node (lf 42334217707533) (lf 3522841) (lf 42334217707533) (lf 42334217707533)) (node (lf 90671650296583557193433100) (lf 7822203199355556839452) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12175328519692063703115) (lf 1157559254183215118) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 15638241477) (lf 1098986069003108374) (lf 15638241477) (lf 15638241477))) (node (node (lf 1728659) (lf 3539277) (lf 1728659) (lf 1728659)) (node (lf 11879686313) (lf 8043699237328807100446) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 13154656324) (lf 14027448521) (lf 14027448521)) (node (lf 1135039062795190444) (lf 115459727441956) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 102814874558603) (lf 3473789) (lf 102814874558603) (lf 102814874558603)) (node (lf 16711622839) (lf 8855364992568851546158) (lf 16711622839) (lf 16711622839)) (node (lf 122060287959250) (lf 7453232280287582666764) (lf 122060287959250) (lf 122060287959250)) (node (lf 66528440148023) (lf 127556905664586) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1315079681447624741) (lf 7600833256674315042832) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12819292319) (lf 8855419053356566134862) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 9224470993237368012814) (lf 8389369885) (lf 8389369885)) (lf 9372076526007534436538))) (node (node (node (lf 95118293049477) (lf 3309861) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684992677) (lf 9297996768450533867548) (lf 12684992677) (lf 12684992677)) (node (lf 44535388872717) (lf 91270269943830) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 1126030756914511894) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 99516339658901) (lf 3490145) (lf 99516339658901) (lf 99516339658901)) (node (lf 133053390700724) (lf 7600842277067709333544) (lf 133053390700724) (lf 133053390700724)) (node (lf 118211795902611) (lf 17248927854) (lf 118211795902611) (lf 118211795902611)) (node (lf 1080995317913600174) (lf 9002893904764476096550) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 51129237069845) (lf 963877533110681628) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001394393259) (lf 9372026952319524274228) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384969) (lf 137448349712396) (lf 14564384969) (lf 14564384969)) (node (lf 1144050661371822262) (lf 137454926381166) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1368103) (lf 5829873772398985314328) (lf 1368103) (lf 1368103)) (node (lf 1564857) (lf 9372062999808240975958) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 7748380189865518874644) (lf 8523604055) (lf 8523604055)) (lf 69826975227999))))) (node (node (node (node (node (lf 1597573) (lf 140204578824415) (lf 1597573) (lf 1597573)) (node (lf 11678318759) (lf 7895909108658213191704) (lf 11678318759) (lf 11678318759)) (node (lf 1548465) (lf 9372063002007264231514) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 7231889370199221420052) (lf 14967070927) (lf 14967070927))) (node (node (lf 7526974222789667537028) (lf 3424553) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941189349391) (lf 8043699236229295472668) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082885) (lf 1056790) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621449416) (lf 6272640667264605274138) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 99516339626117) (lf 3228003) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 8043618178033072422952) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 16778535034) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279995991730552880) (lf 127554489745446) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 85837127663781805736280076) (lf 963877533244899358) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001528610987) (lf 9371846809433940754486) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 9224038647673139658766) (lf 14564368537) (lf 14564368537)) (node (lf 66528440393833) (lf 9224317903835385970762) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 319503) (lf 3187075) (lf 319503) (lf 319503)) (node (lf 128105521160359) (lf 6198817663272125448220) (lf 128105521160359) (lf 128105521160359)) (node (lf 178126521434181) (lf 10805673996) (lf 178126521434181) (lf 178126521434181)) (node (lf 1056849) (lf 8781559987581718446100) (lf 1056849) (lf 1056849))) (node (node (lf 113810124972175) (lf 3359031) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384971431) (lf 6862945487022662680606) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232104534031) (lf 1157532867380150308) (lf 52232104534031) (lf 52232104534031)) (node (lf 1925291) (lf 127553684439066) (lf 1925291) (lf 1925291))) (node (node (lf 47832447049751) (lf 3482023) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 9372080988917983051816) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330785989) (lf 1126030759531855982) (lf 121510330785989) (lf 121510330785989)) (node (lf 1990867) (lf 127554758180906) (lf 1990867) (lf 1990867))) (node (node (lf 34636696870927) (lf 1144026468625399884) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107741) (lf 9371873833230728282170) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 7453232281387094294542) (lf 121510733439131) (lf 121510733439131)) (lf 9445854497302812229816))) (node (node (node (lf 11476770955) (lf 3457297) (lf 11476770955) (lf 11476770955)) (node (lf 102815948431499) (lf 6862945485923151052828) (lf 102815948431499) (lf 102815948431499)) (node (lf 12101532535098593321028) (lf 765700456868823054) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 9445732885817342951584) (lf 909818389160312854) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 97316511015053) (lf 3457353) (lf 97316511015053) (lf 97316511015053)) (node (lf 7583703087) (lf 7379535385880762466334) (lf 7583703087) (lf 7583703087)) (node (lf 5436465229) (lf 1157552658723962918) (lf 5436465229) (lf 5436465229)) (node (lf 16980517037) (lf 7231889378995314442276) (lf 16980517037) (lf 16980517037))) (node (node (lf 50031738724379) (lf 3539321) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825655833) (lf 9371756733043346669614) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 9395421196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664461525) (lf 134153572876356) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1318945) (lf 7600761199080276983824) (lf 1318945) (lf 1318945)) (node (lf 4228309039) (lf 8855392028460266979400) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956382669815962) (lf 127552879132686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139105067163867))) (node (node (node (lf 1207006484530167821) (lf 3326235) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879686315) (lf 7822239228152575868956) (lf 11879686315) (lf 11879686315)) (node (lf 113813212455051) (lf 1157532866306408468) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443547845) (lf 15972810774) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801187861) (lf 3293523) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686353) (lf 9371900839435329765406) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 1157559257807093828) (lf 14027432081) (lf 14027432081)) (node (lf 69826438094895) (lf 137449960325156) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120409073901723) (lf 3539327) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 9298239972726016966702) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 7748398199865981878284) (lf 5973401685) (lf 5973401685)) (node (lf 1684415537855774774) (lf 127557442535506) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 95119098552453) (lf 9371756716550672252944) (lf 95119098552453) (lf 95119098552453)) (node (lf 9371806279240076607646) (lf 9372062995410194464846) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832804045) (lf 84672327663636) (lf 14832804045) (lf 14832804045)) (lf 14020102025499227619388)))) (node (node (node (node (lf 106662426919044) (lf 9445881521099733975230) (lf 106662426919044) (lf 106662426919044)) (node (lf 57727112241189) (lf 8043492068447412797464) (lf 57727112241189) (lf 57727112241189)) (node (lf 1515681) (lf 9372081032898448162936) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 8560054943508725055508) (lf 17114587351) (lf 17114587351))) (node (node (lf 7527046286980976582788) (lf 3195179) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 34637770743823) (lf 7896161312436369653788) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758980293) (lf 141303619682326) (lf 13758980293) (lf 13758980293)) (node (lf 1117024664621220008) (lf 7748380193164053757978) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7822122132367603810436) (lf 3178857) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593222676) (lf 7822320299542938452008) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158341) (lf 1157559258209747018) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507191877809) (lf 137450094542886) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 121506572230797) (lf 918841538044854318) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845856923) (lf 9150539923744552026166) (lf 16845856923) (lf 16845856923)) (node (lf 9150562459341049888920) (lf 945833992576483342) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 113643749955258445145505848) (lf 9224444009022999085138) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 13490266245) (lf 3449251) (lf 13490266245) (lf 13490266245)) (node (lf 12416524453) (lf 6715326497336932417564) (lf 12416524453) (lf 12416524453)) (node (lf 112713432342661) (lf 1098966829160628236) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827025) (lf 9224317874148572020756) (lf 1827025) (lf 1827025))) (node (node (lf 783713206245908618) (lf 3440961) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105015105872015) (lf 8043555122140730982430) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 1157536165915082788) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250187) (lf 137449289236506) (lf 16846250187) (lf 16846250187))) (node (node (lf 10330428900450345598996) (lf 3277173) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1499191) (lf 7822230229749414133804) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 6272532573176966791180) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528305913909) (lf 137450362978346) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 52228882882575) (lf 1117009268907638868) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091067) (lf 8855419042361449857082) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356819) (lf 9224119712466432475150) (lf 138003676356819) (lf 138003676356819)) (lf 69827377979499))) (node (node (node (lf 13624270987) (lf 3277077) (lf 13624270987) (lf 13624270987)) (node (lf 837765199746654346) (lf 7822194192156302082076) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15638012101) (lf 10805690382) (lf 15638012101) (lf 15638012101)) (node (lf 1876163) (lf 11408850966) (lf 1876163) (lf 1876163))) (node (node (lf 14026940557) (lf 3244363) (lf 14026940557) (lf 14026940557)) (node (lf 3288670225) (lf 7896044219945569435678) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 11409825834) (lf 5436448841) (lf 5436448841)) (node (lf 15369609389) (lf 8781415881189735350308) (lf 15369609389) (lf 15369609389))) (node (node (lf 1270064576834273307) (lf 3277179) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8120639541) (lf 7600959373956556062766) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907539) (lf 84671790792716) (lf 65427317907539) (lf 65427317907539)) (node (lf 9298276040563618513076) (lf 8781560013969997512772) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 270353) (lf 9150287701274697891856) (lf 270353) (lf 270353)) (node (lf 8523341871) (lf 9372081006510169096264) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 137448483930126) (lf 8389369947) (lf 8389369947)) (lf 138005018534075))) (node (node (node (lf 95118293049483) (lf 3473693) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915460059277) (lf 7379535384781250838556) (lf 103915460059277) (lf 103915460059277)) (node (lf 8634004080183119200394) (lf 1157540562887917588) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642313) (lf 945866977925742614) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 86321931657363) (lf 3539285) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550840467) (lf 9150566932148176764958) (lf 12550840467) (lf 12550840467)) (node (lf 1728595) (lf 13557047370) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 9224317882944665042980) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043618172539944263826) (lf 963877532842246168) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 34638576050203) (lf 7822239241346715402292) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 9002893890470824935436) (lf 5973385289) (lf 5973385289)) (node (lf 140204444672215) (lf 137453047332946) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517413499013) (lf 7822338300747308433424) (lf 99517413499013) (lf 99517413499013)) (node (lf 499769) (lf 9371909876321398472788) (lf 499769) (lf 499769)) (node (lf 14832738461) (lf 90169885884436) (lf 14832738461) (lf 14832738461)) (lf 16980599029)))) (node (node (node (node (lf 1613957) (lf 1056895) (lf 1613957) (lf 1613957)) (node (lf 10920940896786848227364) (lf 9371765728147973521432) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 2105505) (lf 141303619682337) (lf 2105505) (lf 2105505)) (node (lf 17114587295) (lf 107762072190996) (lf 17114587295) (lf 17114587295))) (node (node (lf 25840603766799) (lf 3326251) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 9150548916650155622428) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980237) (lf 1157518573057687578) (lf 13758980237) (lf 13758980237)) (node (lf 7449960523) (lf 93468823470106) (lf 7449960523) (lf 7449960523))) (node (node (lf 7822230220957885309060) (lf 3244399) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685058213) (lf 9150512894450206359592) (lf 12685058213) (lf 12685058213)) (node (lf 64327672045589) (lf 1157552661676752978) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 8781596026274342125606) (lf 16846332147) (lf 16846332147))) (node (node (lf 8117288054694580748428) (lf 1116999921649516590) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094124077) (lf 9372026953419035902006) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195803) (lf 84671925010446) (lf 67626341195803) (lf 67626341195803)) (lf 136905775456441))) (node (node (node (lf 13490266265) (lf 3383707) (lf 13490266265) (lf 13490266265)) (node (lf 1400875) (lf 7600770212876601507868) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 725160913396727822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810641) (lf 10334978070) (lf 1810641) (lf 1810641))) (node (node (lf 927837191354310794) (lf 3547567) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7010555477762724118670) (lf 9371729702649489375262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532717199) (lf 765703206922960934) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175161517) (lf 8781695098869074690074) (lf 16175161517) (lf 16175161517))) (node (node (lf 10330573028833030774804) (lf 3252619) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16577405111) (lf 7600977387255553949740) (lf 16577405111) (lf 16577405111)) (node (lf 134705007206597) (lf 8559928838321111941132) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675405039931916340) (lf 8781596028473365381162) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 105014032031887) (lf 1144031966183538774) (lf 105014032031887) (lf 105014032031887)) (node (lf 12684992669) (lf 9298239979323086733370) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 8560054940210190172174) (lf 120410684874907) (lf 120410684874907)) (lf 68727732002875))) (node (node (node (lf 1155085) (lf 3424537) (lf 1155085) (lf 1155085)) (node (lf 1053944579064422538) (lf 9297933718055750565916) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1663051) (lf 1157552657113350158) (lf 1663051) (lf 1663051)) (node (lf 133056612303042) (lf 13153894422) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 14161191059) (lf 3391821) (lf 14161191059) (lf 14161191059)) (node (lf 11879702697) (lf 9297996769550045495326) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 1098971778372239402) (lf 5436416017) (lf 5436416017)) (node (lf 1080992568731861164) (lf 9002893903664964468772) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 102815008792731) (lf 3391869) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 8855355985369596788782) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 6272640659568023879692) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040562678857908) (lf 9224416979728653418564) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1319057) (lf 9371657637358869921808) (lf 1319057) (lf 1319057)) (node (lf 12819325087) (lf 9372026965513663807564) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 8781596013080202592270) (lf 6241820701) (lf 6241820701)) (lf 9372081034555501002938))) (node (node (node (lf 95118293082253) (lf 3178789) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686309) (lf 8043618171436002656284) (lf 11879686309) (lf 11879686309)) (node (lf 44535388921925) (lf 1125988427461771284) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361844068098088) (lf 1098993765584617494) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 117108525670547) (lf 3408225) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308953235) (lf 9372062969021915398174) (lf 16308953235) (lf 16308953235)) (node (lf 185823505580115) (lf 15570575464) (lf 185823505580115) (lf 185823505580115)) (node (lf 140203773255855) (lf 9224137740059081523238) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1286173) (lf 878304192388087836) (lf 1286173) (lf 1286173)) (node (lf 12685107371) (lf 7896161325630509187124) (lf 12685107371) (lf 12685107371)) (node (lf 5973286937) (lf 130851279847436) (lf 5973286937) (lf 5973286937)) (node (lf 135805995245751) (lf 137454523727976) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1026915284316102788) (lf 9372026932528314974224) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1056817) (lf 9372081013107238862932) (lf 1056817) (lf 1056817)) (node (lf 6376087631) (lf 7231871355800711905300) (lf 6376087631) (lf 6376087631)) (lf 9445872513900345000124)))) (node (node (node (node (lf 11074183301) (lf 2105599) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 8043744270026546003992) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728707) (lf 1157503178955145228) (lf 1728707) (lf 1728707)) (node (lf 761945) (lf 130851816718356) (lf 761945) (lf 761945))) (node (node (lf 43433863667727) (lf 3522861) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 9371927859933582409756) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758931085) (lf 1157559254988521498) (lf 13758931085) (lf 13758931085)) (node (lf 7181262891) (lf 7748515301152875118618) (lf 7181262891) (lf 7181262891))) (node (node (lf 5838675991) (lf 3375473) (lf 5838675991) (lf 5838675991)) (node (lf 16443154597) (lf 9298140890235679752232) (lf 16443154597) (lf 16443154597)) (node (lf 102762974726248130400518164) (lf 1157559260223012968) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 9224480013630762303526) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302559) (lf 981891933633462330) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 8043699252721969889338) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 7453223274187839537166) (lf 67626072629275) (lf 67626072629275)) (lf 136905641107641))) (node (node (node (lf 109962438312068) (lf 3326221) (lf 109962438312068) (lf 109962438312068)) (node (lf 1342130966965354539) (lf 8855148809891132719132) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1646665) (lf 1157509776159227918) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 11006148630) (lf 2105561) (lf 2105561))) (node (node (lf 82209907429036952849072140) (lf 3293509) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8781505959783715618958) (lf 9371756724247253647390) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074416656526) (lf 11141128230) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980517093) (lf 91270471270436) (lf 16980517093) (lf 16980517093))) (node (node (lf 972878685320454292) (lf 3424633) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16577388711) (lf 9372026947921477763116) (lf 16577388711) (lf 16577388711)) (node (lf 8117540287063797563540) (lf 81373255860236) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028053) (lf 111063828348996) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 999887088878043278) (lf 1144052856904466556) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 4228341815) (lf 9371864833728054919240) (lf 4228341815) (lf 4228341815)) (node (lf 8191345281055680184474) (lf 9224137726864941989902) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 13946297033705294348346))) (node (node (node (lf 42334217805837) (lf 3162395) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068316686594672508940) (lf 8043564128240474112028) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1486246156383649867) (lf 1125988427059118094) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15638241445) (lf 1126007667169984534) (lf 15638241445) (lf 15638241445))) (node (node (lf 1220629) (lf 3162451) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 9371864810638310735902) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 17248583748) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 127554355527716) (lf 1957999) (lf 1957999))) (node (node (lf 120407060603019) (lf 3506557) (lf 120407060603019) (lf 120407060603019)) (node (lf 12416622761) (lf 9150512897748741242926) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101266) (lf 7748380185467472363532) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69826975031351) (lf 130855440597066) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 160531650773029) (lf 7822194185559232315408) (lf 160531650773029) (lf 160531650773029)) (node (lf 17114325175) (lf 9371927887421373104206) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 882786895388655636) (lf 14832853205) (lf 14832853205)) (lf 2072701))) (node (node (node (lf 112710479093893) (lf 3326245) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611185293) (lf 9371783744745506291740) (lf 11611185293) (lf 11611185293)) (node (lf 51132458639373) (lf 141298384551958) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803273) (lf 90170288537626) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (node (lf 133053122248850) (lf 8855220874082240544808) (lf 133053122248850) (lf 133053122248850)) (node (lf 120410819158163) (lf 16375881844) (lf 120410819158163) (lf 120410819158163)) (node (lf 1144046262788145326) (lf 9076680881059448520742) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 33537051025421) (lf 981891931620196380) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001394393243) (lf 9372062981116543303732) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 8560235083095773691916) (lf 16711885015) (lf 16711885015)) (node (lf 1117028513516011702) (lf 135256305746036) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 3154452519) (lf 6346382606463792283672) (lf 3154452519) (lf 3154452519)) (node (lf 1564849) (lf 9372081014206750490710) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 8560036929110215540756) (lf 6376054815) (lf 6376054815)) (lf 115457138711704186634616894))))) (node (node (node (node (node (lf 1204363) (lf 140204578824383) (lf 1204363) (lf 1204363)) (node (lf 12215189671) (lf 8043483061248158040088) (lf 12215189671) (lf 12215189671)) (node (lf 1548449) (lf 9372081016405773746266) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 93468420816916) (lf 17114587355) (lf 17114587355))) (node (node (lf 7527046280383705464964) (lf 3506473) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060971) (lf 9371864809538799108124) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027432139) (lf 2105366) (lf 14027432139) (lf 14027432139)) (node (lf 1117024664621449384) (lf 7231871359099246788634) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 117110136348821) (lf 3260771) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538661720085) (lf 9297996775047603634216) (lf 33538661720085) (lf 33538661720085)) (node (lf 8929206032956583854226) (lf 17249026170) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577380161131920359472) (lf 130853024677926) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 85837127663781805736230924) (lf 981891931754414110) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001528610971) (lf 9371864823832450269238) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885001) (lf 738668406630432782) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393817) (lf 9224444004624952574026) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 319511) (lf 3252619) (lf 319511) (lf 319511)) (node (lf 15637749927) (lf 6346391615862070296604) (lf 15637749927) (lf 15637749927)) (node (lf 178126521466949) (lf 17248124940) (lf 178126521466949) (lf 178126521466949)) (node (lf 106390194915959185433296928) (lf 9002920916466635718676) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113811198713999) (lf 3350935) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105904783) (lf 8043537107742221467678) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028197556239) (lf 11007172644) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846282987) (lf 130852219371546) (lf 16846282987) (lf 16846282987))) (node (node (lf 5838921751) (lf 3506545) (lf 5838921751) (lf 5838921751)) (node (lf 103915996881045) (lf 7600842279266732589100) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 1157562559563251828) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 130853293113386) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915343) (lf 963883583041880142) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107381) (lf 7896161328929044070458) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 7748380186566983991310) (lf 138003542139083) (lf 138003542139083)) (lf 9445854497302006923448))) (node (node (node (lf 13624254603) (lf 3490065) (lf 13624254603) (lf 13624254603)) (node (lf 102816082649227) (lf 8043537106642709839900) (lf 102816082649227) (lf 102816082649227)) (node (lf 14027399365) (lf 1157518572252381198) (lf 14027399365) (lf 14027399365)) (node (lf 2900074) (lf 945847186716147734) (lf 2900074) (lf 2900074))) (node (node (lf 11879456911) (lf 3490121) (lf 11879456911) (lf 11879456911)) (node (lf 3288703017) (lf 7527109338470707314718) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 1157559255793827878) (lf 5436465225) (lf 5436465225)) (node (lf 16174915757) (lf 93469494558756) (lf 16174915757) (lf 16174915757))) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639543) (lf 9371765740242601426990) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 945832893064855564) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 135253084520516) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 270367) (lf 7822122127965194256400) (lf 270367) (lf 270367)) (node (lf 4228309023) (lf 9150539933640156676168) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 130851414065166) (lf 1810525) (lf 1810525)) (lf 139105067032763))) (node (node (node (lf 86321394720907) (lf 3375389) (lf 86321394720907) (lf 86321394720907)) (node (lf 103915460059301) (lf 7896026204447548293148) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410282221707) (lf 10805739540) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443547813) (lf 16375513110) (lf 16443547813) (lf 16443547813))) (node (node (lf 1243022086335823893) (lf 3342675) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12550856885) (lf 8043744273325080887326) (lf 12550856885) (lf 12550856885)) (node (lf 16174948553) (lf 1157562556342026308) (lf 16174948553) (lf 16174948553)) (node (lf 13503521126143666798638) (lf 7748542328248197529636) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 120409073868939) (lf 963877532305375248) (lf 120409073868939) (lf 120409073868939)) (node (lf 16711622809) (lf 9372026949020989390894) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 107761535320076) (lf 5973401673) (lf 5973401673)) (node (lf 140204444672243) (lf 130855977467986) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125905692598437) (lf 9371765723749927010320) (lf 125905692598437) (lf 125905692598437)) (node (lf 516157) (lf 9372081009808703979598) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 7748326146669990330388) (lf 16980353237) (lf 16980353237)) (lf 114852675792889672658288700)))) (node (node (node (node (lf 1155205) (lf 9445881521099197104318) (lf 1155205) (lf 1155205)) (node (lf 57727649128485) (lf 6641602569237720039448) (lf 57727649128485) (lf 57727649128485)) (node (lf 2105529) (lf 88520082333708) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 9002776801278559600660) (lf 14967038111) (lf 14967038111))) (node (node (lf 1171471) (lf 3244331) (lf 1171471) (lf 1171471)) (node (lf 61027123585067) (lf 8043735265026314502172) (lf 61027123585067) (lf 61027123585067)) (node (lf 112713566560397) (lf 141303753916438) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052578913616040) (lf 8560036932408750424090) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7822230220957885309074) (lf 3211625) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622757) (lf 9371846801737359360040) (lf 12416622757) (lf 12416622757)) (node (lf 46734814781461) (lf 1157560357721391178) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175145169) (lf 7748542329347709157414) (lf 16175145169) (lf 16175145169))) (node (node (lf 121508719730843) (lf 927848737299611694) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001260044443) (lf 9371900852629469298742) (lf 138001260044443) (lf 138001260044443)) (node (lf 1794139) (lf 1098956382188781582) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 9224444021117626990696) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 11342651537) (lf 3482023) (lf 11342651537) (lf 11342651537)) (node (lf 15637749925) (lf 6862900449926877265948) (lf 15637749925) (lf 15637749925)) (node (lf 117111478853765) (lf 1157559254048997388) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105567) (lf 9224443974938138624020) (lf 2105567) (lf 2105567))) (node (node (lf 927828394321764490) (lf 3473729) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 131404458746023) (lf 9371720695450234617886) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967695) (lf 1157552658589745188) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 9224281848650087874586) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330573015638421454868) (lf 3309941) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 65424633159703) (lf 9371756731943835041836) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 78074720927756) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 7748542331546732412970) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572614550798358) (lf 1135023667417153620) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685058221) (lf 9150566947541339553850) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 7231889366900686536718) (lf 122610245066907) (lf 122610245066907)) (lf 69827377979483))) (node (node (node (lf 11476885643) (lf 3293461) (lf 11476885643) (lf 11476885643)) (node (lf 1053944579064430763) (lf 7895981168451274506268) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15638077641) (lf 17248141326) (lf 15638077641) (lf 15638077641)) (node (lf 1990891) (lf 909820588183601174) (lf 1990891) (lf 1990891))) (node (node (lf 7674638256168252850316) (lf 3260747) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7583703081) (lf 8043618172535514284062) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 17248370730) (lf 7583965261) (lf 7583965261)) (node (lf 16980222125) (lf 9002776810074652622884) (lf 16980222125) (lf 16980222125))) (node (node (lf 1270064576834289691) (lf 3309947) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 3825541145) (lf 8855337970971087274030) (lf 3825541145) (lf 3825541145)) (node (lf 52232641470487) (lf 7748326142271943819276) (lf 52232641470487) (lf 52232641470487)) (node (lf 9298276040563618382004) (lf 9224281871739832057924) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1319071) (lf 6346391609265000529936) (lf 1319071) (lf 1319071)) (node (lf 8523341855) (lf 9371873843126332932172) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 8781559984283183562766) (lf 6241869853) (lf 6241869853)) (lf 138004481663163))) (node (node (node (lf 112710479093899) (lf 3490077) (lf 112710479093899) (lf 112710479093899)) (node (lf 12684992683) (lf 7527109337371195686940) (lf 12684992683) (lf 12684992683)) (node (lf 8634058123378647646346) (lf 1157552657516003348) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642281) (lf 1071967769371164694) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 99516071190675) (lf 3359067) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308936851) (lf 9298140884738121613342) (lf 16308936851) (lf 16308936851)) (node (lf 50033618231379) (lf 17248632906) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507191861423) (lf 7231889380094826070054) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 8043618172539944263818) (lf 878288799225069596) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 67624193450027) (lf 9371765743541136310324) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901717) (lf 111060070252556) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672183) (lf 130857453863016) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229502117) (lf 9371864802941729341456) (lf 125906229502117) (lf 125906229502117)) (node (lf 499761) (lf 9150666041026793046100) (lf 499761) (lf 499761)) (node (lf 16980353181) (lf 7453223277486374420500) (lf 16980353181) (lf 16980353181)) (lf 139105067245789)))) (node (node (node (node (lf 10000375941) (lf 1056893) (lf 10000375941) (lf 10000375941)) (node (lf 97318121824421) (lf 8043618169236979400728) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445588753034933305504) (lf 134151224172660) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778333) (lf 111060607123476) (lf 778333) (lf 778333))) (node (node (lf 43432789811215) (lf 3391789) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524510375) (lf 8855419025868775440412) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432133) (lf 10805788698) (lf 14027432133) (lf 14027432133)) (node (lf 7449960491) (lf 9224137733462011756570) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080579607) (lf 3260783) (lf 2080579607) (lf 2080579607)) (node (lf 12685058197) (lf 9371873823335123632168) (lf 12685058197) (lf 12685058197)) (node (lf 64327135043605) (lf 1157559258746617938) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 9002956955159259398182) (lf 16443662547) (lf 16443662547))) (node (node (lf 8117414157133615939732) (lf 1144021519413788718) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124061) (lf 9372062982216054931510) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 7748326143371455447054) (lf 67626072694859) (lf 67626072694859)) (lf 136905775325369))) (node (node (node (lf 92369178460292) (lf 3178765) (lf 92369178460292) (lf 92369178460292)) (node (lf 32438747504683) (lf 7822131141761518780444) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412634141899923931268) (lf 1157506477624295438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105565) (lf 945840589646282774) (lf 2105565) (lf 2105565))) (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 6862999530218191224862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131406606491791) (lf 1157518573862993958) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980467917) (lf 9224443978236673507354) (lf 16980467917) (lf 16980467917))) (node (node (lf 12416393365) (lf 3277175) (lf 12416393365) (lf 12416393365)) (node (lf 135802102669479) (lf 7822338316140471222316) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 9224011624975863758860) (lf 121510330671253) (lf 121510330671253)) (node (lf 1675407238955171892) (lf 9224317886243199926314) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 122606218076303) (lf 1135039060579942512) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091053) (lf 9372026955618059157562) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855771) (lf 8781415869095107444750) (lf 138003407855771) (lf 138003407855771)) (lf 68727731871803))) (node (node (node (lf 24740957921293) (lf 3473689) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 6862972507520915324956) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 1157555955648282638) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908965) (lf 909834881834975254) (lf 1908965) (lf 1908965))) (node (node (lf 1269907) (lf 3457357) (lf 1269907) (lf 1269907)) (node (lf 11879702673) (lf 9371783745845017919518) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 1157559256062263338) (lf 7583965201) (lf 7583965201)) (node (lf 1135039063197843628) (lf 9076680879959936892964) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639145) (lf 9371864819434403758126) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 7231871351402665394188) (lf 135804653068499) (lf 135804653068499)) (node (lf 2023543) (lf 9224444001326417690692) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 9371702673355143708688) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 9372062994310682837068) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 8781695092272004923406) (lf 8389369933) (lf 8389369933)) (lf 9372081034554964132026))) (node (node (node (lf 112710479126669) (lf 3227941) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686285) (lf 8855274910680699322396) (lf 11879686285) (lf 11879686285)) (node (lf 51132458688581) (lf 88521021014038) (lf 51132458688581) (lf 51132458688581)) (node (lf 1621357445551554600) (lf 1126015363751493654) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 117110136283283) (lf 3440993) (lf 117110136283283) (lf 117110136283283)) (node (lf 16308986003) (lf 9372080983420424912926) (lf 16308986003) (lf 16308986003)) (node (lf 185823505596499) (lf 17248878696) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144046262788374734) (lf 107763280150566) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 15944730714125) (lf 900827138327379996) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107355) (lf 8855392017465150701620) (lf 12685107355) (lf 12685107355)) (node (lf 8120901657) (lf 134149814779916) (lf 8120901657) (lf 8120901657)) (node (lf 140204310192311) (lf 134156391448686) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1026919682362613892) (lf 9372062961325334003728) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 96718788214909369626001440) (lf 9371927891819419615318) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 91269397528596) (lf 8523604059) (lf 8523604059)) (lf 2089087)))) (node (node (node (node (lf 13221666949) (lf 2105597) (lf 13221666949) (lf 13221666949)) (node (lf 11879653543) (lf 9372026936926361485336) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 1157516373094875148) (lf 1613893) (lf 1613893)) (node (lf 761937) (lf 134150351650836) (lf 761937) (lf 761937))) (node (node (lf 87420906365067) (lf 3359023) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221927) (lf 9372026939125384740892) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738445) (lf 1157560354500165658) (lf 14832738445) (lf 14832738445)) (node (lf 1958123) (lf 9224254827052323602458) (lf 1958123) (lf 1958123))) (node (node (lf 47832447000599) (lf 3408241) (lf 47832447000599) (lf 47832447000599)) (node (lf 16443154581) (lf 9371927866530652176424) (lf 16443154581) (lf 16443154581)) (node (lf 119311307530437) (lf 1157560359734657128) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023667) (lf 107763548586026) (lf 2023667) (lf 2023667))) (node (node (lf 17044242358287) (lf 963880284506996808) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107765) (lf 9371864826031473524794) (lf 8389107765) (lf 8389107765)) (node (lf 104575551798932480008470554) (lf 7748371179367729233934) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 136904835801273))) (node (node (node (lf 109962438312080) (lf 3375377) (lf 109962438312080) (lf 109962438312080)) (node (lf 1342130966965370923) (lf 9150296715071022415900) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 57730333745221) (lf 738678859104550926) (lf 57730333745221) (lf 57730333745221)) (node (lf 1777825) (lf 909817289648668694) (lf 1777825) (lf 1777825))) (node (node (lf 10035389090458612408334) (lf 3342661) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8781505959233624260750) (lf 6863008537417445982238) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297806) (lf 17248337958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175112397) (lf 7453232293481722200100) (lf 16175112397) (lf 16175112397))) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 9372062976718496792620) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 7748299120674179547148) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028021) (lf 115461874925636) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 999903581619609754) (lf 5829873768000938803216) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4228341807) (lf 8855365006862502707272) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675162) (lf 107761669537806) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 13946306040904549089338))) (node (node (node (lf 1206988891270283277) (lf 3244315) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11068316686594672459788) (lf 6862999529118679597084) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1486246157188956235) (lf 1157562552718147598) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2007269) (lf 13556596758) (lf 2007269) (lf 2007269))) (node (node (lf 29139004497941) (lf 3195219) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686381) (lf 8043708244528061857822) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 909834887673495620) (lf 14027448465) (lf 14027448465)) (node (lf 69826572574799) (lf 130852890460196) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 120409073885339) (lf 3539325) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622745) (lf 9298086850338686091310) (lf 12416622745) (lf 12416622745)) (node (lf 135254427492562) (lf 8560036924712169029644) (lf 135254427492562) (lf 135254427492562)) (node (lf 1684415537923154006) (lf 134153975529546) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 160532187643941) (lf 9371720687753653223440) (lf 160532187643941) (lf 160532187643941)) (node (lf 12819226783) (lf 9150666037728258162766) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 9932292116) (lf 14832853197) (lf 14832853197)) (lf 68727732084829))) (node (node (node (lf 112711552835717) (lf 3309863) (lf 112711552835717) (lf 112711552835717)) (node (lf 12684992653) (lf 7600977378459460927516) (lf 12684992653) (lf 12684992653)) (node (lf 12249052440094493458500) (lf 107762944606230) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136905372803241) (lf 7453223280784909303834) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 99516071190661) (lf 3539297) (lf 99516071190661) (lf 99516071190661)) (node (lf 133053390684306) (lf 9150368779262130241576) (lf 133053390684306) (lf 133053390684306)) (node (lf 133605361377491) (lf 17248977012) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144045712696787118) (lf 9224254833649393369126) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 51129237069837) (lf 1080971123422527516) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325099) (lf 9372080995515052818484) (lf 12819325099) (lf 12819325099)) (node (lf 14564384921) (lf 8781596011980690964492) (lf 14564384921) (lf 14564384921)) (node (lf 1144050661371592886) (lf 137455329034356) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1324087980348211239) (lf 6715317487938654404632) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564833) (lf 9298239996915272777818) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 8781397857995132813332) (lf 6375989279) (lf 6375989279)) (lf 115457138711704186097745982))))))
set_option maxRecDepth 524288 in
private def p36063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154410899b0c6e1054204874b211a4304535806d00f643160cb90c381ae0032860c5d7102618f431b8409080207241d287eb12b62574417883111ae21bc2418185083e04fc29e83911f714236410881f0e9a1d2c40e8b971732204c31e86370c5e03747ec8103020e16ec50a8a6b1726072c2bb83a5211a15645c850b9a16e015433580dd103a20845cb881f1732208c4098b310da61b6c1d1864f0d221a84239849d0d0a10f485c90bf0e961d340818107142a29ac0e583530aee176c3c78187205624ea85fcce5217b108c45bc647116e42ee4a38900a17320744108b97103e2e644cd840908021ca43958b8f16de03dc180816f072142de40e8821172e207c5cc88230c8218dc209840905021b4c36d864f0d461a1425084290e962e3c39490aa9713208c40f86410c6e198c01086d30db61a8c2504b47903a208c5ca86410c5e104c20086dd057612fc5a386e31711429e40e84090c6e10540cd8a6b185e31c40bb90a7193942ce008800c82af30bc40e900f02ae29aa807c637082a10248074ac3985e207431b841508122b0c0ab8a6b201f066c068819882af207431784150802055c5c180d7193a0504807415782ae32740bb80d318e12b0e617881d1336190431b8415082610248538c9d033229ac859800d0096316c84480cf1586279c0a08057012a2e0c5988241168d42ce8538c9d185e207431b8409082a06645358177002231c2853c81d133618dc20a840f081242cc0cd8a6b214e0034009832b215642d61c482f8a157335c617881d082610248558cb0a14f30bc40e8641082a104c20490a7009e0124067820713ce086c02b8281166142ce09f881d103e2e6460a881301ba057453585db074a42c60c190af90de20c44ae87eaa15b013c006415d8022207c40e8b991336104c200800d02b6429c027804902ba2e0c5c982090f6e0aec69386a70fad42ae14082591661055e40e863d0c6e1054207815701b20344535813d0a7e31c450a80e1171d42a606c800ca14f331c40e84130802013c0248cd718b60ad41448b46a14b1c8c1c690a381ae0c027e8c6670e323f42850c04902e5427e411881f0d3e1b4284ec38d02d1426e06c90998092003284bc30903c1425612b8fa0a127208c40f86a50da142462f1815d0331423e33f87a8a11b173c2f9906094ab42341cc839514a9423652583a314f5422e40c85690be6189a830d061030d4226200862f0381056e0ad81570019421e0218086a0b7189c82d851ca10b189c3fe896111e5420e1d881d101e605640cb5081883a156a83fc1d107560f4420b507da0d616f283dc65d03ed05be021800c82db05bc003816ca0f3106426d860520e641b432284630b0210ea83bc62f0c62105a83ac4290bca1282839c5dd0bbe10ea838c8ab07ed41be34b8fa18c8e3e8411d506d89b612ea835c5030a0a1c842e05069883210e2833c0430105419641988fea0c720b449e50618c4e21a44ab88f4a0bf255c44b505d83a217b40408198a0b723d44ab88e891f720c447d86269ddb0e8c2eb825f0906226c46cc8fd11b125864b189609dd33bb42cc8ee8a0b3255c4504ca5829e238442fc93510bd328e6528ca3082d415e32d8438a0ab1a8436c505387060ce4828c7230601413e34187a8a09b1a8436a504b85b60ebc0f18280a0931c6c32a50478d5e1952822c6570ca9410e1d782db082d41063508654996f201c37c4cb5996a32dc20b503f90c22464448503d8636042a81dc45d1f973f2c11e41bb839e0f540dd5039919a238281bc863129f23c44a7502d874a40b281ac6ab0ca9153e20d86b108e1152e2a7854b0c4d40ce4008780a0631abc1c58254a05f1a9c32a502d902e176c1fb8187115640ae4ab8868a0530fdc4918925115d409e4709025926a252a811c71f0ca94086069800ca03f1c7c3be49039206191a80ec823103e20745f386e117c1406e31b862f01b6035c2df419d833a053a414c8291129406634e901788c240567e5823e910320a44405013802a0032808c41d0ca9233649a88cca01f06fc561488f911e07744138876a01b14347f6487d905221f2805c6971f5940262398426a00f106c802c6a120071c8c32a50018cc219527f4c823103e3fa27ffc41b0036123c21d4ffd904a21d40f04ffb8a1a3fe627a8ff7884e3fd67de88dc9fe7007c0064feb9046207c7f54ff181ee003242ec177029a03ac42e884b928e212a7f7c1770299239647888e4920f241c3234fed8c8e13d4483c90711c724644714feb84d61b4a7f4c48d0da13f9e0718c709fcb18f431b801d004215127f1c17701d53f860128c4e9fbf241c3234fdd928e21d27edc947106d3f66410881f0a5a1d2a7ebcfa304793f5602080b09fa711cc7e34fd19042207c18e874c9f9f3f0c2304fcd9f9211827dfcfbf08453f2e4498fc991e223427e3cfc308bd3f1600d8fb09f2f1a5c7cb4fc39f5223327e0c45f084e3efe4648fbd928e22da7ddc041018602c27dcc0db06013ede0bb80649f6b003c3288fb09f67003c7d8c04100193ebe447823c9f5b191c7d0823e9f5724d44474fa9904e3e9e48286469687208440f8b4316ba1cac5af4fa58ab61de27cbcf971f47191c7d0c88f1f3f24d44824c87804e321a7cec823103a0a9437c4f9b85163e6634b823e9f2f0a2c11f4f9599a60a2c68d4f938826103c7c8c2010465) (ReplayFast.packedGroup 6 0x230631e8415081e04f23c4c1e306551e1e06a8441802e00320aec0470019055e0cc80f780a2003203dc81d10422e5c40f8b991336208c40986410c7a18dc204840100f6055c0ae864b0cc2195c32f877b1826347c68e87890e521cac3c38b8f16de151407b8109020e03740818a6b060228542ed83a5026a214c415886912aa061c0c187e900aa04fc3d58391001a091402984a10dad057603d881d10422e5c411881f0c7a18dc31786d102ba11042b4856f0ae615dc5c88b8f170a2854214853b0a7a040c3a687130ab911060ae8823103e01ec3688157103a20845cb8b99102618f431b862f1a2e037458187270e521cac5c78b6f0a76040c083841f091a10a450a8a6b170a072c2ed83a5088220ac434895503061fa409f85bd1726166c2ce8d08888320744118b9509a623042204b0382ae20744108b9710462e5440f8b9910263f945818a6a9fcb345c06e8157103a20845cb88131fca1e3c49d8943105620c44aa8859211a285485bc1cb0269429e16884d70e0d423640f881d1732204c07e80fb171e2dbc2e99075873e1faa7f2c353069a285407d8b6e9a2f0574411881f00f61b44369881d0c6e10542048d171fca29ac040819a9fcb055c40e8821172e208c5ca881f1732204c581c5db074a1fac5c3895507e20d441a9882b1606285448f8707006a134c5c24d17903a20845cb881f173218f431b87270e5214fc5c74b87874a176c3c787eb170724ec5a3c95712a9279e4f384269663191c7fe890093cf22fc43e81e0914721ec216c8f11179057603d881d13361c9432a415780f620744cd815702ba197c38b865482bb055c40e8823172a20845cb866d170a19bc581866b00f6266c4098413081e1024200872501b60c0417e815d0cc608cc1958033005a00d410480dd13ce003450a81cd05a2135c12383530aee04d442a882d1086248405f8703011e1b7415d415d9046207c36986d1005a003412280712095055e40e8823172a20845cb866d170a01ec40f88a3168e1b4c368815d093a10b42148156958724fc4ac4157903e20745cc8821172e2e3c3948823172a19b45c2866f160600d4561815720960444853415d903a208c5ca8821172e19b45c2866f1606207c5cc863d0c6e103c204853b16622e3c016803503c61ca419580d3021a057482e4b47914620744118b9510422e5c3368b850cde2c0c335881f1732266c409863d0c6e104c20784090802192c33086630a7608cc5c7802d006a0824394856f0ba6285460a8d1719ca0d4c2878c71026a034c4298301001a04340ae882b048e0e444aa87ab0fc5216e419885a966320744108b97103e2e645b7872b1a2e208c5ca866d170a19bc581863d0c6e14ec6728b8f0a1e00b401a8c71022a0444040900e9147207403d899b0cbe05be38c865480f720744108b9710462e5440f863d0c6e1054209840f08121004324864f0d4a1a7c350816f114642343a58b3100f619ac337866d16062e14119800f0066082415d80411f6a036c06b853d032e1274042407b9662228c0b786491042193c40f86a50d4242343a58727103a1dec351869f104618f431b8b470d0e1a145c1853d093a1b6c03d8b86970720744cd84090802036c1808391008600b40064b479a362d1c5c180db1f692e0e6858d21103a18dc31785bb1a2a165c5c94b318c922084327881f0d4a1a840b788a3211a1d2c351881d172e208c5ca86410c6e18bc2098409050242dc36d84a120ea14a45c285bb0cda2e4c6908d0b0b2e3452451c16f103a208432786a10d461a7c3528b97103e2e644cd863d0c6e10242008b8311461c9c39490c1171e3f9429f80db06020e448558b311a3642645a34b31903a207c5cc8821172e228c3948b8f0e4e43045c186a30c92208c5ca86410cde19b45818b31170931ce639878518dd42ae35186491046208440f86410d0e1a14598c1e320ea1b6a451c16f1662228c7e88c70966305bc7e88b30914705bc7e8881d081218dc20a88a2970705bc3278649103a20845cb881f173218dc20a840916de1d3439590c118e2228e617819b214e29ac06b8177193905be324881d10422e5c40f8b99102603740b781d7003a2e0c5b781f90e560e7c1a686bb061a2e1c45185d7105a25643f54b83863605be06e881d10422e5c40f8b9910262e0c0b78b6f0e560e7c1a690ab0d762e1c2eb87eb12b220b4451830aa15720744108b97103e2e645c1816f16de1cac324864f0e9a005c352869110462e5436d90b908e6127468e866d217d2e0e35186a50c9e19244118821103e190431b841308120a0436d84a1170614e43a54b838d4a432c855416f8d461a7c352864f0c9220744cd8821103e005c0b7874b2196348c0698fb1168d05be00b86a10d461a9440f881d173218dc3178409080203dc0838a6b02de0e442e08b8317260514866c7b71941432e06e86a10d4a193c40e8821172e207c5cc840908021ca43958b8f16de03dc081810706022854535839103960d4c2bb85db074a04fc864c183218f21a44158853026905be40e899b02dd430659880170c9209f418d81f896631a84352864f0c92015440e8821172e208c5ca881f1732204c31e8637211a075c13e8b310db60b2c1d1825f093a22642a2882f171e256c39485d30fd54236207840908020cac17e82fb01ae0e4203dc81d10462e54267881f1732)) (q (ReplayFast.packedGroup 6 0x21d4008882501a624040068647173e09143e98bbb0f6a339a5cfc41308120a0466580470d3a33825cccadd103e208c36b81ef0a16208440e86d12126194467f87290e5e2df45cc8b9119b92e6641188210d0e412c00780d30eaa0434036800c972f2b740f7850b1046208440e86410c7a104c20089b918121ca45ca8ce508422f24229865713ca427c8498cc71a46335c15b828b16cd2e563308b93803e10ea5c8c821103a190431e841f0842114c5e54b8f826a2abc0c34933929224ca5c4c6670e992dce021908896af208440f8719063e1d3256ec31f15b92d163398b209623199c0fb4b0f8cde2c3a07ec821103e03f407d874e8eb71d6c5fc4b019046207c20984090dae197c849828095cb208440f80f501e61d3a55ec1190eb6323a543c72b1fcd2866226843693df109c451c8a303bd27964118821044e1a1a419c8331091209e4138fae93af036c00647e18d563e7236dc8b7084d0dbe480864683df208c40f841308121b5c1b781ef0cbe424c7e8828083df1b6c181836f103e208c36b8257103a20845eb8bd917aa190431e84130812275c39481ef0502424c32b86610fc219b42298bbc8fc332bc4f38ce283df20744108bd7103e2f643948bd10db60dbc41186d717aa204c209840103ae078c13581ef16221b4484f8351059e19bc35090ab19a6304c68d8d210fc20854442882d115a24841fb8707051e132426b8b57179e27bc05382ba93af1b6c1b7881f10461b5c40e882117ae2f544eb81e303de2c4433786871a391b6e1b786db103e208c36b881d10422f5c5ec8bd516e62b7439589d704d6198c84f81f70436348c66b881d0826100415b8cc705162d5a4ebc81f10461b5c12b841308120a0465890930cae198468e8ce50cda19bc4d2c423114607721b7c6db103e208c36b881d134a20845eb8bd917aa204c31b84150812015413e8271157a27944eb8b73073e0d3456e8cd71a3a3054336866f177a2c44019803513de286416884d70aee03044208843108a20ac416882f12aa215445787eb0fca04d41fb85db01ba0dbc543819702b62e7a56ec8231042207c32f874d0c9e1b424ebc055103e208c36b827d157a09c440e8bd51042204c32086370c5e1054209840908022b7432f86d1213e193c35086a30e96275c5438075020e27bc0cb81cd05a2135c06b80c11f6a211c15d84bf10622d5c5e789270dc61c0a56ec055103e208c36b827d157a279436d881d134a20845eb8bd917aa105420784091a3a3054195866d0cde03740698bbd162200cc01a800d13de2864021804100da0b441a99089193a316c543902d034a2b7255ec821103a2f5c40f8bd9081e1024393872b0e522dcc5e8832b01ba041c0818a87143207242ed83a5030e15dc1a990c6955f21a44ab885293cb207c41186d704e2015440e8bd5102619043178413080219ac32b86d1213e1a8435189d7150e01d44f781cd05a2135c38389271062211c05e808f057612fc5ab8099179d275e40e881f17b2204c31b862f081210040e485db074a1fac4ae883110de061409f83910b822e7c0a28bd293ab20bc49146db903e208c36b800f13a91b5e36d86490dad27560098821103a2f5c40f8bd910462f5420984090502424c32b865f13aa2dcc3958d1d0cda19bc5de802d16212756207840900220caa3aac82310421a1c01a86848d1f01ec08c89e501ba0d144118821103e20744098637082a102434787270eaa2bdc5798af50cda2e1c3c78a43127a066c41689210e0e0b2c1688aaf00ea27523aac68f0e4e01ec08c89e5023e2c0406e83450c7a18bc20a8401037e275c3aa873b01ae0c040b28ae5157a15842844ae5904220743bd4abd9046208440e88130c7a18dc317853d0aba107c5fc8bfb0cda2ad63c784451282249446247559042207c32f87190e991d3e3aa864b0e9d275e410881f0e32197c3a5478984fa1b4a347c07b0232279408f80dd0c5e105420089d70d1e1e240e1468f887a03744118821103e2074207840915ee2bcc57a8ae50cda1ca40718d1d157a195c347822f06551e263178415080206fc06b84010c5e10540df804900f6037408f8b01081e10243c4832b156a0032580c81d0c7a18bc20e855b13692ad600c81ed17111e2603d80dd0232047c4f289d7080218bc20a81bf156a0d14410881d0f122fcc0718b7c8f1310f406e881d102618f4317866d16021e243838921105a230c49e84450f1a145c3ab856117d92c0641188211a3a2ba632b8684956b012406e8823103a18dc20a840f081226e45f880e301c22dec54f832b0336054400c800c93cb208c40e862f082a100426984d5098e2bcc4fa8be3014a070a4ebc63d0c6e151420c853f10462074320862f082a104c2008b9113ae070c5748af309f60b2c1688aaf13aa033c03489df801e00324ebc63d0c6e151420c853f104620744eb8ae915e613ec16282d1156a2754050901293af18f431b8545171e14fa3c4c81f103a0b1416582cf05a21e2439589f901462daa3c4c81d081e102458080a313ca277c3c489d6960320742078409168a2cac3c48b009723107c317841508022e445c781c29723208c410881d10262bcc57a866d088a1c1c461893f12412e3e3178415080206fc5c2c04901b22dbe20c90129607104c207823300260032535c0450019285620f899b81ba1512444c8331111) (q (ReplayFast.packedGroup 6 0x5c068800c961f2a7c2ed80df098a2abc0984aa1915a0fda4fbc41500822dca0a8c637082a10240a88196910720744118071143e27dc5508b0f1372003c00680d3103e302c4108c090c6e10542048b5716f61cac4418c7101be035c0cb8a9e910701c44fb881d1046287c5508b0f1372003c00680d316ae208440f863d0c6e1d3c441874d0cca036c29e48839046207431e862f081e10043898717068215744414b5790462074317841508020ba406b807b037e04645794b45823201ea59fc40f0812034c1954a878a8a0cac5f88a8716f52c3e0208af5990e310a574cbb715871edc6004aa193ee20744118071143e26e431784150802023c0e18af30232067c03d8aa113be01140218c951442324a550c823103a18dc20a840905d2034c06b8b7b032e318c06f8a9e9443208c40e84130802023c14482b516cd27de6438c7c9377072c09a80c11157215449f8842914b2fc40838b7a91072fe408f807a868f197c7ec4331903e20744118c0b10423024394872b17e2040c5bd40ef903e20744118c0b074a176c0e488130c6e18bc1e380ef030a219c4378835106221c44ae81af0fce17e43d585c1180103be1e3881d1042208c6048347103e302c1d285db102618dc3178143180217043d58c870fce0cc44a98963114901c60078055104620744dc8071001a1054207863d027a037440f881d1046302c4108c09102618dc317840101a2035407880ef01da06fc5f88b7b0e9e2a7c57985d30e520e7c60a84c5193a21bc0a18831180225742df87ab0fcd01c620a840f0c7a04f406e881f103a208c31784010082070c5798071058f2a7c05dc06f00da1b5a038c1c70082011402a881f103a208c60588211812204c20984010bb60e9426288691056220c4558071167a02ec5908351058e0fdc1e583c707822d9c03d8bb7056a07ec173821103b22dea05dc81d104600d40178bc913ea0b244dd4071903e20744118c0b0bb6071c02a84c510d220ac420804700821904317806900e227d40f784d10176025c25d8be2937713540e4884101811196411881d0c8218dc20a841308121284233804d00a2119460080cf033242245f189f5153e2bcc04b81431879247647e8858906f3e54662472f997e333c1458cfa8bfb013400645199046207415886f889df1a7c37b44c5874a061a21cc823103a133c2628be283b70354282412f8e5641d2054c0a90e5233fc07fc65f16ad03f6411881d01fa19b45a240fd904620745878bc881f3208c4108ae8815302a407c80fd103a20844118c0903b6174c320862f002204bc24a80ff0992135c5f289f7018612ea097c81d104228842b889bb1046302428586410c6e18bc20a84010942055c06880d50a3204bc0df8bfb09922bd408d8be51912118c2778c0482af18dc20a840902ae0432097c0dd10422074409862f082a10040688519037e2fec57a811b0bfa04bc165c6270363215449f88f681ff208440e89bb03b6015424a801701fe01bc00680f315ca2df43978cfe81ff20744108a210ae203f42e9850b01ba204c31b862f154204341d280d101aa146483085bd17f617cc60240f981fa208440e89bb0152076c2e980dd01f22a841d281b10e5e2df407780ff001a10e457a80dd0c8218dc317841508020b2c0df8051094110e6410881d0c8218dc20a841305961284028843908ca013461e8be5019e025c4fb42cb903a20844118c0900aa01c40358187167e27dc43682cb09ae030427fc82f108906c6410881d03b602a407c8aa1074a03f44dd85d30a16037440986410c6e1fac4ae883110de061c0c18055094206c407780ff001a10e609f8821103a1054233804d180a42240a18af48363208440f874f19fd03e6410881d1376190431b8415081203b407c800d00de1284028819881fb208440e81c903962a8451080fd01f630543978b7c8153142c410881d0832007c3308439106e02a40e581cd144200c44fb40a99042207441b801f0832142c330843903b6127424685d301ba190431e862f082a102405486190aca15c45fd8a210a3213fc09f85610ab61c740188507001a27dc561909102ce012457a8aa1177612ec1e083a503062f944338097106a21c40d844ff903a20dc41080a90aca2fec20c850b0cc2076c24686370c5e24742de85c109fe410248ec5190c7a18bc2b0855b0e3a141a474c91d12c621c228cc63d0c5e03542ad40a99042207441b88231812076c246801f083e10642e988130c8218bc5ca88e901522e6431340a983b6106420f801f091a20dc5ca851910422074320862f01a202a46028ac315ea17fc5f2909909752b0e0688163001902a6410881d0c8218bc2fa85f917ca2bd425d80a9001914662e980dd1042207440986370c5e2e7c60285bd0b8213b43d585190fd22b0c4754b9f904220743178415080217e40df8af49733132426b8be513ee12e425d80a7172f1a7c37c48e98ba60374410881d102618f431b862f11ea20ac47489550a321fa427687ab0b763014277855b17f52e56410881d08120e941cc83a315422eec59f815b20b920de330872916ae33fa412c8c9104a20dc03241db8a16076c5c8c4191729076e5cb881f10461b5c56e81ef17321924325864d0cc6195c0ed872919fd076e320863d08a6095c410881f103a104c207840908022e445e58ce519c6328c338872f03b6) (ReplayFast.packedGroup 6 0x2bcc0a08bb7073e287c0cf83310202115c026846715ba316a22bc0bb103a208c4dc800c873f207441184010c5e01c420a81bf15e6207c60588211812204c31e86370aee0d4c08d811917f201ec27c855d0b7e1d5c3d5839f0e560b9c5bd439f874a176c3f38b830f1502ee40e8823080218bc0388415037e2bcc0a080bb176d0c3640f881d1046302c1d285db0392208460488130e5215bc3f3895512b22574415882d1062214c47a88eb10de189c28e84c508f607bc2318be30996131c4fa8bc9006600c45908a1f06a204d2084c81d104610043178071082a06fc5798141176e207c410863d081e004c0848011027a287c00a8119150e01ec173874e8213207441184010c5e10540df8af31042207c31e8637061a0404084801f143e046c5fc84f90b7e157429d871b0cbe1d32186c81d104610043178415037e2bcc31e8637081e04f450f811b17f213e41c585be8177208c40e863d082a103c17880d300f604f405d42459046207c36b40bb8232287a038c81f103a208c60583a50bb6072403689b9104230244098413081e1024038882b10d2255405d812f0fd61fa45bd87270e522cfc1958bf101ba04240c1813f073e2cf4140800d0f56207c40e8823181618dc3178053048a0c321cfc81f103a208c60585db039201c44158869081e02ec4098821181225540978b7b08120e943f5872706560374262872917e2042459f845700da26e432084150826095c02b89f5019e00341cf843108c9115e0f780bb00e220ac4aa8869103e20744118c0b074a176c0e4806d1372208460488130c821054209840f08122c0436b812f0fd60a045bd8729167e0cac5f880dd0212131402c89f503d6033a05dc0711056255446a881f103a208c60583a50bb601b44dc88211812204c320863d0c6e18bc20a84130026198c09787eb0fd22dec39387290f562fc405d81ef0da2427c351831b0a8a14fc20f84b917c610e423f848308ae016460089f50b82426c067430d976e170456140bb9046207440f8c0b104230241d28071105625542ed88130fd61ca45f88727025e2dec05d801300da26e431e8637085211947f8854484b7014c00641eb8096003205dc0711056255440f881d1046302c1d285db1042302440981eb01762fc20f5c81d10460c3412d81eb16f6037c50f8415081e037431e813c84b7208c40e8821181203f43468c8a83d70c3406e81d700e220ac4aa8897103e20744118c0b074a176c40981eb03c6086c1178b3d04b61d6c39387ea8eb7208c40e89b90c7a18dc29f80db073e2c0a12dc81f103a208c60583a500da190420a8413019e27d402b82c9183e096c60e823514410e7e40f881d1046302c1d285db102618dc31784090802012c024804d0da61fa435085c107222ba2186c1d700e220ac450881f103a208c60583a5104230241868b7b063631820d7c823103a02dc02b81af16790c36395834d061906be00981e3007503be40f8c0b074a176c40987ea81771ca43f54071903a208c0e488211812214c0388a1f0aee0d4c0994071903a208c0388b7b0c7a1054207813d06620c7c6464071903a20844118c0910a601c450f863d082a103c09e881f103a208c605882118121cac181806d13723234008874f15ba14e40788465001901c61a681c90aee037c098406d903e20744118c0b1042302402a8071143e072c2bb835300da2dec0778b0f01de003c40e882313ee2bcc0388a1f039626e431b8415081202ec0cb813f0086056c1cf800d176e254c0ac83c1106a300443885f9035d02ee077881f103a208c6058821181201b45bd872b001e26e405d800d15ca32321cfc81f103a208c6058821181201b45bd872b073e003c4dc88130086056c0068bb702b230042e687b70fcd0b1e0e585db01be131205dc81f104602ea077c823103a01c450f89f715e6046c5fc881f00da2dec0078883137218f4317806f0aba036c006804100860b1c0ba80df0216318c0cf8c3680db003c40e882313ee2bcc4418821181201c450f83530aee015440f8c0b137218f431b862f082a1024036806f157a1c643ad800d0086065c54f85db074a2e3c0708bf101de046c08c8bf900f6157427c82e718021f545db8143219903be40e8823081201b431b8415001e26e40388a1f110601bc55e875b001a010c0cb8a9f008e1c9c4fb8af300aa03bc03d82e718f205045db475b81b60ba45ab875b00f52af6007881d104627dc5798071143e26e455e8bbd001a0ba45a28c8c977b207441189f715e601040218c5b193a067c6464abd910601bc0368bbd001e207441189f715e601c450f881f181626e44108c090c7a18dc20a84090e522fc429f80db001a010c0cb8a9f179e05040a18bb718020b9c27c807b157a2fe25e7cc9b0f0a327a2e9cc7318e101be410881d067a1c7c3bd406d801e20744108823181201c450f83530aee072c02a881f181626e406e80d30ba6003409a885310aa20ac41688691086131454f806d00ce01bc59e89f503de0b2426880c0977b195c4f28882971f072c5c745d3903e20744118c0b0bb6174c54f810717e11d6e40e88211046302431e862f191e15743ad4b9f9042207c29487170e952e661fb8133115a2e5649f8854950f207c40e882318162084604863d0c6e103c2048a8693ef27dc40e88231372277c5bec62f082a100406b81be96e7)))) (q (q (ReplayFast.packedGroup 6 0x20846068577039224f44a1893f11fa210c42c80c1026a01640708bd908522fd22a5c81f103a2084606859f144615dc1a381c901fe1c9c03688130c7a18bc6378d150f1e038449e894317ea24fc47e842911ee21645ec8133099e17642a5855b17f9167e40f881d104230340368035164a19bc67b451d89a619b42b98ab4898f065c262c043215111fe38984678cb21952232c09715ed115e0e483a5073d10e615180b4873f176c85784c4868f19945cf433191fa21ba186c7130ca908de332865480f701ec54e8a7d028e290a03dc07b15ae050c5d941af8cbe19520b1cc2b193605dc6374109903e207431b862f0b8216f435087210fa5040632f86d281df40a438340bb80da208440e8bbb0cde2c2203dc14502822bc2038c373047901b6204806d0c6e105440e882300e22a7c0cd807b15ba0044807881f181626e400684650a7202a45f8407b881201b431b8415103a208c0388a9f0336004403d8199201e207c60589b9001a056c8488bb718021edc693809f8d421f5a03dc40900da18dc20a881d104601c454f819b103e302c4108c090e521cac452407180f601c440f881d1046302c1d285db00da208460488130c8218f431b862f01762fc40808a1f0aee0d4c04f872701de07bc25085290fd62554415893b0f161d5c2ae8bf90aa233ca077c06d08e6027c7e88b00813f072440f881d1046302c2ed83a501762fc4084809f030a040450f8821181215dc1a9830d01ba01b44dc86410c7a18dc20a84130a7e151400a80db01de07bc02c89f5019e00340248c9881df207c40e88231816176c1d280bb17e204240808a1f104230242bb8353061a037431e86370a7e037c5bd840f0812036c2a280150656072404f818500e201b44dc8641082a104c2148bc9035e1a3c4fa82e7019e2edc006803d0092012c05081e3192a2d9c11b8b3c813f207441180bb17e2040450f881f1816176c1d28109104230242bb8353061a037c5bd80dd00f601c4409863d0c6e18bc437883112ba03bc393853f0a8a036c04f81ef08522f2434787e905ce1eac5db87b71802170427c8bf902362bcc0b18b6e813f207c40e88231816176c1d280bb17e204240808a1f104230242bb8353061a037431e863701de1c9c29f80df16f6103c20480db065615143348015083e21b441788d710d220ac47a807b039201b44dc88130c8218bc20a841308e60cc402c89f5213e033c25c800d17c610e404f86270bfe2bca198c4730c8218bc2418439213e12e2077c86f1062257440e882301dd0406084881f103a208c60583a50bb60724409863d082a0402084c07b00da208c40e86410c7a18dc3178415081e100409f81bf15e605040a18bb7180217042de87cd073e287c09e8331068e14ac6178ce51a1a128423c81ee817701ec40f881d1046302c1d285db10423024409863d0c6e18bc20a840f08021ca42b78109027e06fc5798143180217042de87ab09da1f9c4ac882d11d6146c06e80e10175042640e88211046302440f8c0b0e520e942ed81c9102618f420a840f08ce287c09e80dd216101ee40f881d1046302c1d285db1042302431e8415081e01ec09f810917e2119c50f813d01a2115a233c56f03920d4c07090c888af2074411807b00a226e4859410980f6208c40e8109180216d4028813f103e302c1d285db0392204c31e863708ae119c29e853b01ba1c9c8584467904620744dc901288af16e480d41838d461952084c07b00a2207441189b90c7a18bc20a84010b1e042430c861b0bea17e42f98be315e62fe40e1808f014a02ac4fa8b670ab6158416180d90e3a1d5c00685070392207441088231812204c31e8637082a103c0088015017e04f42a28843143e1c9c4168353127a1e2a084c58f00f601440ba810901ae05c2084c58f00f6014409f806d104620744dc881f0c7a18dc20a8413081e10241c48183027a042450f80df01c22dec5f886a308de12342a287491fa20a0436941838b1e01ec09f8455103e20744118c0b074a176c0e480dd0306219c4378835106223bc4ae859f09da01ec028881f103a208c60583a50bb626e44108c09102618f431b86a30fd611bc3938729091a14ec5f841099046207431e8415081e04f422b8a1e817704f450f407b80e2208c40f881d0c5e105420081bf15e602ec60081430212287c08c807b08ae037c5bd846719421ab417387d688cf207c40e882318161edc1738bb688af2074410882318120d4c2bb881f18160e942ed830d83924322084c81d104610043178415037e2bcc0a1881f18160e942ed81c9102618f4080c40f021102ee40f881d1046302c1d285db0392204c31e8415081e02ec0808a1f021304f406e83312161040605d881d104610043178071082a06fc579881f18162084604863d0c6e046c08c8bf900f604240808bf109f216fc2ae86ad0eea1f4a080c821103e142c0804109903a208c4108c090176207c605839f17e2040639480e1193a318c18f874e8177207441184010c5e01c420a81bf15e626e420481a302822edc05d810117e2115c50f80e1061a1eac1c880530212003222bc823103a04045f884010c5e01c420a81bf15e605045db81a30c7a103c204813d0022037422b830d00a61eac1c84101903a208c200862f082a06fc5798141176e18f4207839f143e04f440e8823080218bc0388415037e) (ReplayFast.packedGroup 6 0xb440f881d104230340368823164a1a1c3378162835b01a4047881f103a2084606806d1026105431b8409039a0b4405f8847108a23f4492892710ae429c336866f179a2c9401a904b14462dfc1a98577026a037406f819b1545058e6858ce308f230aa03bc44d0d0900b6016844d005a196c28e402d80d2023c40f881d104230344de806d082a18dc204807702c62fd42b78cf70cda19bc5e68b25006600b401a82cf001a27e451181cd09ae02fc1a98845124a215c09a80dd01c22a8c06b819682c733dc03b8069011e03fc40f881d104230344de806d0c7a18dc336866f179a2c94214842f00660b3c01a8bd9001a27e451184cf039a0d4c2bb80bf1092211445a892511fe215c09a80dd0a7e13ec27e8bfd180e172c845407780d2023c40f881d1042303403684150c6e1024020804903322a8c0e481630cda19bc5e68b2500660b3c01a89f91446135c1a98577017e21144928857026a038406f807717ea2dfc21481e30489058e40f881d0c6e01a40208409082a01240cc8aa30096001c00084131856334c0b184d30a56044c18d8caf050206b2269c069009a342c0248c9b103e207431b862f1a2a16f42cf44c785460952232cbf501c22a8a0d6c259168106ae00b8a6a83030a0425086d682af198c7f54153808e408207ac48f008e0212034c81f103a208460689bd00da1054320863d0c6e18bc204840100d219ac336866f179a2c941678453006a00cc0168a2313f2072c1a9857709ae03d406089bb108e212442280dd11fa22d449288b111fe215c09981c315ee046c5fe855b02a6131c06e80ff103e207420784091546038406f8bf516fe10a419581e30119054e40f881d0c5e100420a81c315ee03744098637081230740cd81ab035a2a8c1fb81810c4d03d640e881f00da208460680690cda2f343378b25006627e401a8a23059e105431b840900aa03d410d85730dba054c06e819b1546015c06f8b4103c62dfa0a9c06d09ae207c40e8821181a288c2bb83530396204c09a885911fa249c38140f580aa01b440e881f10423034034866d179a19bc592803313f2135c01a8a230aee0d4c0e5802d0c8218f43358453059e03fc4de84150c6e18bc209840f081208cc03b813510aa24fc42180bf09a603d42a98b3f001a04340ab81990976054c2328be68aa70444807811481eb015440f881d137a105431b8413081210a45ec805900b62a8c5a080f5033242b414044d381fe207c40e8821181a01bc2e9407781fe207c40e84150c6e103c20480dd03360cac55180df16fd01a640f881d10423034269855309a60b3c67b844d0c42207440f806913f2073403b88fd0eb6248c492894110b2208460688130eaa2c9401a822f144615dc09a878f01ba14523adc06d10261c1a3aac20b1046208432b868680ef207440f806913f2134c67b844d0c420b3c4108c0d00da204c44389270e0a1b742b981fb044e2c941a8821280d3134c67b844d059e03fc40f881d104230344de84150c82104c01580cf006600c402a8b2514460d440e5857700ee1d545fa875b168201d40348aa3001a03843a78135073a21645bf88fd167e221c0eb82148eb7207c41182570dad1d5640e881f00ee2f644108c0d0aee015407f89bd0c7a18dc2a2853b01ba0354006806700d22a8c5a085d907422e3a03bc81f103a2084606857700aa03fc4de863d0c6e01ac03c8077001a2d0455183a10e9e2fd42a280d50a751d3e07085d5171d188607f881f103a2084606806d082a190431e86370826188430f84d7099e27e45ec80cf006600c403c807700aa2c945118b4115460d441d08b8f01c21d52167c06d103e207416782d1164a00cc4fc45738c8218bc20984010e9d145607f881f103a2084606863d0c6e103c204832b0a8a2dfc3968bf489a7207c40e8bcd01fe1054317840103862bdc2698a2301f2347462a8c8b035a1452269c81f103a18bc200841503862bdc0e3806d179a134c4de88231042204c31e840f027a004467b868d044e00bc4fc82d101a600342b980bf108e23f449390a68ae7207c40e86410c5e104c2008097012a2f9c5b584bb00a60ad228ac1c7103e20744108c0d0ae601b433684d301fe204c31e86370c5e0d4c08d8bfd0ac21d5c3c6893d1282250c49f892511fa23dc46288590c4e111409a8515083e1d5606e854517e91d3e26082bd103e20745f3806d16d61b8c40f881d17ce208c5b586fd0132315a3a4c8fd108d1a3e16884d7017903fe07f866b0cbe1c9c40f881d1042303441188130d1e1d3c51183530aee1e3c49e893f12421d24335806d103e207440990a713f11d3e07f865f0ea91d2601986868a3b208428e468f904203fc32f851d90461a1207fc40901fe18dc20a851d0336065c021881f103a26f400790c28a3b147440e881f1042303403686410c7a33dc33684531799152e20a863d081e1a3a28ec81d103e03fc3938821181a01b440984150c7a103c20f854b179a14741a9868f827a288a2cfc599180d152e40e881f1546207c40e8821181a152c2a9c35106a62c9401a8a228a970d1c07f8727103e20744108c0d00da204c31e862f0b3e288c2bb854b0cde2c9401989f905a2135c347878b0eae15645fe855317b210a45fa80e118d1154e0e485d900b203044248845116a249447f88570c4e154c099468f80da135c168881f103a)) (q (ReplayFast.packedGroup 6 0x206c8534abd88322e4a0edc41d03b52a1e20c907293ef106482b4963905e40720cbc1d1032d10de20c8436819f0754067419583a206520c9c1d1032506660e8819888db106c23641c3839e070a0dfc1cf037d1c464118710886b106421a443b883210ea282c41d0a09140e20e85028a031074280494f8d3a117a219c4190865141e20e85068a1310742844469883611a2238c41b08e104f60e9813c88d7106c235446f883611ba4a5c6a31fd11ea641087a89023207440847a790421e9a3d2c8210f491e8e41087a28f4320843d041bd839e06f20e0c1cf0381203e40e880e901b2074406480b903a202a3fac81f0fe924560228a86822b106408a406983a601a2482c5e3210524061da905c8a9f014c2a748ad805a333a442c21307ee22b449f888491670fdc3139065116522a645483f6917b0fdc45a88b2914301040618086913f1c0437c4875847607f40ee44c38b2e118425ed03909ed10563238f9f12290a4e14982911de10afe261862d09790ae615c83fd057d00b6352802c81531a4c42c402d805a107405487252089055e4b1889e81fb195c4f240a992a21a946438cbf00de1054627862f0c8227dc2608cfb1a0e1a4c016841d19ee18f468187f902ae32a405488a100a611b4238848d0b1e114c07e8647041624144808935128e252c43a87bf03ba0da412b8252815333dc410881d0c8218f45f28a7d0f0a02a42294415990e32fc15182050416012c128825713ee33ec683869302ae32a41a3c94103b902a61a38cfe805b33cc4fb8cfb190e32fc320862f12a201bc6838d030d261fe4352802d0c8e242447888bd082a1304627894f0836014c2368473091a3374213850f015231a24a7cd0719e6207431b862f19de16ec450859717b910564fb8c87197e1a9420a86410c5e10044a782a3098e12e450c8389037d10e60258438898f012c2634ab5809e2a8e1c4825493f3208440e863d0c5e27e24a7c6b100a6106c1518a6b04aa0bc44a74a9f802a114a4a8c6af12a129f6410881d00da2f943368bc2929f0a8c12a8205071229f2468c7bf129e2342543c6a504e2094a53ec4150c5e1004151800d037e00a40564a6b85460822521c41b0ca9288e151865514430bcc104442f903e20742174a1f80da208c40f8ba30f622f8250cc04b016927e638f8fa493ef1f8440e88230d561be41558af5004a32fa4a8c81f103a1c8c4a849f58f0a1d8a434c82310d227d4339866f177d27d6411882117be19c45e049e18b6a11c24dec81f103a16cc3e84937923224da4a6c919129926e6411882115f62d743378b5a92ab01b45f2866f162d225e410889690d3208c41088689143255467d4897912e228457f866d15f125562538cee92a30e2c3e94943882a18f42078011027a00fa4a0c647217621d249ec3030e9924ee410881d00da30143378b1e924718dc31785c101b216ea48dc823103e01b45ff87b117591f56411881d0fa9244e34987f90b362302485c6930ff22302477c7f90f7d23ae1c485c0918b1a642ce846091831efc7d4894a912f208c410889690cf096411e40fd9042207403680fd10ce19c45e548a58f7e409c27b48a18cde19c45a8489796c62bf43398b4e912b20bc411881d17461b845d24883912a1efc453895090e3241c27b486f8d3a207c40e8b6116be1ec43d7901690d32c4c58a866d1615219e410881d01fa2c8a42cc7f90dd1215e411882116ba2d6c3368b4c90ab252448948499216191a423c7b90f6e00b2422d0950da520de34e903a906b2ca436f8b2690630a247d0482f8dca1b8c036482d812e0264559482b8b3a1f5e34c8fc68fab2d345e186e1177d1d1631b863d0a8a103c204832b104231ac6858d0f19c232b468683090a2e1e145bc4135839203841a781348e731ce43a286548f9b0b74067478b8d2a1b9c22e8fc912351dd630388108eb718342ac4755826e0442382c4e10bbe1912310c81b0e09174e27480ce8b3f1d1c2f387f48ae7207c1b0873f0f49066e0e8819a8adf105c18782808aa71c7c06d85088a970e943f4451d8e36410208ac0150cb62862087c1150006043a034c35900d11456330843689fb198421d44fb8af6182c26d864489a71a7c37f44cf899e278416289f4899f0b441618b6688cb007483d42cf839a01642ec8186836307241d08057030d06b638b841d01aa14b4283416386a615dc31381b1026101a62bf813c805b207440f802d1446230440e881f00d2058c02589bd01fd00b603481630096207c40e89bd059e00b407fc011204100b60348163009600b407f881f103a26f40d68c71001a004c28a42cf805a03fc40f881d082a18f431b840901ba1514167819b08c9058e0b182cf001e01a4020881f103a26f481042cf903e20740078069008226f42678aa3059e0032267c409103a207c31b8415001e01a402089bd2189058e01680ff103e2074209840902c6004c00882810a2a2d046588c2f04b2335a0b1c6370c8200b40b184a100d2013440f881d137a00348078aa301a60b3a217c71b0fa50b3e01680ff103e207431e86370a8a2fd40d680e10a9506b640f881d01fe18f401686370a8a2fd46388c650a1a036c636416380da207440f8bd9099e208460688230826102420086d70502198c368909f0d4606b44fc8163006608bc10d8bcd056e19b441b8b6a848b346c1458cc482c7) (q (ReplayFast.packedGroup 6 0x1cbc3708bdf10d21a8411b865519fe1c6c3c28d0290d3341c3fc806f1a051b7e45686951046207c41786df0cda01b45b288451a0e1ec47d648459046207c35088448dbf20bc4118821103a2d8c36f8b68906b03b467788970c7a19042298caf0c5e03b425c883519ee3374434885708f2129c6138fbb189d225e41a88ad0d2e208c40f881d112e341c35088691f4608fc11d836904ae1f4c32586d29657198c36848978c8232bc31780ed097220d445688230c6e21a443784a7189e3eec25081ef0dbe2d52434c63d0c82114c657862f01da12e441a8cf710d222b401682910e5e313c10d8fbb030120d66578cfa8303208c40f86410c6e104c204818081db32bc0f280ed112e198c5a78cfb081200b42098281104620744568c27195209645a9883516552d4e4178823103a2ce43708b3a969f1a8c023849508d9225e3518caf1046207c36986d104ae12545a78cfb115a1a5c102872f196121a644b882f10d12d3e204802d08260a0412b8cb68fab208c40e87d5105e2d3c36f8b52996f33ec10d8cb699633e9c7d5823b11590796351802d1046208440f84130812195c36986d10d0e1254117828081db18bc3208caf0982252c31e84531962082c0f2866319f603b46138ca9115a1a5c663c259068d03b6026841b092a03b20f2ccaf19f6106c204802d1046207c35186d308261b4424a82810c5e190465784c1009a252c65881e5001a195412b8cb705ea082265bc8ad0e5e41ba4a5c661129532c6657820519ee18f432084530e5e225a0a8c0c302a132be411881d172d0546007803a81db003c0618039010a003405680ed02a1328e351846c99431bd44084c9f86b61e9a64ec19503320ec40884c9b8c6618ac2c2857f20f932562ee85c099271c8c069831b05fd323e0108436989731246258644991b1c842db80d90a0d19d63c2867483e30ba40f84c8b8c2212e2644cb4720e131f62a884f298f3142c2c7850698e715e42a286290ac131c610e820698df197432a4c6d8b6e03645ec4c6b84360812262c41d098931a620e909a98cb0ebc169841698c71f743994c618d4e0abc65b4c5b8b1e253a62bc7150e8e1f6262ac50d0e6d1cce3c28732988714347004b7b8e460c545bd4c3d9e0e30de0138e64985f009c72a4c1f843a081260ec31d05f90c8619081f6982b0c8c5884c1382ea0192606c0191f612eee5dd88d2974b11345d24c0b88e6117a604c283047d023604680010111301e3ec87d307ba1dd2602c201161d30061ad87a497cf1c842838505086a16b45f34bff81b60bfa413c82710ed2ff62c785070a16109a5fdc0d50a4e141a5fcc3650f492fd65ee850697e3168c2d6864497cf15ec2b04be3803610da5f0c5290a0a2f76001843a97b31c8428440c5818a020a233c6a708cd2f5e41d806497ab0e344ab4bd388c22f4681c84f4979f1fdc3b24bcd844208125e5c16b03a206343224bc98a2213ca233c71508cd2c9e2cc8b26978740e42304bc18b323fb25dfc43b0a1613d25dec0271c792eee414823a976f0d4c4594bb3852208ea5d2c01513ed21ce43983f695d32ba449c4ba38a162dfa5cfc4730a1610ea5c9c57d0f49196e20c865b0ca92e1e3c2873496ff2ba43234b7b86f20bfa5b9c18b01052d761be8b5c96d719a45724b6785063e825aec387082d2d6e2c5811096af1f0432a4b5186d208f25a6c21704092d1614f820496830f6c0e14b3f863e2bd259ec5511c792ca67d38fab04760a0c1b78fdd040a082c0ee4b2788c240e449f4b258b3224fc81c894e964708f44a3c1e106d2251a590c20b04092c7e472887a962f018c41d8892962b0ac41024b0f8412081c141820b161d2c4e1418208961f223c11d47ef8e2a1fbc3ec49e18a1e2782585c1dd0476082c14182049613010c00d8419001908de20c8715046d2c0e3c28b01920624cc3b14aff8a1a13ca57ec66908752bee1b4823e95f30c7457a4af78cd2008421d4af58e460e34579c0d705fd2ba647284f295cb00840fc49e19fee13ca4abc04301a206240b849498b3211824a3c30305fd24fe2cc84f6926b1c0c496c9d511ed15be29c86651579072e1d7856e8393072483041638396058a1cfc1c9073d24ae40b8b86924b1074835474f8ae21d3a48cc1c92059243e02889e0826b15c409a475580221d522a5c8170a9504be40c812e8e5f00b439748fd80862dca478c821211d231e1ae9042916b2084827478f90321e3a3c6c8190f1906160e48184830f07240c347fd902a1ff23ffc8150ffd02e60e680b88fcb205c3f240c1839a030205ec1cd01791c1e40d87068263072c098412d839604b2099c1cb02651f9e40b87e68fd7205c3f547e3902e1f8a3f4c8170fd11c0e40d8702913b22d444e48a791fa231a439c8fd10e52196453886490a3229c428483d914e20f2431c8f110c5213e478884e907723c441d48d7924a235a44cc9251131230e49f88c291ab255c46a490d923224b2430c91910c1213648c884c907324d441c49099292243a47fc947125523e64a3890c8c8f2424323462791fe189a47bc8f90c4d23d647b862691e723d431348b191e6189a1fbc8b107ed22be45783f695bb10647e240bf839a02fa0d9c1c703651dd640e87748b3f207c2cf47cd83aa1f322e9c1d50ba503d600d80f48aa710742a945158832145227ec41909f91a3e0e6868e9587) (ReplayFast.packedGroup 6 0xa0c456869d0812211468344098eba22b207cc21b03e903b60f286410c5e12e425d869f0a3101de037843d01f101be411882101da198403b806e84730c240ef406f80de33da0ecc259212d03b60378cf701da01b44118821103e104c20086570d0e082c4f282b7045e1a7c84f86d308e6095c66e89a5195103b60f28823103e190431b86a501da195c36986d1021309c425040ed80de338c08484231f7a03b41b7410983ca342c411881f08e611e436b8271185503b60f28d0b0d2a346c3f08c87198901be016806e817719bc5e2406f924a0764335806d0826102420080bb01da04241c8806f13f20adc15a88b7014e31a44a5894282130da40f2806d0506207c40e8413081e1024200871b0fa2163c03782b7190e22dc6608cb509464062076c413081e01bc07640bb83b201b420984010e8a22dc0ec8925085e341c05d866b03ca01b4320862f0826103c25d82b101db08cc3c4818108321c7c43740bb885e08e40f2806d0c8218dc317840f081202ec2dd89230212107438e886f12a222dc25d82b1009202ac076816906560414634495180da104c2008744924b07640368413080224924a5c6410c7a2a7a11cc06d0826100411c89258d3e1d1603782b684731c4c11c89f883b324944a881d9124a1d1466748478d3a211a492c94b1a0d22de411881d09dd1d16350806d0506207c40e869d108a3e9c3258fab116d08e620e81ae83b307945218ce11296344c3508d0f0cd601b41418823103e207431b862f14fa342420e8721190e1f4c3e8886f19820da42db8cad0caa197c68687450f0a03540ec842d08461094239850b0dae2554492825719a2151c11c888d111624cc7ee876303c219e6196830305f9076606a878506d210740f2806d0506224c488892f127219e41058011040e003419682470ec633442a382390a0a07642858b8694fb0794350881f103a18dc31784ed0e461f4c3e8838d0b79290e4a581e51a2624ee20c86a10cc2400a48dc69f0ca9211e5dd845c8177246c05d88471275246e4118821103e246c42387af176a2ee43378b069237207c48d8a430cde2c743d88b049487208440f8c030f622eba4dec41501511e26411881f0cc61e220c0c1e51046207c320863709422cac0c049638d4a21ba4a5c1e5115a33bc3aec69b0c8e21247e488290d3601b41418823103e08ec11f8257108e302c36b41e583ca1eac57d8a7c83cb1a8c4a5896303ca290c594875d0c7a19042298727104218dc6838cf71a0626f43c2853b151633ca3aecb2900da1a8c0168af7148607944b187271296208c410881d0c7a18dc3178d07137a14ec2ac8cf719e6340c286878517de2fcc5f486710eba2c6c5c6821b1f252ca603686a3005a01bc57b4afb915a1a6c6834af7904620742098401056e0ad425a86f6951714345e34a7d8d4601b41418823103e29f433186d304ae32c253ec06d0506208c40f8a7d0dae12544568c27195209646584a7d80da22b412b8b669487252c66e49bd8e4226f250fc5450a09286e349864693e3082c12b81dc9107220c11f49b9929a22424b1ccff0e321a8c32f8a4292ab01b4411881f103a1b5c36882410c961f4a45bcafb0fa5225e2868b7e912b1a94138804504a1223e06d850890df198c32a4869911e08f242bc0c30105131600784c483db000c0f682fe906b2d1c479482f8086277a409c8b708491f5612287648e5f3f3444946e188e6142c57b46df8b2e13da267c59710e10e3e3b08245926e3f7a0f7c04f071e095207ec903121219e2076c40f08020bec5ff89f9068101b603686571046208434280ed01fa113441088230cae1a1c016822f030103f60768641195e18bc25c8fbb1fc232fc07e806c82cf0a2c7d0406d81da01b4677409384b22ca2036ccaf19f620d420c80ed0c8232bc31784b90d2a005403684a7105e313c04980b516fa0032049c8ad01da00b431b862f081210040248c990126341c2e083910b3a0dcc5a54093915a1984422406d906a19840168823103e104c204886900da1a8436886d3093a0a04456828b18d632fa036c869106a1904657862f01da12e436f8015083200b4410881d00da334c66c809302ce2552049ccd90faa2074019803502ce27c40498823103a133c4b184090802311c7dd80b1102601241df83911129059e4b188230812100437087af143e059c5ed406d90d20a2c3208caf0c5e03b425c89630dbe1f5434a8835104220740368205048a332442b895480db0a44143828f0c8232bc31780ed0972258c34a841f005a207401980350e5e215c03689f11026135c02a849d017e07bc42085d711aa120a409c821103a204c31b840900da2f944f88a1b039a135c05f83530aee210c3a48b9507ee42dc1d280dd03362a2a397c28b0522207420984090e5e317c66486e11f76086c61982811966096459d4869906a1904657862f01da12e400a8695083200b443489b910de341c40f8b5f103a2d8420484010f621ebc5a48b5902cf0e444918167001921be3208caf0c5e03b425c8661005a208c40f86a1108a1b44369823719ae12748258b4290d31904657862f01da12e434a88350cc200b4669886f108a348242bc7af1f9d1cbe411841308123364148828b18be33247dd821b18660a04659825916711b7e21e88350cc210643208caf0c5e03b425c8823104233dc36f885714fa))))) (q (q (q (ReplayFast.packedGroup 6 0x313e00a843495fb09f43318fe7093a1b5457e86d895470e24027801d06360be417f864f0c962a8c12981f705a60f641338c4ea0f3142c08950758a1e109445d88e320ad41ce1c4840ea0df1854406506d8a1a2e1a835c6970c8d41961538299082d418606b905f85fe0d54180505d891e11aa651c3d103f2328c5884bb589b21c8457d872117b22ed428350578a1e13d2827c6a908e1410e12c8fe303c240f64268878a04f13d481387bca0772d54302846ea05b035c84e462f8aa218ba814c31d162118be349862ea0431a4c7ef501d83aa073c0574a9f8c7e075432181d3006e2a7c01f4c2b81ae30aa80dc1d5039e02b27e5c94f0d3a3f2a625c63f0c62190c31c8c4b0a1e314a550cb9515412abe1f383e9155e061a80bc71905f9403e0ea81d3041600fa7fac8bb08493fc607080df11453fae39183790fa5348e26f8d229fd30d741aa82069fcf006413e81f888cb0c6c2324fe58b3613da7f0c377082d3f660b485e303353f4601b803d09d21f327e6c3550cc607da455c2d109ae18822b1c3530aee04cc45580be8abf158c315855e9f8b1064319863508a53ed620d906c9f631064316862b08a53ebe30a81c28383036c39281c103760c020e0c72501b60f6c64381c10c1214227d4c59b09e90bbe32582ef03f13e9613d8275082d09ce1398279082d3e867fa84249f3f0f74306877710213e761d9859e9f2b1aa425a846c8f4315f43d04f9390a222fa700c5ef032d307e10d80130cba307c0fb8077040e0f641aa802c9a4f19a40fb4b4387c618540e041e983d20812121c243052e09045a14d1b84a6095413382610542105a121c21d0cba00040fa8243183d2d0e10e825104a631c45a182a106aa346a134c26904a2094c59481809a470b5c05380ce9a43181c3e5880c9a3f1ac41f083d70811347635883d907a21022686c3dd101932de3018cb699f709ac33186d883030064134818119f634340fc4d1b874e105a5e9c59717a5345e02782529a2b165c27a4d0f84a609440fa81f91a060e9c6874d0d874e3432689c6b1081e0944687c3d31a1b0b5420b4d0b8bda066a684c5e90335341e0098d03845a07d24f2c9e5170d33fe009822d03ed33ee134801903020d740fc4cf78af21582679c86511a533be273871099cf004c10d8ce299cb0ac41044ce383ea0ebc0fb4bcb8cc61a94133840507f2093c1298001009607e40fa82bd076608745e54ce180a611b266ec77b0f0215f43d44cd98c22203a66bc3ab010532863088ca099a7088c1014cd18c0a182c2844ccf80960a8c3558cad995a131a665c5b317b1332612a83a904a1331614b82e3040933061528250997f1aac37f4cb78af61c1265ac4a708c132ce3528654922f24dc48b4cb186b6327c3d4876b035d32be1bd82529953177c25047e1840a32a412a408984e2245404487e10756057c00b8196995b0814654c25107a2328e1ab8c5e9933095462f8250990f0f6c30781c298cb184c30a86fe881f1ac42074c5f85b60ea420b4c4f86ae105a623c21d0d1530ce27a885111cd309e0ea81d30026309a615c1cf03a20e240b44c27843600da605c1d5039e2fca601c01d03a2074c069903c97e70a8c0564bf1887a00fa5f4c01f02192f9631f81d50c72074c01b8015002214f25f1c7250a092bf601083b30d86167c57e4bdf8da61b541d985eb8bd61fd25edc4dd0dde0b643884bcb8db22f163698bbb89c61c425dcc2a504112ed62bc8b8d8c1619125bec5b308dd2da639182fe96cf0f543048165037d2d9639182fc96c70104061800f0f1202145b0c3b5032d2d7e02686ad08dd2d761ad8c010f521dac56b4b598afa1e9a45ac365116906162ed8b472056417c3f4818506e609725aac48d19452d4e38c831905f52d262c5813c955f2abc0984b438cba07ca59dc64d0d0d2ce61528894965712745f14b29808a09441e98252963b1c2458383e10ded2c1e38486fa95f7177c2f2850695ef1c2436a4ad78d424112016c02d18c92ab60168bca955700b45f84aa9805a2d72382c02d0e0913ee01684fa839700b40e54a8b805a41e2463c02d118d29f6016907e8c8b00b43224417805a105a53dc71105b2290e1328250904320845774a11828629ea502c6b10ca9105620a86e893ff109c216892e93f31cdc27a89e591ca24ba4aacb1f09e9228e451842492a3086c103494b8a223fb24a1c601079e42124a0ca3902322812492ca2d023627fa491c71b208d24265428adb02822e7245bca27155a051455448ad9556045c50848a1818600e2438c55116fd211601081f490470dcc11f41ef8d5e07ba410cbb102822a6a40fc04f01ae05ca40ec59d1f8d1f8602280868f13003c450475f9fba077a3aec94103bd1d162cc84f4848b1434212406f848a01ba320c0430312022a1a3c257068d18f600b818901a2044a31bc04d016918be3fc88a48a331544438411f959a2afc08f8a0a885f3ef421344138f5e2b5a207c05304a5102602982548803011c247846c83cb2424481418184d200640fa40f98eae1ff2076c01f086d01de00980f880df1fe43af406d91fe0dba016c1e519de01bc21e806d0c7a18bc209840f080200b420486490c9a198c3308181001e01dc45b82bb0082030c0068039015e06fc068813c80ef01dc037843d03ca01b4320862f0826103c25d80a701da08cc01d440980da) (ReplayFast.packedGroup 6 0x1ca42bb835316e22ea40c380dd065615140eb841f1dd9061e2ed8817123206a40e441318e4e05e40ea89e903a6285c0e78acf21ce18fc206840702fa208440b85db073a0fc416682d1160a2eb447886c7157e2e74395857709a201645b881e3065603740c381c910d6068c5ca8130873b05f441085db03aa27a40e78acf0c62190c0b18bad0d8e2e742688059073a13fc46b80bd0902023c04a809708aa2d2c5d086ef097d0e760ea89e902fa20840b18bad0d8e2e7435a86c102f2074c50b863f0c7221b416780dd01c22ea429f87252021058e2ed881702f207544f481d3142e073c567899d21ce18fc20681c503a2058c26b8abf0f5243143358ac3124e24a44ea8749117a43c41a28b0514c622d48648b9b00f615d430088f682fb101c31c86b90fea1b2c4ce900282f3439c1f683ef074205f41ce8179074a2ccc5b88bb10d8a2eb40ea89e909ae074c50b863f018226ec3a485710aee249c5d48abf0e0e19ac29a50598fd6134441a40ef85a2135c0774aeb83a207544e58a7521ce0b241688a510d8a2a5a547c63107fe203c4068713123524b63618ad491e7135c4968ac291ab134402c851b91e62354240410f839e0744873907b145623b40a185cf14021c9c0e9873d0e7e043c5658ab70ae203841a5851a91db439c5158a0120f61c9c0e781d103a625d45d7807b151e1cf439f810f14e6297c2e485710696038c28dcc750b36146c476885b216d2a3e0e781d1145e0f3c2fc81d5138618fc20681d314222b542e687e312a6256c4b089d50ffa1d5c3d3866b158643b453b4a2ba0f61c9c873863f081a07540e781d103a605140a389bf12de2ebc03d87b90bee0f0c5158a4107321f944a9895b12c227543fe87570f4e19ac56190ed147928ae0e781d303a227ec39e873f021e28dc51580e318e90c2e0e781d121ce41ec4be8baf00f628ec1e08a0d0e4e07141b590330e7a1cfc5478a610696038c838905906152a5e0e781d1152e050457550f3a1d243ba878c34f018205f445e50ef8c7e10343d381d503a643b633f90eb8cfa00fa874c64308221c4c3c8891b0e212ebe31883ff101e203434f9084957f439c55f8bae9043439c0e781d110412e0620883ff04a6093c02582bc95db09ac1274abf839e07445764a63a1ce073c0e88b81157e050c53150e7839e07440b68c96a1cb011c23745598c7e18c42ac50e384b22cc2870c4530071437e35087d90fb61b2635086c916ad437639187daa1b71f6404f871b1941059e34b8166a1b3195c3508709208a43543e086d0a1af1c8c8234c77850626f634989bc987730ec0118c76a1ab1a7c38486f8a1a71a7c822504f896a413a868c2d10e0524d616884d712692ede2bb8bb6a19f1fe43b250cd8d46011c24a846e8b3f036c5ff859f0a0d432e11781f495e30a9410244bd897a117a423c5971f8d1ede2538291108d104e20987b70f622bc2209c413159d431e14180aca183216c41990c0953718c432184b88d1f2a6c26b82d111660fdc0bd817f0e922474347819f02612a6e1688a9a82c70b442bb8353074a058c54dc1a9034e068c1fb8749123a2a6a0b1c3a50bb6135c168857706a622cc31381a5034220cc347817702c543164ce81cf159e07441e783c700f643245c050bf923a1d242ba90c49a5318fc0e7834f06962a9c55d87431169259631f840d039e25944af87fd0eae1e94393873d218d119e31f8631081a0ffc3b687a708ce1e92550c1cf130e07441de83c3158222ae864807a8ff70d3c16683f715421d2485f47e7839e07440a08987219201ec0ea89d309ae0e5c31f840d038a15cc3d38c0121562bbc04f866b0e4e34a43f3895b12ba275447d87fb1155432631f8631081a0ffc3b787a708ce3002863c7e715dd431626a90c1a16e42fe0bb80c095430b3455090b68aa71c7c06d83010eee154a85dc743151d42e60e781d1028e05143db8a40a16307540e789d105a22b42857c1cf03a22b4c0a18a789423073c0e88a10a15b07540e789d109ae132c56886eb159128060e781d103a628040a18a0a95371a3c0bb8130953307540e281d103a629d454d8a991396281c54b836b06e2205c1a982d109ae22f4494870295db2a640a08aeca15705042ed8aee941b073c0e881d3141a0504503487382320d1443981b2a067073c0e887b90f62208256ac1cf03a21ebc508ca1115a91d0631886430096014c25f40f181e204f233dc33d0e3e1a9c400877b0e820bf400582070caa0d9432f867a8e831c7c19e86a7100242ac3bd90a520660d8485790ad0fa20e0c30182070cf61d0432a841b083a16f41048639053e105a857c801067a1c7c3bd873f040e19ee19e871f10021dec819857d0f521a9c85683832156339433d88f10442195437b841720ee106c32184baa15b0cf438f877b0afa3ee484a87daa1570de47f583b305f542a61aa83408fdf177c3f74b618bc62d82853c0d301ae184c0df83f907f60f6c1ea832b05f5427e06b837705fd42761ba82ff000e094a84dc25903b94256301855aa1270a8c10250918d561bea373c2910d2e1b9a233c80d08ce2042847c60f037d33863588ce08a6b0d843a187a88a5f14bc29a8644a11b1234237508b8d560aac12a50898f9a137c27586fca10b1c4c0d750838e3641fe35087da994b3f942cd8ca4a0fb11bc26c8470a0f71a8438a87ed0fb1)) (q (ReplayFast.packedGroup 6 0x432455f41418f5618c41ff81cf03a2439c41080bd14ea1ec403d880d101e1b744be863f081a0504378908515321ea43b3904482f3074405e8a750732205c0b181cf14760f040e98a0712fa439c31f840d038a1fa44a9895d12be258445e834506a60d2c5348abf14c2432403d86010ffa23ec3ab857121761e920b1c1d1017a29d40e78a3b0782074c50381d5139625f4873863f038a189430f84d109ae132c4848a9715121b1c35986c3104229540a087e912be22f41a7834506a6291c5348abf0cfe32c20a0d0e70c62073c0e883ff0f561ec4098c07b0dd6203a05ed0e703aa073c0988a0d0282274c0bc817d02c60fa41b88aa1157e15dc05e88212156152c4ac895b172a13fc85b813302ee008c05c40bda1ce04c4506814102f205f40b18aa1157e15dc0e781d1078601ec1df8ab3077a2b041b681d513a60e5c31881c50c8605fc54b84d7030a22dc36786cb15b601642ec81b1124e1d2446c88fb017a1204252808f08aa2b7c37a84be836307540e789d309ae261c318841107fe1c1c868866f0dba2a9c0c3c80f1022080449182b6830b135c02b825d11361d24060417f839e261c0ea89d30c6207441ff86c30d7a1bb43628adb011a203c4088059124630820bec1d5039e439c098814113a6074440d8817152e2bbc36186c515b6023402c8c0e82f307540e790e7026205044e9863103a20ffc16482c305a222dc5598a970d6a1b140bc86ed101e20440bdc71b0fb105e60ea81cf21ce04c40a089d305a22a5c0e882c9116e1b1c56d80590d8a42ac41086c10d6a261c1cb8a0d081a101c04f84130a9630c44ae827d06620b3c163865501ba2aec38c832a82c7073c87381310282261c1cb8a0d038a0744203863902c6186430e856b0ae215dc2ba8ae715c62afc56c84671a5201ec45e89650f5640cc39e87f482c7073c87381310282261c50681d102c60d141a9834b15822afc55d90c900f605bc41090ab2066152c4ae895312c205e42fd8ae70ee243bc3f38a9682f307540e790e7026205044e981c511f6135c3fe8a970eae43ba0b7c63f080e18e42b9873f21061fd20b1c1d5039e439c098814113a60e5c50681c5115e22f483883f71132235c4ea895f2056247485f81630ff605bc0bc88b302f642da0bcd0e7026205040e78aa715b207544e983970c86104430b81790e062a5c340871102fa20843f484130dd61bb44168ade82fb07540e790e7026205044e98397141a074436286c3116e2b6c02b825f03623fc42414179811e073c8738131028218c432186dd0952130456f416f838a04c41cb907102c622f44af88af13aa13fc0ea81cf21ce05044e9863103a20ffc0bf80bd0c2e015c02c88b712121b3c3638821152e1fa486887ab08261b74407416383aa073c87381310282274c1cb81d109a2135c4848a970d861b1c41088b700ae0612098d0e703aa073c0e281d10c8610440e9899d159e285c4f481790262058c0c38abf103215dc0be865f20f62a3c03d83cf0d1e2eb40e4866b0e221a7c0b7417f915e22cc27f817f017905f60e98a17030e2afc2bb881902c605e40ea89e9039e2b3c87381c502fa2eb416884d70d1e06940d0856282fb073c567899d21ce18c40e8864308220ffc0be83cf079601ec5a586ed0e220e7640788110e362b5a0bec1d3142e061c55f85771032058c098817903aa27a40e281d10c8610440e4866b0e2205f445e839d12be2ccc02b8c2d011a1b0c41085db0fd505f60e98a17030e2afc2bb8819026205e40ea89e9039e2b3c87381c503a20b241618b33169605f436386ed10422e7403d85db0fd61344300883483932064495878f1762251436288bd05922cca0c3c163026205e40ea89e903a6439c31f840d038a43140c38c170f5219ac0778bad11e243aa0c3d0e7218a058c098817903aa27a40e98a17039e2b3c4ce81c503a2197c83d8a8f00f620540c38bad05a21a3c45e861d0ae2257c5d487eb0e7a2ec20c3c65f133a43ca0b1c13102f207544f481d3142e073c567899d21ce07140e883f3068a0d4c1a58a63157e2dc4864807b0c02058c39f874310422ea42ed857101c21fac1cf895d00ae016447d8b331212135c3638bac82c7074c50b8353157e0d14531834f160a0fc44ce863f081a101c31c88f116ba2eb43fa8163104104c60e98a17133a18fc20386390e4e061c5d887f502620d141a98a6316ba2afa098c4070c721c9c0c38bb10fea1a840e98a17133a18fc09880dd01c22ea42a2853f0cc206a63908654826307544f4813116660b240bc81d3142e439c0e281a90c4618742bb81b1157e0cc486283f6835307544f481311666015c16481d3142e06a430f89ba835307544f481d3142e04c4599805702f22e3a0c3c1d513d204c459980570592074c50b81cf159e439c2ed81a9157e15dc1a9818701ba24640d08aae830f06a455f872917521cac5b881d3142e0d4c0c381d513d204c4599805705921c9c0bc90e70c7e10342038639065615140eb842904be2e6c85f889a83531c9c0ea89e902622ccc1648163175a205c0bc81d3142e439c31f840d038a1ea486288f10cfa2c145cd834f217e0fda0c3c72703aa27a40988b330592058c5d6863f081a2e740c38abf0f5223c433e900f1609061e0ea89e909a204c4599805705921c9c0bc81d3142e073c56790e70c7e103420386390e56) (q (ReplayFast.packedGroup 6 0x1b241198b5f02c60822096c1cf03a228bc0ea89d106a615dc36e90d1218224a208fc64308221bac388410f839e17cc566861b130618c41ff866b021e1c1c56887091022203c3b98ad6821f19ac0e785f5159216540e88a2f0b9e260c50083530aee18c4203863907fe247c4908b4720c6152c3c68a110eae1fd43648ca121b2204207cc0bd21ce18fc20681d5039e07140e881d301f2050c2e7814513a2282c4c18ad3023e043c45a87a911e22b14335812d15a242c42ba881b1586249c85f88fb068a17dc4558a62821f047c05e90e701f2050c0e7814515a6260c2e781d10c861044393865f20f62a3c087807b142217dc56a83a50fd6254c4b0813507d642c43ff867f0dba1c4209ac72701f2439c05e81450286073c569810f14220e942e787eb12b627544a9896103a2197c83d8983151e01ec56a85f7023e07544e8863f081a04d41f487fd0eae1e9c335867f025a1c1c56841358e4e03e487380bd028a050c0e78ad3021e28441d285cf0fd6257c4ae81d10cbe41ec4c18a8f00f6205408f81c5117a04d41e48a62826b205432f81cf1306074c50581d513a218fc20681c508220ffc85f88bd158a0f343418ab10f4e0804389891b056e1a94658411f817a439c07c8143039e0514569898303a6282c2e781d1154a047c393865f20f62a3c087807b14222b541d287eb12b22e5409a8acb0e862adc06f8c75035a2f9208fd0e7017a03e40a281d3039e050c0ea89d1059a2b4c4c1863f081a07443d287a9025a0504060805700b222dc56386cf0d76411450887670ed61da438d8413023e32420a0c1cf03aa2744206863f0f5204b433581d314160b341a7863910861d245ca88c3124e04d43838acb15a219f45628575088a285485b412d89ae1354568867d158903e605e90e70c7e10340ea81d1028223b43d480f902fa28044e1812d030a135c26a8a770cfa29b20c2c1d503a2270c52282cd030a02fa096c1d503a2270c52282cd069e073c517840d0c7e1ea433581c5080e067c0d281a714ee206c56180ef124e24a448e8889025a085406e81d7060e0cac52f41a783aa074c875418583aa07444e18a45059a103431f87a90cd6074c3a489270e0e43ac53b417d881a18fc05e88ed0f5219ac87381d5039e07440e98147144a05f48758a3c82fb073c0e981d121ce02f40a389fb03aa26fc166834f09ae2b0c49389290e92222405f8025042503e687380bd0282103431f88ed0f5219ac07c88b502fa07540e781d1138628bc53b82d109ae2b0c4938749012202fa0bec40d0c7e02f447687a90cd6439c0ea81cf03a2074c0a389bf13f628f451884d7158615d449388a7088505060e781d1215e051c51f40f9817a18fc20681d101f229e447688f081f302f4873863f081a073c0e88147147e28ac47840bda1ce18fc20681d503a202f44be8a75139603e416482cd05a229445238a970d82050455f88f10cfe43a43d34141817a03e487381d114ea07544e582d1152e2bac41082c914a21b1c54285d709a21b0435a83f107ea073c51d81d3140e25f40e28577028204cc08c81a314d223ec4ae812f14c20bac32a4141817a03e4575882103a207544e582c914a2439c53a82d1152e1b1c54285d709a20fbc1fa81cf147607144298b95168e23d43f485ff02822a220bcc19f034e0b2c099416f8aee0d4c5cc41638c62190c20883ff0dea203c15d84bf0d921a843a0846e81f307440ea80bd1396073c51d809101f2058c0e880bd14ea439c0e78a3b0782074c50381d5139625f40e284070c7205bc3d5836b0fea197c547807b102a0c2c0c2416f81f2058c0e880bd14ea073c51d83c103aa272c31f840d038a02fc3a4816f02fa2afc3d281790ae641ec5308c1907260fda0bec1d103aa02f44e58163017e1d2407c8a75039e28ec1e081d3140e18fc31881c510320d4c2b183f70232046c1ca839314d22a4c5288a610aba1ae436582eb202105be0e881d5017a272c0b180bf107e25843a48a75039e28ec1e081d3140e439c3ab816f157e158c08c811b034629a454987fd0eee01ea0b7c0f903a202f453a81cf14760f044be81c502f205f41fb83950726294453086b90d9605bc3b3865482fb074405e8a7512fa439c0e7881b102a306454b807b0d421f0435e865482f3074c0e880bd140e25f41a2834b14d22984864816e81f3058c0e880bd14ea439c0e78a3b078207544e581790c2e05f40d8807b039202fc41f825f12c203e212fc17902fa074405e8a7510420e6440b81cf14760f040e98a070c7e10340e288410e922d1c1fb87e506a61c9c3d28abe839306c404f81cf03a2439c0bc817d017a28ec0cf8c90836307440e790e7104205e42eb8909017a28ec0ea89cb12fa18c41ff81c9151206c404a8a5d0dea3284407871b21bd06c605e81d1104205e40e7861714ea0e6440b816314760f040e98a0703aa272c4be81c5036107260e880bd104205e40e7861714ea0e6440b816314760f040e98a0703aa272c4be81c5012e06c64398a692192061655f8353115e05fe27f80be82fb20840e781d1017a28ec0ea89cb14ea25f4873863107fe1eac1b987b10fbe050403d8a89101e203404b869f210a316466a82ab016505e60e880bd14ea20841cc881702c6073c51d83c103a6281c0ea89cb12fa439c0e281790f6201ec0a08a89012e17fc4398bb714d2) (ReplayFast.packedGroup 6 0xfac0ea89bf12de18c40e2841107fe043c47b89d5026a28cc0b788b70d8a1b2c51e8935025a1b740c38a2482df016c12e4135821e073c0e886c30d6e1b3c09a8a3c8287073c0e8896f080e18e42e685cb0b9229045198a370d6e1b2439c87f4826b07440ea81cf137e10441ff812d0e06289436e820117020ada08fc1cf03a2439c060807b01f202f405f814503a6051c4fd857703aa26fc4b788190c620ffc08f8929026a22dc1ca82c90282187c2e685cb148228cc3618a3d0e061b74364880e8283257c0e781c503a2189c3f4810f148104d60e881d5039e26fc0e281350c4e134426b8a330d8e28f209ac1cf03a204d208fc0f921ce02f405f8145039e074c0e8814713f60d4c0ea89bf1032071409888b7023e04d62e685cb14821b3c519411fa1ce07440e780bd017e051c0e280f9103205140ea89bf03a627ec1a98131116e030403d857712de18c41ff811f14821ae436286cb147a24d436e8b57101d04c61ca82c91179047e07c90e7017a02fc0a281cf03a607440a389fb06a615dc0ea89bf103207141cc87e9117a257416882c911f628f445b84d10d8e28ca060c0f921ce02f405f8145039e074c0e8814713f60d4c2bb81d5137e20640e287b90bee0f0c0608a410b9a0e643f4895d12be23ec45e84d109ae0b245198a3d0d8e22da060c0bf078602f407c90e7028a073c0e981d1028e27ec1a981d5137e206431f81c50c8603042e585c9146628dc36186cf147a22dc1ca80ef0cd619b4518842908a5030687380bd017e05140a3810f078617dc3dc87f701f2073c0e981d113f615dc40c81c5080e22c44b087fd0eae1d6451c80c10ab1043e0e881d5039e26fc26884d714661b0c51e40c18e4a41fc2cf40bf817a073c0e890e7017e197c83d80c10286260c547807b0bee07544e885cf0e4e03e4500857710320714087847309a2016446a88fb0b3a16644ae8c311a321f8c046871714221ae432a410f817a439c0608143039e074405f865f20f6260c547807b0bee07544e885cf01f228041a9857710322b1c08786c70d6622dc1d08057171e037c55b874f0caa1cec565410f839e07544e881c515a242c409a40c1839e074487380bf0cbe41ec4ba8a8f00f602f451785f903aa270c39380f914020d4c2bb8819038a03040878a77023e0fbc1648a4b0d8e1b1453790591421047e0e881c5140207544e181cf145e17e40878a77079e05e42688141125a29ba087c2d109ae05e2060c1cf03a228bc87380bf0cbe41ec4ba8a8f00f60f3c05e81d51386280407c8819038a17342e585c9034a28445378a7314ee1b3c3a382d11496297c1cd811702dd02fe87380bd023e043c0a181d10b9629bc2e48a7303aa270c0608a7701f2280404881d503a2270c26b82d106a615dc31f8639017e210c3a48b95124e42dc56180dd0cda15142148a6c823f07540e880bd21ce043c0a189c3018229dc26b82d10bf203e450083530aee20640e28178818307540e880bd21ce043c0a189c30bf203e450083530aee206431881cf038a0ffc0d28131148a047c31388fb1066216c4ae818514960b240608a6f0d8605f45088a550f561ebc459807b0796203c3768a56830b06940e88a0106a615dc20684070d8a28440978a5f03c60cac06e90b6818307540e889c30592016c060417d834a074436386c314aa1fa4508411f817a439c087814303a204c452281d5138603e450083531032073c26884cb09aa29bc5388a6d0d8e1a04525811f059201ec1e7817d028104c687380bd028606940ea81d1138617e407c8a0106a615dc40c8631039e07141ff818509a2132c5378a710d8628440d087ab0f5e04c20d0c14303a207544e181c5140217e40d2818509a229bc3618a110d8e295416681410fd206844ac8b95026506960e885cd0b9628443618a6e830b0b340bcc17902c7189c41980be828307540e889c3038a187c2688a6f0d8e1b0c52a8a11117a257c3f4410f81f2439c05e8a0106a615dc31f81d5039e074431c89d1145e173c087807b030a05f426884d7158e2b4436386c3116e027c1d0805718621d3c5c7849d13362b2a087c1cf021e2a940ea89d101f202f4873863107fe050426884d7215a2b1c5688811101e1acc361817a828328040e781d513a20b340e88a2f0b9e260c1a985771032071420386392182257c49486270b2a17d42a58ac914221fd43e0812d15a22b5c08f412d8cde2b0a087c1cf130607544e890e703a2190c208810f21620b2416188b715621b1c56384d1030a058c3768710821f02f40e781d1145e173c0ea89d101f2439c50083530aee20640e2810f00f617dc0968ac5028205f40c284d109ae132c5638ad115921b1c3618bdb116e284455883a10fd20f346444185a1ce02f40e781d100f605f42fb8a2f0b9e03e4500857710320714203863911f625742a58a110fea1a8486e417d880e18e43d587f515a905060e781d513a20714335868102f904b626a812c821f02f40e781d1145e173c4c181d513a203e48738a0106a615dc40c81c5021e0504335816302fb23cc56841638c620ffc384839c8283073c0e88a2f03aa27440e28643082205045688711215a04b20a0c1c5026b135c096d0c10c4d043e0e7898321ce02f450080f90c62103420883ff0c3617d42f98ac9159a043c08f8ad1025a20444078a9b0ee61ddc35087d910de)))) (q (q (ReplayFast.packedGroup 6 0x54a3b4c499019a021a39ec6971091173e285864b0ed21d242e787670e7a076a383c7070e911da63a480d50ecf37242868dc28e93372428b8d828e8718ec2b0474187c21dea249c3d1082d122624484928e7f089c10346c987a21c0a33ec3ab032d186e43e82831642077a2fdc7c70bf5186636b808b075a38022fdc3ad0fe9054e0a985590cfa17ec32b864b01aa1864284858f0342186c17e8369065a13146c586271b2a3f7c4308937029e048c3a146198e82035439f84f9219a195c2a380170d92192c32481a10c360bf4199832d067218643a4874f8e76373c34b8db28e933f7c49b87439b92372c4fa8dc48e831cfc27c90cd0a462ce432b854701aa192c32481a10c360bf41b48561065a183430586ff0506189c7ef8849126e20a411f8db91b6a27d46dd473f81aa192c2e7873d8a0e15fc30184830ac11cee34a869d1b6d1c1e00b87068e7311c483e8b8c8e0f19340ae467d8ab219f40a946278c4e3702381c3d304111bc632482af04120f7437f46cb8d96105a375c6290c561512371c6350c761512365c3370446081a35ec64b0c921bdc35e87d0837b18240de46c38c921c2c14f86fa8d67372c3c28dc48cfb195c20f864b0c92036c0d082fd0666120c33f83d10392366c37582150d86177431d863f0c32158c33e86b30d961b8c6e58db11b8e371434b8fdf1b9224345c346eb8cae192c2418d9b01b60bf419987a3083e19fc27c86e316f237146e487851b951b8e6c183091b911b2e324870b0ded1aee28286bb0a111ace1e880db082e10241bc86b28ac716cc2da85628c33011430c41c387be070a364c1d303a2042a361c215074a1aee2ee85448d7322fc21346b787c2203a359c5c10c56180c50f468f854a332233fc0db074a31cc283461986ea186414b84168cfb12ec302860b0749190613f8277082d18963028b390112137c260461986ea094413184168907036c30c41539b861564241864d02a637043138fdf11c623f43a28d9482a7005c3268152890737242ac8d9b0c4a37046c18627001e120a313c6950d3a371c59c8db089073fb4241859900863652312cd9b0cae43342c78d831b8a0c2482b862391ba18867ee8fbd11fe077c21286730e69187e400877a8c3b166422f461b81a6186619e82fc8c2f089c01e45d98c8e10b42ec45ff86ca1ea22ecc6490ae2252a2e1c5c30a1a17646d345fb808e19343c345f981b60bf22fbc3731f3517d61b481a08ae3163c2b845db8bba179423745d98a1a15aa2ebc69d08c1173e00b81108b9b0e2c0d045cb8b660e545da84708b93163c1d245c59b32009c6c345c39b56009c6c7454387122bca2a0c5430c6615022cfcbd108bd164e2cb8fec8aeb1a6434e8dbc8ae7165c34c8fec8ae34024237414784da051a249c4930c8915ae0138d8c8ac70e4424a840507520eac05fc0470c9a192423680bf011915666d1854b804e362a29acdb10d36373227fc6490995135e2518b4e89ab18ac2df44d188da11c4239858f1ff1132e7f686db0953163c252c47308dd120e28b83091fbe212436d884d10fa11cc233c0eb212e05d412b808a888b0e2c48a444384c60a6c128406f8d2601ba209c81b11e503be0e680ee88130f447f043f7838e250a1fac69b11050fce0218aac830b198c0c243f18cce328a121c24904850fbe0298d1281130114044418187a60602162c7e10411050e26c814281830b1406043ed86ae3f321f5c48d20750fa606b8aa287cf1a9c82443cf852e2d321e6c00f11410f263328be087871a9457640f18b0a03c21e0c6a321190ef6332801f0a7241a21d2c725111d0bbe00182ee8743005c320439f808e41721cec69f160d0e6e1ac813c8733333c67243978d3e2c721cac6ad16f90dc60258c0a86db012c5f9436b8cba311a1a9c2a5197d0d3e1c4881e86971a7422e4345883a243a198c5db0a9505e6358817881f3198c07c40bd87ae02f2185c3db211d0b462c18534859f012c84542cd8cc63f9a165c3e320dd0b261f18fae858f309c60f425f809e30aa12ec6611655085606d8be284270d9c5a441c987ae34820d8c6b10811069e3928fb8834b19a464741a18e4a2ffa0c3c41b14090616135801303f105f60fa800104a505ee1b1813c82f3014c237416f8e121a1a0a3c6af195d050e31a863b09b610dc21a86650a7d05061ba9064826b171431485c282631c643a8412d880610147c8411f8bc21fd2087c2d3056903e600c827d03e903063718620817f137c4ef80ce817b1f2c303880e80f718c40e781d107fe439c05e80bf028a051c060807b025a043c30b861b0bea28d407c8a4107321fa44ad89d5023e203c40886a102f5047e0e881d5039e26fc36e86eb21a228f207cc1cf03a2439c060807b017a02fc0a38145025a043c2c9861b0c2e03e40e989fb06a607544df896f1032071408f86a10f821b2432a8a330d9622dc046805b1852120420788db18420db4098411f880e18e408f412d839e07440a2814712de101c31c87ab2172047e5d787f4821f073c0e890e7018201ec07c80bd017e05140e9814713f615dc0ea89bf103218c40e283ff023e0f9c1df8a290286043c52087e912ba23ec26884d7099628cc51e8a350d661bb486d880e821f03e440c90e7017a02fc0a28147039e074c0e889fb0aee047c1f380c100f60ef451683bf1452050c0a0889d06da) (ReplayFast.packedGroup 6 0x19243e0865f1b923ca448484b520d63dda1a8c0d3128903be011891f11f613b420f80d30cbe150432b89450856192c324800711e2243c41983091212429c43d892f0472425c39b873504ae0e8c40b835104a6094417882ed17b6348c5b68ab916ee278c1e3866f01dd23c66c1884311e1251632f87ea91f7366c42188fa921f3724421890e92870c2431049398cbe3aa248fcdc11086247a365c2a10d9524d606b8e94925b034c6f6492b81ae034c6f2492981860212442c3491109249e2a88ae913e924864728938923f009c780491987b20ad2487c0271e112426003842d11ca12a621384a909e92416148823e91f7009c75e48f58c2a06fa416c007096a20b2479cb67143123c60138df691db034c6ee48eb98ca06fa46dc6611bd5235e28884f491ab0d6c3d448a781b6229a461c4730f1106f646b88f6837706f40dd82c90fb522f62878812916f055c14a48b599ae170a458c50d0e89186630c8fe2915f197c3308ed49157145c31048a781ae38da450c0db1a8d227630981be90f3034c43c489b841a426a44cc309208505660ac8194911f0f540df403d806e174c01e48838a1e220a444c32d177115c62b8905691071434707487981ae379a439c33d040d21b62c08585079921ae2dc84709087001c421485b81ae38ca416c82d08e1214e2c78fec866f0cdc10440e9825203a2421c3711083192441ac2a3195a29aa419c50d0f8120b616782ab16ce02d240fc20d04711f9e01c8037087a082c4d24749963e08e2215c749025b035c069812d0fc218a4316862b16c613fc215865708a513fe061800309fd19f61c58252825b192c32f8661214e04b227fc3cd02f705ec01d412d8cae13fc06b80d30006001c32580c3015a1f9c366849f0b86020c20183b10cfa0bec09685888fcf030c001878916c618cc31a86390f96114c15983cd00760d8c32047cb8c5218d425c44ff81ae001c32484ff103d18667c9842689ff197c27f45898b1200da27fc4ff01b612d47b386191e46035c3e580d30c9220cc79f848f21ca1f9c416483381b63da40698e19083e145c2a0883304ae12543c4483381a6036c70c83090d2e398484b802710f63c0c427878d161e03a42af82e9023a2dd240fc471000e207a416d0e50966030c4164619895a12d430c482d81ae036c001800708c616fc2f180848c33035c0698003000e192432b849504e2245453d86189043145c36d44ff8cbe13fa40fc0c30fc2206e30480ae9033009c77b47ff85ae105a3fece1d121638823fdc33d14d51f8600387e08fcb0cf43be44ff8f96035c069849509fe1f943308f448fcb19243f286611c291f9628890e50b1e13d446e884b1fba119a27fcb4f096a001c3f58495219a163c27a88dd10963f7427f87fb08ce3ddc34987e51efd1fee70e86930fca388a233c003000e0c2423347eb8a1a143c70f47e984ae1e223e5c0db0f963b6a3f3c4630fcb169c5b147e3867a08223f0c0c31f761f7c05747cb8cbe1f2a3efc3df037d1f2e0698ded0f96198476847cb9dc214443e08495219a12d42c78edf09ea23948358ec704e21e223e0c0070c9213423c6c33d161d1d2632f87488f0f0ccc104476790020d023a4c0670cc236fa2c4c13d0b1200ea33fc5790a7909b6325864904da4272313c6290c66156a2e1c083010e17b40cb4489882e41dc31f855a88b3127c32242af8c0a32520a9c4730db5051e1c88300817f192c324837f06020f6412a40bd86ea0ebc129406782a611642e180bf01b6192c28585050a0e051c31380430912195c3018067017a1582033c0170afe15ec0868067007102f63258555067a0abc2ba81a7017a1dea313c489002e1d9c2e1457586c21ea2244c749017d051e2e180db0c9602fc2858507083e19340228147092a12245a740bf8606195c05f80470c4d0abe18b867b067a069c10482af072102fe32b8303017e189a0d5c5751ba21a6c6d941478356051a2e2c1d103aa020a0a3c915074e09c43248b291672036c325814706560e2417385c506c21bac4078c950ef619fa2b1cfe9082d09fe34d836e817f170c06d80bf092a2d3c86684890c9a110406d832b07f60ccc2b181a6817f125420283b104fe02fa3bbc33304051d9e06d864d00191d762bc85448b871d9c18185c30cae189e6cd8dc90c4e3714383c62106dd18962cc859e8c47082c0ef45c38606195c866858f1b3637246e18dc50c4613d2244c6051672189431a84c0828f051c195838b06660c0222cc1530606193422c80db0912170c6cd8da30e92370432b8dc5041a077c7ee836f0d3a06ac6d845c581b614142838603008a09c448a88eb15f6178c007808a8b87036c383448982a6116406d83030c92366c6d18dc90912370432b8dc5041a27bc0ef847310f23f74486836f001e2e1c39a86950d321a746e587831b8e37346d885c5008a09c448a844306aa29f40454489989a368c1818649008e172c6e686571b8a08340ef88791fba24341b78b870e6a1a4c34d8dcb0f06371c6d88271008e192c3248251081e0b9c3be877b0c1a155437a848908d911662e184588c3f08343ae45c58c96187a22cc1530606195c2e28d9b1b46370c6e08dc5041a27bc0ef887b1fba23941b7845909e9171632b90cd0b1e17146e183031b463714106895503bd1dce23989ee8ed70f6401645cf920a022a0a9c5590b9e)) (q (ReplayFast.packedGroup 6 0x171e755850f1ef229b47b044f3837a034c71081bd01de1bbc1988a9913a106f60de80ef0dde0cc4279854d925624bc2a880d30a9a38a452f8e2e8a9b3f9448386990d26272a279c0d7037a03bc37783310a1e13cc2a4c9091d4228f443844f3837a07260e486ee8663002c5dc82f50ca907262878331039112062cd8f62866315445bf8023066234146e68f630732297c7bd43318d321a4c6758dc107323d720e4c50f151d06f60de80d301de07243f541bd837a24bc2a884f311ba3f7437780d318ce03bc5178a071259072638c8186837b0cc44848331000e2984287845509da157c06b8e6b190a32047d488dd1f7a109c2128473099a05e430285bf0b8e176c2f085e31f52238c0e484810a9a15240de44819f52238442f88e30b363f7c24081771fde1ed454841c997d62a347ef817703910cc60038a610a1e1bbc276855f01ae15444f084f308e6237c4718179126618142df85c70bb617842f18beb151a0cc47568fdf0d261eb475388890ec90cc628784ed0abe278427988dd1f7a1094266847302f211540bb89d10393120446c895d06621eb43da8bed03922e9a377c6ef13c6034c54bc0271bbd278e37780d31bed1bbe35286ef13c6143c0138a8f9cd615cc72f49e39e161bbc2878a8f0aa213cc47189e2951f392c2b98e4493c73c3478088bb8d323f7a377c0ef0016195417b86ef1176278c1678a8e91771bbc00380ef0016195417a8a6109da157c06b8a8f096a12c454b80251b151bbe06b88bb08e605e40038a610c0a13b42df85e101de002c32a82f704aa2a6c3778a8e953711cc3684a978a1e13b4197855113c22e2c23985db0b7e05e2547ca8f152e274254ccf790d263e0254bc0271cd61a4c7324a8f8a1e035c45d847302f2163c82b88e31e162a3c72490211c952a3e2a88b7f1e0e1a4c78648bb8a1e278421388bb11c62a3c2a88e311f52392a547cf1d1f523a42542c7ed0da11eee3fc87ba947b28f434c8eb68b271a4c2c94a698d4a29a252fc69514bd173e866849504fa173c1664a7987fa1dd253bc7f907e929d618e82cc94e71c243444a718d32212250bc7ed142d29be28b8b8685130a246ea4a6d8b321a547f64a178ea61d342ed8a1694d309c424a86d491df1a4c47749c38d26270a4adc7ed12b641ea530c50f08da11c4239858f14c1298e3f6875294c33fdc82b4a5f8b32146252ec21d03e9295e34f826b1981295652a8f370d263cd252ac69b0d2e3e32528ca4b1e5e1a6479b4a4b8d361a747c24a478bc21b42522c19f029d28be3528a2e94833ccc3498f30947b1a543498eae947711e451cc2591f9528ce3ee86d8946309f43c44a2f8006001c1358d0e945b40346c74a2b8d32165c8064a298a1a3e844584a258b323c4a50fc6970d3a39ba50ccbdf03f1285e2c1853c942b035c71849d18a1e2742508c50f10e128360138e509417183440748f18a1e13d44788426940f03bc0c382f505ee081c4f8840e868f0d1c1264a0581a637e2500c59b13f70dcc48549e98b360dcc7f28123029d278e01380251b2127566d680231c95274e0138e4e93a3001c26549cb81a63892478c58f11e1270e7ef8937219d26ee6d480231c91158e613856293370a9435582c4930f3f2433749838b36252a4bec28306d206c24bac6af04a92596391902e92c3167422f456399ce31ac10d8077040e07dc16983d90ac5257e7f4802c92b71f444acc3d71021254e0128c52928b369c0118e468ad700942b54943804e39b20d4c6ad03510f1e0128d8281df03bc1e3892f81a6377a1e3c0ef078e242606b8e348c4300946ca43c781ba03bc32586490016001c06d8e610a1e195c437865f1cc638f473383090c42237482b8fa91162163c7358e5f08de433448486cd1a8a21ec497867d20860f1a49cc6571eb5247e0128dc8921f00946e048fb81b639b2478c47302f11bd61f086f519b121ce0698e18825b0eac0c940ef81b603bc09686631db5116624c845890870c2428b8618825b03bc06d80d700463a8c06981d70856370c70c8d71025a0c2428b802720863c0c4218f22825b036c096461988f21862383c51706121c1a426c6571ae5212e28b8fe290670a447cc45138cbe3ca221fc65f0cae3dc2096c0ef02590d4621f8513084904b632f8f6881df03bc331802306a220cc28680d702590d46419850d06a2195c07780d3109a22c446e802710963f747de842708e611e44398621061237da439cd5f08ce37f2426c351004e035c7444833804e197c784835186a2035c33180ef004620cc286812d9cfa22c446e8fbd1b3604b46a98479084d0d4607783511066008c32b8663109a22c446e8fbd084e11e4069842b1a7a250c6b9484d81de035c1a880230cc636544218e950d3a21c4755842b0f1a09646a6483386a2035c32f866301de24e42cc80231b92210c794869d1f8211e42158d768f831a5439bc4a71f9d1b2e49f88e50cdf1a5432340ef8cc603ba2ecc5b908dd0e8e14b86ca81df008c07783a31db23c8432f8f5f0a1a034c06b842b1c2e3a8444c8d6e8747001c1a8842b074620cc32b866f125a3b1c6cd84b51dbe1a5c2ec466f9066034c324890910f624bc1e3866f0e6e0c2411c81d920da082c1068d7910e6356239bcd83096a41ac70e466f9c3607646b943c7926a3c947038d63061208e47f187350ce621347fa43a386a2) (q (ReplayFast.packedGroup 6 0x320a084cc47083e190c31c810898d7008c63d4c399872314e0138c40988f01fc31f841f0822101c140801303aa190c0e98c47006e08bc2294c47802630ce0ea81d3007101fe13e807e87e701ec31f8631039e101c32183ff07e5254e4a98cc287e70e4406b83f280ff01fc6238473092a30ca623c41f04ae11cc321863908aa128413e807f0fcf1f9c6534c438c6207540e78643015a02bc15884b885ef18fc31881cf080e190c31c83ff0e461c942dd807b05ee0fcc1c84c3384ae32ac3f3c1d503a61f9a618c5310a6e1912550c65d154130b638f82fc983b1c6460e4c2b8432081a098c5390cca04c25ccc669004208a45cc803e985311e47e04ae38e4a036c1ea8ae2984315fc09e4c1f80422d7462f81f89833161c6004c17874a2d2c2bc860b0ac1303e19e8bfe9817158435d4b598f4e2d642c1850497ff081c16a820897e71a846034bed843e0a74102477590221dd430683a497d70d7c2fc457f8afe16142824b7d8b0a2df22bac71f0ef62c742be857497cb114c00a84fc83cf078c0f3875297c7197486545e78af2179c3224be18086011c2e04bb787661fd25d8c37916d112065d78ea109023d625d7cbad1eda16747514bad8b32165c75640f7883603da40ec47910392ea633181f4974f0b5401b4ba1876a0a023ffc3d90ffd2e7616e8280973719a40fa4b838cae1a2a3c7cb830f1d2b3e16b825089d713ac567426184c208a40fa4acb8e320c745654b9985ba07d25cac2e701b60e945a5810702da05c40248c8683370ec40cd4b8f87623422249c35509252e362888c331fc51dae1aa84c90ed640c2136c7ed0d4241ec3e986070bba16f205ec649008a02f41364b8b866a0c4417e41998016194c17e82ff06ae29f2088c10b022217a40cc4b818e320bfa5bec103027920d6154883496f32de45be85990b363d3a5becf530b3a3d2a5bcce9f1d3a165c74d4b7796ee3a0c74085971cfd2dde774859d0b363b9a5bac339037d2dc659e8ee294471ac420d84c71082288a5b6c6b100a60dfc150825496bb00846934b5b80a61ac468d4b57800607e25a6c339040528965128f191d1a16747874a25944a166c2cb8e8a944b28947494b4b8e4a036c2834abf8bb62afa5a4c6a519f52d1e00082509667014c35882509657198c3694b21863a199c0f94aed95da04d258ec71f067a1e02588c1a721520682583c8cb160b21540544af395de3be477d85111be92bbe5778c431bf52bbe28b850f1e2d2bb62df85df19c12bae003903095d3035c0b48ae387b60c0256fc267062a094c324864f03f2000c17f489d815a2274058434987260d222fcc7250bf12b6e275871095b317bc0cc48a98e3e1c8c4054349869222a256ac389009e0932569c04f21852b4638f9034959f0b940674acd86fe0e2c4064acb87e20bfa564c7170a0d2b1e1ec82d9082d28f632b8a3c958b195c3848ac38daa1b441db85e70fe92b0638b85290a092afe2bc87389577412c3444a2f945e41a255ccb5b0ea12ade23c845e9567139c3684ab186aa0d6c3a64aaf927e40e430e4a2f887632dc283495d891e10da232c22f08c920561948b108827197c4ae4105896a134203ec07d020a342a0e6c1cd08250fde40a83f68353106c0d445cb8d5a172a3b4c00f0ed1115e40b8456866f012c19b40718d3601c2377c6590ddd208e3318a2e8d1f1aac347467d8d36208a241c71d09051326357867c81831324060416f8cae05ba221c04508850fae35183ea87931c5c1e445d980a21762435c05110d527c64f8878884b7106c12d48358536105a1b8c371009620d2556c62b0b792a9e3f687d0954b11e46bd4aa3855622546ac41af8e2a06ba548c011002637b2475c04d056212d447580b4866f0a8c1b88337152121061b88840858b0a8c1b8804b0d4a0b12134c04504d12a861178a9b802607da54cc04b04a5210602588409523424c151833f19312a3e20d85fc94db1fb482a4a3d8e121a122e7c003000e173a50bc69721c5281e81e8fe293d31a7434b8f5c92bb1ab44ae439986e20e62473c7dd13d122fe47388bf0953143425449e984ae1b622ecc6ad0bb121ae356886a93c7035c75549e19dbe1a5476c49d19e0e1a54780495d8e2a285a0dec1bd0d4225724e5c3032085257600580ef200606f2497c00b21ad248e0058922925b143c2b9433f867e0ab4104492b8d4a1a8c79049079fda165c76c46b784121dec3be860d0d6d23660128dcc9113163c866482d9bb21a546e840eb860603aa3f0c0271cd51ed6358882c8f5b12d453044d58c6613523c8c0271ccd1c4e2cd900c8ddf1c4c3c8874a8b8f11e47e345359216399227fcd9b084b008c71e41bd884a24ac21281bd01a6388c6ef8e070d363e9c7ef885f11c627a2212c5c70a1e06f406b80d31d2a38d4756869b0a6a3a845e985970946415c7e088dd08f23ef40118d4d084a36543f0843d0c5613fa2e3c50f037a14d40e48fed0a9b15347b1869d1e59153634d86991e4114d60de85350a921a8c4e845498a923dec34b8f2c8a931a6c3498f268a6b001c3548a61096a06f44e88331004614d2198ce4d0d3639aa0e4c59b0b323d8a0dec6a5001603bc81180d7037a1ac435581c90b8e13ca0e4c1bd0d561ac42a6850f01ae06f435886ab0a9206f435881c8837b06f419884f381a63882198c0ef0dde0cc40de84f301ae) (ReplayFast.packedGroup 6 0x426354902280ff097c03f81cf03a2042402880d702d6118c0ea80af18e9068e32f8719196504260d18cdb00fe042431f81d50c86074c0b1801321c1068e64b8ca7188e097c03f8495038a082c1ca8893184a068c666825900e234143668a9e872b336c03f847303aa074c2168bf10845071666d8c2500fe11cc0ea81d3188e068c666909b04b221ec4d2883b087a019401c80111491068e0ea81cf06da31d20b1c01317c504ae35186570836408a08dc7250a5a0c7c3a9407f99b6320c011807f04be176464b888b106e015403f825f0bb2320c0ea81cf038a074420883ff03a60e540008007009a304445689190a76043408d8c35056a05dc4e38a03146e2a0452d812b034611ec23e82c302c514ee31f84070c72074c29e853b063e044208dcc830c7e18c40e781d103a6043461a8177140628dc08c811b14ca2a3419e855c923307440e9850b1896043461a48ad8d5a18c432185b308d230e426085b30cf6305a1cac07f04be0e546788c83115a15446808c83039e074c6238127023a048c19e8a08915b097c03f86ad08de163c41b888b03aa073c6668c4d07e633e434b84f711c2311c7d580ad184e0a0c65b8ca69117323c63a4837984a254c12f46cd8cae401a25fc25708ff197c536425f988e31d4621800103aa074c12f803880ff01fc63a8c4703aa073c1b68ccc87e701347ca40a98046313203fccdb08fe01fc0548c7319d6222c11a86cd05ee11e441b88ad069612fc46983f310523022456c0d703aa073c25188ad14b202cc2c78283202a3112456c259190630fc6138c52906f320c0e781d3115912fe0ea81d113d62cd402b8a7e87e708d43668c8905ee07540e784a3106e2ecc31884070c8618e425f8c3f0d3e30cc33183f2904f0964413909a91171a7434d8d108153320c01180a887e71b6438c87f48153313403f847f03aa073c02683f3218e02a21f9c04d0d221a5c34d846d096a3492054c04d0c6210340ea81cf080e10441ff823f111a222c42a8fdd1a0a311c05780ad0562309c251880f19f2329c05482591a02078458e833d060617e4244407f984a08d4318863907e62f8403f447f990618c431c836900f6270406d847f17c22c446558c1b06d201ec4e081a108fe036c00089cf1622328c655858f1876246451089bf0d3a11e46398c3f18060c745308fc0937f3144641491986d201ec4e080db08fe0004318863917c2273c5888ca3195630ec17b81a70342075420881d318ba308c6248cdf04b233044df8919040200da660c3031ffa232262ec6310c722f841818cc11946163c641825903c221ec7e48c51188b11e44a74c3b988a320a588c3691382036c03d847f0002273c3188639190617040268c45190630ec1b98c5c88ff0da44e080db083a42cc318863906d201ec0e781d11382036c0b485c103421c9420e840d080e10441ff8cc30d6233842078ccf162200340f6832b08fe08cc54f4ccf8362073c31881d50c860db415284c099870da44e081cf03a2036c0b48c97199a0dcc68249c180f618c40e781d10c7216fc2dd80d71381130e34c84c2988b008c6224c5d80463172660cc831837008c60d4cbf802a10ea651c0d9194532de12c823a835f1a840d74cb18d4210648004caf8cbe246a4e2c0d51389328e0e781d11945254e023895280ff003c03f4cab839e07446554cad80a20f020ecc1d904b2209a655c04902d1328e2da805102d5328606b9098975309ac5d44c9183aa074c00a844d0071323e0ea81cf06da311a63fc72315ad319e391838b06012fa61c581a694bb3f7411c4949894e1a544a44a59839e074463f483784b220da526cc971493319c0bb8c2493bb293402c89dc937f1a742c7894f08c2128c4df4a27865a0da40d349fd8cc21b6203fc1d503a2171403f808481c729244fe80e31499276e12c8fd693b3197452e49cf8c6218e4027825b0b81091e3578247054a301a12fc63f03aa190c0e9825e938b07440e9852b17d11d66246851487ef1d641fb49c180a205a24dfc1d5039e27144ed89bf00ba273c04e89d8937f07540e781d1138202744df49db839e074402d809700b2289a4e2c9c500b229624e2c1d503a2276c02e89c4991318c40e781d10c720024005841d0b7605aa17bc2f7184e311a63fc04902d531460118c5090b3129c148885898f708741014c6b8d3a08ea62cc4731f95311e65d8027190529660e781d114b2025451a46cd8c62101c31c83ff0d9930ce34f886e9767012405646cd8722170403d44718d4221ba17bc1d503a2101c208828108e21b3420c866100360bdc04247e78d2e2eca366c4710822101c14081d503a21f9c619808500120bde02186cd0d420bdc32a4c338822101c00782808e5f1cbc11d4aed800a19523f3c4710822101c14081d503a21f9c32b80010c7e190c2298c3294c3316428b8c34944331240118c7e92a707540e887e7801e0212366c6310c7217041f94471821210442038281093a336a12fc037044e114a084c473188e09ac084825700061f9a084cc470212014c12f847100f609040ea81cf015a30e40128c6a88e3311c084805308360034623810908c6097c00886cd18ce014c80e86b10836195439286b100a629844a9425f988e042420d86cd04be118c03d8241144232ca12fc41b00a61ac4238825f196618c486b872515d931d66268c738046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c20c801f01a62e0408983ad02b62b620a1d0cd169e181424a801b0eb219840a184fd0b022a1c15d40fd8f0a03f2532c25918d51176253869508f21172530c3550362103c68e802c85d70b9c1758c06902b007440a4a598ca2193452c4a5b809e1a941358ba914b3094c12881f91a060b544e24a5380a211ba1f9c48d07e5293e0298488949b192c2da8a4d0a111cd60368734821b32740864a4d8c9619242da80510b96141a524c5b30a0d28de28285a1065d28be1d285cb1695288606b82ff20c200b250ec723009e42942ae854294270f8c47a43cb85c606ce1ab824a8183030404e83cb0365283e1c187db07ba0c02501c2d7019d27ce1f0880c8a03149428086330c5219845fa871d0ac1140e679814c8a031404281864b17b927ae1d6824a80b3016460e49d986ca092a0edc7170a5a076a340c2e30d0233ba4e7c56d0842416a2c5c7990575039634e86da81bf037c50780e11659037e07280df14250ed600780410f120ed404243678b160d9c3d249cd8cbe1d4a4e4c71d0aae14224e2c3a707a6092a381c70307cd270638f891a937f013c27d44ef8e1213ba4d2cb550cc20f0418687589337147c15d495f8cae29ca3dfc7bf047e1fdc14184d292a7161c474c4db057506ce47481b2928313e43a9492589c22aca48cc49d0875231e34e900c8f1f224c431814c869b0b6c369412f869a04bc395878e915b009c71d488b81aa007c2958642908b16dc8528b9515e920de12c81e08c2b182430783a4866f20dc30a83e3066e0e6440848378c2a0f8c35786ab101d20d61c483009047098c14b824c88c31a4c2538b0708c11ffe25e825a8fc70dcc1fa47cf843e1f16111824a8bdf17bc1dc8196855f141415785088ee31c5c29486428ed710743908ad687e300741f847398b2e3f3a382c0251b61190e32185048d9b0c0417e86c90c8b0e9c125405980b22b2a321c059145d190602c895e8c7f01643ff463980b220d2318c0591861179e02c85e68c2f016456345cb80b22afa2e2c0590e71167e02c8b5a8abb01643b5449380b2124a297c059183d116602c845889f701644cd44bd80b2208a134c05904d10e8e02c83a2891301642e5443180b21902214c0590a5d050602c814087d301641f4427380b209ca204c0590811105e02c8d1a882301647d2440d80b241921f8c05907e1090e02c8242880f01645da43ff80b232621f7c05907dd0f9e02c8c5e830301640c0402d80b200b21cac05915550db602c8aa886d70164382432f80b213ea0e5c05903950c3602c8a8a85ef016446342bb80b21912125c059082d08de286859e83ab0b7c67741d38d32165c25e40f18e7e185c1ac80f083a34294391838d065a2f3c3ed41cf809a413a0a3c021173619740d286c70d11045e02683ea81eb033c3e68ace80ff1064332830c80f719a442240599906008c02c807f0832313400a8ca080b3320c31f86310c72074c0a3856100b203d42e0807b06d20e946808c971a0a12046788551194a045c50e40f580b2341403f81d103aa03d46128c83039e008c6238c4d06da309c6488a9f009a333465380ad0d36096460240a98cc212345aa8001086d01660a38d0100b231d4026807f08320054054800c838b005454740a98e46320c0a3863f0c62158402c8c8f015233c42a8804d00fe07440ea80f50d5a073c20883ff03a6034c05780ad149a12d44a082b714ce196c1008a9e8153036c665405999060164054807f0036010464782f70b890166206863f028e016403f81c50a521e944e287211906073c0e883ff03a634046758c2518ea293467e8c8f05ee333434e823704960d0465d832f1249092e0a38d0119d618fc318856103aa074462180070a12163c1258cf50f0a294c4e6805b1f8d092e648807e846f051c680863f0c62158403f8c83081a07540e781d107fe074c527894113922a5402d825914ce1e145418ca7068233d4214836a838b051c31f86310ac2320c0e7863903a616f46808cf1192e33ac2a88599143a045c5734059828e18fc3188561038a08dc64181d503a2222c6808cf1192e33346758c250aa2166459289f300b22a4a11bc7210a010716318863900fe16f4330872100fe10648204147828e092c03f89c5081a101c11b83e7038a0cac15d87cf072a069a0e2c64901b61c7c56085290a0e1f3c3e281c5034d0aee125807f169608dc0a3807b0f920aec35782f70c921c7c0108ae505ce1dec16889d9188d08de0a3824b00fe271420c840d080e0f9c11b832b0cd2412211bc23700fd0f9e1258483188d0aee31886430b661ab45a582bb07ce11a45af84c087cf01fc2189006849701fc0a3824b0d5a08dc03f871f0cb618fc20687a9080e10441ff84890fca311a125c1470c6218e42de824b057701fc20c825f8cc20f9a125c6310c8612e403d838b0c7e18c40ea81cf08220ffc12580b3056e156c19e871f00fe18fc206901f163a1f2432d82370f51092e641802308220ffc15d80270fc631020a3c07f0832320c20383ff04be051c4e0839120460924125901b0151051e12f807f083218c420383ff028e01ec5a583910a522b444078c4700fe271420c840d080e0cf42419023065615d41248c7a828f036c12f871f0c62101c31c83ff0b82311c19e8187028d14ee24686a30da1118e2cb845e872b0cf4623425f8cc201fa0e2c7710e95) (ReplayFast.packedGroup 6 0x12820f3c3830861073618f8a6281831c543f68a630cbe1d2c1b082e3075e030416f824b0706079a0e3c985134626cc4d4899f136a071c30081cc83cf030438a87ed0e121bbc00586a1180e0c020e6c8171165030638a87ed14c6197c3a5836105c60024092841908361a8436880c103ce104407c868909c212842ef87ef07ae2a9a092c3af0d42099412583850fa61db44ba40c18fda1a8432f86d10e2a1d2c3cc86ef03c6106420d82e314c60d840f781cd0d12113c0608431094218a42ef895a81831c5432f87ed0e961a84368841d14c60d841718799039a1a24227875b03c624043358005075e1c9c1fe828100aa01e422c80370be2191440486050c121f4c24983d30426030406e8457135e26dc4d989690aca04920e6c1e305c61fb4350865f0da2240438a874b0f3219ac20e800514c60d84393868305ee0b6c8258055093201e422c875b007217c432288090c0a2f8c30482130fa603741e989770182115c4d789b712d215b4092c5d5039903064b7897f12e225e44bd8973024a03020f7c7ed0d42197c36883af04ee2e740f74277886209dc22c83970c0a19120f7c6a10cbe00241d7828120960ff416986890df20e74402889d1f69078e53182e3075e1c5432f87ed0e960d84350836d0da2162c1c3876d03de0f8c040c3af05ee078c040476d87c200b21f1c7150cbe1fb43a58a6306c20b8c1d786a106da1b442c5838707c6106420d81ef010210c4250838d0fdd0f8e0058009102a104407c8d0b07ae0f8c0b44081801600241fe83d707c60a040408168870f106420d86a10fda1c543e98aa7070e177c21884a08b171fb4350865f0e2a1d2c531836105c60ebc1b6858b071a1f4a2c5c6a10da2138424c863b06c2162c17b86890f4e1dbc852458b86c2200c1f087a703de2aea1b6c6a10fda1c5416f836d04961f643e988071012200c2d4858b0c761c3c3d3458b8b161c420b2c6a10fda1c543e98aa70bbe18240b285bc85c71c5432f87ed0e961a843698a6305c60b9c3ec87d30c0e0f743b788110e161d1a3adc57d17ea2a9c3b6875a97eb177c30182ba94f310742af857d212a1db45534a098b0e114a171c1af00160014350865f0fda1b4c53187150e960c7c180838304261d1c17182e5006d1916553907b10121912093ca790e2104760938123023a28225f8c0271cc12f8e35087ed0e2a2f8c30382e70fa52f8e173907a97c31a845764bdd81a6007c29587250c852b3e241833d159d170630185610c6617025e7cbe90aba17325dac04f07122ad451082528e8f0c4c18c824a8aa716dc6468af5071a42943a38c57013e0f7435385530ee92c1635685b308d127e624686610eb2160421d40ed8cc212345aa83eb01d92416349890505222c1444648e78e3a14223c7c07106e61e3a318c9f911ce2552076cabd01da136c318495592aa425a5bec35f16f9173e02380190b9e00320c0c663122a060444a4bb3870a092a5cdc041018622720a3c22f089a051a5c3c18920cd2d86391838b2062001c17f41d58fda199421b847f03aa1b42080c7ed02012d6e3dc86e88fbf02bc3ef80b096af107438e891a9687001c00087718cca1dc259acfdb1f7a0194213817520f1273e4e78de31cb6143c73a49cf939e378428b8e58939f14442868ddc86fb0df43e949a1856602d24bbc97708ae2682459c4cd0ba2273a183c30711652cb67658ecf0a1a3b12595c0271b112c96069830080fb0ec403e4b118c5a18ec2ad4931865e10da428c8511261121624282ba94c71c5432f8a62960f324c18d80f116c90b462c182d1193e0bf2573c0010c0a182405a4aa78e2a1a845534ae5959e17e21a2c6a306892b5e2d586a3145d10a608b804d085212b45aa4ad185fa2b3e55f81a694171df43bd83d714152afe1d386c917fe2afa565c317176123ae02684888de323ac25a86f080db01b45c349f98a220c244fc4ac781a6007c334831b01e20bf2475c6a911d52b060428b61010d2afe7f4824a92831c5c3e3894095670cf48524aa9895a11b2055c6130156070a54fcfff091e011c454c64908d91ce634c87388fcb0c7c80b47c9867e2ffc12547c381a601622f7c08d0db2421c2f740c580820312379c0db00b10bbe11581f483e31c8420e902e83db2a541f081ed03e21bb4379829f04960ea41d68b2a83e32aa41f088a9152a07c44078a0b101618ac19e87e518e21ea4333831d16ae30720f8c1ed07c22a7c16c8aa90f921f0c59541ed87c22a540f688a9155207c418a824b05aa0bbc180833d1016198c0fa800508e10bbe1748bfe83e30bec17f820103e107b61f08a95053e092c18a82b105de0bec17f820103da07c2177c3e1152a0a7c12583150c962acc10082f908220bba559ca95053e092c18a841103e507b65ae81ed05fe338c555c0ef1caa008c6df4aa987c22a542084a9f86f20e2c12582b7152b0ccc61541f1800607c2035c22700d52a4e34a8cb494d31c8c534415f8756057c56c4a8d866e2d0a521c6a51485124e1d384929517161c3d24a03808e1222078c3d103f207dc1ab83e6814319a42b1406b840a10642268015174a0454078803b09ca0034050806b14052a0e14e820294ff30842c2839b17d529ce24e811494db0fe420282b494d30e2c530c2ff14c20c02533c89514d22f6c5a745558e3a141c28285a10aaa0aea0adc7190cca)) (q (ReplayFast.packedGroup 6 0x32ba4f2c551061214444f28bc8961709ac5b54af78a520302574c721196122961b988a495bf0b241cb48a58d36166c4524a878cc6158a3ccc301074e0bf2320c5ab0f31121e24884870575043e320810e85df0bbc1254a818f2a08c40b74217842e086412549ed84b221f44148b0a876b030c1da453f809a12344fc83c108762a1c214853e93b3399c2868e609173109c4f388b906063eac5a881a0938f0c7c5c0477b83c2279c43d850b1f92316c5a542db8e3e001c3bd405d85b6276202dc01303e9015e02b89c700b62a0202bc05700ba27b2565c0db11d5105634a8414946f03bc325864915b612e45658a370a0d2b6e077864b19a12b2e2ed858105750a9e14c82a7005a271454c4ac58c2a223a55dc37515752afe32486f9212218444064abb875e093a55cc5830429249e2868926955b1934325864910de21046a94a79908229e24b4c0271a8d237e26c84a0909b1fcc7f54841909a210455689691af121064208aad1ae2197c3308d771ace35143c2850d0aa231f446f8933157e1d8a420c65f1aee2ae44208d78913f092c4ae87f305d5210655d8ab9155a195c6b980ef0d9a0cb419c83331a8a008c697884117da358c1258ac5041608045658d75113e35ec475895d0ada35bc1818d3d0d3a22ac1b74acb81de1cf434b887d071e077c3fc830312ba35ea562c8411ac61b341968649040a2c541418d750d2e402c1b7838f06d223fc3fc81a1136e35ea55fc32d0d992aee3308d6695732b3c556caab1ab1290e1ba804b11f3290c125489f8c921a6c13f838f11f21fdc44f86749557009c6a249f580a628ba360c4b50d81248657f892113e92a0e0138d4894ff34bc0118d4494f3210469580230c9a192c324886f1a81298e3a3895c813f1c8c18087d9013e1a9c7cf415b863e056a03ec00300020e3457a85d90b7201f40b84a5b843e2a0a52cc33d1771293618b909e94932d2c06c81a7034205c45ca8b8e941f014406c84888d83192402582ab04a21b0437d4a09801e05724f5c0ef0c96192402780bf176926de1818c6305d51dbe3b782fc936b0f4c4f549b386ba27124d7c049016925fe1ab835d0bf125ee2bd855a92030e744bc84a3120122ce1fe88b292f31a7c32b8af692ef1f3c102497581de192c1ac835f05f9057620d815c92e7020c042825718b125c62538291203125be1bf85d5049525a619e86cc871f1e141c746cd97fe03bc32586cd1fd20bf24aecbb116ca256e199824a92b31c8c18087d905fe0ecc1aa824a92ab41f42378491057512ce25982ba924b2ef475e490188e60d2a077c66101dd23d60118e60916b12c415d48b385c2227240cc239163e2f2240bc78500dd20560118e4c8de3008c73240ef81de2aaa340c0231ca910ae2cc87c081df03bc40c80d3102a035c0eb88b30de2023c07788171dee10ac74c88411ace166478f82590d02197c7a248af8cc622ba459c0ef185d1d263a488d6908f009c72b46f181de1bc440cc6631da11bc607786f101ae3a62378c1d701de3cf4047813f01a610ac40a8d6702ee03bc72a881903ae023c21580ef1ace39540038259004e3bdc3788f430e7a1a5c41e8829161e017c11d8339016e0a0c44e48199e3e210440c48359786235a411c309142d205e07780db1e7d20560778e14902310c43c448098006001c45a47ef800e030c5cd83d587aa02b23ddc4730c491e6e68f880e8f33168415d47538e9a1d4c2c18c9e8ef70cf43b7cabf06011db61ed81be8eb734cc12c8d9e8eab0bfc0788c2c864b0c943aa426d84da0302299c5331571038e3928a7e81bf037c071474b8d32211a2bac33d0ae91cbe34f8ac48ddf1a645e941a5834a2daa341c6930f751a0628889548cb3002452c46458e46283a0adc53902b5189e1c08ae88a5f19a429744938cd2124a112c6590449173e20d85ce8c1f005c5c3460d81ae42d2050c015014118063318a5a8bf71c8452445f1808a208a1f8c0d710690ca619483f08a77198429d4109883604222eac0d3171504c618f81308b17006c4ae4261802609822bec37515bd158e00985628adb034c565456581b22932257c5e10bf5110e35584428927097424e827d01f20b34340904d03490896112879b0d0d115e39e88290fcd113e25e800c834b01ec010866909fa06947ce86d70db21a7c34043e388323fca1cbc7810ef6189c588860f0afa0aea16bc2b905ae2ca415e43958c16183437f43878c16183437b438584b2059a1b6cda3051636c2171c69d0e5d049605784b702490a061728ada84ef033c01c4213896a21aa0f1ce431e16154478141cd8a1603020e3c39517b1049625782ba818303040d740e18c1a2562060ca6305c60ebc38a865f0fda1d2c1b086a10836001420c841d03c6030409281c701c2151c0e682db05ba00ea0f3c6330c7612820e6c3610e2a092c24983d7154e1e043d386331559071e35087d90fa6181c2de86330c6a177c3d386d11002059616f8710824b249450440e18e2a1fb4531865f0e960d8417181e3083a106c1d786a101c20f5412582df0da223d40b240e18e2a1fb4531865f0e960d8417181e3075e1a840e681e7024a064c36882df04960f5c10987150cbe1fb43a5872714f2071c4d4897b01c225b2092c7150fda0d84004812503ce412c20e8419000a106c1d781ef154e0f5c2088b9d007507be2ef85bd0c5a) (q (ReplayFast.packedGroup 6 0xcaa4efcfb301a62d8a242c5b3074a2d2c2bc86ad145e00042468b110909239e0778a6891ab3ecc6b841a997e206a407788eb0a95203e0138e4c8a9700942a54387890e1afc1c347a78a161e9a11ec259047a07841b4830316d11ebe24e81d487470e8c6cb4731802a239a2ffc027121114ce0258a37148606821d1cfb31a9d04be299812f058a2f4a124c4190e3e0cf43668209040e408c35b82a1074609245a982fb0bfe15d4315880e8d87331455f45398e4a3072220c7a518020d8417e412f8d8604bc2208ea117ea3ab42cb85730a16005429c4441888214cc5678ea28d871104615812e8a5326d438486d2888311042948eab1d422fd471a8551099e3ab2294ceab088204bc29985291cfa3a8c7508bf51812142c295806b1d523794184806d1d4914a6220812f1d4614a46044441927604be0978e98848b0104220412f825e0914594853288870a745e642478d421c8c1c58c6720a6091a122c12f0a663a8473e8eab1d3209147568bad0d861a642218ea71672171c6a644438d32286c4858fc906d22adc22146c39d5a1a645d681bd0e9615cc80684790a16143c7548d4d1bca005c4e3831f0fca0f441c883ab0225091629982450d5e0e2c51e84c71b2909167558ea11d2a38d434e864711ca008c63e81cd048912fe1368369097d1a0e25387388abb165c28c424796d20ccc2ae8247040a2aec3e7412f9d4614cc567812e88ef0cf4633412f9d4604bc75541af8d322124414890310aa0a4441987c1094e2d6a097ce991d4214cc09781af083a1c9406d8c090a1611dc6598ead0d322fac53c8623808a277a23bc53301b61c9420e8ea117ea3a947568a7112063f7c311882910aa24344a68e9510b23a9c46a8b0f065a3aa423b8785071e151c39882af0f5e1ec43df4623883a2fac5f141af835e3aaa2b4c5a317f506be29981af0e421074350865501de2f3c1c585cd17d2414c7f48247040a0a5e17b824e848f0a5c12387f3049506be74c812f0a663a845fc841d035e39f439086a10caa15a4311832d15f9188e077905308ee151c5ec82150b1e142c7e784a30d863a94754895d060601b22b4c721083a1a8432a80ef20a606bc5f5884115fa0cb419984770862151c5ec858f1f8e11cc3c48ea70f82365223bcea516063aa2097cea31d3230ec73e85331d562ffc7508ead17ea3a5432b841d0e4a036c86988d5065a3a9c33587f90e7a270c4818fdf10fa151c499894d042a0e943b0850b0b1e1e0c2b486db10261a0c23b843d025e188c3454c3f8e7a3eb443e836903be0c0c17c477b88f209647d1823d0bea1dea61dc76b1d45300e20e8c0291a3151c61d45d78d3223442eb4c3b865a270a61ccfed0a1614e261ac55d18cd14e67e984fc82b714e40ad8c31893a2e42273c60709cd17165d285c5022930ae38f8cb0984f128c39c4443922a353205ec045088602f405f824a984b0a0c5cd4bf98d3a3a5225fc0c10a163e9c36d8fab08e612fc11e4245909221f4323842d1d52365428682450db610f423984791a9a27c64f8815097a7365451ec0231c6927de5e98c668f4f3f4c21d453397923a22192c74b173e15ca098c7190cca007c29c8131063e034c29983250f4d14c600f89f7147a257c2988bf8984715cc2858ba4983f11341de4c1d883219846594c1b8832198448d4c198e3232ba608c5470dbd105614586991f5a3f3c3dc841498132d2c2e08214980b11e436d4c038e4a434a5ffc41d0cae1c946594bf58d321a7474b4beb88f23f1c63c86da97a724bc5e94be39b2a3ecc6a645f5860617d25e9c7230aba002486b4bc9804e38d22aec38b0aba0bfa5e1c50b0b1e2d2a57ec6cd2005124e249869f15f92ee6333856294c7414c5314b29837a2b6638f833d0edd2b464af8c1902dd2b0e3a38b8094870a9c12a4a37828227f61bf8a4292b7004c02c4931803a0c6c07848e98672256a473c41d1686275a46ac72515a119fe3758c948c371a4c4de861b109103c62fc80f10341112e22588e88b0b0a44805417b82f600e22c0c5850b0200e2110c24b04420d0227cc4f90cfd087e065821f006d22d60db80ae91533aac7c0859b1ed5137626e86f88b971c7428385cb11cd19261358a988b8b11cc285845f0aab40e468a44e98a1a1cd2273c77911aa1e021fbc56907ed137e35189fc87730ee456c44338db210cc36b44698e3a15542d58506886f1aa423484ab116902a626e84e7015110ce32b8bda8793199429483c9065e10ca045c01b01150ede33086a30a760f041db86d4873f011c29289310a560e7c5948ac109d2137c4548436873f147c29283a50b8a0e7c1978649086d24c62da8565074a24c41cf4435886a10ec26d8a3689671a8c56144ad895a12ca5cac6d50da20ede1db811e86db0134029829306d915ee2c0857b04292e3e00d8047134914062d085009717149432082bb08de2c440038508970f1aa4236846f09561902300c0210c01266e1d282150b5e266a5b2cae3037d2d4639280db14c12ca628f8640963f05dc3c740a5814a00e2582c2a504050fbe00d815c87cf1c94530897f06ea0dfc1f383ee8e1b005422380c900711bee12586390e1a1bea474c447057512162428525160a23a421b448589161212522c3730cfa40fc522439b87362fac09e4b118c06182c2344aa9809a2aa224bc497088e005428a4b0f8e2e) (ReplayFast.packedGroup 6 0xa7c4bb480985fe26dc18040e588f203922e4c59d118a0dcc25187be88c3202414885470b9211824b7c4a31189216634d88588df71aac37d486b8a3e2e2a32dc01b0cb514c6069886a848f11dc123422186ae08821dec3bd0a610e7e00d839e876f12341db453f8cc214fa4aec37512dd2566322895891570c2445548b385aa22ca3aac71f0ea910a63308428817b03bc05e45338d4a14ca098cc1f0261255635189548c93414c4ae40e381b6038a04fc0d7013d076e06d81da8a031a9432444f98bba13e226fc48d09bd087e007821e87cf036c1f3448b891614024ebc41d13ad277e35889f482031a8408049618d32258232cc0050cb1046e32f811a82b3178c0ac40bf81de02fa3f2c0d30fc9271e06989c693670b544d945d58e3e1752042c1d701091efe34d87be8c63144431841d58d4207524c5c3f1176a0f6455a49058712150c1f88107168205a2404c4a71012289c48249178b3a27ea44dc41d183121a643482591559202634e90cf122e21623b9cfbf0695187e4a58ee08bcb02145de40e981862022042c02701d22afc5b187730a962fec20e80851cc6393410685e50c3d1dce73080e9804e03a449787728fd303bc00187a6833b067405a477380fa03a456087730fd2035c09747e981de000c2cc87a70d3a39323d7c5990f4f1e9c7f64773837a395238dc70d0575196e35087ae81d3009c07446278c1e1622074c54b17f603a230fcfb31a8903a60748b630c3e393211ecfa706de3eac7ee823c8c3f1a74042854b1cc608346638add1a89179634e8cc681d711cc44d40e99caa03ac7268b6303fa143c042854b00fa3514731820d0bca2bd418180e88bcb143c06e812f0b32196a075ce5501d62d8c6ef8e4d03fa13b4042854b0bca2bd4181831f1a8a398c4ec87d1041a1dca2f2c1fd0e3617542b689df049613b4042854b00fa04bc2cc8d451cc62e6c00b80c31f66083416a803b13163f147d885bc81d72d8c075861e828b083466340eb810a152c0fd872301d6051457a90a5071a0c0c18f8b530d3a179483080490312189c1a045e59ae635e45928d76828b03ac726869d00fa04bc2cc854b201a07ec0a2869d1f8e212423987e910e905160a28d7681d702142a58bd500922bd4075830308f23c942f2820d13dd2f5623c807d025e16647fd807d025e166461a805503f60514729461f96c602143918e070d3a2f5457a83030c3e386a5eac07d025e1664703869d186d2d8e03e8e5e957f036c730492f81de24ba4a0c0d31c2923ee4a58e66810b250404244bf804e23ea042c4bf143a02124f3c25908f2279a042c76b010a12fc2a588a380922dba3e8c0110092062449445e58a1614345fc45a98bca14f2075c259071a11e40754085958212fc2a587d111462aac0088af50e4601245ea8189157e030c2d485b10c4e419c04282bb05ee2d8a451c1fd101d1f4656084bf0a9630245f88c2f0a9612fc57a8303152e143c0138d450fa2082c074c1df114621ec21e884f01d20f32609c0271a8530266048f3f071a012423c8a0d04b203ae61a80eb0b1e20ec6098170981330bc57a830308f22a5c28789e7004e09645a94b6389c205423e8c0c3001e429457a83550b1103ae449887b01d503863e880e10fb112fe25f876b17e121d643e882910e926ae34e8bea8cb73fe423989aa897f302425f87230d42196c61744bf80fa04bc5df85990d3a1c8c2768027201a12fc73341cd839a3d122dccba50b720452560c07d177d26ae020800f01863ecc5b18ac1010a17a44d54c3789da403425f8e1e986b1a7455b88c911a63f74414823c9813152c5fd880e980311e47fd4bfb809617620fec2590d3a2124663882903fa31aa5fcc0c11e512fd67ec81728f171a8423f810108e61c043c541278d421fb483d847f02021f4c2718126954f41ec0708aa68dcf1c04373409f98da16dc2a98af5214a0e34422809f06aa1fcc195492381de248a4a0c00b18fd076e0d681db0cbe271c18f894097a719844454bcd8d3a08fa5dfc0271cbd1ae623c86b8807b08cc01e45698e4215a2595c60b21012c3e08a8f42930f11cc5df486b8e46197c18f87e50fda1d4a3ddc6a1161d17663918c348b73142c3dd426d8e2a09b222ec98708b916361848b8c880f143c2868e2684cb1a841c582650536093a075c69d047901f65de807d01d616e42ec886b080e2fc22c5cd71070a3d9a075c0eb1791101e06c84068847108c213843d0a161632186c01b061a162a03ecb2b0bb212346178b2b037a01f407b4b2b96562f22596c05101ae2cb25adca1d1b612d4e50e8e4c965b106c03e800c965703ac5de4b298a1603045964b258a1a01b2587c7470e16040255fc45102720f3253cc70f0981277e391833b07062c92473c65703e1226e21e85149083374c44d8d32828b00440a245a786ce1a32275c03b09d61a32268c1bd0353009459541458ada0c7c4e387e502220e0c1ac834081d71fac075413f802e0572075c54b01d6433424a85a7083604fc4ef40eb8a9606a402690070e4603bc420866109a203ac0a247eb91ce401a268c4d1038a30ba268cc370d5a106c25a84d10a16030485987ea88530134076853e82cf10a40604145870a3c7a075c027037a013420d90b31c9a0a2c34b816720d63eb412c884f11ca0da469e905705fe143c0a280ea948700544d24a3d8fda)))) (q (q (ReplayFast.packedGroup 6 0x71c791809311a9071e54781950a922b640e38f2b0e7a28244f68d78838f2a3c0ca85490aa21464438858f219a21240e3850f0a223c7c6b38f490b463d12143ce650a9239ac7268ddf1cc232146408e551cd2143c1a287f90db6204c4818b7f0b1e17cc2c88473099a159c42a846b09461ba430d8287051e0c1418340e981d23b7a2d1c7190cf114fe2048ac288ef1a1c3444195809a12d41588194868b3f7c471851920ae377a0e3cd3d13da381a0cac0b1024300a410240e18dba14fc06d8ded068a027c73e80e117d2293c2e68bcf17f63b6423b80451b36070415f81931aa6129c0bb8a35033e38f2070c92509fe0d1436e853f01b6414c04f8ec70d2e10745658ed91f66354c070858f0b4616b40ca81bf02423b447e18c44824338f404f8e7d1bda036c20e8fb31aa605dc56787250242141428f80e30e1a071a070cded159e036c20e8fb31aa638f404f8e7d02ee2f6430586290c2a065407081218a8e3b8c3b8806b1dc21e8476e87851606048451f434589fe14fc7728345124a036c0258b6f1da210743118d530d261c945118ad51db220740974345924a14fc7728ec7068a39f41b98ded01b610745678ee31f66354c3bc858f0b3a0e945a58ed90af2013456b8560868b249429f8ee50d26036c20e83451db22e14768882f186e354a1a2c53f159e1c9406d83448a7f1b7429f4853984e02c2419c3730c5d187e06b88a28a7f249427f88331db21a5429f8edb1bda187c76881bd0a1e2b644298bc11cf9214e3508723214a0e3457a8333180e20d61d98a3c8c3f20cc29f8ded106a000c07780d71cfa3b6c4198ed9083214fc6f6861f0a3a3b8a30fc59908321a5459e8aaf18fe11cc0ea861e906b106476c86950e463b6c56e8ad91aa6198463f88a31cfa16644a58ee104da03043f683690a160b4449e885c906714fc3f584ff1d8e1a5c29f8edb1bda20cc768850f10a6054c5af48338a7e071407790068a7f2494074cedb1dca1a4c6f680e91da2143c4838ee51db603a47688ded0d261a8c52940e99db63b943498ded0a7e3b642cb80e91b360afc25386ef098620d42858ee10e3219944198ec710b239f409a80150876126c24e81951aa605dc54448598e320fc419e8b7090672a4c4698829119621544b8885910660da47718e7d067a428a074cedb1dca3b642cb80e91d8e1fec77187f9067e04d45b8855f151a130a19fc2a315aa193c55a40e98b2e10643498ded002a328473e894b06e63b8452187191c7a18bc771833d181e0cfc10482070e8e0a0c3e782fb0cfa0ea444980e910c6318a521cadd15b2354c3bc8ee28a7f14fc0298a23148514fe7728edb1d8e14fc6cd8291002a31ac73e859b148a38f2635c0d701ed317e2ce8c5e98c73fbc6a94771802a1dc262fcab719e63fba3bccfef206e23ba357c01500a6269229fc0150a7d160e81288ee88ef2fec35783f9080a2aec1d982bd08ee0baa299c5830ef114864ef85ab0b42312c290853295ab0a8c1f8854315aa0ce417b90928b6b03642da85ca87d70f241f54c578d4a315a5cfcc7715692d56352898a85af1ac48668271092a225416b8088954f03bc00187ae951b128c5fb8a8d08711f5e38c898a8983165c3eb8b9f1fd90fae5aa83eb076e02a4260470f8e1e0aea070c6a10e422f642838aa701c1175e3fc859d0bad182e5a58cf707490d162da85070a1215e42b0860b06892d961d8816895cf0eac1c8499b8e8e405a05ac00115ce2d9405a45578aae266a2ebc3730bad050e23983b4808f011c07681428a5714ac5c84c5d8006001c21489a49687106c3cec05101ae404a242c6610909125e39286a3092d0f262468b4309160f221cfc047073d1486392865f0a420c4c3ce875098af315c48a48f98c7223e2219cb4f112a1254138843298b7121c5c34497891a198400a849710d610ea62cc48d07820fac2df85db197d294e7ef88e30a1e415c36d8fa90b1e11cc5298e7c8f5b01343d64c57969e125444a90cd04e2314e257843298a3190454fc52308d10f261e48b54894b0cb43f244358b1e1a8c252439f891e006c1cf8435153d312e351804d095a121c23643718d5e0dc261ac04f01a20f8a5b1c59718952c2e12c84568bc7128c61a449f86062c2a0cbcb631b49026e1b9809b0cf903ce0038013018609f416687890106127c1d880f3032d177e02085df0bc624a2626c6990d2a3e32625c4791ff117d603685f520152f763308bdc98930dcc4134c47802631a20c2c31d0309310e2ce83731fdd063e06d80490b4a0ddc0c7817098831a6c34e80271ce519e64e18679142d30ee34e8c3788f21b6c5e18fc68ef71a743bd49af873a27cc27744d3935e0b2c2694c358fee134a070c75d0fe2038202dc22900b5067614184a30339307e23c882a981316744854bf986e63e5a592cfad1fbe218404dc09b029d29065928a410d2e3e1a419c37310652f562da8051145d2ed61b4858f12152e2e148837320152d8e0118e4496a7036c1234b47804e3972343ca8b0d0d2c9634d8a4095832c940118ac0964b36940428d9c958338fc0428e44944f0c04643816c93f7198c498467f874a19fc10a49f581b6256a4dbc6a504d62d1c5d4490581b61c942d78904913f1a7434a86991e71105625384148afb115434c882c87d30ccc19c889e869f0e2402783e9069e15f47ec429f8496) (ReplayFast.packedGroup 6 0x1fec26384810b461e9c2d643378aa21fe42618bf709460cdc21c45ad8a323d822d1c0ef00061e9c72f44c785461a4426389fd05e2334a235c09301ae072423584810a9a1fa2269c67d0fc6224c3fb88e518222c72235c09301ae0724097848101a63b647b18f211c2e03a423582b119ca0ce4374446b83923b6404980d709023d8c0698e17025e3c840748d6f1cbe3d744198f610e3e12740b043b599ca0bd460d43459186253a0e4ca230126050c06b81bd01de002c0a781c91e3e3d0c72a8e9906e6166c3178f47067f1a8c81141c9837a3d220b0c33d0d6e081c1b283b50f91053e04980030851050e1588ce5039e12d4354863702c231943b640938286024c79180930c36168c097814f03920ac46728b1504160ce45cd8f6d09a631246b841c99e463db4269813503923d641b9859d0b5907261b98ad91ece35c424085cd1ed5053e0498eda826325bc3df40938262168c30d813515b2050c04982b119ca2c5409783390abe053c5cd854d0902072412683451e423cac19f8d62868b082c1b988271ade0d146bc41c99af63d8c60086c8829f04bc7728ec71db23b8c59e846a8127050c56c85a30c3604d4098809303920c1c2f1812f0b36193c2cd814315b20dcc0a785ad0c51053e0a18307029d178e2d18ad90286186c18384810bc51c3660f8d628c9f3cac793890b201a0da44e38f2883933b8c73e8edf1dca3b1c2cd88331c7904c60a18ad90b46024c30d81350c9e04bc0e482b102623d2479e8f1f1e8e39541a2c55108d504c658a820b19ca0cb40a18ad902622b741a2854d0e921c347958e4d1e521544581806b1e491c362cd8b1504160ac41b988270e1a11ac2a886788e9335bc6248f20868b15347968cc71af507260a18ad903923d2479e8f1f1e86245c7a341c982860c1c56c8add0392166c0a783451e55053e2cd8ad906e618a40a789db1af1053e0a78687922e35d20a7c3730b36219c449889110c623944a6814f1fca23bc0918e6483930c1c0e485e38bc63e02327c5a30c3604d456c8b771dca193c2af8ed1025e2b640a18ec719ca0dcc7718b3d17560bcc60d464f825e050c56c8edf1d8e3b8c48b8ed88c37024c0088a8e8b9b219c4dc88ee8b47133c049433f8aa20cfa269ca5514a206560ca8a8e899f0124859865317da1dbc52688e888131a6c12c884910fa20a459143ff989a3e143498f82867f11e40e94307913e2902126c8491c9a064e4f68d448127024c0a1c33f00960a8c53590930f0e0ce445983ff0496193c1ba82ff075e0932049cad90126064c76d8f6d1e463d6470c8143025e04d4240837301d216b46b841438326024c2a68edb1c320c1c1588ce5162a1e1c19c820b081235c456e8f3f17da14fc1258f690612145c0a189ee8813082c6638f22860f064c049854d1db63c8c7ac8f670b460ccc19c83070b1e10246b88fc708e62042204c8a31f8e11e479f430783263d9c02483330672202c1838d7108620c1400780c316e61f3a183c1931eda3dac70c833906661fe40248bed1db63c8c12c8055081214fc12581711ed22e841d88309165d064e049854d060e3cb47638e071e423cac2cb84cf025e04d40c98b15041639342af87490aa21a1c79441939e5a165c7958e071e4e1fe4496894b1e3e3ca456e87191ac605dc3bc836917020c0418c83390326202c54e44cf8b2e3cac7638e4d0aa21b7c472866f1e4e0ac46728b150f0e0ce410587490c363ca2183c0930a9a133c2e682b109a604bc09a84810abe1e847108e231c2e377c2a883068f43339419c812f162a082c158854d0e921b241b980e90dd21c3418385510b5a35e2386c5ad1a891ba65cd8d6e8d933e047bf8e6b0aa21a1e4d88c1889a7173458a820b19ca0ac43c380930a9a133c34386c91c42385c2698dde8d93339419c8b1504160ac43c386c90b2e1d24374861b1ef91ba615886e909a7154426184a309a51ba6672833900920ac43c38b151cce14fc17088528d93339419c8b1504160ac43c38f611cbe154440c861b1ebd1a1e19c8e231f0239ac2a888191efe186e5f6853e8b9b024c2a684cf0b9a186c097848106e61ff41b980e90c520dcc4968679121635d456e8f428cf335e456e8f468c533d744858f608c371734049854d099e186c7108e170aba377a30dc54d0c36165c3148519125a228c7a34629925a228c72a461b9eba3d8472f855110e2143c2888f3d1ebe2b7438c86791add1736049854d1c463e042e684810bc7146473545cd9f0239ac438850f11463d22267cee31dca3b6459e84ce8b5b3ecc02080c3001e26744b986c915cd168e10482070506082c61f45718e32306a235c69d060f2c9c2f188a4860b030c0078588806f030c007803681272b6404940e984b22c7a049c093151e06542a480e9060a3db47918ea31ed63d9c3fc83730e7a2304414858f00e209648668d70860b2a3c0ca8549060e3dec70e8ea70b360c147f6850f1e850c1e54781950a920c1c7968e951e56166c1a2c5191c990c1e54781950a920c1c4548e21060a3fb42878f46860f2a3c0ca8549009a0c141b78fdf1f7a238c3518345140237941838e98868b388c7a483078a1e15c2182c04d0d460a3e3308c58838f05dc0e3428786e629da0e3c59b0f1d024e5478195009a2b642a480e911460a1c0498e1d1ece3de45088f4281272a3c0ca85490836)) (q (ReplayFast.packedGroup 6 0x2424186453d9e5a3dec7b18b0b004625246bd890916123ab20eac4390a6207547b68f671eb23dac25387c1137a120414186a51569075621c8419002a2b4c097802303a910e629886810d5e005463584391eda3d9c7918b8b1d4510e600a8c6b0a92191c472853d0cc22e3c246843b0046142c21c8fa91a9a096474a44398a9210e4726453d9e5a3dec5858b8f1af5135e26b89bc8873212422b88291c7201c473d42978872414c35382a507162bc414b8b608a7701ac340453192761a020eac1d51cbd058629d80a902c10ed64fc83b4844b089419f451d8afa20b43498dce81ef036407b43b5891a13f428583b489e7106447e44df80a22692269c01b093a1cbc27e44cf98a2172a263c6570daa25e453c44c388361aa432a448f80ce1952235c59d1fdd0fbe01985ee85a30b441f7445d804639aa215ca6f10a2212a200c05309f50ffe28788891fd90f06533865f18ad0ee634e82a2876b13d429b858f086d0dc632f86a1094e0a443c582570fce1edc446847310aa1b9c542433f844e2b4439f43378036198448c42258e1231841128431020105963508164861b2c2409742f184b23512168c0ef000e1004247830d08dd08862cc858c83ab10ac73241cd88ba39920cac0231cbd059e2ce80e882631674098415981c23b7a0a1c1430329049e5f683e88127024c1b881cd1e46024c0938ce506720ac458a83470fee19ec21c819505ea0cb411081cd1eb23d947b583ff1ed1049e09381cd1e45049e0938093001603bc8024127824e073476d80930d421c8c8298ad905a20cfc7b389e91eca3dac7b4823d06de35c447f880906d20e34612900a824f073476d8093083631fc0ac8f671eca3cfc34b816701de21cc28e81270e0e3da20b3c1cd1db63d9c049841b0d2e08f446a412781a6000c02686a10e46030420985db0a7a1604176831910da2e7409341598126106c63f804d0d4231740b3848d01da0f0455481610fe61f1c8288b6906660caa096c3b9025a05643ec41cd81260cdc1da8003001603bc0de84390a3a31fc0e689351c9a3c9c78f8f2b0aa210a43658f20839b06f406b8003039a3de44f184f31e8e1a5c2148f610b32252c7be826d0cb607541b48d7908e628e20e6c0d701a6000c1788551039a10a409789e908d6191c472893f1eb6385c4f28f5e88d727a45d180c0839b06f44a08f431e821a5c4f281cd10e10bc60de80031212399472a869720d610a47e488e505e2397a21cc0ef001625921dac33701261c8c56c83b519ca2c541968c1b04420bd421c8f2b1c9a3c7c79289271e5110e682982b119ca2c541a387f705ea08843918c1b032a1e1c56c84391ec23d1c7be869d0a1a0a8c6bc829f01862e6c007843117620ec4833443999ca0cb40ca84390aa211ac3ea869d1ebe248479e446b8aa22c5410582b10f0e414c7b888191c3615b414f44399cbe399c73183ff8d3a0e3a1dacad9066e024c39186a105a20cfc1da8f271e563ca479283ff1e421a543378fdf11ca24344048e4d071a154449f8e9487ff1a8419f8f2515b23cac20d804d1c9a279407f8e06876b024c16886a1067e2b641da89e907fe10e47bc8f7d1ee63d84835836f11ca08f433c88ab11623884267812e887327a42a886471206239449984f70b1e07440978599047a3d7c6b7889715ba3cf21ffc9e9067e2b643918e691cbe399c7318e650cde3f7c11e88e5121a35144048add071a3954458812e876b1a8419f8ad906fa0ed47bc8697047a28246bc43b5809a106c2a883b50d2e3dbc7bb89e501fe38721dac64711ca13dc2c790cd078208f46bb8aff1acd0df67328697047a0d365048d44868f1a9c37c884d079508863538b1519ca2b6482984430e12195c11086490fe60ebc36942d18d420cfc56c872314c6197c06087ed05a21d341758a5a867f2b64391844307d21dba19bc093066e002c07780d301c2259476f43379d8e1c8c8298ad91dc60cdc76c869d067e0ac46728b1518360cb417a8ed1167a3b8457f8b0311c23b744668443120208841d78648867f2b647718ed90d3a3b7c070833f1dc21c8c6588b3d112e3b4219fcad914c6110c2984337883601340ca8edf01fe038217ac6a714c6197c3f6870b06990bc607780030c3a16644c342dd8d3a1a5c7a642a393da1ae20e4c9d91ca905963f9837c82c3137c0b2853a829f09646bb40938392053c1cc809301a60cdc0b083ff0546001c535909305e2082c1a34161829e024c06b82a3000e1ac45b681b11666332444e82f105ba1f14101414f8126053c67280ef00160bd20a7c1c91e46072452a8edb029e024c06b8161025e3db47b38f3f1eb212041b98a3b121635c47b5833d0f1a082412b82830cfa224c7e488c312c1058604981c91db6035c077800b02c23d9c7518373076a0cfc7b543b592161cf42c78829219a219c6b8433781c23baa0a7c093076a053a0b0c1c91ed9053e0e48f2303923b6c0a7809301ae04bc0698f6d1ece3d6470c848101d235c424e83371ed61c7c0b0433786e6175c53b84a305063eea0e4c093037a072406b813508722de423583990ff6157c7a48f3d1caa3d0c19b8f4688d7024c0de81c901ae10e45bc81351da23d2478f8f3d12823954097837301d2359c2358f470abe15444198bab1e860ac43f7446b867a2c4c26942f585ea246a21cc1c90126035c077800308d6) (q (ReplayFast.packedGroup 6 0x41845a08b65065502a61e486a307d61984246800109fa12cc054886a817b04745678023023a073405e8e4d0e4a036c20e82251caa093472f869d0ef6351444d90d31cce398c7d3836f1f56233481288ab1bbe13140ea8e350b9239aa126c72501b6074473584090699089608e82250399091e39280db081108963928c1a817b1c9420e829714b20a943558e6b032a089432a8e5f017a1a646a28c1b186e395211ecaad123508964bf8776832b0f9c0ca8b0483a307c42d9860b182e201435e41cd839a008c12341cd839a074408e8225004608f473242258046399408e872516aa074434a8023039a1154112812e839b04740e8824d00460732126c0231cca2d4c34a8e4d05221dac1b88e631cce1f045e185f4847b39ac2308e4c844b39ac2ce82f283a304740e880231cbe07341128e65087239320e8c1d1023a036c011829f047a2b3c126429f80461d5c72f824d81b616cc2fd8a030d5a29a4665850b1cca182c6a28e4d1622096434b84731171074601181d1048f04740e6c0db039907460e880231cbe04741128e4d1caa04741cf8e6516163512112c9df16a2163c1b485351cd50746011811d01b607443ab8483047a0b6c24441d196a6397c06d90530eea1c942d986ad090a1f6c7a1837d1e3d047608e8dc3023a23d20e4c60f1c31064e0218af503160ecc81682c91fd504760e48d8b039204740de8ad91b960a7c0c981c903a237041268dcc83a307240e8867b1b960a7c12381d10392047433d8723037a1dbc19682251b92298c17a8b44844b154434e850d12420a8c6e282251a5d074608e81bd15b207240c98dc11b960a7c11a819303921d3c6e386a120d623940e8429f823a06f456c81c91b9604740c981c9048e0a7c186833f080215746de44018aa20cfc4df812f155e11e459c8d2e867f1a646e6430d8392372c0c981c9053e14742a882470392064c08e8a110a32225c2cc85971bb604bc6de8d850e320c7c2a1429f8392372c14f8dc7052e36c214fc2470392064c34a85190b322d6c09742478392064c6e041c9839204740de8023039b2b6473441c9848e04740c981c9039a008c72f845d1cd628ac0de8e670e321dbc19c83330a7e101414f41cd8392091c08e81930046393472f869d037a414c39187570ede0ccc0ea829f1bbe2ec418c850f0606399c19f806d1cc507260c9858103921d5c0c9811d0e46008c18690a5143e0e3457a90611cbe39940e682f317e60dc46a2858f0fe6255c195430d804604bc4f48e5f0b320bce39b8e64848f08d408e819303920a5c4df80231cbe39ac24086991672171c6a2423d95b239c20e4c815023a06f40c98023048e39942be8e6a832b0a940d880530d1e2db419982f304961b0c26141938326370c47a8193832a072408e81931b9a10046d8869b0d5206f411e8dc90a1a0c346ca8051117e27b4147430d8d360dcc7d488e11f56219c147423d883630620c9c1950392047411e80230d520c3422b8e6b0d3606f471a80511412064c45f445788363064733430d80460c34735423d8392008c2008e4c832b072408e81bd20a60a5c59686a90836115c6ca8db115fa06540ea83331b0608f414f4457837a414c14b8b2d0d52106c40a80231c6a2bf4199819503aa0a7c6ef823d9762143c4e541c9823a06f456c811d0392372c6e3823d1b9a1fe43498d8b1fbe24dc2a88a11112e1d946c184a51b9108f60de8a691b621a5c11e828f941234ba0e4c0231cd20a3c01181c91cca10e6148845704b239ac26b8d4483930a3c08e80230392399438c81bd1cd63934358898b14c238d41b4891283930a3c0118e65023a107c73581c91c9a286c34986db0d6223942398fa919c238d42518b9e85a31ac43eb428f823a008c168828e86fb0da42c242d1837a0df2147c023023a06f45348e4c84931a5c11e41d58e46414c2b6876f06660a7a0cad00701de2824556411d832a36fc08e81d50e3e306a0eacdc303aa36c449d8dcd049237046e5824d8d360b42124c93b1b9a1a6c6e58fdf11c6362c2a884f71fca163c6568d9483ab370c08e893b1b9a372c15286ab156a362c6ca85511fca238c0ea88bb1b810756029828e823b370c0ea871f067a2b7c124824d1b8236c46c58c2b1b9a0cf46e3906b0ae61d2c472850b08e61b7c6278207006a0472126c1d518ba2b620eacdc71b86372c0ea824d1b62362c6e68693087215746e044399b9a1fe42a888a516863652126cdc703aa37343498dcb1b8609346e082d18b2e14646c5424d9b8e362c3588dcb1b9a370c126806b1b8909362a886930a3201bc2cd87851b2a1f5c6e441d59b86372c0ea8db10d2e09346e086a120d623946c581d1920624cc2a88519127e163c0e88d94849b372c0ea8db10d2e1ab41688d2f18ba08f20eacdc3143a36546c587eb14be37020cac8f503aa14c434081950872153422e80d71612008c126445d825e1174011830d1c9910e620c879d004639ac726830d1c690a3e15286ab156a0a3a0cac2a50d562ad420084fb090200040ca845d0d3230e2186c69b06e6166c59242498e3e30720eac53b0a62075421c830d049214f42c0c45d0de2008c2bec6831cbd0756298843903aa0c367a48f431e7a1a0c79f41d5887214c40ea830d0a7b3db47b38f59035e3c8a186c5491092191c7e4853d0de220a43418f2105222c2c011867d1ade) (ReplayFast.packedGroup 6 0x3c4181872501b6190c28586f3123e0094359873486e30e0418043678e2a2f8219fc50f0aaa0cfa1a6c1e70b5109fe13f8517085d04e625a89ae822b27ec08a410d82720354319810c864f0354267416f845e05ba08ac115003a0d342a5430d97be0bbe3888bbb0c6a2edc5a4427b8c56180c2734115861a045400e80d3151e09ea08ac115003a034c1868a8f0ad50456186841b01a600742fe811505de0c9c34d87e0864f00740698059063600943238d8b1b9223942868c7d1b96198c3aa4115803a034c08a830c820b1aa4082430d803a1f0c186831b059909e600e832704f207e2186c66306ce0dc41be839d061a25a21cfc3730b3a3f2a1cec94306fb0dc41b382ef177e0df41ce839515050e760138d4a872b165c463437d86e22efc1b3830d803a0c6c0fc825708f21a7418d80d3003a0c321b8c367003a0c6c0fc825701a60bbc1b88a511aca3cbc23c830c86e30d9c17789d3182611e479686990b2e08dc0138e5286cf00d4617434f885a3f241a743539f6637021a7c47917fa31121a6c04b060d0c3659a836e860f09ac5d48659089d05be4af8a8b02dd0bbe33182ee85eb009c47642ef803a034c583428988f22ab213dc0350351076e7908115951e1c1201ac0350bca045401a41cd8c3a1b843a2410785160a22019c107006602320e0c41105dd0456391830c806b2f7401a40ed872a158201ac035022a014c076415b8d160d9c01f411581a6045401a801f083207ac4874115822a00d400f841901a607ac2b54115806a007c20c80d303d6198407ec32511b103ae1ce861121a900d607584930cc2007c069831b069a07e45ae842909be1d6413d8035022103ae407811502b62ef40e08661003e03ac2468759172212cc07e816182c233bc20287f481fb12340ad8b910cc212cc38080fd0d360bd400f8759087a07341068677122223941da41cd804e39e207ec01f13f212345c881c1086e163c2858429008e3fb407e40eb822a034c5de81cd01d60c1c0ed8419109203f41a988a31052023c0a283a31b0217dc6bf41db869e034c1b8820d028a21244408d750516076c19681fe86e321244148d73070a219c7c7837311463ad21a7c661003e0d3c0a280251a62130469b434f804a375c1c28d3481d7073408a8bbd01d629441a74353909220a47c48d7d04b201c44518eb0869f3d940a28d7081fb0d3c012875a81d7073408a8bbd0a9a056c33084191382007c1a9820d028a35bc6bd8d791aee1d2c07580fc86a735cc0fe8f5a839b310420c80d31f6615ac618850b09e60e7a08ac1cd091a04520e6c1cd06a63c8a0e6c54d177a07342268a7306fa162a0e6cbbd06e211341be8ba50a16034c0e688a3073f12047f641cd873e0e147ae81cd1ef50e7e6bd8d6f1a5e10546ba437d8cc210644e083bc86e3056c618850b09a6127420f84f3090213d4472906b161d0d4e7968c231e410d3e1b788311fba21021a6c31b16ba007c33481f904f6034c249854d069a228c0888481006a14542398fc7177d0d36334854d004a37346e084c11b850c3618d80d306190cfe2cb894e861b2b1c17f42f5804e39da179c7b503d50b6e31c86fc858b19a426042a3808224a214fc6a115090a5e06b834e85231c7c4ae428f8d4610ca028c0510b69093600785de84930b1405e422581b621e210fc0931d81019e0eb80668127024c05e41db8d2e30fa0e0c6610381074606985d8839b165c2e241c1893614dc55e40458d4a01120d5ca1d071609b2045c1c103550116330801b008a127448a82710876022c36c85e907561fd20e0c4b10e12195c354816f12be161c4a98487148e25520d5c54f135e181c277419b8d4e1fb43e9880715850436291810c832b0e7486a84b11a3e203205ec067017a366a08ec597129502f62128067823a2b3c08e80bd049a019c04f8195137e066c09181ab0e4a036c6d78db317d613146964195832a047405e824d00ce066e0918dbf1b821dec2628d2e832b047405e8067013e1c946e58db11b8e37341f888d10335048e3518bd480cf02f46c5811d032a070409781cd049a02f408e8725083a372c6df8dc10ef634bc0338dcd122e371c34f8c19091d019e08e80bd1b8209346df877b1a5e107409181f11832019a091cdc10ed63714350877b1a5e372c15f8dc703a2048c6e441d181b6076c53180c101c6087a091c69d06de23fc7d38fab01b6414c39288090f0a0da41bc8bcd0f9e0a0c101832d06662c041c78b5902461b9457041cd823a065412680bd0e4a036c20e8db11b7e37040e68dc70d2a2fac3118d2e832b065405e81d1023a1c9406d8dcd08120a3a0cac0bd08aa04740ca80bd03a204746e58db1044a371a0e8c0bd023a036c0e88a0314d236c46e382491a5d093608e872518360a5c08e8725052202f412680db1b8e373414f8409161234ba14fcdcd1b96370448b812e852f0474392866111160a4411a80bd049a1d3c06d876b15ee372c6e38dc51b0637241848a1700da34bc2858015093a2f9a126c24d02390a4605e8db10a720472126c725090a02a20e6c297039906566e08db103a20652112c9df16a22ed46e641cd8e4a036c15286ab039a170410a82af192a181c1a941cd874a0e54305419b874a16bc10a85dd0e4a036c1c483f10a86013c48281cd06722d043a381690be2066a0e6c72501b60e241f88543009e))))) (q (q (q (ReplayFast.packedGroup 6 0x39408a812d051606f416e80271cae38cc4e78bc085170e7c0c280cf022a039407b812d0cc60b143508b7b06fa19142c78027143e273c7f6412d822a0e7c0728663058a03dc0c2812d0f46033c2a086a10e461eac238800b16f60df41c1864505fe41442af8c2f128607bc18183d907ba0f6c1dd828b132226544cb8981132626342e8847507ed04b633182c50d421c8c19f812d072a0e0c19d88030fb61f4c3f885bd0c56180c3d4877e819f198c1628013022a033c166827d062a0df414b854a819f03dc39180130d42039408a830f000e04b41ca83fd0706201c3ed87d30fe216f4316862b0c121814229817b1342033a187c0f70e46198c162811501ca1a845bd837d0706191417f858f06062fc40138bc91cce377c5c68d44830b198c16280f70d421c8c06b8183214a0df41ec86450b620614187827d00861da425c8fbb0a950c3e07b80d7067e061413f86a10cc60b14391818306fa19142c7839f022a07ec13081a9004a009c487873b1459061607b80d70d42198c162872303060df432285b1214a0f741ec8013022a061407b80d7067e04540fd82610a9507064a78942830b09f402182970ed212ec37f40058d42198c3918c6f000a002c1878b7b030a07021ddcf511f1635fc7158eb30a2e18647c1439f927603da130c04904c10e5633182c506fa10441bc83150fe60eea187c30f07da0bf219fc663058a2dec0c2837c836734740d942f58e46411c00589f685df106433490d685db0f741f08aeb18cd099e18a8267213909865bd90a515ea0e345fa830f07b60d02115c65d045607d416f8476830b0e0c19d905081ef09840c280f684c3098407b41db8cc60c3c0ed8bde84c3198c352826b00260984162816303f20c545ef837d05de0dfc15483c2844b0e2468b413d8c7604f2027c38901ae013c0b840f7901e03dc53a8224838f0bb417483e481ef09fc11280f7038e004c02c81bd05e9071e07b822504fe071c0098059037a2d1a0e3c27f01ee0894009831d0cce01640fc81bd1ace095c01381c710b503de11280f701ca09de0108c5d00b10896112833f04fe004c07b827711b10cfe13f8225002603dc13b80130d3600946358dbf1b921c4c6ca4277951e08f60de8c2e844b039411280f7047a04541e3422584fe03dc11287e0847b004c214422580261a6c012802718d6089411e8dc717f2365211eca8f12122fe47324225844a37244c18d94844b073c2c788fa834b106c351886e823b415c46b8f4481ef03dc4e98277023a0e540d2411d834a03dc08e41a5834a03de07b823d044a211c1ca8013097e0162112c23d01ee0cfc20083950802039408a8e2d14ea039408a8d3f08f2004c18e866700b207e41128257073d100600982f500b10cfe11e8277067e0e560de895a867f08f453a8277047a004c34e80e500b2009c4508e77114e0dcc62f427f81ca2fc213bc0f7185d08f611e80f7022a100413b8e17047a03dc2008277022a0cfc203854d1ebe33a46768f6300aa225c806827f102617cc2b38591099a146a19fc0f7047a100479e8277822a09dc19f8e1f072a388a19fc4251efe0cfc239802514623722212c50f0d3a24b400c900d0db62eb4012847304fa421c0618dcc852f010406182b3052d100611e80f7177e045413b84011c3e28ac71144018d3a143c2b98aa50db509de08a8e151e8a14442b98b46847b03dc11e80e5022a09dc70c42c5861e33fa13bc0e51ed20394525827701ca2084239827d0f1215aa14bc0ad036a170a11ec0e5047a250a13bc0e51e7d08f608a80e501ee292c70c80e51ed2039479f882108f235c207bc0f7101d047608a854d1c0e3cb408e8f28834b03947914131804e2f2458f8d4481ef2efc2a680f70fc2008416240f781ca250c0728a4b01ee009c73b81a51c6d03de07280d7114615aa078c3731f562334812813081cb045439283f101ca060c07b80f113d60a5c571842e81ef036c392838d191a16dc6368a491a1208f2078c0f713ea03941f881150cc61c940c1801301e20c3c1be83fd080231a406d872518420ed42d78c0b0c7615ec13b437d8cc6109207bc0e5004203dc2a6802101ca10e45c2814706f910e633480210e4a039408a80db0c86038c39281830cd20084078830f0802092c06d86430a4a2e642238557089508f60248a2683070c5484f40e581ca2ba411e8bc901ca1c940c180e5004219a407883030e4a036c321850b07e20454392841d123610e421d8e071c462fe470e44398872358a21dcfe3004e213c72f866f1cc910e66bd8bf91ae910ce392818684f709ec4e441838cd210740c141a58b3a29c47e3882908e601c412b81a4885f004c13080f1061e092a072c0e5047b1c9420e896283b70b644e240e581ca3a5408a83f101ca27d400980db1ac6381c78f8f29085e145c30c81da81cb004c06d823d01ca3a84547862081cb3a644fa8ea9022a379428b83f101ca353211ec23d13ea1e4211ec725083a11c4617811507e2004c06d823d1a7a388c60f8e17151e0f1a11ecc2f047a009c012801301b62efc5478d8a847b145c009823d0c3210be181866301e108f61f88725083a35ec5fc823d1ae91096125841100b510561e9839c8803036c392833b06e10fc606d841d07d73ecc2a543bd876a170433f43b596961bac30543a389f214cc2a2439d849609cc02d437d8cd2) (ReplayFast.packedGroup 6 0x3d7c60d89391d42385c556815f1e7907265438092838f198c54a841100ed049e04980db017a049c36641c1950e2b3c04941bb9de21a747808ef10d3606ec0e081c71e1a3a245078213128907060e081c7838e06ec0e481bd1bee0044547813e839304fc34887ac838f3bdc77886610d36401c78641c5892e3bda0e0cef10376070434d8f0d1e0617ec50188eb1996142c6ac857903e21a6c78685b30d22198c32f838709fe3c2421b8569113237da0e0c1bb1de21a6c0778f0d03e23c0a0ddcef10d2e3c1a0d6c049016106a60498eb8822304dc08840eb81d6203486a419d802a10a20c8c0051da202147a44185800a3b1c0428f2c82f70aac16784b511e6073a0b7c69b002d057e184842a81ab03542348a9f0a4e0aec32089c882a702b430984b90c76136c0bd41158ca60fec1ec83df07c204540578cdd0f021e4c595414f88160b54182414d9e1203047864089851e125486685e10112030c16b413f9b4604e60118e42824b37dc3188f0882131c7c08480ef14c20dd402980bf0d56175419384ab0df5044e00b880e80e31e5459d40418186003c020859d06e604e200bc17d00e2005c08981bd0836009409283ff027e3ecc6c1412590920494012864711ca106c697804d01fe34f42879057086a1b6a092c25910e9044e00b814d024a044a0a6c0db17e1049620d83ea822705f4424802705e221d200bc07102fa044c0428f63024a1c6411a814d1eb206f401284091b8235bc0a7850b0a1e385c3f2831f138e0f4400b414f909221f436d881308e610f44f8414d810a107406d814f004a0d4c6b7411380e205f40af8145024a21240de84ed010a08d443a825702a61f9418f89c707a2005c28586db1fda11cc1d08bae802f005c31e814d0225054e042816f11b2388c3c4850f02a505be496874b11860f1a0afc15f07e22fc20afc17d028b009c0fe8d44824b057c0a28849004a21d412b81251ebe3d646e0850d02a61e22092c84910ea095c0128085024a3da47bf8dc911861d2a092c84910ea095c41486471f92218c0428125201a14342cb86db11862362092cf6d0ad6030c0208789024a11cc75188210391057e0a28085109221d412c8d771ae235ec5158d6e829f036c3928beb08123d8a0a2c0db083a0fac0138144820b14340268104829b06441c841459cbe1dec6a240e38022038a08dc89310f609644a3886681c7271c18f80d3023614b40d6815f022501c62a580e300e230bc62e8bf10bfe2a9c5df413992e605d40a6878f10c2095c467834481c7038c617413592ea092a074c135049a041c2dd40e380e205f456e81c5010a00d404780e3114612040748e171a7a37940a285b91c3503a60428005027205140a7812f01d216e47b1414f9eb63dd40b38ea48273005420c8d6f17c6252c6bb86650f5d038e042803511463d6470c8d711eda059c751407181b601c43b880e28263013462585a112a9038e20e8fb301c504962ce8373118a067433e40e382de021438b8d6708123d22064c2bb01920492038c0e3083a0014392807100fa01340c2817d1f6642cc56b814f027206a40984185838a01c6392841d00e205bc0428fb3035204c4869841d1f6605bc0428725030a359a0d4c3851acd053e042884910fa053c0c2c14508123d520a7cd6d1a76207c6b44071883a00140fd88a31f6601c4042892480e30014097803500e2053c424882910ea09646ba85f71af5053e3928035083a0614424814f10e90616424887d10ea096469e90d3047208346b94071800a04bc00281590c8e218c0388ee51aa6310c76c40719f4e409442488291be237bc1b9882b00e2167423982570f7a236c34f8a3282fb00145de40e3800a038c0428ed1010a1074002803504be0562071c0e3185d04c67ab84091ad5038e00a817d030a31a433080350e3a036c32180e31392163c555800502b2096401387e10262377a0c2c04113ad05f638e8c1b185d05be0028ed081c7038c292851f0e35058e14d8528825b1a64231411587b21d02083c043018612dc45a40f7845a3052079c01308360bca072c013060d0066334801901f209f4249849d04ba1a841f740cf8082215a002c11503f6039407b87230cc61a8406780050716099c13584bd0a020f0c828817d07b20d5c16a86390579033e18e80cf04ee104c000800700b1033e391831d0fda2e240608a7515f2198c136838306f2033c1a6847f00ba0d9c81440cf96ba0d94297400581ee001439181a4800b203c1cf8005047a09fa002c1fb022a03dc067822f000a03cc33182c502de058c208838304ea2a841cf86a10e4603944ac905105d61fc436285bd0c561104346843d04fe30bc0138bc91cce28a472f40f38cc60b140b7816304ea08bc07c8aa100261a8406b90a504c20bac36285891fa2174c2d340cf873e03dc0fd8185019e04b40dd8107035203cc26841a9830a03dc33182c5025a0b3418a837d073e07ec06781bb020e0e0c07c822904fa1a84072895920a2163c1ec82eb0fe216f431686050e223eec8268473035200940138ffb1b1d041e07b8663058a0b3418a837d01f208a4105827d019e039408380f30ad5041e1c186a112b241442c7832d07b20bac3f885bd0c5a18143888fbb209a041c23981ff10fe3f240e041bb8cc60b14166831506fa1a84391833f100603cc15c81bb038d04b61cf8185019e)) (q (ReplayFast.packedGroup 6 0x107420d800f071a0ddc0aa824b0546033c26c84b908b21b1c37c813b05960f3419a879712f61df2040c6530ca2262c20e82090016002420d800f042608ac2059061056a0adc1c6810701d2066406482a302d6116436380ab02761bdc01b89f301020d5c61640c98ca6084c20e82090ca2262c20582b5056e041c8308009031a03220ccc6530426107410486511316102c15a82b7020e030c8308009001e021c83385ed01930554064813b006e26cc0cc422b8ca6084c328898b083a0824007822b056a092c1bb818b1442033a115c00f05aa032c169862684270f6410942098c9a070e2b180928147028c0e140238046009c6d14207952a1c7c19e8c2d040e0bec00180ef0e0607e20f4c65d045611dc16c81e883db31c418e857503da0822133ca950c7e0812132c663039d04de3518136827b004c09e42618cc628620f2c00703ca19d212fc00721790976003890284ab3f74127c00706dd09367e4823c8487239421684a8847b001c3234239800e132a114c24b1562266a0e3cb9315721e92019c54b1b4602f44a8854b1b4602f419c81c68033006416680f904ba127413e8033186104f654a821b039e01dc18d813c84332a1c05e421381ae0dc20f7c0071661076e00383690342069c181832d0e661ec41c741d1800a021427f41cf84362a6a0cbc219039d06560a180bc8303142c0608af282c3061477840eb88920582072cf031ff63c2204fc35f06c607da038c01d064101a60028068800f001c04f819501ca03ac038869911b2001c0c0809f032a039407580710d322752038c09f032a039407581d1030201c40cb41d1800a03ac038890e832b074434c819500e2027c025890e83a3027c02580071b9a00940cac09f0096060400389d5013e01c40c086990096065a0c0c09f0492058e13580f38cc601da038c007013e1a440388137049101c6038809f0d22060404480eb042501c60ca80f302c6027c038810901d62512038c071032a058c04f8053083607440de800d002237da0e8c09f032a058c0afc1031ded01c604f8163032a042407581ef0d22001c03884ff0206014c20d8f0d1dee3c1460c8f0911560c2446e815f20ad0656079809f000e1a440498137879e014c52b826b0cc62ccc2078243026e26d410c81f306460c3209bc66304d62f145a4410980261ffa079c163000e027c3488b5107ce03cc0e889b704d6198c0f98b2103b503ce348809f01ea027c07980ea81eb014c51785ab16a20dd41f380f50c7612ac5c3836b09ca138c01f839b021204dc56682da81eb014c51780f5045219020b1c00501d6152a045cb3317b61b4a038c05301162a040b181b1199201c2045c053032a058c118808a82c70aa432b805311f209bc0b1840e84531c941f380db0af615fc01f421387822d3c24a82710962131a0ffc48d0a3e313a0f7c0eb03a207bc0128dc683df074401281ef0d2603ac0038d9283df009c0e8c1d10d2603ac04f8249137501c686a83d700e223e2075c1ff03de027c124817b187901c632b80eb0e1208c403889c08223012c07f80110ca6262c0ce8403022107fe04f81d10d32092478081d10d322efa0e8c1d1013d07be04f869303a309240038f0d000e1f820ddc1bb146e09bc20681b083772ccc0a0840e82230c44088419d809628dc12a82a705fd066e1e7819b0b3d01f6002807c800f027c3f5800682071abc02dc4970339001e02d8007013e09ac3318d03000207f202dc007013e074402d801304d6198c1e181f9062a18e202dc007013e07440dd810304d612f433183c300b60af41ec8c6683a30e2c04f41bb800e027c34883cf037607440cd841683a3001c10c809f04d6198c0e7cfe903e506ee04f8007000206ec10c8ba88377027c00383cf03360f0c04f83cf05420a945e5824a83370dec5d94103813e012c00380e5013d001e04f8007020606ec0e7804b03363afc1c58a1d17f611145e784c9025e28146ad826d1e1e095c78890970612144450341cf837602f456041bb837602f44e841bb8d2a012c0cd8ec3143a073c097419b80962f3c0494103800e02144f04069810a13fc02bc04b03f9001e04f81bb000d00f6390803d0dc6141a01ec7210a0e2f6437585e68077015c4ee8b36800f1a441c581fd000e414439182ff06aa002400082cf143a0744222826512b208cc01e8c9b00d215b4081824b0c720bb412787d321121b3c362803b17ca136c37e406983fa001c1c5826512b2002450e8c9b0e46066c222905105fe0d54195806904de2aec3f98feb0dda306c36b86bb03dd07f649785d883a30e6405e41bb8376027a0e7c085088a358450e838b03a22f3c1368dff1e2a088478d41c18a82157c57981e3135106ee32b82f4813f027c0dd800500fa021476c809f03760014042869d115906ee04f80270661057e28686910b1e1ecc2378c5508e627fa04fc09f0376057c04980bd1596027c0dd815f017a050c2a440a781261c9406d80bd009a28bc2d085ab189615fc2bd8bd513ae106c32a86cd16ea070401480a7040907060568201007d04f62c48fd1027a1f320afca870375027e0dd815f150e1a6434e8f2d01261a5434e809f025e3c9c04980db083a02f47d987250d3a07c460d81d5155a381c763851310863c7a0afc1bb03823c847b089e90a9a2a1c04980bd1db2107444d80db0e4a07c404f81d51f66) (q (ReplayFast.packedGroup 6 0x1a8401e80830cc6024c0b8865715ea42941aa865f0656101411988351fd60ebc1fc8541165a1b5c65481e709c21ea41a08093100205640428181005a3c12041c6a1007a2bd48528355143a2cb4391838d010605c441a87d307ba031408083af03960b7c195829f069a0302080c6d90da6138c65440c5a14a1a841c6872315ea0d5404188350fa60f7401e809306822bd485283550862020c39180c510021eec0b2832a818b0e3457a90a506aa10c4350803d0106024c50e8b2d0e46035c062824b0062064a062c159010a0d54350840506561fb423f81010fa6126416c82e5191642147ea80c48107035c19f86a101ae2dec57a90a506aa1c8c04190530822085c0e6408395f200143918082839b2bb40fa4083810611c20b8c6a115ea42941aa8723071a035c83d87d90c8a1fcc1be832a82db0e3406b817102da0124164403d8e460e3406b85530b6e00f43ec41c180622a3c6ac846b1e0106e678080071e41063612b86a504490346068818c833f3c0423c819f01921d2c057850f1dea16646f98b3f1d0906de2878140836b14340a0419f9e12066628680c8831b010c006415184ba24cc11e88e50ec6054439687b909e1036606c85af036e428200bc2590315001e00380168237001c08d418b800e3f5a0c4c00718bd05ce003882082d7001c3d74155800e07320a9c00710d1054600387d4829f001c4334141800e3012099c007185104b600385b88253001c5f54119800e13a208bc0070e6901b6003806c822b001c6634113800e0e3a087c007156d041e0038fac81f7001c46040f9800e209a07bc007046d03ae00381d881cf001c31240e5800e4032067c0070c39033600390268197001c4a540c9800e1b6a061c0071fd902ee0038fce8173001c5bf40af800e3f1a04fc0071fbd02760038fa6812f001c22f4095800e116a043c0070f790206003823a80f3001c11f40098012188a03ac59717a204b2038c3c90d461234245804d1552045c1db82bb01d607fa02ac007117901060038848806f001c438403180123eca006c00f00120032016c02d16362c643368b0c805b00b45f78671178d00b633980ba8013003c328864d08321074104802d03ae0014134800907f60d0c116809f00e2341c07b8cff006e15045798361021e26444b58989135a0b042bb8211110e24740118132801300b4002841d0412194420d80fb0102157c0f180411b46002416483df00620afc30981128063194420d89a70dfe0292004c02d000a107410480411b4602040f1855f01f6390c00584190c9a00240078985033e01544d3809d012e264c4b380e507b2266408c896d006200bc4cf81f703ea2df403a8079135205a44d184211d0d015601680410012106c00780550976033426c827d010d015620d8041083a02042af8209005a00140f189851b4603ec721800b0ca6002432886050c2226c406580e507a2264c4cc80950232259c4b6802f01f1010606180fb008201541e980e680ab030c07d8041011e1074104802d000a02040f1855f0012106c02a8fbb015a264c0dc80b90dba033c064863b0971020607d8009020e030c05780ad036a0202057c107018603ec020802d0ca6002420d82b307c204540578781045e1f2c19781508227137425d4107883a08240168005027d03ee326802d001e09cc1ce831503f1039e00586530601032e3ed8173144902be061864d0ca200b413480091f7602bc06583df04f20e72072c64d0ca200b4134841d041229b420a40b9883a157c0f1896713320b0c05c83c5116e20fa067c41b057e030c004800f02a5032e20e82090012030c7dd80af07be053c15b40c98186107410486530012194420d8fbb015a1f2c30984b90ab613643e880811426223c2de81e30fb628944d840c58836368c15f82b9014a263c055c2931e0d029678084a71e0d020e20e84190381020620e86530012030c5cd80ad0082284c1cb402d800e0024040802d014a020c2a580c300822274089800b0ca61944153814105fd020e0038081014a020c089802c8107194c00583010f320bf40048651001e0dfc12580cb04c6170c041825101f62e9a052c02d014a02ac2a540a5881600b4005865305fa0bfc064854a805b00b420e8209027d00b6003802d06d2106c040812f083a082400780c507fa02945cd82d30f12033c23981751e021664281845e818b002c32980c505fa0326064835906ae00da064c3d1001e29f412583a9019d03160618009074e02ac4e283d5049502ae1af835d006d00b601680a5883a0824781402d8016194c17f830108360204097841d041202942cc8e4300460d540618041005a2e6a020c009015500b620c841d04123bdc328841b054e00b47788789008211cc786826d01c902ae1ec83db0159029620d841d04123c02040c41d0412020409f80070ca619444c580170e0a02060408009001e030c05681b50156102c052815501890296055840b0102002406180ad036a3eec25186530ca2262c20e82090016003c17f8303019205d40c4858904160bdc0438473020e10f4052812901d23af40ef887b109e039c6fb41078ca619444c58419083603a47788ef70ee63c02074c00702250326205800f018b10c406240ab8102002406180ad036a002c329800f01560bfc830824b03160ebc06740ab8102002406180ad036a3eec30986530ca2) (ReplayFast.packedGroup 6 0x2a3a018c003006105760018afa82ab000c5b4414180062dea09cc00303d5042e00190528213000c28240fb800605a207ac003021503060018300817f000c17e406f817e030478180c100de148409f40878d622e540bc406f80de10ca041c08302f101be62b8565028203ec0868c570d6201bc36080f48107338402986b104a2314c129406f8006030424b810900a6122478681390c9601bc282850b019211cc32b8ebd028203ec0aa863b0106010443e86b114f62d442c78f0906d212bc36b8257212e380c4858dfe80df000c06084970c96050407d81550b1e020c784813900a61224786809f129a151c09f86c102ba2d442398369019205cc043872900dd057600180c1028203ec2a384970c9605542c7863b0106195c784805309123c3404f894d008221f408486b11d7a29ec5a88369095e021c36b825703de425c395806f9c0601bc6ff4155800618cc28385090a461d720a0c5ab15b6153a07dc0c10262368c06081188107000c32b864b018204e424b805309123c3435885cb04f6168407d879b0106312c09f408380061684325863b153e020a07dc00300a61ac42e585a10b1e192c32b827b0912316c31d8a9f08d2142c1d180c90fee11cc07d8ce106d21bd40d84139838a03060608248817f02fc27680c1012502fe00180530bb23c341278fbd02be08f447288f1013e253405f838906d21ac411c850b0a1a3c24744859b010e1f7438c8df7063e273205fc00302be298438c80bf1e11003e007800302b904de0018b6e826b000c008825a823f000c4ad408b8d62022a054c21d03d101c603880a8814b02946d1407187e601c2086c01102190466012813881ef074446c40ef800a3c02004c003001103a6001905e81c7000c17c40e18006271c3f283290126107407182450179025e4128096801b000c00640db836a3c2206bc9bd12fa242a069c02d1d1102e60498ebc80ef3b6c0028f02807b297412740378ebe093a005c70103c9000e01b803d037a30bc01e800b01b603bc0018c5d00ee05ac72f40778bfe00da01ec00b157d00de005803d01b6391c0de8e41142a03bc03b400b807a009c00580db1e05002e013803d001602e4780400b806e1c6400580ef030d02e622a8027007a02e40de80d701de000c77b816b025d02e625e800a806f009c01e800b1e1200dc0de80d31bea035c74380db15e6032c05c859b0aa23bfc4918efc806f00dc01380ef000600f406d816b023100de07080d301ae03a475580371bc903a606980d71bca032c06b800b01de1c7c06d8187025e0bbc24040e181ae3aa2005c00b007b036c070400b81d23bc407480d71d1203dc01e80e901a6036c6fb800b1e1a04d408c400b81de002c80180f7007a03a40698df7023e3c0409a86a11e1904d600d8d591886059c42f88611d7a23844678154823f03dc06d8c5c8233317478040f781d200f40de8ef680ef3174780800302d500f601e80db01d23c0a01ec0f701b6024c07781cf00ee086c12b82e9007a080a080c207067a07b207bc0db01d23bcc070c09301de158a062c007141903063318137033609ac0cb40bf80a61ac4121823c808f02fc09a404584ae062a011c59d0ef1006e00c8ef7037a390c01880228033198424e80191d7a006c34f80c51e06011c0608f00803701140168ae91d12006c78140459e0e0cdc2858f0d008a3c0c02385931e0101167868f0700323af419b850b093a125c398852b1e023c240228df71de219bc39e81af109e21f46d18467006103163988f0900323af424e852b1bee0c2419b850b0cc22d5c785806d1e0a239c26940c18ae2006c74480d1005a04942cb8f0c803713b40238f01003619840b5409981b6107431140959f3a047c5a5408d81b600c2041c3a308d101ce5c2813e807b02741418fab010100ee79e8f5f1eb63d847ac8785023100de2888036805b1c8c6588a1d165a0e3401680d11926211401d8007010a35445948ec902823b1201dc02d108a0e34649809301a22bd41818a1d00763aec7778d5704aa20da01dc03d005a21141c68c9301262cfc7848b2d1e0200ec0688af5214a0c0c50e84790512357404187dd00e63152041c7230d421f643e981010da20f7416f81ca80e7243404f403d805a21141c68c930126034459f8f09143a2cb47808af506061a8401e80931d763bbc6ab883704b221ec43b883b1f923eac031834b14ca02dc2518099050606b46d0403b805a21141c68c9301262cfc0688af50606287459687230d4211cc0418f011e1200f475d8eef1aae20dc12c803b10f6163c41d87db00ca05d40b6403d812628745968f0115ea0c0c391838d01ae00ec2c787db0fb205b43ee8175007a087c0398d5c8107001c0428b2901923b12039c03d1de609645eb811a807b14344ff8c548077024c04b88c91fba00ec01e88371aba03dc6ab403d8126087c07b8eba80773bcc07b8eee805b2bd485283550d4200f4041864d0cbe198c1958093106a0fe41d883af1fd605c42c7802d00761b5c2398af5214a0d54195840507f200f40498a1d165a0d040c98801056e32840398fd509460234003808501c23b32046c0931e02093404a403b8cae2bd485283550d7e02343b38280805b2bd485283550106198c41a86a10cbe0cac7f583af07620fe401e80930a82195c556802d0d7e0d04400828102b202140c0803a805b)))) (q (q (ReplayFast.packedGroup 6 0xcc045803d18763bc2019c00b028e00660058c031e0e3c2c01e8ef1005a3c343928ebd003206e42308da300ba02343988bd31ab23c244118df68033002c6018f07005a3c3401e8ef10e4a1a8c5ea8e8906e6072c2c28d59011a368a005c02d1e1a00f477887251e0a027c02088611052002c75e81cb1ab2023401980190d4643345ea858f01363a2200cc03d1de200b478687250396356404680330032022c04e824f037206bc783889b1e1222ac6fb80d101e23a22005c02d1e1a3c2c01e8ef10e4a002c78381a501de06bc48b8da3188e3a22005cf050d3e00b4786803d1de2027c486801300b23c2400581db0089002e331800a80c305bc6bd40398c5a1d0a016c72119621a84390841d10de00e45de8039005a3af201cc02d00722b2c0434039805a0214780805d010d00b6567802d017a2b2c097876b0e42042c07487f70eea201444d81f1162a0ac467280290c16082c111832d006207344bb8aad0002163c0b981cf02da15ec1818039016e040c0848ed90512043c4648fdb00c205dc6f64109807a077c43d8fc9021e3c8441d825900be05dc06f4103806e22bc76981131dad03a605e86a1083a2bf4074829d056206f2074c41d0d422bf43908655021608141a3812681cf0a74156824a81bf38540ea8e1681af16ac09840cf8026057a060c41d02ca021a005c1f504c2082c00540bf84b20202045c03d1e3e02260038ef6810f04642ac407d8c2a06fa02ec03d1d7a3bc40468ef70ef63562014cce5162a0ac44eb83390052227201ecbff00ba006c041807d083a1c94731820d010e017400d8083006a1cc46ef803d1ccd021e72a812903b23512041c17d003501f603e805d1cbd01f603e802b083a014c07f407d82f6039a02ec0270035011e01880f68057006c00281590176039c07486b10836040c015852113be2d445ea858f008e095c120805d094602d409c40478036020c239804680bb07047be801b00fa3dfc06b8f76808f30bc06485170f2100ae20d81a30206039c0dd84030816006c05d80530056192c023818700820da443e805d010e095c0e081dd041a10fa043c01b03f60224599808308e6021c691803f087a097c61740878a9e163c084405d8806102c0d9835d017d00ae08180e70376100c00d80bb03f6022402986b100fa00ac237854f092217ac68584ad0276017412b8b330116348c2288231007d01760e0813b0a82010443e81e103ba0c0c105820d01be1b1c7b88451018100ae01581b106d2163c0818108805702ec00d81fb0112039c07481030056163c0dd80530d6201f408e805d19c22aa40438d23019e29ea08ec10306d2042600d807d017603a408480cb013a3dac7b385831ed9042605d823d11ca04747b4405d8036103c12b86c703820174020887d03ba08347b8405d88060fec344805d0d0900ae015840f04ae070421e858f1e8a41d47b4402b83760fec029801b00fa106c1c4813900560424248808304822272084c4d50b7e12b440d40e981ce006c03e81bb0e3e061c19a80bf06c2282a073c0cd0065033e118815a819b009400d40c18f3e1a3205dca97003502c619c80c080ff04242e08168803701fc0b1801a812f18b431d81ce80ff092400d40758d4a1c640ce83fb0816100c0748313038a07941b4835b0fba1d4428580cc80df00b47864063894602ea02bc04b026d006e03a805700de06ac031847300de3c0400d8ef70832015c78180751e1a01fc000804b09fa142c3778c19014901fe00d81371ded018e0318df700363bdc00c8d5900de3c0435280571e0601d404b8e89005a3c340e9807f03c5025e0378f010b3205dc06780971192233c12b8fdb10c201847f7814b06d2024454c8da28037018c6fb80571e0601bc780801b036e3562031c06f1e02039c744805700c63bdc03a812501623562092c7271e061664099850b183e0532073c0631dee03446ac806f1e0211e403a872700ae3c0c1278fbd084e142c3a5814c80eb015c781806f1e023c240588d59036a3bdc03a84730d4a19840738601005a3af47868597186a0492073c06f1e02015c7818f09016235640da8ef700ea198435284731d1216640738df7024a2e3424f8ebc81cf015c7818e8900de3c0478480b11ab206d477b8661003e05aa069c16b1d1101d60378f0100ae3c0c78480b11ab206d477b80750a2237dc031c063032501d60378f0100ae3c0c06980751e19034e02b8f0300de3c0407380d28163015c04cc01b1e05018e025813e80af14e409f80570d4a3bdc025806305320264129850104ae3af4020887d03c20c0c0d040999e1a0da435281e71e0e01bc780872513163a242ce890b1e160a4404c8df703123562031cef70d4a012c0378f0104a2225412b826b1ab23af423c8041107a21f403181e1016e0c0c05880ad0bf21c944c5830b0301079e025841d00de3c0435582cf06d22a8c07f8df70e4a262c02b8e8903123c320e0c255212d000e00181c083cb000c114419d80060672088c0030221076600183ea83ab000c1a741d1800626aa08dc0030235073e0018c0a839b000c0ea41cb800610220e2c003133506f600183e88253000c094419b80061dba0cbc0030f31064e00183e2830f000c530418180060aba0bcc00317010166001805882e7000c6104171800615fa0b6c003176105a60018ac882cb000c606415f8006) (q (ReplayFast.packedGroup 6 0x144c0b5403f8606055201ec2c7012500de000804d0836057c07f8013012600da019ce070a1e24ac11c402f8002013420d8f23005703fc015402d805a016c026841b01fe00cc015802e80733c2c0038f2a805f00e4003803d005e381a01ec001018900e60008f03006f00bc6fb4033811200ac78f402f8a1e030c21a80c8805b00040678092805705ec01540239e0216642cb806f025d00766c581051ccd003678f8f21003a00140168019004637a40428e13013a165c466810f1a72010c0064023803a061400e801901a200b42cb809d119a043c609401d8002007470280231ddd0076000802d003200746f98093005e220c0198e1316c634e401ac27d01e500ce000802f1c1e024c54a810b15662bd40a0824b1c220c0c054806d1c1900be0008bb90125007600080d1003a024c0cf8d54803b034418d8af50636007423c82651aa9007600e80590e96066479d402d80023c8a014c001004700b404940198032008c00080a10125008e00c8ef1006a381a00cc0010032008c0d480291e0200b470440298002006401181a9005e00a478f402f8002382c779802d86360992014ce071de23a54070859901ca3ca2011c00103ae024c7784019800a04bc00581fb02c23c843868f1e801700940188db08007019c6d140018002001c01e8e4d004e000600084c500060004005800100062b3c016866312622ee42e784930089002e01880bc8003000c5678725005a00f400c8455006600dc0d085f906d22b1419c8391075600e405e812f00162f4c011869f162a0ac40148001021a03d4076802f030202ca011c02d007a008c7968f2b18123c9a011c02d0092008c772877b1e91008e2ce82471dc6242c76f400b803211540198039034200b41b48acf0e4a00fc3988c1b02b2008c0058283040a082c07c80499af61a1c6bc400b8016012471180eb1efd01262ce816707ea38743fc8e20804700f47968d631e56381c0118f26807f006422a8033007217e40d0802d007a0ce41c883ad0e4a0da456780450cbe226c03f875302b2142c1138205050600fc7968d631c0e062478f403f803211545678725005a01e4449800b01be0ee40b38f48801735ec2ce800a80730684016803d0bf20ce41c883a9159e198c4988bb916d6011201bc0030066006422a8acf0e4a107401b86570caa00e454a89311772087402284770d6a01ea01cc037000600cc00c8455159e02f42218fe915ca0ce41258747062e01ac02240378606000c019801908aa2b3c392802d007a00e418c8315062e04bc0228c1b02b20274020809f006e3eac43e890d04160814141803f1e5a358c7928f2b1c0e3c9c794859d03b61de201fc8370cfa35ea01cc303000600fc5dc80e11136056401c820b006d00e65dc8038807f00f401f904b007200f48258725152a104405883d3169900fe56780330032115401f86631262011403d821706722b92022c02d077900fe05e802d012a1c940cd8fe900720ce4073832b0796092c03e8bd30dae0b84059815d11bd00e605e82051fd2039a019c03306662b92019c7250032115401980bd083a32840248acf00721014526909f0632065c0c78377075e0ecc1d88173038e292406c80fb0b1e018c02282b10402028c01f8657170611dc2bd870e807f02bc23986d719de00fa022c121035900e63928033017a01240228acf0496039c01c81a100a2031c05640518c2a2d9c3054039840a00b401980bd14b62b3c17380d91a1a1c94022803d20960f2c17081ad00722e5c25c4039805a00e426c82151f3a1b5a019c725006601161c080b0806700b45dc87250306198c4988a95159e104410b81f300f602541da80970b4a128436b819b0c2e081200cc019024635bc0198a871db100ce01680451ec50066392802d007a006474a8ead1d42353401981cb1cf900ce33180cf0279006600c8219007a3c840168f6306e635bc5678f6100663d740228ed90cc624c45dc8e171ebe1de42c783a50a8e0b1c40b8f5a808b00f41238f20806700f47908725083a1a7c6198b150caa3b641058152803300f4392802d0d4600647968219159e01340a180cf1e5628bc79380710b1e035c3fc8f1f02e2242c04f824f06d224dc7de81a7065a029c4e1876108da151c3c184730845006600c803309fe198c09e40338032050c0af80cf02b2037454840198d46019c0268a2f0b1e00b40eb819515ae057c56780a7016a11b43ef828308e602dc0058259162e02fa005cd7b1af20a1c6ba40038e4a00f4778800b00063af400c8df717a6022c0198d590ef606e406a86350c5a18ec6258086803300646ac8033811a021a00cc0031d7a002c01e8ef1197a32e40168f0d0e4a096400c808b0ef6046c0dc883b10c610b4351805102563a24782837302ee3edc7f7835101f2052402f847b08fa165447b820f012205fa00cc0031d7a00f4778802d1e1a125c03981b902ce3a22001c0c10016198c5ab803d1de2000c07789311bee3c1c0168f0d0e4a356483581d110c6021c77b8c43170a3a22001c00b0cc624c45ab8f071bee00b478686a300a200f47788e8906e604fc39e88650026000a005c03d1de200b47868f0b0016195c6018f07003224c46fb803301de1a8c2e78bd51ab23a241b987790b1e28bc1b681068067002c00c8c031e0e3c2c01e8ef1005a3c3420e84611b4600cc0b28d588067) (ReplayFast.packedGroup 5 0x35640048d631aa602140304005802200140078a871ab1003e54380010026003c0028f0100a23c0a009c001000a2a1c77b80210cd23c0c0078f0102d63a2430f8086802300d400080050131003e22a8006801b000405c400780020024006800f000e3c8c0128db100b6057c0268f1f002200ca007cbbf001b00040078f0101260284000800d001e3c0404980130cce040413283030075004e000800f03863c02007c00f00020722007c00f1dee016c043400f80023c0c01b813e801b005400c800d00363c0400c8ef71b4619ac00984ff00123bc465e8cb9013a01047d5887d001e356484d82590102053c41b828d050a0e4c4424013800200647818013023e11941178aa11e122bbc6fb8303022e01543c1843d001e13aa00dc54b001b006400481b90256003200cc00100790056004806b002a00640af81b8803301ac043400980121984014802b003601a420c8015027203f448740098012008c0168019003a34f409a8023005a006453f8019008a35ba00ec019003601a46bd823d11ca093c7de892d11e235ba00cc02f0032020c358801b03f60b448398ab504ae0b4c0f780490606183468e82bd004e009400e4019805e006c00c8049121d006600d84790e96032407b850f003100be000801b005200bc0428481013a23340878bbe805f00a400d800509fe3b640348042805b00b40008f59003608d4017856a805b00046b88023000211e422a801b03f601dc0428f6d000a307c04e80af025e20e42c7804f02ea0634032402b80022fc400d40298036106c0138053019a00ac6c54023985e006a006c001011e00b4006801b0096008c01480931e023c2c7788cb9197a3af40188d59013a096408a8fab03de062c10780bf06060da41df815501c605e41a48f0d065a3c240ab873902261b9414a4029805a00340148f01009600c400980570c3e19a406940238052008c009804b001a00b478080590c3e051c334816b1d1d0166016800d1e02008c018804b00af356477b8051823e036a011c0010062012c006802d01263c046ac8f0500a23bdc23c8023015d014630f812d025d012e00680011e0600a600080930cc6004c162821b0052339c2c480e704ce080a006c00d00022fc2006c02d001a01240258057108d012e024802d001a012c01881370322165c35281111c2a032c7a2865f00e90126018802d001a2efc022c04b03fa010e00080430902012c04e823d119a239408790571a7a03fc328811080870064287892d154a032200cc04b017603fc3288653131500360fd80190372107c00381fb02c224b40064019806207ec0dc8007000a3c7c7638d630c3e005400c812f0442))) (q (ReplayFast.packedGroup 3 0x14049800900223bc4006800b001e004c78680191bee001c22a8167025e187c0008011000a024c00a80091de200340038f0300263c34005800f08aa1c6460d859704b2000c05280ab05c5006600080150cca0044002809300263c34781801f0ade0c942468f00802b0004002809300223c0c00680131e1a002c00780091de20964784824f0316072c7ee83690e3e20dc01c830301c60cb40f18150802700040028011001a024c005800f00123bc412c824f03163f741b4803f106d00460028bbd000e0044005814480230024407400b801600440b7804680170044004800a8023000400280930131003e00080050126) (q (ReplayFast.packedGroup 1 0xc77b800b001e3c0c00381b51e12004c1b480091de200340bc89c7060637dc28789e68027000400280930016003c00480111de2005c00640038002) (ReplayFast.packedGroup 0 0x400880050126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36063 : (runProg 6 (evenMask 217) (s36063,get4 s36063 0) p36063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h57 h68 h75 h89 h99 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36063 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3248,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,Z4910,Z967,Z967⟩,⟨(R u96 Z1647 96),Z5865,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),Z7224,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z293,Z3506,Z293,Z293⟩,⟨Z1142,Z5158,Z1142,Z1142⟩,⟨(R Z1948 u54 54),(R (R (R Z6257 u35 35) u75 75) u99 99),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2673,Z7404,Z2673,Z2673⟩⟩,⟨⟨Z500,Z3765,Z500,Z500⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5339,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2130,(R (R Z6594 u35 35) u99 99),Z2130,Z2130⟩,⟨Z2840,(R (R Z7597 u35 35) u99 99),Z2840,Z2840⟩⟩,⟨⟨Z690,Z4200,Z690,Z690⟩,⟨(R u89 Z1504 89),Z5658,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2279 112),Z7021,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3051 u115 115),(R (R Z7796 u35 35) u99 99),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u112 (R u96 Z3309 96) 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1022,Z5055,Z1022,Z1022⟩,⟨Z1723,Z6054,Z1723,Z1723⟩,⟨(R u48 Z2465 48),(R (R Z7263 u35 35) u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z329,Z3564,Z329,Z329⟩,⟨Z1185,Z5191,Z1185,Z1185⟩,⟨Z1972,Z6348,Z1972,Z1972⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7453 u35 35) u99 99),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u3 Z529 3),Z3828,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1347,Z5414,Z1347,Z1347⟩,⟨Z2165,Z6672,Z2165,Z2165⟩,⟨(R u113 Z2936 113),(R (R Z7652 u35 35) u99 99),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z736,Z4584,Z736,Z736⟩,⟨(R u32 Z1533 32),Z5727,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,Z7097,Z2326,Z2326⟩,Z3099⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3393,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1070,Z5071,Z1070,Z1070⟩,⟨(R Z1839 u35 35),Z6118,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2484 112),(R Z7322 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z379 u4 4),Z3653,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1206 32),Z5253,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2028 u99 99),Z6420,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u118 Z2773 118),Z7494,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z621,Z3862,Z621,Z621⟩,⟨(R Z1411 u75 75),Z5508,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2186,(R Z6918 u75 75),Z2186,Z2186⟩,⟨Z2987,(R (R Z7735 u35 35) u99 99),Z2987,Z2987⟩⟩,⟨⟨Z774,Z4754,Z774,Z774⟩,⟨(R u32 Z1575 32),Z5765,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2345,(R (R Z7137 u35 35) u99 99),Z2345,Z2345⟩,Z3132⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3446,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1122,Z5122,Z1122,Z1122⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6172 u75 75),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R (R Z7363 u35 35) u75 75) u99 99),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z472,Z3701,Z472,Z472⟩,⟨(R u96 Z1244 96),Z5289,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z6540,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2796,(R (R Z7536 u35 35) u99 99),Z2796,Z2796⟩⟩,⟨⟨Z657,Z3880,Z657,Z657⟩,⟨(R u96 Z1452 96),Z5565,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2240 u75 75) u99 99),Z6967,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7774 u35 35) u99 99),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4825,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1607 96),Z5833,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),(R Z7181 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3253,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4925,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1651 96),Z5870,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),Z7230,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z297,Z3515,Z297,Z297⟩,⟨Z1160,Z5167,Z1160,Z1160⟩,⟨Z1954,(R Z6268 u75 75),Z1954,Z1954⟩,⟨(R Z2677 u115 115),(R (R Z7414 u35 35) u99 99),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z505,Z3773,Z505,Z505⟩,⟨Z1327,Z5372,Z1327,Z1327⟩,⟨Z2135,Z6604,Z2135,Z2135⟩,⟨(R u118 Z2867 118),(R (R Z7602 u35 35) u99 99),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z702,Z4288,Z702,Z702⟩,⟨(R u89 Z1509 89),Z5686,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2286 112),(R Z7058 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3056,Z7822,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3328,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u68 Z1027 68),Z5059,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1749,Z6070,Z1749,Z1749⟩,⟨(R u112 Z2472 112),Z7271,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z341,Z3614,Z341,Z341⟩,⟨Z1189,Z5211,Z1189,Z1189⟩,⟨Z1997,(R (R Z6368 u35 35) u99 99),Z1997,Z1997⟩,⟨(R u113 Z2719 113),(R (R Z7458 u35 35) u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z565,Z3832,Z565,Z565⟩,⟨Z1353,Z5427,Z1353,Z1353⟩,⟨Z2170,Z6710,Z2170,Z2170⟩,⟨Z2958,(R (R Z7657 u35 35) u99 99),Z2958,Z2958⟩⟩,⟨⟨Z740,Z4652,Z740,Z740⟩,⟨(R u96 Z1547 96),Z5733,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2331,Z7103,Z2331,Z2331⟩,Z3104⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3399,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1083,Z5089,Z1083,Z1083⟩,⟨Z1858,Z6130,Z1858,Z1858⟩,⟨(R u113 Z2507 113),(R Z7328 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u68 Z386 68),Z3661,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1215 32),Z5260,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),Z6448,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2777 118),Z7504,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3868,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1424 32),Z5534,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2192,(R Z6929 u75 75),Z2192,Z2192⟩,⟨Z2992,(R (R Z7740 u35 35) u99 99),Z2992,Z2992⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4762,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1579 32),Z5785,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),(R (R Z7142 u35 35) u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3146⟩⟩,⟨⟨⟨Z276,Z3452,Z276,Z276⟩,⟨Z1127,Z5133,Z1127,Z1127⟩,⟨Z1918,(R (R Z6200 u35 35) u99 99),Z1918,Z1918⟩,⟨(R u113 Z2558 113),(R (R (R Z7368 u35 35) u75 75) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3708,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1283 89),Z5302,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2074 112),(R (R Z6569 u35 35) u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2813 u51 51),Z7545,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z665,Z4044,Z665,Z665⟩,⟨Z1466,Z5585,Z1466,Z1466⟩,⟨(R u48 Z2248 48),Z6995,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3028,(R (R Z7779 u35 35) u99 99),Z3028,Z3028⟩⟩,⟨⟨Z923,Z4854,Z923,Z923⟩,⟨(R u32 Z1628 32),Z5840,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),Z7203,(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3262,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1010 u4 4),Z4957,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u96 Z1655 96),Z5883,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),Z7236,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u3 Z305 3),Z3522,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1164,Z5176,Z1164,Z1164⟩,⟨(R u118 Z1958 118),(R Z6290 u75 75),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2681,Z7421,Z2681,Z2681⟩⟩,⟨⟨Z509,Z3799,Z509,Z509⟩,⟨(R u89 Z1336 89),Z5389,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2146,Z6626,Z2146,Z2146⟩,⟨Z2891,Z7609,Z2891,Z2891⟩⟩,⟨⟨Z714,Z4396,Z714,Z714⟩,⟨Z1516,Z5697,Z1516,Z1516⟩,⟨Z2301,(R Z7066 u75 75),Z2301,Z2301⟩,Z3080⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3337,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u68 Z1035 68),Z5063,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1755,Z6098,Z1755,Z1755⟩,⟨(R u112 Z2476 112),(R Z7294 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3618,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1193,Z5224,Z1193,Z1193⟩,⟨Z2017,Z6392,Z2017,Z2017⟩,⟨(R u113 Z2726 113),Z7468,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z588,Z3849,Z588,Z588⟩,⟨(R Z1381 u25 25),Z5453,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2177,Z6893,Z2177,Z2177⟩,⟨(R (R Z2967 u50 50) u57 57),Z7663,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z748,Z4676,Z748,Z748⟩,⟨(R u96 Z1557 96),Z5745,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2337,(R (R Z7109 u35 35) u99 99),Z2337,Z2337⟩,Z3109⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3420,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1091 u81 81),Z5097,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u68 Z1864 68),Z6138,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2516 113),(R Z7336 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3668,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1221 32),Z5264,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z6464,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2781 118),(R (R Z7522 u35 35) u99 99),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z645,Z3872,Z645,Z645⟩,⟨(R u32 Z1431 32),Z5548,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,Z6947,Z2205,Z2205⟩,⟨Z2996,Z7750,Z2996,Z2996⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4773,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),Z5801,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),Z7151,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3152⟩⟩,⟨⟨⟨Z283,Z3460,Z283,Z283⟩,⟨(R u118 Z1131 118),Z5140,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1923,Z6224,Z1923,Z1923⟩,⟨Z2647,(R Z7375 u75 75),Z2647,Z2647⟩⟩,⟨⟨Z489,Z3756,Z489,Z489⟩,⟨(R u89 Z1292 89),Z5306,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6574 u35 35) u99 99),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2827,(R (R Z7569 u35 35) u99 99),Z2827,Z2827⟩⟩,⟨⟨Z669,Z4136,Z669,Z669⟩,⟨Z1482,Z5603,Z1482,Z1482⟩,⟨(R u48 Z2255 48),(R (R Z7002 u35 35) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3035,(R (R Z7784 u35 35) u99 99),Z3035,Z3035⟩⟩,⟨⟨(R Z930 u81 81),Z4882,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1636 32),Z5849,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2401,Z7214,Z2401,Z2401⟩,(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u48 (R u32 Z3283 32) 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1017,Z5028,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5951,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2457 48),(R (R Z7258 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z310,Z3531,Z310,Z310⟩,⟨Z1177,Z5184,Z1177,Z1177⟩,⟨(R u118 Z1966 118),(R (R Z6316 u35 35) u99 99),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u49 Z2698 49),(R (R Z7444 u35 35) u99 99),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z518,Z3823,Z518,Z518⟩,⟨(R u89 Z1340 89),Z5399,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2158,Z6650,Z2158,Z2158⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7617,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z721,Z4492,Z721,Z721⟩,⟨(R u32 Z1523 32),Z5707,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,Z7082,Z2313,Z2313⟩,Z3092⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3375,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5067,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1762,(R Z6106 u75 75),Z1762,Z1762⟩,⟨(R u112 Z2480 112),(R Z7303 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z374 u4 4),Z3635,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1197,Z5240,Z1197,Z1197⟩,⟨(R Z2024 u99 99),(R (R Z6413 u35 35) u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u118 Z2769 118),Z7489,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u68 Z606 68),Z3856,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u89 Z1397 89),Z5484,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2182,Z6905,Z2182,Z2182⟩,⟨Z2978,Z7684,Z2978,Z2978⟩⟩,⟨⟨Z770,Z4720,Z770,Z770⟩,⟨(R u96 Z1561 96),Z5750,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2341,Z7115,Z2341,Z2341⟩,Z3121⟩⟩,⟨⟨⟨Z262,Z3437,Z262,Z262⟩,⟨Z1101,Z5107,Z1101,Z1101⟩,⟨Z1879,Z6158,Z1879,Z1879⟩,⟨(R u113 Z2550 113),(R Z7355 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3677,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1236 96),Z5272,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z6492,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 Z2785 118),(R (R Z7531 u35 35) u99 99),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z651,Z3876,Z651,Z651⟩,⟨(R u96 Z1445 96),Z5561,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2236 u99 99),(R (R Z6962 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3005,(R (R Z7769 u35 35) u99 99),Z3005,Z3005⟩⟩,⟨⟨Z894,Z4799,Z894,Z894⟩,⟨(R u96 Z1603 96),Z5816,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),Z7169,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3156⟩⟩,⟨⟨⟨Z289,Z3493,Z289,Z289⟩,⟨Z1138,Z5145,Z1138,Z1138⟩,⟨Z1931,(R Z6236 u75 75),Z1931,Z1931⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7387 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z496,Z3761,Z496,Z496⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5330,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2110,(R (R Z6586 u35 35) u99 99),Z2110,Z2110⟩,⟨(R Z2835 u115 115),Z7590,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z677,Z4160,Z677,Z677⟩,⟨(R u89 Z1499 89),Z5635,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2269 112),(R (R Z7007 u35 35) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3046 u115 115),(R (R Z7792 u35 35) u99 99),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z934 u81 81),Z4903,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1643 96),Z5859,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z7219,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3250,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z4914,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1648 96),Z5866,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),Z7225,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z294,Z3509,Z294,Z294⟩,⟨Z1148,Z5159,Z1148,Z1148⟩,⟨(R Z1950 u54 54),(R (R (R Z6258 u35 35) u75 75) u99 99),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2674,Z7410,Z2674,Z2674⟩⟩,⟨⟨Z501,Z3767,Z501,Z501⟩,⟨Z1307,Z5362,Z1307,Z1307⟩,⟨Z2131,(R (R Z6596 u35 35) u99 99),Z2131,Z2131⟩,⟨(R Z2864 u54 54),(R (R Z7598 u35 35) u99 99),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z694,Z4212,Z694,Z694⟩,⟨(R u89 Z1505 89),Z5662,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2280 112),(R (R Z7044 u35 35) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3052,Z7799,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R u112 (R u96 Z3310 96) 112),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u68 Z1023 68),Z5056,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6062,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R (R Z7264 u35 35) u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z334,Z3566,Z334,Z334⟩,⟨Z1186,Z5192,Z1186,Z1186⟩,⟨Z1977,Z6362,Z1977,Z1977⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7454 u35 35) u99 99),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u3 Z530 3),Z3829,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨Z1348,Z5416,Z1348,Z1348⟩,⟨Z2166,Z6692,Z2166,Z2166⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7653 u35 35) u99 99),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z737,Z4600,Z737,Z737⟩,⟨(R u32 Z1534 32),Z5728,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,(R (R Z7098 u35 35) u99 99),Z2327,Z2327⟩,Z3100⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3394,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1071,Z5072,Z1071,Z1071⟩,⟨(R (R Z1843 u4 4) u35 35),Z6120,(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R u112 Z2485 112),(R (R (R Z7323 u35 35) u75 75) u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u68 Z380 68),Z3654,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1209 32),Z5257,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2029 u99 99),Z6422,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u118 Z2774 118),Z7497,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z622,Z3863,Z622,Z622⟩,⟨Z1413,Z5513,Z1413,Z1413⟩,⟨Z2187,(R Z6920 u75 75),Z2187,Z2187⟩,⟨Z2988,(R (R Z7737 u35 35) u99 99),Z2988,Z2988⟩⟩,⟨⟨(R Z775 u75 75),Z4757,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1576 32),Z5767,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2346,(R (R Z7138 u35 35) u99 99),Z2346,Z2346⟩,Z3135⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3447,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1124,Z5127,Z1124,Z1124⟩,⟨Z1899,Z6176,Z1899,Z1899⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R (R Z7364 u35 35) u75 75) u99 99),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z475,Z3703,Z475,Z475⟩,⟨(R u96 Z1245 96),Z5293,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z6548,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2797,(R (R Z7537 u35 35) u99 99),Z2797,Z2797⟩⟩,⟨⟨Z659,Z3881,Z659,Z659⟩,⟨(R u96 Z1456 96),Z5581,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2241 u75 75) u99 99),(R (R Z6973 u35 35) u99 99),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7775 u35 35) u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z920,Z4831,Z920,Z920⟩,⟨(R u96 Z1608 96),Z5834,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R Z7185 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3259,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z4926,Z989,Z989⟩,⟨(R u96 Z1652 96),Z5871,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),Z7231,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z298,Z3517,Z298,Z298⟩,⟨Z1161,Z5171,Z1161,Z1161⟩,⟨Z1955,(R Z6272 u75 75),Z1955,Z1955⟩,⟨(R Z2678 u115 115),Z7415,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z506,Z3774,Z506,Z506⟩,⟨(R Z1330 u25 25),Z5374,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2136,Z6608,Z2136,Z2136⟩,⟨(R u118 Z2870 118),(R (R Z7603 u35 35) u99 99),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z705,Z4296,Z705,Z705⟩,⟨(R u89 Z1510 89),Z5687,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2287 112),(R (R (R Z7059 u35 35) u75 75) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3075,Z7827,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3331,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1028,Z5060,Z1028,Z1028⟩,⟨Z1750,Z6080,Z1750,Z1750⟩,⟨(R u112 Z2473 112),Z7274,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z346,Z3615,Z346,Z346⟩,⟨Z1190,Z5213,Z1190,Z1190⟩,⟨Z2006,Z6370,Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R (R Z7459 u35 35) u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z569,Z3842,Z569,Z569⟩,⟨Z1359,Z5430,Z1359,Z1359⟩,⟨Z2171,Z6887,Z2171,Z2171⟩,⟨Z2959,(R (R Z7658 u35 35) u99 99),Z2959,Z2959⟩⟩,⟨⟨Z741,Z4656,Z741,Z741⟩,⟨(R u96 Z1548 96),Z5738,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2332,Z7104,Z2332,Z2332⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3412,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1088,Z5091,Z1088,Z1088⟩,⟨(R u68 Z1859 68),Z6132,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2508 113),(R Z7331 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u68 Z391 68),Z3663,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1216 32),Z5261,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z6456,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2778 118),Z7505,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3869,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1425 32),Z5537,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2193,(R Z6931 u75 75),Z2193,Z2193⟩,⟨Z2993,Z7741,Z2993,Z2993⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4763,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1580 32),Z5787,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),(R (R Z7143 u35 35) u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3147⟩⟩,⟨⟨⟨Z277,Z3454,Z277,Z277⟩,⟨(R u118 Z1128 118),Z5137,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1919,Z6204,Z1919,Z1919⟩,⟨Z2628,(R (R (R Z7369 u35 35) u75 75) u99 99),Z2628,Z2628⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3710,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1284 89),Z5303,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2076 112),(R (R Z6570 u35 35) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2821,Z7548,Z2821,Z2821⟩⟩,⟨⟨Z666,Z4096,Z666,Z666⟩,⟨Z1476,Z5586,Z1476,Z1476⟩,⟨(R u48 Z2249 48),Z6997,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3029,(R (R Z7780 u35 35) u99 99),Z3029,Z3029⟩⟩,⟨⟨Z924,Z4868,Z924,Z924⟩,⟨(R u32 Z1629 32),Z5841,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2388 112),Z7205,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3264,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1014 u4 4),Z4959,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u96 Z1656 96),Z5930,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),Z7237,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u3 Z306 3),Z3524,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1167,Z5178,Z1167,Z1167⟩,⟨Z1959,Z6300,Z1959,Z1959⟩,⟨(R u49 Z2692 49),Z7422,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z510,Z3820,Z510,Z510⟩,⟨(R u89 Z1337 89),Z5393,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2151,Z6628,Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z7611,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z718,Z4400,Z718,Z718⟩,⟨(R u32 Z1520 32),Z5701,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2310,(R Z7067 u75 75),Z2310,Z2310⟩,Z3081⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3339,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1037,Z5064,Z1037,Z1037⟩,⟨Z1759,Z6100,Z1759,Z1759⟩,⟨(R u112 Z2477 112),(R Z7297 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3619,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1194,Z5230,Z1194,Z1194⟩,⟨Z2018,Z6400,Z2018,Z2018⟩,⟨(R u118 Z2763 118),Z7470,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R Z590 u4 4),Z3852,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u89 Z1388 89),Z5459,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2178,Z6894,Z2178,Z2178⟩,⟨(R (R Z2968 u50 50) u57 57),Z7666,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z749,Z4688,Z749,Z749⟩,⟨(R u96 Z1558 96),Z5746,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,Z7110,Z2338,Z2338⟩,Z3113⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3433,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1093 u81 81),Z5099,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1865 u99 99),Z6142,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2518 113),(R Z7340 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z3670,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u96 Z1229 96),Z5265,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z6472,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2782 118),Z7525,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z646,Z3873,Z646,Z646⟩,⟨(R u32 Z1432 32),Z5550,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,(R (R Z6950 u35 35) u99 99),Z2208,Z2208⟩,⟨Z2997,Z7753,Z2997,Z2997⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4779,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),Z5810,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),Z7152,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3153⟩⟩,⟨⟨⟨Z286,Z3465,Z286,Z286⟩,⟨Z1133,Z5141,Z1133,Z1133⟩,⟨Z1924,Z6228,Z1924,Z1924⟩,⟨Z2648,(R Z7376 u75 75),Z2648,Z2648⟩⟩,⟨⟨Z491,Z3758,Z491,Z491⟩,⟨(R u89 Z1293 89),Z5309,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6576 u35 35) u99 99),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2828,Z7571,Z2828,Z2828⟩⟩,⟨⟨Z670,Z4144,Z670,Z670⟩,⟨Z1486,Z5624,Z1486,Z1486⟩,⟨(R u48 Z2259 48),(R (R Z7003 u35 35) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3037,(R (R Z7785 u35 35) u99 99),Z3037,Z3037⟩⟩,⟨⟨(R Z931 u81 81),Z4889,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1638 32),Z5851,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2402 48),Z7215,(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R u48 (R u32 Z3284 32) 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u68 Z1018 68),Z5035,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6030,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2458 48),(R (R Z7259 u35 35) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u3 Z317 3),Z3533,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1178,Z5185,Z1178,Z1178⟩,⟨(R u118 Z1967 118),Z6328,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2699 49),Z7445,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z519,Z3824,Z519,Z519⟩,⟨(R u89 Z1341 89),Z5400,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2159,Z6660,Z2159,Z2159⟩,⟨(R u113 Z2930 113),Z7627,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z723,Z4512,Z723,Z723⟩,⟨(R u32 Z1530 32),Z5712,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2314,(R (R Z7086 u35 35) u99 99),Z2314,Z2314⟩,Z3093⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3378,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨(R (R Z1065 u5 5) u17 17),Z5068,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1763,Z6110,Z1763,Z1763⟩,⟨(R u112 Z2481 112),(R Z7308 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z375 u4 4),Z3637,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1198,Z5242,Z1198,Z1198⟩,⟨(R Z2025 u99 99),(R (R Z6414 u35 35) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u118 Z2770 118),Z7491,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u68 Z611 68),Z3859,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u89 Z1399 89),Z5487,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2183,Z6907,Z2183,Z2183⟩,⟨Z2982,Z7686,Z2982,Z2982⟩⟩,⟨⟨(R Z771 u75 75),Z4728,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1570,Z5751,Z1570,Z1570⟩,⟨Z2342,Z7116,Z2342,Z2342⟩,(R Z3126 u57 57)⟩⟩,⟨⟨⟨Z263,Z3439,Z263,Z263⟩,⟨Z1116,Z5108,Z1116,Z1116⟩,⟨(R Z1892 u33 33),Z6160,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2551 113),(R Z7359 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3679,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1238 96),Z5280,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),(R (R Z6534 u35 35) u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 Z2786 118),(R (R Z7532 u35 35) u99 99),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z652,Z3877,Z652,Z652⟩,⟨(R u96 Z1446 96),Z5562,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2237 u75 75) u99 99),Z6963,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨Z3009,(R (R Z7770 u35 35) u99 99),Z3009,Z3009⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4805,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1604 96),Z5828,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z7171,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3157⟩⟩,⟨⟨⟨Z290,Z3495,Z290,Z290⟩,⟨(R u118 Z1139 118),Z5146,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1937,(R Z6242 u75 75),Z1937,Z1937⟩,⟨Z2669,(R Z7394 u75 75),Z2669,Z2669⟩⟩,⟨⟨Z497,Z3762,Z497,Z497⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5332,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2113,(R (R Z6588 u35 35) u99 99),Z2113,Z2113⟩,⟨(R Z2836 u115 115),Z7594,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z678,Z4168,Z678,Z678⟩,⟨Z1501,Z5649,Z1501,Z1501⟩,⟨(R u112 Z2273 112),(R (R Z7008 u35 35) u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3047 u115 115),(R (R Z7793 u35 35) u99 99),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z936,Z4904,Z936,Z936⟩,⟨(R u96 Z1644 96),Z5861,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),Z7220,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3251,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4915,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1649 96),Z5867,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),Z7228,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z295,Z3510,Z295,Z295⟩,⟨Z1151,Z5160,Z1151,Z1151⟩,⟨Z1951,(R (R (R Z6259 u35 35) u75 75) u99 99),Z1951,Z1951⟩,⟨(R Z2675 u115 115),Z7411,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z502,Z3769,Z502,Z502⟩,⟨Z1321,Z5368,Z1321,Z1321⟩,⟨Z2133,(R (R Z6598 u35 35) u99 99),Z2133,Z2133⟩,⟨Z2865,(R (R Z7599 u35 35) u99 99),Z2865,Z2865⟩⟩,⟨⟨Z695,Z4232,Z695,Z695⟩,⟨Z1507,Z5671,Z1507,Z1507⟩,⟨(R u112 Z2281 112),Z7052,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3054,Z7802,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3318,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1024,Z5057,Z1024,Z1024⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6066 u35 35) u99 99),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2468 48),Z7268,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z335,Z3572,Z335,Z335⟩,⟨Z1187,Z5197,Z1187,Z1187⟩,⟨Z1992,Z6364,Z1992,Z1992⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R Z7455 u35 35) u99 99),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z531,Z3830,Z531,Z531⟩,⟨Z1349,Z5417,Z1349,Z1349⟩,⟨Z2167,Z6698,Z2167,Z2167⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z7654 u35 35) u99 99),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z738,Z4620,Z738,Z738⟩,⟨(R u32 Z1535 32),Z5731,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,Z7099,Z2328,Z2328⟩,Z3101⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3395,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1076,Z5077,Z1076,Z1076⟩,⟨(R Z1844 u4 4),Z6122,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2487 112),(R Z7324 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z382,Z3656,Z382,Z382⟩,⟨(R u32 Z1210 32),Z5258,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),Z6428,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2775 118),Z7502,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z628,Z3864,Z628,Z628⟩,⟨(R u32 Z1419 32),Z5520,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2188,(R (R (R Z6923 u35 35) u75 75) u99 99),Z2188,Z2188⟩,⟨Z2989,(R (R Z7738 u35 35) u99 99),Z2989,Z2989⟩⟩,⟨⟨Z777,Z4760,Z777,Z777⟩,⟨(R u32 Z1577 32),Z5770,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2347,(R (R Z7139 u35 35) u99 99),Z2347,Z2347⟩,Z3139⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3449,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u118 Z1125 118),Z5131,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1901,Z6196,Z1901,Z1901⟩,⟨(R u113 Z2556 113),(R (R (R Z7366 u35 35) u75 75) u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z478,Z3704,Z478,Z478⟩,⟨(R u96 Z1247 96),Z5297,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z6560,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2807,(R (R Z7538 u35 35) u99 99),Z2807,Z2807⟩⟩,⟨⟨Z660,Z3886,Z660,Z660⟩,⟨(R u96 Z1457 96),Z5582,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),Z6975,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7776 u35 35) u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z921,Z4837,Z921,Z921⟩,⟨Z1624,Z5836,Z1624,Z1624⟩,⟨(R u112 Z2385 112),(R (R Z7193 u35 35) u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3260,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z993,Z4932,Z993,Z993⟩,⟨(R u96 Z1653 96),Z5872,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),Z7232,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z299,Z3519,Z299,Z299⟩,⟨Z1162,Z5172,Z1162,Z1162⟩,⟨(R u118 Z1956 118),(R Z6284 u75 75),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2679 u115 115),Z7416,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z507,Z3793,Z507,Z507⟩,⟨Z1333,Z5375,Z1333,Z1333⟩,⟨Z2144,Z6620,Z2144,Z2144⟩,⟨Z2876,(R (R Z7604 u35 35) u99 99),Z2876,Z2876⟩⟩,⟨⟨Z706,Z4388,Z706,Z706⟩,⟨(R u89 Z1511 89),Z5690,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2292,(R Z7061 u75 75),Z2292,Z2292⟩,⟨Z3077,Z7829,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3333,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u68 Z1029 68),Z5061,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1751,Z6090,Z1751,Z1751⟩,⟨(R u112 Z2474 112),Z7277,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3616,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1191,Z5217,Z1191,Z1191⟩,⟨Z2007,Z6372,Z2007,Z2007⟩,⟨(R u113 Z2724 113),(R (R Z7460 u35 35) u99 99),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z586 u4 4),Z3847,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1360,Z5436,Z1360,Z1360⟩,⟨Z2172,Z6889,Z2172,Z2172⟩,⟨Z2962,(R (R Z7659 u35 35) u99 99),Z2962,Z2962⟩⟩,⟨⟨Z742,Z4664,Z742,Z742⟩,⟨(R u96 Z1549 96),Z5743,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2333,Z7106,Z2333,Z2333⟩,Z3107⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3417,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1089 u81 81),Z5095,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u68 Z1860 68),(R (R Z6134 u35 35) u99 99),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2509 113),(R (R (R Z7334 u35 35) u75 75) u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u68 Z392 68),Z3665,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1218 32),Z5262,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),(R (R Z6458 u35 35) u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2779 118),Z7508,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3870,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1426 32),Z5543,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2201,(R (R Z6937 u35 35) u99 99),Z2201,Z2201⟩,⟨Z2994,Z7744,Z2994,Z2994⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4765,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),Z5788,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),(R (R Z7144 u35 35) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3150⟩⟩,⟨⟨⟨Z281,Z3455,Z281,Z281⟩,⟨Z1129,Z5138,Z1129,Z1129⟩,⟨Z1920,Z6208,Z1920,Z1920⟩,⟨Z2645,(R Z7370 u75 75),Z2645,Z2645⟩⟩,⟨⟨Z486,Z3715,Z486,Z486⟩,⟨(R u89 Z1286 89),Z5304,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2083,(R (R Z6571 u35 35) u99 99),Z2083,Z2083⟩,⟨Z2822,Z7551,Z2822,Z2822⟩⟩,⟨⟨Z667,Z4100,Z667,Z667⟩,⟨Z1480,Z5591,Z1480,Z1480⟩,⟨(R u48 Z2253 48),Z6998,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3031,(R (R Z7781 u35 35) u99 99),Z3031,Z3031⟩⟩,⟨⟨Z926,Z4869,Z926,Z926⟩,⟨(R u32 Z1632 32),Z5842,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2389 112),(R (R Z7206 u35 35) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u48 (R u32 Z3274 32) 48),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1015 u4 4),Z5001,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u96 Z1657 96),Z5942,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2437 112),(R (R Z7248 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z308,Z3525,Z308,Z308⟩,⟨Z1173,Z5180,Z1173,Z1173⟩,⟨(R u118 Z1960 118),Z6304,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u49 Z2693 49),(R (R Z7425 u35 35) u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z511,Z3821,Z511,Z511⟩,⟨(R u89 Z1338 89),Z5394,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2155,Z6632,Z2155,Z2155⟩,⟨(R u113 Z2924 113),Z7614,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z719,Z4412,Z719,Z719⟩,⟨(R u32 Z1521 32),Z5704,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2311,(R (R Z7073 u35 35) u99 99),Z2311,Z2311⟩,Z3087⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3341,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1042,Z5065,Z1042,Z1042⟩,⟨Z1760,Z6102,Z1760,Z1760⟩,⟨(R u112 Z2478 112),(R (R (R Z7298 u35 35) u75 75) u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3620,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1195,Z5234,Z1195,Z1195⟩,⟨Z2019,Z6402,Z2019,Z2019⟩,⟨(R u118 Z2764 118),Z7475,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R Z591 u4 4),Z3854,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u89 Z1390 89),Z5473,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2179,Z6895,Z2179,Z2179⟩,⟨(R (R Z2970 u50 50) u57 57),Z7669,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z764,Z4692,Z764,Z764⟩,⟨(R u96 Z1559 96),Z5748,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2339,Z7112,Z2339,Z2339⟩,Z3114⟩⟩,⟨⟨⟨Z247,Z3434,Z247,Z247⟩,⟨(R Z1094 u81 81),Z5100,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R (R Z7353 u35 35) u75 75) u99 99),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨(R u65 Z441 65),Z3672,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1232 96),Z5266,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z6482,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z2783 118),Z7528,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z647,Z3874,Z647,Z647⟩,⟨(R u96 Z1440 96),Z5555,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,Z6959,Z2218,Z2218⟩,⟨Z2998,Z7758,Z2998,Z2998⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4783,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),Z5813,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),Z7154,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3154⟩⟩,⟨⟨⟨Z287,Z3488,Z287,Z287⟩,⟨(R u118 Z1134 118),Z5143,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1925,Z6230,Z1925,Z1925⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7380 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z492,Z3759,Z492,Z492⟩,⟨(R u89 Z1296 89),Z5311,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6578 u35 35) u99 99),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2833,Z7577,Z2833,Z2833⟩⟩,⟨⟨Z671,Z4148,Z671,Z671⟩,⟨(R u89 Z1497 89),Z5632,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2260 48),(R (R Z7005 u35 35) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3041,(R (R Z7786 u35 35) u99 99),Z3041,Z3041⟩⟩,⟨⟨(R Z932 u81 81),Z4900,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 Z1640 32),Z5852,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2403 48),Z7217,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R u112 (R u96 Z3300 96) 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,Z5042,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6032,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2461 48),(R (R Z7261 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z320,Z3534,Z320,Z320⟩,⟨Z1180,Z5186,Z1180,Z1180⟩,⟨(R u118 Z1969 118),Z6340,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2700 49),Z7446,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u3 Z521 3),Z3826,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u89 Z1342 89),Z5410,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2162,Z6664,Z2162,Z2162⟩,⟨(R u113 Z2933 113),Z7632,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z724,Z4536,Z724,Z724⟩,⟨(R u32 Z1531 32),Z5720,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,Z7087,Z2315,Z2315⟩,Z3094⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3380,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R (R Z1067 u5 5) u17 17),Z5069,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1818,Z6112,Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R (R (R Z7311 u35 35) u75 75) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z377,Z3639,Z377,Z377⟩,⟨Z1199,Z5246,Z1199,Z1199⟩,⟨(R Z2026 u99 99),(R (R Z6415 u35 35) u99 99),(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R u118 Z2771 118),(R (R Z7492 u35 35) u99 99),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z614 u75 75),Z3860,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u89 Z1401 89),Z5505,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2184,(R (R Z6908 u35 35) u99 99),Z2184,Z2184⟩,⟨Z2984,(R (R Z7733 u35 35) u99 99),Z2984,Z2984⟩⟩,⟨⟨(R Z772 u75 75),Z4732,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1573 32),Z5760,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2343,Z7117,Z2343,Z2343⟩,(R Z3130 u57 57)⟩⟩,⟨⟨⟨Z267,Z3441,Z267,Z267⟩,⟨(R Z1119 u54 54),Z5110,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6166,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2552 113),(R Z7361 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z459,Z3697,Z459,Z459⟩,⟨(R u96 Z1241 96),Z5284,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),(R (R Z6536 u35 35) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2787,(R (R Z7533 u35 35) u99 99),Z2787,Z2787⟩⟩,⟨⟨Z653,Z3878,Z653,Z653⟩,⟨(R u96 Z1450 96),Z5563,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2238 u75 75),Z6964,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3018,(R (R Z7772 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4806,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1605 96),Z5831,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R Z7178 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3158⟩⟩,⟨⟨⟨Z291,Z3496,Z291,Z291⟩,⟨(R u118 Z1140 118),Z5147,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1942,(R Z6244 u75 75),Z1942,Z1942⟩,⟨Z2671,(R (R Z7402 u35 35) u99 99),Z2671,Z2671⟩⟩,⟨⟨Z498,Z3763,Z498,Z498⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5336,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2116,(R (R Z6590 u35 35) u99 99),Z2116,Z2116⟩,⟨(R Z2838 u115 115),Z7595,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z679,Z4172,Z679,Z679⟩,⟨Z1502,Z5651,Z1502,Z1502⟩,⟨(R u112 Z2274 112),Z7016,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3049 u115 115),(R (R Z7794 u35 35) u99 99),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u3 Z942 3),Z4906,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1645 96),Z5862,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),Z7221,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3252,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4916,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1650 96),Z5868,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),(R (R Z7229 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z296,Z3514,Z296,Z296⟩,⟨Z1152,Z5164,Z1152,Z1152⟩,⟨(R u118 Z1953 118),(R (R (R Z6260 u35 35) u75 75) u99 99),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R Z2676 u115 115),Z7413,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z504,Z3771,Z504,Z504⟩,⟨Z1324,Z5371,Z1324,Z1324⟩,⟨Z2134,(R (R Z6600 u35 35) u99 99),Z2134,Z2134⟩,⟨(R Z2866 u54 54),(R (R Z7601 u35 35) u99 99),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z697,Z4236,Z697,Z697⟩,⟨Z1508,Z5679,Z1508,Z1508⟩,⟨(R u112 Z2285 112),(R Z7054 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3055,Z7814,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3322,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u68 Z1025 68),Z5058,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6068 u35 35) u99 99),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z7269,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z336,Z3613,Z336,Z336⟩,⟨Z1188,Z5203,Z1188,Z1188⟩,⟨Z1993,(R (R Z6366 u35 35) u99 99),Z1993,Z1993⟩,⟨(R u113 Z2718 113),(R (R Z7457 u35 35) u99 99),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u3 Z532 3),Z3831,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨Z1350,Z5423,Z1350,Z1350⟩,⟨Z2169,Z6708,Z2169,Z2169⟩,⟨Z2946,(R (R Z7656 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z739,Z4628,Z739,Z739⟩,⟨(R u96 Z1546 96),Z5732,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,Z7100,Z2329,Z2329⟩,Z3103⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3397,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1082,Z5083,Z1082,Z1082⟩,⟨(R u68 Z1857 68),Z6124,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7325 u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R u68 Z385 68),Z3658,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1212 32),Z5259,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2035 48),Z6440,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2776 118),(R (R Z7503 u35 35) u99 99),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z634,Z3866,Z634,Z634⟩,⟨(R u32 Z1420 32),Z5531,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R Z6925 u75 75),Z2189,Z2189⟩,⟨Z2991,(R (R Z7739 u35 35) u99 99),Z2991,Z2991⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4761,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1578 32),Z5771,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,(R (R Z7141 u35 35) u99 99),Z2348,Z2348⟩,Z3141⟩⟩,⟨⟨⟨Z275,Z3451,Z275,Z275⟩,⟨Z1126,Z5132,Z1126,Z1126⟩,⟨Z1906,(R (R Z6198 u35 35) u99 99),Z1906,Z1906⟩,⟨(R u113 Z2557 113),(R (R (R Z7367 u35 35) u75 75) u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3706,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1281 89),Z5298,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2073 112),Z6568,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2810 u51 51),Z7539,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z664,Z4028,Z664,Z664⟩,⟨(R u96 Z1458 96),Z5583,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),(R (R Z6992 u35 35) u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3026,(R (R Z7778 u35 35) u99 99),Z3026,Z3026⟩⟩,⟨⟨Z922,Z4848,Z922,Z922⟩,⟨(R u32 Z1627 32),Z5837,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2386 112),Z7195,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3181⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3261,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1002,Z4953,Z1002,Z1002⟩,⟨(R u96 Z1654 96),Z5879,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),Z7235,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z300,Z3521,Z300,Z300⟩,⟨Z1163,Z5173,Z1163,Z1163⟩,⟨Z1957,(R Z6288 u75 75),Z1957,Z1957⟩,⟨Z2680,Z7417,Z2680,Z2680⟩⟩,⟨⟨Z508,Z3794,Z508,Z508⟩,⟨(R u89 Z1335 89),Z5381,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2145,Z6624,Z2145,Z2145⟩,⟨(R u118 Z2878 118),Z7605,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z707,Z4392,Z707,Z707⟩,⟨Z1512,Z5692,Z1512,Z1512⟩,⟨Z2295,(R Z7065 u75 75),Z2295,Z2295⟩,⟨Z3078,Z7839,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3335,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u68 Z1031 68),Z5062,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1753,Z6092,Z1753,Z1753⟩,⟨(R u112 Z2475 112),Z7289,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3617,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1192,Z5221,Z1192,Z1192⟩,⟨Z2013,Z6380,Z2013,Z2013⟩,⟨(R u113 Z2725 113),Z7467,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z587 u4 4),Z3848,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1380,Z5442,Z1380,Z1380⟩,⟨Z2176,(R (R Z6892 u35 35) u99 99),Z2176,Z2176⟩,⟨Z2965,Z7660,Z2965,Z2965⟩⟩,⟨⟨Z747,Z4668,Z747,Z747⟩,⟨(R u96 Z1556 96),Z5744,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2334,Z7108,Z2334,Z2334⟩,Z3108⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3418,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1090 u81 81),Z5096,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u68 Z1863 68),(R (R Z6136 u35 35) u99 99),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2515 113),(R Z7335 u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z403,Z3666,Z403,Z403⟩,⟨(R u32 Z1219 32),Z5263,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),(R (R Z6460 u35 35) u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2780 118),Z7509,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3871,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1430 32),Z5547,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2202,Z6939,Z2202,Z2202⟩,⟨Z2995,Z7747,Z2995,Z2995⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4769,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),Z5795,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z7148,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3151⟩⟩,⟨⟨⟨Z282,Z3456,Z282,Z282⟩,⟨(R u118 Z1130 118),Z5139,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1922,Z6212,Z1922,Z1922⟩,⟨Z2646,(R Z7373 u75 75),Z2646,Z2646⟩⟩,⟨⟨Z488,Z3733,Z488,Z488⟩,⟨(R u89 Z1290 89),Z5305,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2084,(R (R Z6572 u35 35) u99 99),Z2084,Z2084⟩,⟨Z2823,Z7568,Z2823,Z2823⟩⟩,⟨⟨Z668,Z4124,Z668,Z668⟩,⟨Z1481,Z5597,Z1481,Z1481⟩,⟨(R u48 Z2254 48),(R (R Z7001 u35 35) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3032,(R (R Z7783 u35 35) u99 99),Z3032,Z3032⟩⟩,⟨⟨Z927,Z4875,Z927,Z927⟩,⟨(R u32 Z1633 32),Z5847,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2390 112),Z7207,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R u48 (R u32 Z3280 32) 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1016,Z5007,Z1016,Z1016⟩,⟨(R u96 Z1658 96),Z5943,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2456 48),(R (R Z7257 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z309,Z3528,Z309,Z309⟩,⟨Z1175,Z5183,Z1175,Z1175⟩,⟨(R u118 Z1962 118),(R (R Z6314 u35 35) u99 99),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u49 Z2694 49),Z7433,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u3 Z517 3),Z3822,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u89 Z1339 89),Z5396,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2156,Z6644,Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z7615,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z720,Z4420,Z720,Z720⟩,⟨(R u32 Z1522 32),Z5706,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,Z7075,Z2312,Z2312⟩,Z3088⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3372,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨Z1044,Z5066,Z1044,Z1044⟩,⟨Z1761,Z6104,Z1761,Z1761⟩,⟨(R u112 Z2479 112),(R Z7300 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z353,Z3632,Z353,Z353⟩,⟨Z1196,Z5236,Z1196,Z1196⟩,⟨Z2023,Z6404,Z2023,Z2023⟩,⟨(R u118 Z2768 118),Z7485,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u68 Z605 68),Z3855,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1395,Z5474,Z1395,Z1395⟩,⟨Z2180,Z6900,Z2180,Z2180⟩,⟨(R (R Z2971 u50 50) u57 57),Z7672,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z765,Z4716,Z765,Z765⟩,⟨(R u96 Z1560 96),Z5749,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2340,Z7114,Z2340,Z2340⟩,Z3115⟩⟩,⟨⟨⟨Z261,Z3436,Z261,Z261⟩,⟨Z1095,Z5104,Z1095,Z1095⟩,⟨Z1873,Z6156,Z1873,Z1873⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7354 u75 75),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3675,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1235 96),Z5267,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z6484,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z2784 118),Z7529,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z650,Z3875,Z650,Z650⟩,⟨(R u96 Z1444 96),Z5558,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,Z6961,Z2227,Z2227⟩,⟨Z2999,Z7765,Z2999,Z2999⟩⟩,⟨⟨Z883,Z4798,Z883,Z883⟩,⟨(R u96 Z1602 96),Z5815,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),Z7159,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3155⟩⟩,⟨⟨⟨Z288,Z3491,Z288,Z288⟩,⟨(R u118 Z1137 118),Z5144,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1929,(R Z6234 u75 75),Z1929,Z1929⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7382 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z495,Z3760,Z495,Z495⟩,⟨(R u89 Z1299 89),Z5312,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6580 u35 35) u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2834 u115 115),(R (R Z7588 u35 35) u99 99),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z676,Z4152,Z676,Z676⟩,⟨(R u89 Z1498 89),Z5634,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2261 48),(R (R Z7006 u35 35) u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3044,(R (R Z7791 u35 35) u99 99),Z3044,Z3044⟩⟩,⟨⟨(R Z933 u81 81),Z4902,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u32 Z1642 32),Z5856,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),(R (R Z7218 u35 35) u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R u112 (R u96 Z3306 96) 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u68 Z1021 68),Z5053,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1712,Z6052,Z1712,Z1712⟩,⟨(R u48 Z2462 48),(R (R Z7262 u35 35) u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z328,Z3536,Z328,Z328⟩,⟨Z1181,Z5189,Z1181,Z1181⟩,⟨(R u118 Z1970 118),Z6344,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7452,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z522,Z3827,Z522,Z522⟩,⟨(R u89 Z1343 89),Z5411,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2164,Z6668,Z2164,Z2164⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7643 u35 35) u99 99),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z735,Z4568,Z735,Z735⟩,⟨(R u32 Z1532 32),Z5724,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2317,Z7088,Z2317,Z2317⟩,Z3098⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3392,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5070,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1832,Z6114,Z1832,Z1832⟩,⟨(R u112 Z2483 112),(R Z7312 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z378 u4 4),Z3641,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1200,Z5247,Z1200,Z1200⟩,⟨Z2027,(R (R Z6416 u35 35) u99 99),Z2027,Z2027⟩,⟨(R u118 Z2772 118),Z7493,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,⟨Z1404,Z5507,Z1404,Z1404⟩,⟨Z2185,Z6910,Z2185,Z2185⟩,⟨Z2985,(R (R Z7734 u35 35) u99 99),Z2985,Z2985⟩⟩,⟨⟨(R Z773 u75 75),Z4751,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1574 32),Z5764,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2344,(R (R Z7128 u35 35) u99 99),Z2344,Z2344⟩,(R Z3131 u57 57)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3445,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1121 u54 54),Z5116,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6168,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R (R Z7362 u35 35) u75 75) u99 99),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z471,Z3699,Z471,Z471⟩,⟨(R u96 Z1242 96),Z5287,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z6538,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2795,(R (R Z7535 u35 35) u99 99),Z2795,Z2795⟩⟩,⟨⟨Z654,Z3879,Z654,Z654⟩,⟨(R u96 Z1451 96),Z5564,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2239 u75 75) u99 99),Z6965,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7773 u35 35) u99 99),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4812,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1606 96),Z5832,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7179 u35 35) u75 75) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3164⟩⟩,⟨⟨⟨Z292,Z3505,Z292,Z292⟩,⟨(R u118 Z1141 118),Z5157,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1945 u54 54),(R Z6254 u75 75),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2672,Z7403,Z2672,Z2672⟩⟩,⟨⟨Z499,Z3764,Z499,Z499⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5337,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2121,(R (R Z6592 u35 35) u99 99),Z2121,Z2121⟩,⟨(R Z2839 u115 115),Z7596,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z680,Z4176,Z680,Z680⟩,⟨(R u89 Z1503 89),Z5652,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2275 112),Z7018,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3050 u115 115),(R (R Z7795 u35 35) u99 99),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4909,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5864,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),Z7223,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3235⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36063 ok36063)
