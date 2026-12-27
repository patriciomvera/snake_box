import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s14427 : Store4 := (node (node (node (node (node (lf 2113540) (lf 8389107741) (lf 3473693) (lf 738667308058443788)) (node (lf 7527046286980976582794) (lf 13893214411) (lf 6715299469142098378768) (lf 8781695092272004923406)) (node (lf 1315079681447624741) (lf 6375989279) (lf 882794047046451212) (lf 9224281848650087874586)) (node (lf 1433647) (lf 9445818463007429755056) (lf 1062960573539254346) (lf 111055641034802))) (node (node (lf 1155205) (lf 17114325179) (lf 3375425) (lf 882782497476739084)) (node (lf 7600842271574581174406) (lf 130305886871693) (lf 7379517368183718068248) (lf 107756837699606)) (node (lf 96218610196615) (lf 1908841) (lf 1044923633766301710) (lf 1071946878650040356)) (node (lf 131403384938639) (lf 17114816699) (lf 882780298318888968) (lf 9224434994127162933316))) (node (node (lf 9740205152083120300036) (lf 9445588753034933305504) (lf 3195211) (lf 693632412638461966)) (node (lf 152835740336151) (lf 130855844044942) (lf 8855337967672552390696) (lf 738675004639838234)) (node (lf 97318121824393) (lf 1958123) (lf 882794047985975322) (lf 8781713118765142343716)) (node (lf 1482805) (lf 2105599) (lf 8781397851398063046664) (lf 9224444023316650246252))) (node (node (lf 13624270987) (lf 57729259986953) (lf 3309933) (lf 1044913185855258638)) (node (lf 12684861581) (lf 8120901717) (lf 738678858701897736) (lf 909811792090644506)) (node (lf 128654538801290) (lf 62129856700463) (lf 1044926383820439590) (lf 1071947978161831974)) (node (lf 12416639145) (lf 3178761) (lf 9224281838754483224584) (lf 12416639145)))) (node (node (node (lf 9262121092) (lf 12685058221) (lf 3195173) (lf 8707601870102859120652)) (node (lf 25840603766799) (lf 59928551710789) (lf 6715326490739862650896) (lf 909811792090447894)) (node (lf 99517413531813) (lf 1810641) (lf 1044923633632083980) (lf 9224434971037418749978)) (node (lf 11879702695) (lf 2031796) (lf 630578717978099720) (lf 1044946171204288562))) (node (node (lf 1613957) (lf 12819226783) (lf 3547567) (lf 1044912086343794700)) (node (lf 82209907429036952849072140) (lf 8117504253868195217548) (lf 7526983236581629083676) (lf 1126007667169984534)) (node (lf 1035927981128999046) (lf 1621361843598065704) (lf 91270269943830) (lf 9224254832549881741348)) (node (lf 7583703057) (lf 16980484285) (lf 7231817306008113594376) (lf 1126010965704917062))) (node (node (lf 110511187370119) (lf 13691846853) (lf 3391829) (lf 738668408912248846)) (node (lf 1269787) (lf 14027448521) (lf 7379508371979579588652) (lf 8560027925209495666714)) (node (lf 128104447402121) (lf 1941613) (lf 1071945232335880218) (lf 91264163135526)) (node (lf 12685058213) (lf 3162371) (lf 909801896485994504) (lf 12685058213))) (node (node (lf 15944059559941) (lf 128106595131529) (lf 3342703) (lf 882783596988366862)) (node (lf 17044242358287) (lf 2056395) (lf 88519813414920) (lf 882790194058133530)) (node (lf 33538124849165) (lf 8855513644349823500462) (lf 4698030113) (lf 8781559997477323096102)) (node (lf 12416524441) (lf 3211535) (lf 9224443968341068857352) (lf 12416524441)))) (node (node (node (lf 4630585349) (lf 16980091053) (lf 3162407) (lf 747674508655378444)) (node (lf 1216014783430770703) (lf 114912724082885) (lf 6715371526736136437776) (lf 1071946878649925654)) (node (lf 98967322140804) (lf 1925351) (lf 88520215674894) (lf 7453232293481722200100)) (node (lf 12819226791) (lf 2039991) (lf 6051171642093026263048) (lf 1071984262045827122))) (node (node (lf 11208351879) (lf 1564849) (lf 3293509) (lf 9224281840953506480140)) (node (lf 7674638256168252850312) (lf 43435743043599) (lf 7600842270470639566876) (lf 130849266253846)) (node (lf 22542605918217) (lf 1080992019110232232) (lf 111061479538710) (lf 1071946878650204196)) (node (lf 16174686383) (lf 14093889002892771967038) (lf 7231862342004387381256) (lf 1126029657402867782))) (node (node (lf 7379454317793767399558) (lf 13691822212) (lf 3539297) (lf 747675606824828942)) (node (lf 155035032059931) (lf 16174948557) (lf 8855247897879028072492) (lf 7231871359099246788634)) (node (lf 8560118009301034123428) (lf 1639378441399271468) (lf 90170758578212) (lf 1071947978161668134)) (node (lf 31339772796967) (lf 3260675) (lf 7453367386077380771848) (lf 31339772796967))) (node (node (lf 42334217805837) (lf 127556839309448) (lf 3408249) (lf 9224254820455253835790)) (node (lf 104464343359630) (lf 6241820701) (lf 1071945231127920648) (lf 8781532969282489057306)) (node (lf 15906250925) (lf 1974385) (lf 127554154201138) (lf 8781713119864653971494)) (node (lf 67623924949019) (lf 3277079) (lf 8781289767206029213708) (lf 67623924949019)))) (node (node (node (lf 9463472261) (lf 8523341883) (lf 3309863) (lf 882782497342373900)) (node (lf 6420178585566483398790) (lf 130305886871749) (lf 7379400274593406222360) (lf 111055640870934)) (node (lf 161631296618535) (lf 15638257831) (lf 88520215904270) (lf 90164651507748)) (node (lf 16040583343) (lf 2040041) (lf 8707502788712033533960) (lf 8560199085085080240196))) (node (node (lf 22541129293829) (lf 1548449) (lf 3227975) (lf 909805195020648462)) (node (lf 12080873624) (lf 114912858300559) (lf 7527046288075924013086) (lf 1126010965704917014)) (node (lf 97318121824421) (lf 15906726091) (lf 130852689133590) (lf 8781559996377811468324)) (node (lf 16174686377) (lf 1056895) (lf 9224110701968642834440) (lf 9224434997425697816650))) (node (node (lf 1155211) (lf 21878128711) (lf 3342697) (lf 9224119712466432475150)) (node (lf 10478020867438799962124) (lf 16174948497) (lf 725156514947497992) (lf 8781397861293667696666)) (node (lf 8560118009301034107016) (lf 1080994218401956012) (lf 91270270042150) (lf 9224254833649393369126)) (node (lf 104465954168998) (lf 3350935) (lf 1044909887320539144) (lf 104465954168998))) (node (node (lf 112711552966797) (lf 181424653697099) (lf 3219847) (lf 8560199055398266290190)) (node (lf 1319069) (lf 2072797) (lf 738678858970333196) (lf 1062934181703106586)) (node (lf 12684992653) (lf 9445818464107210014928) (lf 1044942876494856260) (lf 909834881834975282)) (node (lf 16845889723) (lf 3293467) (lf 1125976880844029964) (lf 16845889723))))) (node (node (node (node (lf 1106053) (lf 12685107381) (lf 3490077) (lf 7231862344203410636812)) (node (lf 7527046286980775231620) (lf 13758980235) (lf 5829873768000938803216) (lf 9224416950041839468558)) (node (lf 1315075283132653572) (lf 778329) (lf 882782501436162060) (lf 8781695098869074690074)) (node (lf 26941189316623) (lf 1007667) (lf 1126010968322555978) (lf 127550328717362))) (node (node (lf 11074117765) (lf 12819292335) (lf 3408193) (lf 7453367388276404027404)) (node (lf 7600842271574514024582) (lf 114912724033677) (lf 6346391615862070296604) (lf 909834881834975254)) (node (lf 127005338427527) (lf 66528037642313) (lf 1062938032275816462) (lf 882795691616272420)) (node (lf 8781505959783715618958) (lf 2072701) (lf 74771488489480) (lf 9224444001326417690692))) (node (node (lf 9740205152083657170948) (lf 1613893) (lf 3244363) (lf 9224065669270903930894)) (node (lf 152835740385303) (lf 1712209) (lf 6641611587432091074604) (lf 7231862351899992031258)) (node (lf 128104984289447) (lf 16846250187) (lf 88521021374490) (lf 9224434976534976888868)) (node (lf 12416622757) (lf 2105597) (lf 9224119709167897591816) (lf 12416622757))) (node (node (lf 1269899) (lf 57729259970569) (lf 3244399) (lf 1062927584633176078)) (node (lf 14832345229) (lf 8120901705) (lf 747686057956655112) (lf 1044919782925025306)) (node (lf 128655344107658) (lf 1648379043718479918) (lf 1062940782329954342) (lf 1125991174495584294)) (node (lf 12416639129) (lf 3211529) (lf 8781695088973470040072) (lf 12416639129)))) (node (node (node (lf 1089541) (lf 12685058205) (lf 3227941) (lf 8781388846397831544844)) (node (lf 43433863553039) (lf 42336231399437) (lf 7379409277394614468624) (lf 1071941381091704854)) (node (lf 99517145063557) (lf 1810593) (lf 1062938032141598732) (lf 9224443978236673507354)) (node (lf 11879702671) (lf 2064564) (lf 7231754255613330292744) (lf 1062960569982206002))) (node (node (lf 13221798021) (lf 96718788214909369626001440) (lf 3178821) (lf 1125976880844423180)) (node (lf 79724190736521) (lf 8707854109071898083468) (lf 7379454319987958022172) (lf 111055641034774)) (node (lf 1035927981531652230) (lf 136904835915945) (lf 10804936726) (lf 909817289648947236)) (node (lf 11879702701) (lf 16980353213) (lf 693629114103578632) (lf 1062977062656868422))) (node (node (lf 92918464454789) (lf 112163609419908) (lf 3424597) (lf 7453223274187839537166)) (node (lf 32437673631771) (lf 16174948559) (lf 7527082324569524437036) (lf 8781388854094412939290)) (node (lf 97318121808009) (lf 62129722466349) (lf 1125988427864424474) (lf 909818389160411174)) (node (lf 12685058213) (lf 3195139) (lf 1044909887320375304) (lf 12685058213))) (node (node (lf 24740957921293) (lf 128107132035209) (lf 3457393) (lf 7453367389375915655182)) (node (lf 855771900802187406) (lf 1663131) (lf 909815644542287880) (lf 7453367395972985421850)) (node (lf 59926403915789) (lf 9372026984762365821102) (lf 10805100594) (lf 9224281855247157641254)) (node (lf 16711622825) (lf 3244303) (lf 6051171644292049518604) (lf 16711622825)))) (node (node (node (lf 2483134469) (lf 16980091037) (lf 3211559) (lf 7453232280287582666764)) (node (lf 96216999387271) (lf 130306155323595) (lf 7379454313390888255504) (lf 1125990074983677974)) (node (lf 98967590576260) (lf 1917158) (lf 725164211931660302) (lf 8781397866791225835556)) (node (lf 11745419407) (lf 2089143) (lf 639585917232857096) (lf 1071986461069115442))) (node (node (lf 91268995678343) (lf 1564833) (lf 3342661) (lf 9224416948942327840780)) (node (lf 7674638256168252833928) (lf 61028197556239) (lf 7379517370382741323804) (lf 137447141326870)) (node (lf 57727112241189) (lf 1117020816129196200) (lf 127554154201110) (lf 1125990074983956516)) (node (lf 11879686313) (lf 17114816751) (lf 738665110377365512) (lf 1126030756914511942))) (node (node (lf 7379454317793767399556) (lf 179225630408775) (lf 3178857) (lf 747675608167006222)) (node (lf 155035032076315) (lf 14027432081) (lf 9150395803058917769260) (lf 747682205236772890)) (node (lf 8560081976655523119240) (lf 132507057627309) (lf 909817295487451172) (lf 882796791127900198)) (node (lf 30239992635415) (lf 3293443) (lf 8560172030501967134728) (lf 30239992635415))) (node (node (lf 9887797121270329483268) (lf 127557309112456) (lf 3424633) (lf 909805195021041678)) (node (lf 270365) (lf 6241755165) (lf 725157614727577612) (lf 9224254827052323602458)) (node (lf 12684992677) (lf 62129856946281) (lf 129753177489458) (lf 9224434977634488516646)) (node (lf 12685107355) (lf 3326231) (lf 9224011624975863758860) (lf 12685107355)))) (node (node (node (lf 1122437) (lf 12819325111) (lf 3326247) (lf 76970511974412)) (node (lf 7600770206283894702214) (lf 112713566560397) (lf 7526983234382605828120) (lf 127550328553494)) (node (lf 161631833489447) (lf 1958119) (lf 882794047180668942) (lf 909817289648783396)) (node (lf 16040452239) (lf 2056315) (lf 8781289765007005958152) (lf 8781560013969997512772))) (node (node (lf 22541666164741) (lf 1515697) (lf 3293511) (lf 1062927584632946702)) (node (lf 12080840836) (lf 131405532717199) (lf 7527091324072197799966) (lf 1071984262045827094)) (node (lf 101716168335525) (lf 1941739) (lf 137449758998550) (lf 9224281854147646013476)) (node (lf 16174686353) (lf 1056893) (lf 747672308289945608) (lf 9224444004624952574026))) (node (node (lf 13624254603) (lf 1646665) (lf 3178861) (lf 882783596854001678)) (node (lf 10478164998020239958042) (lf 1531274456747122756) (lf 725157614459142152) (lf 9224119719063502241818)) (node (lf 12550791341) (lf 1135037413930401964) (lf 882796797234806822) (lf 909818389160575014)) (node (lf 3825655861) (lf 3449251) (lf 1125974681821167624) (lf 3825655861))) (node (node (lf 6346382602072256233604) (lf 181424653697099) (lf 3416479) (lf 8707773007988211138574)) (node (lf 1319065) (lf 1810589) (lf 1157515273583230988) (lf 1071941381092065306)) (node (lf 15906218125) (lf 9445818464107210014896) (lf 1062957275004371012) (lf 1044942872669356082)) (node (lf 16845856923) (lf 3375389) (lf 6125012663782550487052) (lf 16845856923))))) (node (node (node (node (lf 1138821) (lf 12685107373) (lf 3522845) (lf 738667309400621068)) (node (lf 7527046286980976582788) (lf 1053955576194228362) (lf 7379400270195359711248) (lf 9224434964440348983310)) (node (lf 1315079681179164676) (lf 1056863) (lf 88520081850380) (lf 9224416956638909235226)) (node (lf 34637770711055) (lf 2064632) (lf 1126029660020228204) (lf 129749620408370))) (node (node (lf 13221601413) (lf 12819292319) (lf 3473729) (lf 8560172032700990390284)) (node (lf 1187857) (lf 121509793800333) (lf 6715326497336932417564) (lf 1044942872669356054)) (node (lf 1035927981531660455) (lf 62129453998121) (lf 1125988427059118094) (lf 7453367401470543560740)) (node (lf 3288719377) (lf 16980599021) (lf 909801896485765128) (lf 1044946171204288582))) (node (node (lf 84122371432583) (lf 46734412161093) (lf 3293515) (lf 738668407570071566)) (node (lf 1253401) (lf 7583965201) (lf 6715425585324827770924) (lf 738675005982015514)) (node (lf 101716168335497) (lf 2056427) (lf 909815645750247450) (lf 9224443983734231646244)) (node (lf 12416622757) (lf 2105593) (lf 882780298319118344) (lf 12416622757))) (node (node (lf 1663115) (lf 128107132035269) (lf 3285391) (lf 1071934784022134798)) (node (lf 8117414157133615939724) (lf 1810635) (lf 88519813251080) (lf 1062934181702942746)) (node (lf 128655344124042) (lf 140203907735727) (lf 1125991177113255974) (lf 8560199068592405823526)) (node (lf 12416622761) (lf 3178765) (lf 9224416946743304585224) (lf 12416622761)))) (node (node (node (lf 872488965) (lf 16980091061) (lf 3309861) (lf 9224110704167666089996)) (node (lf 1216014782356914191) (lf 59928551710733) (lf 7526983229984559317008) (lf 90163309215766)) (node (lf 98967590600869) (lf 1712289) (lf 1071945231396356108) (lf 747687701452734500)) (node (lf 16040468655) (lf 2089209) (lf 7453115184498247565320) (lf 1071967769371164722))) (node (node (lf 9597689991) (lf 1564861) (lf 3195205) (lf 8560199054298754662412)) (node (lf 114908697059465) (lf 1695823) (lf 6641602571436743295004) (lf 127550328717334)) (node (lf 1384489) (lf 1117024664621465800) (lf 107762944606230) (lf 1044925280483328036)) (node (lf 11879702697) (lf 9445872513899808129212) (lf 7453178234893030866952) (lf 1071984262045827142))) (node (node (lf 6198790635083801870468) (lf 112163609419908) (lf 3318163) (lf 8781388847497343172622)) (node (lf 1270046982769180699) (lf 14027448465) (lf 7600869300864496861228) (lf 9224110711864247484442)) (node (lf 101716168319113) (lf 1639378441600868428) (lf 747687708901818404) (lf 1044926379994791974)) (node (lf 1482917) (lf 3219847) (lf 1062924286098292744) (lf 1482917))) (node (node (lf 42333143965709) (lf 127557309112516) (lf 3482023) (lf 8560172033800502018062)) (node (lf 104464343359642) (lf 2056347) (lf 1044923633363648520) (lf 8560172040397571784730)) (node (lf 11879686309) (lf 9372026984762097385646) (lf 8657616946) (lf 8781695105466144456742)) (node (lf 16711622809) (lf 3457297) (lf 639588116256112652) (lf 16711622809)))) (node (node (node (lf 4630618117) (lf 1564735) (lf 3227943) (lf 8781397853597086302220)) (node (lf 96217938927759) (lf 114912724082829) (lf 6641602564839673528336) (lf 107756703334422)) (node (lf 1368103) (lf 16040927463) (lf 738678859104550926) (lf 9224119724561060380708)) (node (lf 16040452263) (lf 2039929) (lf 7231763262812585050120) (lf 1044942872669372484))) (node (node (lf 1122313) (lf 1548473) (lf 3162439) (lf 78068681195534)) (node (lf 98966516727940) (lf 61028197523471) (lf 7379454321087469649950) (lf 1044946171204288534)) (node (lf 57727112241161) (lf 16040960235) (lf 141302814277654) (lf 8560199067492894195748)) (node (lf 16174686381) (lf 17114718399) (lf 7453223270889304653832) (lf 8781695125257353756746))) (node (node (lf 9597722763) (lf 179225630408775) (lf 3211625) (lf 7453232281387094294542)) (node (lf 837756402579759242) (lf 16174948553) (lf 9371756731943835041836) (lf 7453232287984164061210)) (node (lf 8560118005452542083208) (lf 139104127393965) (lf 1044925284308811812) (lf 7453367402570055188518)) (node (lf 12416639143) (lf 3318163) (lf 8781532959386884407304) (lf 12416639143))) (node (node (lf 95118293049483) (lf 1663051) (lf 3449251) (lf 1062927584633339918)) (node (lf 270353) (lf 8389369885) (lf 88520081457164) (lf 909811792090808346)) (node (lf 11611185293) (lf 111225898279995991730552880) (lf 107762944622660) (lf 9224443984833743274022)) (node (lf 16845873339) (lf 3244315) (lf 76970511745036) (lf 16845873339)))) (node (node (node (lf 11074084997) (lf 12819325103) (lf 3195187) (lf 909804095509250060)) (node (lf 7600842263877932630150) (lf 130306960629963) (lf 6715371531134182948888) (lf 129749620244502)) (node (lf 161631833538599) (lf 16040911015) (lf 88520216068110) (lf 1044925280483164196)) (node (lf 105015105872015) (lf 17114833147) (lf 9224011622776840503304) (lf 9224281871739832057924))) (node (node (lf 22541666230281) (lf 1515681) (lf 3342663) (lf 1125977980355657742)) (node (lf 12080873604) (lf 130855844045002) (lf 7379472340983537303592) (lf 1126027458379579414)) (node (lf 92919941079177) (lf 16846282987) (lf 747686059164614682) (lf 8781695104366632828964)) (node (lf 3691421747) (lf 1056889) (lf 747672309632122888) (lf 9224435013918372233320))) (node (node (lf 10403045515) (lf 57729259987013) (lf 3195245) (lf 78070023602190)) (node (lf 10478164998020239958028) (lf 1531274456747122756) (lf 88519813021704) (lf 882790193923768346)) (node (lf 102266259734666) (lf 1957999) (lf 91270270205990) (lf 1044926379994955814)) (node (lf 8120639543) (lf 3482023) (lf 8560199052099731406856) (lf 8120639543))) (node (node (lf 7526974222789667537028) (lf 22146547787) (lf 3359103) (lf 9224281842053018107918)) (node (lf 1319057) (lf 16980353229) (lf 747686058225090572) (lf 1125984577425817626)) (node (lf 130303739076749) (lf 9445818464107209818288) (lf 1126007669787672644) (lf 1062957271447273522)) (node (lf 1126004373065261210) (lf 3391773) (lf 7231817308207136849932) (lf 1126004373065261210))))) (node (node (node (node (lf 1138823) (lf 16980091067) (lf 3178789) (lf 7453223273088327909388)) (node (lf 1171471) (lf 1679437) (lf 6346391609265000529936) (lf 9224443971639603740686)) (node (lf 1315079681447600132) (lf 106390194915959185433296928) (lf 909815644810723340) (lf 8781713113267584204826)) (node (lf 61026049777679) (lf 16913465524) (lf 6051162634893771505672) (lf 130849266253874))) (node (node (lf 1351813) (lf 17114325175) (lf 3506497) (lf 9224254819355742208012)) (node (lf 9346855575561) (lf 8707854109071898132676) (lf 7379409283991684235292) (lf 1071964470836232214)) (node (lf 1035923583082487942) (lf 1621357445551554600) (lf 90170758299670) (lf 8781532974780047196196)) (node (lf 7583703087) (lf 16980599005) (lf 1071931485487022088) (lf 1071967769371164742))) (node (node (lf 92919001325703) (lf 1459208065542299652) (lf 3342667) (lf 7231862345302922264590)) (node (lf 101165808427144) (lf 14027448525) (lf 6862999537914772619308) (lf 7453223280784909303834)) (node (lf 128105521160359) (lf 1925323) (lf 1044923634571608090) (lf 882796790993535014)) (node (lf 1515701) (lf 2105585) (lf 74771488718856) (lf 1515701))) (node (node (lf 1155085) (lf 114912455598217) (lf 3309935) (lf 1125977980355887118)) (node (lf 1302559) (lf 2056413) (lf 882794046778015752) (lf 1071941381091901466)) (node (lf 1417261) (lf 9372026984762366017710) (lf 107762944606258) (lf 8707773021182350671910)) (node (lf 12416622745) (lf 3244301) (lf 8781713103371979554824) (lf 12416622745)))) (node (node (node (lf 2483101701) (lf 12684992669) (lf 3326245) (lf 747674507313201164)) (node (lf 1216014783430656015) (lf 59928551661581) (lf 9371657637358869921808) (lf 909817289648668694)) (node (lf 94569275629700) (lf 140752254009504) (lf 1125988426924900364) (lf 747687702794911780)) (node (lf 97318524477583) (lf 2040039) (lf 9224002615577585745928) (lf 1062977062656868402))) (node (node (lf 11208302727) (lf 1564857) (lf 3227973) (lf 8781559983183671934988)) (node (lf 7674638256168252850316) (lf 61028197556295) (lf 7379481341585722294300) (lf 129749620408342)) (node (lf 26940786663461) (lf 1117024664621465768) (lf 10805100566) (lf 1062939679261245476)) (node (lf 11879702673) (lf 14093889002893577404478) (lf 738665109035188232) (lf 1126027458379579462))) (node (node (lf 7379382255801213173892) (lf 13423386756) (lf 3408225) (lf 9224110705267177717774)) (node (lf 155033153011739) (lf 14027432137) (lf 810742496564248620) (lf 747682203894595610)) (node (lf 6789194545579406164104) (lf 1639371844329504812) (lf 882795697723179044) (lf 1062940778772709414)) (node (lf 1499191) (lf 3227907) (lf 882780298453483528) (lf 1499191))) (node (node (lf 42334217707533) (lf 114362699776136) (lf 3252619) (lf 8781532962685419290638)) (node (lf 855771900802187406) (lf 137453719077018) (lf 1062938031873163272) (lf 8707745992987516633114)) (node (lf 11879686285) (lf 9372022478413690945710) (lf 111061479538738) (lf 9224416963235979001894)) (node (lf 1531963) (lf 3211543) (lf 7231763265011608305676) (lf 1531963)))) (node (node (node (lf 4630814725) (lf 4228341815) (lf 3260711) (lf 9224119711366920847372)) (node (lf 113811198713999) (lf 121509793849541) (lf 7379517363785671557136) (lf 4698030102)) (node (lf 1324087980348211239) (lf 1908967) (lf 747686058359308302) (lf 882795691481907236)) (node (lf 12819226767) (lf 13872528070709319761976) (lf 7453124191697502322696) (lf 1126007667170000964))) (node (node (lf 13745036271621) (lf 1548465) (lf 3211591) (lf 882783596853772302)) (node (lf 10470228100) (lf 131405666967755) (lf 6641602572536254922782) (lf 1071967769371164694)) (node (lf 57727112224777) (lf 16846266603) (lf 129753177489430) (lf 8707773020082839044132)) (node (lf 11879653521) (lf 1153061709118554302) (lf 8781388844198808289288) (lf 9224416983027188301898))) (node (node (lf 10403029131) (lf 21878079559) (lf 3309929) (lf 8781397854696597929998)) (node (lf 1286173) (lf 14027399313) (lf 9298086850338686091310) (lf 8707610884998695272474)) (node (lf 8560118009301034123400) (lf 1135039063399415980) (lf 1062939682818326564) (lf 8781532975879558823974)) (node (lf 12819292327) (lf 3326211) (lf 9224254817156718952456) (lf 12819292327))) (node (node (lf 112711552835717) (lf 181424653697099) (lf 3187075) (lf 1125977980356050958)) (node (lf 1319071) (lf 1810637) (lf 725164211797442572) (lf 1044919782925189146)) (node (lf 15906218149) (lf 132507192074417) (lf 909834887673495620) (lf 107756837699634)) (node (lf 12819325083) (lf 3277083) (lf 909804095509020684) (lf 12819325083)))) (node (node (node (lf 13221568645) (lf 12819325087) (lf 3350935) (lf 1071933684510507020)) (node (lf 7600842271574581174410) (lf 121509793849485) (lf 7379454317788934766616) (lf 130849266090006)) (node (lf 100617059377319) (lf 1892519) (lf 909815644944941070) (lf 1062939679261081636)) (node (lf 131404458746023) (lf 16980599019) (lf 74770146312200) (lf 9224416979728653418564))) (node (node (lf 40133852274697) (lf 1450145) (lf 3162443) (lf 7231817309306648477710)) (node (lf 30238650343447) (lf 114363102478478) (lf 7379517376979811090472) (lf 1126030756914511894)) (node (lf 128104447402149) (lf 16040943819) (lf 88521021210650) (lf 9224416962136467374116)) (node (lf 1378133375436881971) (lf 1056881) (lf 7453232278088559411208) (lf 9224444021117626990696))) (node (node (lf 1171595) (lf 40136939708425) (lf 3244397) (lf 909805195020877838)) (node (lf 10537361549) (lf 5973385289) (lf 725164211529007112) (lf 84667093368858)) (node (lf 128655344124076) (lf 69826572574799) (lf 909818394999078950) (lf 1062940778772873254)) (node (lf 12416639157) (lf 3514795) (lf 8781559980984648679432) (lf 12416639157))) (node (node (lf 7527046280383705464964) (lf 22146564171) (lf 3383707) (lf 8707908115977032499214)) (node (lf 1351717) (lf 8523604047) (lf 88520081686540) (lf 8560199061995336056858)) (node (lf 8707709976289488437388) (lf 9445818464106941382832) (lf 127554154201158) (lf 1071964470836232242)) (node (lf 1548349) (lf 3440925) (lf 693631313126834188) (lf 1548349))))))
set_option maxRecDepth 524288 in
private def p14427 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x22ce00d82f390520bcc12743f3818609641f9843c889b0d9c1b7844d024d21e60e9887891630cf443348af853221ba456c19508fd218e02c8161043a058a0a3c14703aa04a21e2c3c510c521561e2885485e70f14179444f878a113a23dc3c508f50c3e1e2830e84830f14120417182e20582455c3c502c2049c095817103c20902454c287055a0a120fdc34503f6058a453c0a907ba1002452c4291147003c3e7407f803201fa450c017048d227e3e28254913b008406f80bc91370f8c1a7481f805a207a44cc1310835225e0178008912b01940b1489380ca0592448c05b05360a12447c2b1077522360ba8023021d222e09981188863005c218488982f60aa222cc3d908b1221e19a8312910b03a40484883825a1f8a440c133023521fe0c3811890fb006c004487b86760c4a23fc33b02f611fa1d8c47d076121e61e9811a90ef005c12e843090eb0ce402d82a1050921ce017812690e30974123882190420952437c3390509082e072820b017521b60308008836306c41be483b90760952435c2af04f514d629a8533048121a6144827c90cf0c54189486585960e02067c3d107ce033a431c20903560902430c28d0512186242fc1b506f9216e18c885a90bb196c12f859290b704fc09347d784c61152134c0230f8d021613487d681030214002808090b3060402948578f9e040a42ac2e7061d11de23b824690a710ec12b484b86e60c9a0a1c143024d2046014824a885304c421447d7803e093a3e9c00f07a911e63e9827a88ef10ac000447584c2095a237c2b108cb1f5c13d40c181820fc41e8445f85a602c20e4c1c902250a96152825088ab0a24008824680e7029c039445383820e22228c25f04ad113616581b90701112e09b8429801e040a20fc0a7001a0f3c1eb8072869b0e8c1b8834c849b0a1c12643ed858a1f1412b43bd851a09ea100c2b104b1070e07981c281b303cc06c41e981e60802063c1e9018d0ee602b83ec872f0ef41cb40db81e6036a1d7c3b9075d101621484048787107c1e143f3883e0fca1fcc44d07f10fde23a844a87cf11941fb43e388de117a1ebc46f07cd0f2e23c8454879311e41f143c788ee114a183c451060d00061e4800087870f5c00042c58796000207ac025058900ae015824e815303d405443c18046204209dc027027502ce07e80b2816303f405840af81fa02ba072c0f901c903c607b80f081db03dc076437f878e0dfa1bec3c706f90dee1e3837a86f30f1c1bc40ef81ee03ba1dbc3c1076d0eb61e183ac88430164425422b884208aa03fc055015601fa428c7c50811213e0148008909b017c0c98031014520e602f883890970cec0bd816287a30f440004849832600c409541018266040221bc479086e0962423c1350235211612c836308c610e2421c80f0239118e2378462908304741e9c00107a6106241fc013020520f612c883b800210dc23c83ca900f201408e47fd805a1ff23f3c02504990fae12e824680a703a404880010fce0faa028c05300060142233c36304f6111423340c7808e031a239c2c708e50bce16782f7061d037607a806d05e60372066c001100e033220dc41b023520e60c98164903b008440e42c58536016c03e40a983520b1405448378032002241ac029049d20ce1a3831290630c5c189482f80ca0022416c05f00110b7612282dc9057015c00443ed804200221eec3dd07d920a601482508f93017c3e448278326049a412c05900fd208e0e68027022510c612384310205208621584349007202408d4431881a0db6226843086d70db4188836a87c311dc1f0441b8836200c12b481f80ba00220e1c1c301b9207602c800885eb0c5417a481b80b201f223dc47b089d0e061e3838088f70bdc128447385020afa227c2c9061d0ff602b807a87b70f6c23941c3860e0ff423d844e81b3070c06c4449867e0c4a16dc30705b6113c23d844888ff01640b0447d88fe11f21f7c47907dd0fd623783f490330c7c0944817866e0d6a27dc31f0625110627d84f90481109e1a2831288070c6418943df866e0c4a0e1c40304560f7c213413b838604ec088421f81f6031a075c0f7043e03aa1f4c3e908f2110240ac091079a10e2409c33d08d50bd61a083128403080417a446d868211ae18d8312884710541e6c46f07d50eee12a8437079a110413d43b187720ec217ac3bb05ea08ac06e8423084b11ec1fe4375877e0dd4115846b08da1092408c05902ea01ea22dc47708b5105e20b83f188ca0fc2407c7ff04a910ee226843a901b1fa413f43cf879e0002405c02d013520262038410900f1f9c1fa47f180aa1fc21eac00107a70f541e947d584fe1f5412a43d987b2106a402c41b04b2200e1ec843c900311e41f447ff8876113420c47fd803e00223fdc0270011110e23784428ff3005c083440f87b2103a3fbc025053609423e6c0010f9a041a3fac18702391fce12e82548fe3009400447ef804e02f2203c477080d1fb6015825087cb11dc1f243c5878a0f0c1c247eb84fa1fa600084430fcf11bc1e747e5882604623f1c01702051f86222827e8fbf0a2400b827d0fbb1f4c1234445889a11123edc2af0fb309fc3ebc2590fab1f1422047d3887e10ae23b842a8fa304143e7c0010f9b101c23b83c88f9701543e4c02d00111f1e02a80088f8b11e421b441388f2104a3e1c2af04b1) (ReplayFast.packedGroup 6 0x1f963f282c48feb0c440b0818b11690f4e1e987f4827705cc09d824081a703a406948039006040a494c3c3056624a21a7c34f0205245e0998916926b03a40e4c1c907a1114e074893507a1041e0e0810687e300541ea4395872a114a0e4c3f1018505ce0b981c892930e641c4485b83de224a0bac175104504fe1c186b88253216c09f81110252043a4a3c3450ed525160e0838a9083074c4204943826624e2048c18701212506008893f84c611da49ec3830ed524ee1318137109524e61e9887e926f04cc43c447988f22282233c2b308cd24d61f380d29267074c3fa4931826a046242bc13310ad24be15887d890cb06d4432492d8562014a495c3c3056224a6223827a924f005c00a8606924b005448e4923855a0962245c1330916222a490c1b50701205640a8254923f0ad40c380529043200c08243a384be2082083c3a3020d247612e84769237097421e8433100f0954454880692330ad441e4221844207f248bc1031156222a48ac1d3110107560ea812a922704cc42548219042160a488c3830e51243e093812b03c20562486c71d026a1c32485c3830b710f8e1c18676869f0f8c1a749098cc20e0c3414907870619c2482c3830c9d240e12f82549203098441d489b913610ba47fc25d1042201a47ec373069e0f5423047e3845203b203fc17b00fd0d2e12e840708560f1c3f1880706960c9a47dc287050a0ab441d445f832a04aa041c0df016d01ee03d845f010523e612e83ec91ef079c10f48f584be0fb2205c0f901fa01ea1a8c0d701a1082610482031129041e083835107c70f8c20540e381c6020a479c25d107523c601080e102f201ea477c25f08ed0a7e14a829e816b03ec07c80b4816306bc05848ed832a0812475c28904ed23a612e8256856f016c15b82950509233e21a8256918b060423f48ab82ce233a14fc29f061d20e6143825b08ed209e19d88aa8113016c0444073801a01ca197c33b11890cb618b832c84770c5c19741558062209a0a9c1550476054a0d0c8390341051e18b8146917f017c45f48bd80be22f2464c1951191031e07d80c691cf088447347cb80be1f2a0fdc06303f5224e1a388928397072c086480784ba22821cbc2b5030e201a171c2e306460e5a011c02302fa043a473c3a1076d2396189831f02a123160bb815e916f060404f4335866a219a43bc33508d500d62a0830d090a09bc01a483f8fd209ea196c39906590cbe1cc832e903304cc43b480b86fa22c41c041ab835605fa1b4c34106d120261a388c48f970d040cd816487d30acc0c383e887970f2c2044583802222da2b7c2b31019157e17b802b059e0c3a25fc01d0f910a9601282a4896b00643e544b382d620fa257c25b025a0cca136c0fd01ee202a026c0fd061a03ec0268051003e09b2253c0fd01ee066c15d809e807b03f418680fb04da00f402844a185d6150a245c809020512162a1825f09bd1076010807c8823097c01a41bf87320e1a08fc583070615ba08bc50f070613fa060c55f09d610a42a9408981fa03dc07c8099013e000c140807c807b08f411f8159005e054201ac02101fa03dc01a848b007a030201ac0c10036136401a84a1011200f601e811e8113006c26c84110112009c005811709fe08cc11f823d047211040df841d0792010409681370a120c64242403d81fa03ec096803d00a21362060c41109ea002c06044a1800a03dc07c81ef0196035427b44118112000c0e7811f025a206208fc027023e006c26c411f846608fc11e82390882002c08b88a30209045e07d80f9093102fe07b80fb096a02fc24f4089801608f407e80f7047208fc11980fb09fa047c02884d9004e11040988493096a127c044841111ca045a208c0f901f6104420381050933070405c40898006001407e80f70111125e18b848587320cca0a7c0fd01f612fc250803d092d02260c08089013213ca08fc23d047e009c00d814e806b00d411e80fd01f208fc07d8485093200f425584af094e047c013814e894f03ec07c849901ee129c25988e5817e13d2257c0f901ee129c07e84850006001404c84af011213ca471c3c905892386131825d09d10286011817d0225027e04f800701411fce158883c8fcf0ad43f9429b85361f9a46fc33906250eb61b6845683bf0cfc15d8284825304a411181df07890bf617e83ac91af235c46ec8dd05660ad43c048dd8f1a0ac43c348db85f20eb2085c0030216049a46cc161000a043a226c31d089906460b1816502e605b40c8824091af199432e82af0cbd06b60ba81ac91ab0c5c21341ad82c2058c43181ac91a705d40bb82aa91a30d1c111821b112522361b9834e83cb0a2c12341ad804605d444681e5035a044a467c18102c106b610181ac919b0d040b041ad835a09020a6c01d029a043a0f2c175004622340f28112834300c418e81a10255232e3c1825f0ef523160328284916f097c1234329916e0ca241cc05f032600c41a0831d118a20e2102c165040a0582439c14910e523261a0831d06dd231e159827e904b05ec0108824918b049c0b0821b03c2230a112c16511860582078c22501e10fa613f83e9012122561a38894918706cc1028240917b00c445e48c18a4e137409ec0fd01f600bc00e813d009922fe07e80f7117b064c04c48bb84ba0c9c45cc255116f10ec22b48b586220d6c1ab82d106fd)) (q (ReplayFast.packedGroup 6 0x22ba026c0f509ea107c26e804d1181013e01d851101ea13d4297809f047a03f411c823f046603ec15a83d507860f3c20c843d079a0954047825b014e1374028812d023214a40178149009e14d400f87e70a5900ee07e80f7117a09bc298852f00c203d427a809f062a00ea04fc0f901f6004c29381cd017100ee07e80fb013e00b4136803b009d027e29480fd01ee137419282ad013e06043f2813506fd0c96480837e862b09bc298834700ca03f407b800b00060c5428888bd0132026c2538529030214bc156853907861f9441d846906c60c941bfc8310a650c5618a801b09b90c56005837f0a5e03d427a80a704de14c41a38065047a08e411f8233083e0b140b3880102c2060404782b50a720c7418a85290a6a04d43f2437f84de20cc29840f584de14c405fc0fd01f2019c07a805b0a5a053c05f852e829f03f407c814e8247006409183d6857b03f407b80550136000c205426f84de1444237852e84df00ac29d83830a550546145828f0a6221bc29b414f80fa048e01e840a817f13d4296801904de1372015c05f005500ee15681228073150428d84530a5900ae015802d05d20af201bc1810fc900ae21780fd01ee22f41a2823d01f208e4186823f046600e4240802b0a5223540ab85351026098409a853906fe124c25584c106e614dc01b8527078205dc27a806b097900de2178039047e08cc11e82390056235429a826101fa0d1424080f7117a055c2948135092603ec24f803710a6245a015c8d5085e00e405f826101fa03dc45e8151029e00ac2aa800f058a03f407b8413086e046415688b6805700ec1a284810055053e01d8345090200ac1d040bf807210bc07e80f7117a23541a28481047a08cc0ec823d047e055c07e80f9029e02fc1d083c1090a074c09a8570890b13f400683ec89030c344188272807310bc07e80f7117a08f411981d90ad614bc2ae81d3068a00e420c884711aa15fa01cc23d047e20c40ab803907a910be26e80f701fa22f427184e503a60ba427584e9085e027c15687d8885f03f407b88bd09c606040cd811d09e2106415787e0857b03f407b830d01360af404c441191c601021ebc0fd01f2006403e42bd83360af21d0c3a10a9a15820a8c55d02a2138a1d0c131026a15521bec017020909be186826f08210cc618e8426829f08f4186823f04e6055c0a7413981f203ec09c415184c2158209cc029016d00ee09c81eb0ae900e607e80fb0072124401b849c807303f407d803b0072120209cc1eb0af20984273412384b620ea090c337106101de3e7844a809b005c07e80fb08ee000412d84071106014201ec889068e0c4c090807704860c3418588d3047a08fc18b803d02a20132090c243061a0c2c4698077111208e411f8065112e00640bf80b5863e21ea03bc88904860c3418588d302ce0a1c07e80f7047208fc03b817f024204e445e80b501fa03dc45e887b063207ac21888a1026e10bc1eb8122816b08f411c823f046602d42204139802208e411f817f027221ec18b893f0aa904e60b38331129a04e42b0433184c6153421841398022059c4b141238a1201cc290412180ee090c186830b11a608e411f817f06aa13840b38017128a1f3205ac41f0a2901de444828104860c3418588d3050e01dc0bd816701fa03dc09088bd016a004409c83a0824304840b38123002204e609c801112c504e647785508247059c05ac4e1002e1f340e080b4824301941a3812109c2136c27484e3002e137417584df0272114c27881ef056a21640b2412180220484064847704be1282090c1210a7a150c28984850272160c2a4842d056a227a090c011061a0194004823f074204e41be8121112607bc477851d08a614ba090c011061a090c1378121024611dc19881ea8273065409c43a1802223bc2ae4139868e08e4186823f0466224c09c83a103f9222612182a7861a0c2c44482a68a9b04dc09a854c89db009c27648e1871e0e12276c1cd016907ae47084ed04be15fa0d9c1eb0366055a436c02d10d902ce0db80b2821304241c5497180b600224b7c2d105510a7e0ec831f024d02be16c80ae82db05b40a5810e83c7078c10f4199802e23ca071c05b08160c3c14f80e2831b06640c6496d80ca0d1c0b042f785ee0bba1b4c31b06d10e0600c889682170624085413986de0dac18a8380821704e408548d981da02620ddc17f06760592085c16d11b20c4408540af837602ba46cc16d03122362478c00305e523b6145827c915704c421488ab023104460e681109133037c03d47ed84be22622afc55f0fd9089602f8224833b0c7c0ce4173804e05ca0eac31f03a9117e18e845e917f0164478433f868223b215bc33f056d06860d08031117d25ae06f80d4905b00c44164969832a0c74093418d831a09024b3c04b121d25961c9844c844b0c7c0188193117e075411248038266200a42fc1771045043616a885e82170434085810e835b01640d649638f9e10a24b0c01b0f91257e02f8162844b05540c9819d0449205e1d2881692bb253c3c1435b868a0e940bd835a92b705dc1d28356900f097448b843b06da201a40ac0e9030e20524acc31f084d255e12e81330835075e19d83470e6d06760eb819d0255255600a83c282530c64094495387320e124a8c33f08d5253e1ea8917881a106448b494d862e20ca4a5c3d9122d) (q (ReplayFast.packedGroup 6 0x91403681c31022140a101c4cf06060b7c17084c909a60b3c16482d705aa0e3426584cd092a134426a821906be03741d883fa83f70eac02840ef819203ba0f8c0210f8d03be06580ef096d07b60f6821e8093012410f41eb859e01420efc203043a00f20ecc01302d60a340d6c373069d06460018105038202ea059c2cd0165063600880150b0d054611b822d02c605741a081a2829f1db409b8712827b243409881370e9904ee2e2825d0b8d04e6465812984c2098c3bb4123805200aa08ec1d3023a047e20b80c2822f201408c402b80560bca087c02b031903f601588f081f700ac09d40f9805604a207bc02b0359038e015819081a700ac2af40cf805622ca060c02b118502fe0158826811b00ac1e2407180562152037c02b089d01a6015847a80a300ac187403d8056090201dc25d0fa900e60028284806f0ac413f4035856209ea015c13900720bac01c803b005600f4186830b006a01a41554035807600ac01e8051006a009c087403580a200e401d82a1006a00ac143812d017e00ac2828015006e04f42ae88790ad5014601c8339047a08fc028808d11c901460388035005600ec14380fd01f60144274894100de15fa05fc4e9128202342bf4071806a00ac01c803b0542141400a8838806b00e401a808900e1023601c8089867220c2038c03900760a84015803d00e2005c00a882309f101c601c8339007600ac14383c308660fac23b802b079e0fd40f58039007600ac01e803705060a04136852101a607bc0b14035805600ec1438543006a13dc0378015123a151a01ac03900b600ec015803d00ce048c01a840a80df253401c40698042038a01fc38f071100e601d830b061a0aa407c80fb004202da015c02b0a0200e428d803b00d20a9c15e82ad0aee00fc143883e80d300e428d802b0a02015401f803b01fa03dc07c828101120b1404d826d0302104c01884e70ab604641e081310a9d00e603482eb0a82021c01f803905d2159c0f8857c80d300fc01d82870fd615da01fc00b01f203ec05b402b807600dc11e80fd01ee03e4186830b0466019c15482eb0a8200ac0058013001a153c2b384e710da04f428d855b03b203a40e984a500d21222015c30b061a00ec03382a9007e0bac11c8233112a07bc0fe802b007100fe185830d0076019c15482ab06aa2384419403b80e200ec176803f0a8200dc01d802b0a3603f407480f700de123405f850101f212a403483c3088e15dc067827880df00dc01f803b00de00ac28d854101d215dc05f8501051a15ec0bb854f00260b1440080c100da0234067c2b10ae90306029803680df00fc05f850100de00fc01d8037005607ec28d80e90a8102fe01080be807f00ec01b823d01ee08cc01f800b002e00540088071017e141c27c84d909fe04f427e81d903a6208c0bb802b0a1613cc14484bb01d20bb427b40bf81fa03e440d407185d200ea01fc03b05d200fc03880bf09ee01640a783d7006902fe176803a80e300fc01d807105160bb42a2406f80de02fa038c03b007e0f0c22382ed04fa151201fc03b007e0302037c0fd01ee03e403784a900d61232037c0fd01ee03e4038806f090500fe0158037007e147c07480cf102e208c05f858102d6154a067c4ed02ce03e407d855309321f3201fc02b00ce08e411f803f09da05fc05cc3a511c2109a01fc28b07e210344aa844701f203ec40b882308ee02e40e0803f10d2155a01fc25b006e03f407b80fb0f9a04140b5812d0a46014407484ef093600fc24640c1807600ac0608037022e114c27940c1807603f407c81ef0002101c015811f018213cc28b808100b20f040b383d7019d030600084070786111c07e80f902a2077c040805902f6059c1eb826f10d20302137c4ef0aae10a42b141df82a200dc0748345047a08e411f82330a0e110427e83e90a1a077c0c0815f02ce05fc42b83350a11077e0ef803682a300dc1e1844701fa03e41e0850702a206040efc92d0a09054607e80f907820cbc434850a823f0f0c22381170a0e09fc01584f305660cc4286411780b200840a740f580c2077a067c5150852136a05fc0fd01ee03e425c84a300da121a029c0e9019d00ee029803b05d6047a01dc0530076018c05f80f50016053c08b40f5817e00ec3f58289022e03f407c808102f615cc1c18584817f00ec04fc015009d014e029803b8076159a029c233047207f418582ef1126060440482ad006e03f407b80fb017e14fc04f801500a6146445e85590ad620ec3f2825b04be04b402884e4813f027c27f40bf846608e40fe830b05de224c0c08383006e202415680fd01ee152c04f850f002a014c29288bd1082159204fc0fd01f2016c20e408f8036225a027c28b0fd500ee1c1857c806f00dc01d8287105100de01b853100760a1c07e80f90a5a0a2c14484f50a6e05ec040403782720194296804f0a2220cc29780bf09ea00ec1438151055a027c07e80f701f60f0c21e825504b6097412f853309ba0c6401680510a5202640968036809f02fc27a803b050e14b40a882ad061a021c160852f017e13d401d852d051e14dc04f823d047208fc119833511e614d201dc26f0a620d1c01d404d832a233201dc03b08d614e201dc03b0a2203d427a826f0a620d740278181030e14a4032816102ce0134296808f01fe107c460408f84720c3411f817f0582) (ReplayFast.packedGroup 6 0x116c0f6411988261f141d9833d02320604491836e805300a415380bc85a70e0c321427384e60922168c16b114909ce139830905dd080e091820284cb09244a9826505f20142101c42704060aae15586f2818b04cc1b982af03b203142fe863f096a16a413088b912250aae1c186dc8407080c069842710f60a9416782a90556066423682cc85571c141c186e285531bdc154846d0df50aa6099828906e607640cf82ab04c61f5c1d68196840721ec21380d3054a005c16582cf07320b0423687c50f860aa4101868a859f1c241c186e4859b1c2c1c186e685971bf41c186de854b0a9436642c982660912163c133002e09161ea87d1083209120ccc2af03310b0e15783a2858310b422e81ec820f005c144810684930bdc1244035851200d215fc2b112050af60e081a4855719042d584b50bfd092e15a8187022d041612583950209034e06986e10706256438042a785f60bba069c2bd0dd61b5415386ff05560afc06986c6857f1bd4099841b04b620d215ec2ab054e1bfc37a86d504ba255c20d86c7057304b407742ab8daa0aac37042a7854e1b52155c1d30d110aa63e2841304ae12bc08d42a7862e0a9c36381cd12910a9e34486e103a60a9c09186ea854f1bd400b87ed0b5a0e644a98949038220841c1812d0e020ccc1d3826b00a109be131826e8363049c0d8823a81bb097406e42a587061b02151c28f12490a7609186c280db01b417e42978d0e0e0c33242938e920a361c1876285070e0c35f428184c2203c498427f863a221a13ec097101109ee11b81a280df01bc124427985720142058c2d3016109be1b9826e83d7009412882a503d6093a137c93104db11640cb426784ce0142134c6970cba03a436f41a7852e069a07cc06101f100e61248251059200e2123c44710d10386070809484470a3c44d824684370a741498050837706ec009800d0b6106ee301800f0b15065e09a832682bb088c10d8231045a06ec0ae41079292041c4a9418b85121f74475408d8316065c04681df12bd0416082825590a211d2125c13704c20ca423a4245837a046a120c1871266108c442423f881a10644554019803225c211ec021113108e600b8233879e110c4344179804a0a8c125415182f201640a840a380ba028a114c6850f620ac43dc422786d2239a10fc28711f9085e11882168433015c4b54217836e2362109c00f00261622108c0130bdd0836207894a818302540b140bd818202f20f6c289048e096c0f6419f830e119a082c137001e041206ac23101a9053e07f814e82770c740cf4129825204ea0f0c33712b503ee01380fa832300840c8418d802e06320b6c01d02d9021e0f0808684170c64439420780be1fd207dc10b01f506261cc8385041a2522088c1890221080e37381d30db106be0d78863034507fe016847283f70b2c1b741f9856220ea0f6c953069a0cb20eec01b103d070e12f82af107506ce0e687ee8323037c1fe40c5856a21fc0c3841508c60d8a021c01107c2101c02180c50321026e04d87e3013906a6002802a80e705ac1468072829f06a40a785c0835304c409985e2834f0a4402841a5826620820b8c1cd104603bc0d9838881f30ae41424097859a025a02ac17100aa004400a80f907060c7c0d284270b1d069641181cd00ea1fba07cc055001600440b88007002a03e42c485cb00b6069c2e381a50b91015600b801102e2063402d85b500aa164449785b282e3005c008800b02e216cc2d78009006216441c1892f0b720ba42da419d806206720d3c593006209a20d2c2b1007503560ef822901a9067e0cf844d044e04aa0b8c00b039a0e240f680ba82230cec0b840f5851611e2052c31b014903ce1728050812f025c05840f185660a2c13d404180820462077c02702210376144888e81b704cc1be40d988760db412a88a9048d02de10580b6819706544b2845e818323dc05b408b84c604dc1a588ce8083022c02040a9800611cc12582c9057e0b9403740a587660cf41b3409583fa08740b0408784360302040c1f9007901b6108820d03f601b424a82d70992133c16984cb048a0b6426883bf03fe081c2638213095a080c17882c301e60b6c108820d03f601b424a82cd099a0b5c26482d909a2084c25684cf05e20b0c0798207098e07fc11682ff0602135425b839d071a0e4c1db84d3098a0d740ee8323042e0b8c1ba8471034e109426180db012a03ba036c1fb041a084410984ad040e131c0ff822d01020c1405284c9059e0b2416a84cb099a134403680dd05fe06a420084d507ba0e34054839309a6021c26281dd01de085c06c40a5845a07fc109820d0422081c26381fb010212b410184cf05e2029407780db07fe0f6c1fb80f509a203c426682c7019503c6106821105fe0c0426a84b7071a03c426984c503ba0b8a07ac1ff0426084410684ad099e0bc410381fb045a131c05280ef01b60ffc1fb820305a2032e16e84ca814b08b40ff8213041a084410384c703f6020418282c3061212b40798087014a133417f84d5073a0e341c983b709a613141ae81dd042e032c26882d106ca132c07a84c300da0bbc0d280c901b1032e0d4832306e9029616382cb0996134403688a701b902062568203099e0bc416180f3010213441df8307080a036c06480cb01da12da040c0a5095a133c17882c305aa0b4426484cb0102)))) (q (q (ReplayFast.packedGroup 6 0x2b600a823c813702b404d423d85161f74476421d80ca0d1c4b68895043a09ec04a423b8e5200543064043826e098c021422b87061e72113c71b07061cea111c65f070619f2108c9270c46004c39242018e4e00442db40c387de030a0fdc3830cb5076e394800f0bad070e0e18017002216ba0e1c717001e17120ddc2a9002e08420c6c3830c1902461598090815f0f64057418590f61dca0c1c3830eb105a600a8222829f015c11e40d5845e035208fc33b044900e6148803882330c5c43d4117831a06ea004c0ff001103ae00881c280d319441c1865880370e0c3ba4009801201a446a801b001e005c009812303050026174801b00d2005c009800f0012045c10184b50352188a004c2ed001102160e38048801301a400780170016021400d82e90076017c3e4800901d603f42d040eb80161f240078017122a10641fc80eb0b9e1f6c2ea80bd02d21f2a075c05f04c901a600d806911aa0ba4075805f068a1e9410185dd029e048c3cc40eb81d60b6403488d50232006c46a80eb010a017c10182d9022a047c43c40eb80d2235400d805f040603ac1a48233044e07ac3ca40858036021400b8013001e048c098c619096a1712042c069030a021446a801b05d21dec3c4805f0ffa172c09882d9058a09543c8418580d223541748789046609220c1c1830c490216042806911aa1e0a0c1c4b50ba501a600d805f00d10316213817b0189043624b810d047505a60f78350829f0a6c228412184b6125a00dc2e900360bb401d411f9026053a08cc8130d7501a61a2894e8083097c00783ec8037010400d82e900d2005c08c87db0246048208cc1230cd501a600d82e911aa01a41ea84190232048c08f4119817208cc12183d50832198c08c89150cfd01a646a8068823f047c31b4121902619ba08fc65b122a19b208cc637046618ea020c0410036005c091866880d318e433c89370cbd010600d82e9024619cc3348233017219d200dc2e90036010400b800f00d224bc08bc1230ba101a6020801b00d101c600780170b9d01a600b800f0246173a028c43b08e9010600d82e9078610f4034807100a208041628413022e04c443c83c9078610f402081230d45045e3f982c50826177448a85a480a30b1420983c9078610f4174812300a204c402088790fe61a8a028c2e90fe622c4028407180d2006c46a806b058a104c2ec89150b4501a600d82e900d20b1420983c9078610f40918071008203363f9877880e31fcc2e4406b82620912034c8d500d1014648c85de803701ac038801b05ce033400b88d502320ac4028846504ce0932028c2b101e20ac417386a50266092c08b80510d4e060408dc33d07660c6c0fd80a4823301ac06688d5002e048c35080e903a6047c3ca40f181d2074c1f940cd80e21fcc035807111aa15bc07882c50826046448a80cc8233033c35040f184660b14209834501e2046448a80ea82331ab416b85f481e308cc1e1844701e20b4435888770d5d03ae05c87aa819b204c3d640af888e231a038c06b05d202bc00b801311aa033407481d3023e1e64038862c819b1a8c03885f6815f0ba403582c5082623540578919019a0c6c08c813305a21ad2057c2c508260ba405740cd8d6e24543da40af8d5624543d2406b80d624bc17480af002e048c3bc40af85d201ac16280af12320b6a057c699123e22c43c6406b80d6021600b81230eed01ae04280698f0604cc2b68569068a03241cd82c507aa01a44a787d1082610343c380591116046c081861b030206140c181db02ce05a4115815f08fa07bc0758269019a0ebc03583b3014a02bc2474085810a0ba43c0812105bf1ddc16ec2330f090b6e3c4878d0266095216bc059129d0b4e0b5828f08610b460e98934854b005415242cf802a23e2165c8310cc10aae00b80130c310aa632380150bd50a9612e88fb12490a7612f80d8853710ec11f411f823e2452139c25f01b208fa020c0170262240c12f804084ab0c6c08c424981721e3a113c6290f560b442ec41ad851e06b2034c78312861972012c29b004a01a44484207844e0daa0d6c01302d606b2101c02d10f9034e02f819b119903161d28206807700ec02582cb01a60c6c16682a504aa080c0cc82ab019e09ca01dc0d30096080c01d8255018a0a7418f8248853b0c6c18f86d30db20974157826b01ea0a1c14485fb06b61b5a11cc0590701031612a80d30096080c01d831b053a031411c426581fa0022062c31b0246099406286f0853b0a740cc801701721c1c144891c853b02e415486f884cb048c05c86ee84ab034c025820304aa048c376425580760c6c38186f7055e005c41e403b853a1b24362831b0d960abc01d424982461b4211cc1230dd1080e18b804b8406012c10bc34109f5012e101823904aa012c213821701a609cc124801f04b6094414382cb111e0b4a10bc0d30dbe1f6c373404b806206740aa819300be085c46c890f009620b212ac239084e09920bcc25b050e0eea038c2e700e2099c0bc418f80621fc20aec255089502fe19d80310326017c424847f040a057405f41438062063c0a1423985ae08e4155426b855e23fa11cc2d7047106c613581b0847321ec06982cf04720a9216cc2af10790b5e4ac820285ab22f40c9805f02aa06dc4b3800881970d0406542a780b220da101c203084e1b6c1c186ce83db) (q (ReplayFast.packedGroup 6 0x240c2f34111868a021c427840301c21fcc053c0a70bbd03863f9879a81972464006407b8bca097c3cf400d92b20034062407780b2021a039c31d08910036070865d12b208b43c0800d00c6023c2e3800f00e6186c40e807b01fa0b7a039c08f0b8e003c00083e500e61e142b78787009a059c03b8110801b038411687810cba256400680590472171c0078136801b0384116878112b2197430d8013029e065400685c7005e032a006c137001a001c156845f072623220a7c7810ade1e1a09bc56f101a1e1c1568341032a0cfc464822102c904463c1831910f503864ac80e107c502160108835113a021404140e192b208b40708147070600bc40e81110c55032e105827f01950446009804f02461e5a070c38301c225642ed800f0786111c088862b103a01ec3d8886901fa1e5a088c00f00020f94039813681c308b44ac8146810f0d040ca896908be0134043816480f7008402c833b022205ec210814f01c201ea0c7c19510b504de05a87b0814f005c3da8263026e207431780a7082104fe00b80130c41047e14582890c1103b63c4878d0f161de449d85c88187098c09b82d2813b0bb4174803a80bb0e0c3594029834200a409f809d00ba030c02f811f05660b643c940c3805200c402f81f10406186430f88610586162202ec029013a04fc02e831f0186017c08f82030361030e033886102aa04b4259840d081e1114123886b0efd02760148031013a07c4076409d8052030c04e805f027e017418f816b040620cc0aa87790b9204b4147825f086104fe018805f109d03b614c861c81870c7c05f409d85321e2a04cc27f0e3d00a618f842703420e0c02e8029096a033c059831f00620a6404c809d0326212410581cf05aa039c0e440b3802e004c313409d863e17e435f86a9051609ac35e887b0241026602e831f0f7618c43ce8193023e055410587b9025a06b43db4029863e00a4156819300be050c04e4029805200c4136883c8053026413a8031005102661c1813f0532017418f80310bc2047c0aa87b9025a02643ce825f103a03b204cc31f02aa04b442481cf032606740c78631016612cc04c840901ce030a09fc31f106604fa02ec1a100c100a6014805d109d06c63c985cd01d61df20d3c25f03c906363ed87a2828f0e0c3d4412792aa246a025c31f009503b631882d30f7102ce02f81930062236405980ed1099028e451844a8133017401880a3013202cc0934143833a00c40a18147031200f20a1c319028504d61c187b282570e0c3cb4121829206c424b409d833a00c40ea812b053e243c0db809c803300bc00c40f180c203661c18732818b1ccc1c1871880c3018439080c505da1b2c06c87390242002c09a8727040200543e4860b0c9a08e4158871301e21a4209ac02b02430184090864d01b21fcc39c412180c2036439c81210e4e0f0c119843d0e820464474873c8243017c0308721018a0d143fe85b7058a104c090871310621cf442381d30d21048614880c481b30ba4062c27b00c31f6c03081a7018a004400582ed05d2086c38d803b0e2216d43e4823d0502090434740c580c2069c174871b01b21c44062864b050220ec49c825b04ba04b424b8734818b0ba406c8711068a090c02f8121096a16d412f818d0642054c13880c5026a0c8439b837304de13040c0829b06f50636174834510621cd2090c60712aa10f4347887911d2095c09681210e69036617482911232192a030c7db034e036410d818d00c2253438d418d834e036410d818d07061cec3278715056a1a4c17582410d99086e0058055005e0a9c4178926831b069c06c80110016090c3e4826681b30b6410d826901b219140d381d704ba0632134c0d90436191438d8347034e09a414281d704be08e42d7426984361c6c1a380d9034e1c7c32282b50c020a3c43888310e39086e1c180d91232193a0c6c1190e39036616c80d90e360d1c134828481b3036411382e5043503660d3826900be089c1c183471062036439f84b5054a063207cc29501f109a614c8226834f069c134802b05d21f6c392426984d2069c015c00b0055069e0d3812305d20b6439241a784d200e416c822680730d1c01c40d98e861c5434985b90e7e074c06c40a980ca213c05481a68567002c44b81c2835f0d1c0bd82a108fe06bc41242a985120e8a14dc16f02c10a661a3822485230d1411240d986e60362142c83100c108b61a384fa835706ac0bf8893046207f206cc26101b10036006880c83470d1c032822d046e068c1024281855e0ad4325427b8e8a0e0c390418d831a1802136c00b0f8e045a134c9110e2d099e2dc838303850996482864484ab0d0c27d406f853206a4172806e80c301844a8871a834f069c404424d856e03ca037c06f115d075e15a883a80c3018438d40d984da211a030c2eb0e36018438c4039807203ca030c70d0e3a1c8436080610c8a036438b825d049a1a3206cc2b50e3a061c14085af003e036438f81978532094206cc187056a0dcc42240618e421c7412a871704ca180425a81c30b5e04d412e8061068e036420c84571262065c1b081d684cb01841a382a484ab018407e884e84370ce4030827904360a12126c2b51029075e45d824d06e6075a126c871050e092607c80f2829705f4011814b116909161c187b6847b258432541e5802a07920cfc373033d) (ReplayFast.packedGroup 6 0x75c32c808b014102de05b80b901761d8405b80bf02461d5a05fc7710512005c1a28477106209743b640bb816e02e43ed81230ea6005c3af82891252194c02f88d50eba250410185bc816f006c05b8123051a0abc1c18759002e0464479876e816f048c0c1828d002e0e0c3b9828904d61dbc16087c50f8502d6418876e815702e43b1409788fe0a8443a8825035e02ac04b40a18406170a04ac42908121f14228408381be00840ee80bc801b009c006401d82ee007444a8065067221ec17482eb012a08dc11a82090752072c1c3832b02ad008e19b83a50142008c0be80b506ae071404140b5874a052c1ef40b38ce21a1c342859d055e0aa2054c22f008d029e0bb81e105ce25bc40b40a390ee1e3204ec34701ed00760b6801d12da22540a681df022502663df88770f79023e1c185da804f009c043c17310be236c03bc1cd071501d62368786808f0d04087831b076a01dc4328366804f0454173802705da208c07781cd010e06cc0b880bb041e039403a80470ff5021e41180ef039a04241c4839f06560c4a039c0730fcd0216052811b12410046008829c810706e40ab4077821e0dba039c7ff10fd016e059823a80ab02fc00140538042020a014c0290005006607f8002800b0064002801904c900160028648805f07cc0a840198246006401782e90e660e0c0178003068e09d4142402f80321c8c001870f0e5600bc1a280430e5e0a242368731033e20c43964043817200be00c80c480572544030401988da0182006c87700c1000e00180190056003402a801504721802006c003003200bc38d802b0c8a003403080430e3a09fc38f80530069010e03080dd013100ae00180190c8a003438b802f0e360ac401587f30e350066001804300322412026c43d11d1010e0178019001a000c4978226805f0034001807300c100660068003000b204c030400380320014001802f024620740dd4019800a005c001800d0032048c155808f00b624bc3bc4019800a000c0068019024624bc017881d042100ae005825102f2093a00cc005000609540918019070602ca002c02b0086000c002865b045a197c3f488ed047217b2021c31f10f600140158959045a241c1c1867d04661a12020c16b02d100ae05a8041000a00ac00680430fe61e2a021c77d00ca0d1c1e1891b08061e3a015c00500820034001802f045a01341ea83c3081a10f42238043006a0d743f3802b0f110136066800c808700bc02180350f1a25a411c812d09661872021c77905620ef411c8618808301040218383001a2564114883c8083010c0208003001a0e0c1e1843d04aa01cc18f802f0f8204843f387bc808701041c18003001a08b44ac802f0786000421e8447006a010c1a08969080604b41a587b680870c7c01787bb02421f9c3db40418706001402089590f4101060068003000a08b41ea840d070600bc020834112d2065411c812d028a05240a08103096604ec01e81670c4e07d40af40418786111c1c1802f009a010440e8042809b24643cd404392b2189a020c2b1077900ae18c8120800b033c001c041000600140e18213010a0ee2002c041002e000c01582ed000900ae01580418006003402080430b2601dc04e808710ba196c176827f0cc61154219840f00c60cfc02688db02ce1fe422581c1037e1982043c003013a018c07e8086813b01dc02080430cca1f6c00640778082010c32f82eb0005010e05a800d0fe6010a029c43f085607b2021c0410006010c03985c900e6018c1a0804d0806059c05187888087048c020800d00060bb402982eb0ef223740218457009603b2029c2eb0b910106020800305da00341c1859d063e21ec02581050d05010600687f3000600341c1804080970e641c2818911b5010e12f843b04a5010602182ed05d61e7402085e080870bac07e81a905da0e0c04389190f75000e00180430246070a021c003001a010c2c9822d0cbe012c07e81a9010e0b64332404b90ba196c23b80eb05120a2c3328663115a17b2021c003001a08b402187f3009500de2238036809717240208778808706a407e80870786246422380370f19009618880248007000c0078017001a08b403b85d10fb611b42ea40058706076a001c04b000a000c003800d00a6048c05380bd05f60bbc1a280b908060274054823300021664021867e815302a42cb40a78246029a054c67b011619e2053c7db016d014e025800d068e02a4174840300a5027633785950cda01340b3815c80a70e0c338859d0d060c7c46f808b0d09012e00280070196014c0258347013a029c166405380ee032c0028003000e00341e883e701c202f406b82fb00a6034417781ef068a05940b18403032a059c2d3815d0d7503861e18003000e0d1c1e883e7017a100c06b805301a2063c353891b0d75029e18e8195067e224c0fe822f04622344092840302b101de07e8005801a001400b800f01c2029c08b80770ba90386070800f002620743ed858c81c3002c417400587060034116800501c219f43ed82170d0d0386002822d001a207405380e1016e0444000842b102619bc0d385f08223204c2cd40e185b202de2cb80410cd50016116800d078610f40028919014e085c2f487bb057e0632053c1a9109d001600683c301960444002805903520b9c1a2843d0172100c05b81e308be038405382470562))) (q (ReplayFast.packedGroup 6 0x8e3db80370049008607483c3004200dc04887b280431ea448f87ba803f000c00483830f6620c43df801d8006083402640199062179200ac38310621eba008c7870cba25343c18003030e009c00282e9022a122c0b382eb0439001e13c802d0135000e00181750006005407d8011000e0054001822f008e021a008c003010e000c0b987fb00c60b9c07281b2800700540188011103a000a008c015014200a400880190e55000e00a800300be00c442780a100520064302809f0e450056091801d0ea6007c30880150022013c011401f803a007c0ba870e803f00743a48753002e007c3af83830155007e0088023003a08cc3a9401d88da007400887db00450076064801d02ea185200ec0110046048c3ab828b002a24ac03484bf11ea1702008c951045a0074174801f006a00441c180b7010e0312008c02100ca007c091822d05d200d400e83470706183c3a787490e8e16ec3a8828f002220c4230888d0e99008603282e9045a080c1758951043a0194174801d045a080c4a881a311b6007c17580770355007e1168065013a0084101801f0009008640e822d006600841a382488043012c01080790179012e017881d00ca0ba41a38161009622fc060404b812602c413e401d803a21dc00c401d803a08b400280c501a60aec05c87ca803b08b400e4035806a021c38a403582461d643b1804b0046005c0298617006a1fcc034405382461d640258023002e013a025c1230eb2012c3b1401f849a007a025c04b00a61c5201ac4b5006a170a029c763068e03dc30b8831059e1dba01ac03501d61dd201ac27506821d8c01a80530c2d00d607b8715006a0062029c0230516249405a4035802e008c1e18433006a12d40cd85c308fe097c22a8772806b0f0c223831b004601a401a81848097012c1a380b48097005c47c4049868e09ca023c10b068a0202000c001016500c60188002808b0464025403d83360da2017c2eb02ea020c0018021105605d404180df00a602f402b804500fa07fc14380c7113a079c0248497024602940bd82ed0382059c036816f000a00bc01e821503ee0354023821901ce029c03388d700de102420687c5088a096413b878080df1fe4080877a80cf048c03380cb019a24bc037866f10321a02037c383055e01bc34180bf00fd033606780cd0cd6206433c40cf8f6a20643cd40cd830e0e5c15a824b0962135c0e8812f03d1032e1f180cb0d561e9c0c3811c81970fa409a40a7804601a44978292814b015c0c88045106d008e3a58023019a1c42011c0a50c26033c01140a5814a048c3aa40a580ce090c0658711019e0e0c3b580a70149033e3a58383128e20c2065c74b01960062066c46d0031032e409893c80471d2c3ad876503d61d54474825d086a0e0c1e3876b10261da401187670572212a064c019018b018438740bf86e602ce05f8684807311b4059400188da000406580bf0fb60a5a000c0c9069202fc0628003000a01a4066803902d600042038103025a04cc10e810d121103360628123000a02fc00b81fb00dd00e6062800300d2001403280390bda1fdc1a3865b100e0b2a01cc0c5000601a400280bf00720d1c1c186711062201c34140cb817e088a062c0bf010d01a603480bf92b202ec17486550ca61f6c40986568177009c00480048173056c4048353040d02de3a7816b0c1d02963ad86130ece0a8c3b2408181c607d404040a18342000a044c089011700240138061000a034c0cd808b014a046c04283771015022e004800c811302e40048027000a017c00480270e5e0e6c09180410512001400d82030e5a25042d9407f826622ea037c1230ce101560048017001e048c2eb4041804e1c8c0048796804b009c39680090f5d006e46a804a803303fc00d80290032064c18f822502aa01541a3812d004a01d43c287810082186c0ec84b30f06103410587d30b8d009600c8225068e03fc18f842700aa00a4020806f00fe00941c187b080ff109c09a406f81fe0c7c02a8849084e064c018831f02860e444878385046e236a012c155025a109c0a4802507061ebc0ec862a80830064018881c804b109c0a3401b80361d443a4801f0e9600942dd800f05b10096067801b0ea21d2400f874b055e1d1c01285bb04be240c1d180f508720a1c144860f08c61d3c0bd847f067606041b1837106b1009600d8747002e006c00f874b0ea21d2401281190e9a09ac12e8287051607e4307807f0ca1009600d8751003e1d2c3a4874f051209ac3a68017020e05ac494860f096a194200fc01b0e921d440328041003e16ec00780250e9e22bc156808912021d32012c34701fe20cc41880250e9a04f4307826110960f2c259401f8082006c3a8801f00de065c3a7406f803e0d1c4198831004a1d34307801302d6087c128404180361d243a38041012e183c1a380650232049c3a64041868e20c400d87470e9e1d443a683730e920974020860f002e0d1c07f81d70ca203e403783790b7609c40a9813d098101be0328202803701bc00d80b705d21da200dc01b00df01bc05c806f016e0284091834510621d543b3875b0eca097400b81d70caa017c101808b0b7d0286174806f851a02dc49e80a10232028403780a1012e019419d83830eb21dbc093861681430a3405b80a1007224f2050c0b7030624f41a38065002e0e0c3b980b504ba) (q (ReplayFast.packedGroup 5 0x19840cc8664801b048c0018005000e00343bb800f0f0604cc03a80af10fd0046003800b0465003e005800702320b72006c92f000d002e0918005002e002c001800704ea00341c180550f920092006c00d000a004c0078017000e04c4497865a801b001400b800300820e0c3bb4005800a000c013800d02461c5a006c005001a000c013808b0706048c39440058006009c002800d00c20d0402f819b040a034c003820300220064045801f02fe047c0da803d055a0e8c485401f8006009c02140198486000c013800500be080c0088117001a23d42d740118006009c002800d00c2066c23f802f0006009c00280610f960d0402f819b040a034c04581fd106202a2006c003004e001c38c808901b1001e001802700220034015800d068e11ac006834701e620c409182e505d600640088003004e001c0058017038621b43bd877f0cb604cc125400780ca0d1c0018007047e04e4429400780ca0d1c001801f0266201c2e2877f000e092c32d401f8dc61e4434d85cb123e001c3304019801a0e0c00f801900ca0d1c00182e90022009c09188310ce21e7c099894f00b6093412587a2803f003403282030006048c00c834705d200441c185d7106208fc028879e803300344a88003001a0ba41a380650022005c0248807070600641018831003e2464341400d8006003400480450022003401080230052000c00482448053000c026840f07b2036c0de88808047003401080030012048c115402180421e2c001800d001200440918779004601143c4402382660d2c21a88e88043003409180210ef2005c001833b002220c4051878902660074039805f0cbd00860918003001a002408c83830f3a0b1c3db400d80220084006800280430044001802700c2000c013800501a60d040cd871b070620c4042873a802300443c08003004e1cac00481468023000c08a89510246004404b8023027e00840018065068e04644ae402185d6000c1748065024604540088097004604fc01083830bb6080c10e81670051008e00182e9004e008a008c00305d2009c008802381e21c62008c003024601941a382e9022a004401181a305d603040b38029002e04aa014c34700060ba402e81d310060052011c06505d2080c0918071011e008603580028023048c03287850eee004410185c70046186c061802080470d1c07c80f28023048c3bb8017002100861a388310f05000625a8025096a000c0138005002e02ec017803b000218f435987f30d71000625a8003004e001400b80bb00b2008433b8667000223144204021802e000c1e182c5100200841a0894f10ce008a012c00301760104338892f0f39) (ReplayFast.packedGroup 4 0xe002c497800d000218d40028001000600241c1863c801b11b4002800d0002000c004828300161f6c003400d80be002c0008003000a001c013800d0246080c0e1869f0d2a167c157819904be062c34d81190d390036069816700be002c00080050006048c1018695012a167a005c00b0002000c002800900b9002e34b8001800600140048045001e0004006805f0016080c008878311ea172a008c00d00be080c007800102460014003812900221f7c00588f90f090046003800f0246003402f8203000204a4056800b000a0cec189801d0c3600fc23f81c70119003e00081230eee003402f8005001e1dec10181050b89003e00081230eee002c00382f505b21dfa000c1230016000c00280090706074c000800f0592006c3cf400f8016000c002800906760464189879f057a00fa000c0110002000c0028009008900060018007013e074c1c18123001e000c0028009000e09d401486330f7a000423f809900f606041578842801f000c0e9800b000a00243d787b1034a0cec18981c1007d0036091800b000600140048007001a0e0c0e9800f07a621e41e18133006e00541a087b2801f0e0c00180050012001c13a86710cee027c01485f30d06000408c8038801b0034091865b001e0044331400f8cba0014003811910ee)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h74 h85 h89 h105 h114 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u105 (R u74 (R u65 Z441 65) 74) 105)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u106 := (R u122 (R u105 (R u74 Z2172 74) 105) 122)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u107 := (R (R (R u105 (R (R Z2133 u73 73) u97 97) 105) u106 106) u121 121)
  have u109 := (R (R (R u105 (R (R Z2134 u73 73) u97 97) 105) u106 106) u121 121)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u123 (R u107 (R u105 Z2218 105) 107) 123)
  have u111 := (R u123 (R u107 (R u105 Z2227 105) 107) 123)
  have u99 := (R u123 (R u107 (R u105 Z2229 105) 107) 123)
  have u75 := (R u123 (R u107 (R u105 Z2231 105) 107) 123)
  have u45 := (R u109 Z2295 109)
  have good : Claims4 f s14427 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u32 Z1535 32),Z3455,(R Z6948 u89 89)⟩,⟨Z297,(R u109 Z1899 109),Z4739,Z7159⟩,⟨(R (R Z905 u17 17) u50 50),(R u48 Z2410 48),Z6062,Z7467⟩,⟨Z1148,Z2892,Z6610,(R (R Z7697 u89 89) u99 99)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u96 Z1602 96),Z3614,(R Z6992 u99 99)⟩,⟨Z351,Z1960,Z4992,(R (R Z7353 u75 75) u99 99)⟩,⟨Z968,Z2628,Z6146,(R Z7518 u89 89)⟩,⟨Z1193,(R u109 Z3147 109),(R Z6769 u75 75),Z7762⟩⟩,⟨⟨(R Z164 u3 3),(R u96 Z1658 96),Z3663,(R Z7073 u99 99)⟩,⟨(R (R (R Z536 u3 3) u9 9) u43 43),(R (R Z2028 u99 99) u111 111),Z5378,(R Z7400 u89 89)⟩,⟨Z1021,(R u113 (R u85 Z2720 85) 113),Z6310,Z7557⟩,⟨Z1307,(R u112 (R u96 Z3300 96) 112),Z6814,Z7845⟩⟩,⟨⟨(R u65 Z233 65),Z1828,Z3816,(R Z7122 u89 89)⟩,⟨(R u74 Z714 74),(R u48 Z2254 48),Z5974,(R Z7436 u89 89)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z2797,Z6426,(R Z7601 u99 99)⟩,⟨(R u96 Z1444 96),Z3351,Z6862,(R u96 Z1444 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u96 Z1556 96),Z3489,Z6954⟩,⟨Z308,Z1930,Z4772,(R Z7299 u75 75)⟩,⟨Z920,(R u112 Z2478 112),Z6078,Z7482⟩,⟨(R u85 Z1175 85),(R u122 (R (R (R Z2996 u106 106) u114 114) u121 121) 122),(R Z6720 u89 89),(R Z7706 u89 89)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u96 Z1606 96),Z3620,(R Z7003 u99 99)⟩,⟨Z377,Z1972,Z5064,(R Z7361 u75 75)⟩,⟨(R Z986 u81 81),(R (R Z2652 u50 50) u51 51),(R Z6242 u75 75),Z7530⟩,⟨(R u32 Z1221 32),(R u122 Z3202 122),Z6783,(R Z7775 u99 99)⟩⟩,⟨⟨Z176,(R (R (R Z1759 u97 97) u106 106) u114 114),Z3708,(R Z7086 u99 99)⟩,⟨Z618,(R u112 Z2061 112),Z5433,Z7405⟩,⟨Z1025,Z2734,Z6334,(R (R Z7579 u89 89) u99 99)⟩,⟨(R u74 Z1350 74),Z3317,(R Z6831 u89 89),(R u74 Z1350 74)⟩⟩,⟨⟨Z258,Z1860,Z3825,(R Z7128 u99 99)⟩,⟨Z735,(R u109 (R u105 Z2338 105) 109),(R Z5994 u99 99),(R Z7444 u99 99)⟩,⟨Z1112,Z2836,(R (R Z6497 u89 89) u99 99),Z7608⟩,⟨(R u96 Z1456 96),Z3384,Z6880,(R u96 Z1456 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1560 96),Z3498,(R Z6962 u99 99)⟩,⟨(R (R Z326 u3 3) u5 5),Z1951,Z4787,(R Z7316 u75 75)⟩,⟨(R (R Z933 u81 81) u114 114),(R u113 Z2511 113),(R Z6106 u75 75),Z7493⟩,⟨(R u85 Z1185 85),(R u123 (R u107 Z3035 107) 123),Z6734,(R Z7719 u89 89)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1645 96),Z3639,Z7015⟩,⟨Z404,Z1990,Z5107,(R (R Z7366 u75 75) u99 99)⟩,⟨Z992,(R Z2677 u114 114),(R Z6262 u75 75),(R Z7535 u99 99)⟩,⟨(R u96 Z1236 96),(R Z3236 u59 59),Z6796,(R Z7790 u99 99)⟩⟩,⟨⟨Z192,(R (R (R Z1763 u97 97) u106 106) u114 114),Z3764,(R Z7096 u89 89)⟩,⟨(R (R (R Z643 u5 5) u9 9) u45 45),(R u112 Z2070 112),Z5439,Z7413⟩,⟨Z1037,(R (R Z2759 u50 50) u53 53),(R Z6366 u99 99),(R Z7584 u89 89)⟩,⟨Z1362,Z3323,Z6840,Z1362⟩⟩,⟨⟨Z267,(R (R Z1868 u99 99) u108 108),Z3859,Z7136⟩,⟨(R (R Z775 u75 75) u111 111),(R u48 Z2361 48),Z6014,Z7449⟩,⟨(R u85 Z1125 85),Z2840,(R Z6510 u89 89),Z7623⟩,⟨Z1485,Z3427,Z6897,Z1485⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u32 Z1576 32),Z3505,(R Z6982 u89 89)⟩,⟨Z347,Z1956,Z4911,(R (R Z7345 u75 75) u89 89)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u113 Z2605 113),(R Z6126 u89 89),(R (R Z7513 u89 89) u99 99)⟩,⟨(R u85 Z1189 85),(R u123 (R u122 Z3080 122) 123),Z6743,Z7742⟩⟩,⟨⟨Z153,(R u96 Z1650 96),Z3645,(R Z7060 u75 75)⟩,⟨(R (R u74 (R Z508 u73 73) 74) u106 106),Z2007,Z5213,(R Z7376 u75 75)⟩,⟨Z1016,(R u113 Z2713 113),(R Z6278 u75 75),Z7542⟩,⟨(R u96 Z1245 96),(R u48 (R u32 Z3274 32) 48),Z6805,Z7811⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),(R (R (R (R Z1791 u3 3) u33 33) u43 43) u51 51),Z3800,Z7106⟩,⟨(R Z692 u10 10),(R u112 Z2076 112),Z5954,Z7419⟩,⟨Z1041,(R Z2783 u114 114),(R Z6406 u89 89),Z7596⟩,⟨(R (R Z1407 u75 75) u89 89),Z3328,(R Z6850 u99 99),(R (R Z1407 u75 75) u89 89)⟩⟩,⟨⟨Z293,(R (R (R Z1893 u5 5) u33 33) u45 45),Z3868,Z7146⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 (R u109 Z2377 109) 112),Z6046,(R Z7456 u99 99)⟩,⟨(R u85 Z1129 85),Z2887,Z6546,(R Z7689 u89 89)⟩,⟨(R u85 Z1507 85),Z3447,(R Z6931 u75 75),(R u85 Z1507 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1546 96),Z3456,Z6949⟩,⟨Z298,(R u109 Z1906 109),Z4751,Z7162⟩,⟨(R (R Z906 u17 17) u50 50),(R u48 Z2457 48),Z6063,Z7475⟩,⟨Z1154,(R u57 (R u49 Z2911 49) 57),Z6626,(R (R Z7699 u89 89) u99 99)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1603 96),Z3615,Z6993⟩,⟨Z352,Z1963,Z5058,(R Z7354 u75 75)⟩,⟨Z981,Z2645,Z6150,(R Z7522 u99 99)⟩,⟨Z1199,Z3158,(R (R Z6770 u75 75) u99 99),Z7765⟩⟩,⟨⟨(R Z165 u3 3),Z1712,Z3665,Z7081⟩,⟨(R (R (R Z538 u3 3) u9 9) u43 43),Z2030,Z5418,Z7401⟩,⟨Z1022,(R u113 Z2724 113),(R Z6314 u99 99),Z7560⟩,⟨(R u74 Z1347 74),(R u112 (R u96 Z3306 96) 112),Z6817,(R u74 Z1347 74)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z1834,Z3821,(R Z7123 u89 89)⟩,⟨(R u74 Z715 74),(R u48 Z2259 48),Z5978,(R Z7438 u89 89)⟩,⟨(R u85 (R Z1093 u81 81) 85),(R (R Z2810 u51 51) u53 53),Z6430,(R Z7604 u99 99)⟩,⟨(R u96 Z1445 96),Z3352,Z6870,(R u96 Z1445 96)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1557 96),Z3491,Z6955⟩,⟨Z310,Z1931,Z4774,(R Z7303 u75 75)⟩,⟨Z923,(R u112 Z2480 112),Z6082,Z7485⟩,⟨(R u85 Z1177 85),(R u122 (R (R (R Z2997 u106 106) u114 114) u121 121) 122),Z6721,(R Z7707 u89 89)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1642 32),Z3632,(R Z7008 u99 99)⟩,⟨Z380,Z1976,Z5078,(R (R Z7362 u75 75) u99 99)⟩,⟨(R Z988 u81 81),Z2663,(R (R Z6250 u75 75) u89 89),(R Z7531 u99 99)⟩,⟨(R u96 Z1229 96),(R u122 Z3203 122),(R Z6784 u99 99),(R Z7782 u99 99)⟩⟩,⟨⟨Z179,(R (R Z1760 u97 97) u106 106),Z3710,Z7087⟩,⟨Z621,(R u112 Z2064 112),Z5434,Z7407⟩,⟨Z1027,Z2750,Z6346,(R Z7580 u89 89)⟩,⟨(R u122 Z1351 122),Z3319,(R Z6833 u89 89),(R u122 Z1351 122)⟩⟩,⟨⟨Z261,Z1863,Z3829,Z7129⟩,⟨(R Z771 u75 75),(R u109 (R u105 Z2339 105) 109),Z5998,Z7445⟩,⟨Z1114,Z2837,(R (R Z6498 u89 89) u99 99),Z7611⟩,⟨(R u96 Z1457 96),Z3385,Z6887,(R u96 Z1457 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1561 96),Z3500,Z6963⟩,⟨Z332,Z1953,Z4789,(R Z7319 u75 75)⟩,⟨(R (R Z934 u81 81) u114 114),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z6110,Z7497⟩,⟨(R u85 Z1186 85),(R u123 (R u107 Z3044 107) 123),(R Z6737 u89 89),(R Z7723 u89 89)⟩⟩,⟨⟨(R (R Z139 u75 75) u99 99),(R u96 Z1646 96),Z3641,Z7026⟩,⟨Z405,Z1993,Z5128,(R (R Z7369 u75 75) u99 99)⟩,⟨Z993,(R Z2678 u114 114),(R Z6270 u75 75),(R Z7538 u99 99)⟩,⟨(R u96 Z1238 96),(R u123 Z3248 123),(R Z6797 u99 99),(R Z7793 u99 99)⟩⟩,⟨⟨Z193,(R (R (R Z1787 u3 3) u33 33) u43 43),Z3793,(R Z7098 u99 99)⟩,⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R u112 Z2071 112),Z5440,(R Z7414 u99 99)⟩,⟨Z1038,Z2776,Z6370,(R Z7588 u99 99)⟩,⟨Z1374,Z3325,Z6842,Z1374⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1869 u99 99) u108 108),Z3860,(R Z7137 u99 99)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2363 48),Z6030,Z7452⟩,⟨(R u85 Z1126 85),Z2841,(R Z6514 u89 89),Z7626⟩,⟨(R u85 Z1500 85),Z3430,Z6900,(R u85 Z1500 85)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u96 Z1599 96),Z3506,(R (R Z6983 u89 89) u99 99)⟩,⟨Z348,Z1957,Z4928,(R (R Z7347 u75 75) u89 89)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u123 (R u113 Z2612 113) 123),Z6130,(R Z7514 u89 89)⟩,⟨(R u85 Z1190 85),Z3105,Z6744,Z7744⟩⟩,⟨⟨Z155,(R u96 Z1652 96),Z3649,(R Z7063 u75 75)⟩,⟨(R (R u74 (R Z509 u73 73) 74) u106 106),Z2019,Z5249,(R Z7384 u75 75)⟩,⟨Z1017,(R u113 (R u85 Z2714 85) 113),(R Z6290 u75 75),Z7545⟩,⟨(R u96 Z1247 96),(R u48 (R u32 Z3280 32) 48),(R Z6807 u89 89),Z7814⟩⟩,⟨⟨(R u65 Z227 65),Z1818,Z3810,(R Z7118 u89 89)⟩,⟨(R Z694 u10 10),(R (R Z2158 u10 10) u41 41),Z5958,Z7422⟩,⟨(R u85 Z1070 85),(R Z2785 u114 114),Z6410,(R Z7597 u99 99)⟩,⟨(R u32 Z1414 32),Z3333,(R Z6855 u99 99),(R u32 Z1414 32)⟩⟩,⟨⟨Z294,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3875,Z7147⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 (R u109 Z2378 109) 112),Z6048,(R Z7457 u99 99)⟩,⟨(R u85 Z1131 85),Z2888,Z6550,(R Z7691 u89 89)⟩,⟨(R u85 Z1512 85),Z3451,Z6933,(R u85 Z1512 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u96 Z1547 96),Z3458,(R Z6950 u99 99)⟩,⟨Z299,(R Z1920 u97 97),Z4758,Z7166⟩,⟨(R (R Z907 u17 17) u50 50),(R u48 Z2459 48),(R Z6066 u99 99),Z7478⟩,⟨Z1165,(R u122 (R (R (R Z2993 u106 106) u114 114) u121 121) 122),Z6686,(R (R Z7700 u89 89) u99 99)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1604 96),Z3617,Z6995⟩,⟨Z353,Z1968,Z5061,(R Z7356 u75 75)⟩,⟨(R Z984 u81 81),Z2647,Z6166,Z7523⟩,⟨(R u32 Z1209 32),(R u122 Z3189 122),(R Z6771 u75 75),(R Z7770 u99 99)⟩⟩,⟨⟨Z172,Z1723,Z3668,(R Z7084 u89 89)⟩,⟨Z565,(R u48 Z2050 48),Z5431,(R Z7402 u99 99)⟩,⟨Z1023,(R u113 (R u85 Z2725 85) 113),Z6318,Z7563⟩,⟨(R u122 Z1348 122),(R u112 (R u96 Z3309 96) 112),(R Z6829 u89 89),(R u122 Z1348 122)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z1856,Z3823,(R Z7124 u89 89)⟩,⟨Z721,(R u109 (R u105 Z2326 105) 109),(R Z5986 u89 89),(R Z7439 u89 89)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z2822,Z6446,Z7606⟩,⟨(R u96 Z1450 96),Z3372,Z6873,(R u96 Z1450 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1558 96),Z3495,Z6958⟩,⟨(R (R Z322 u3 3) u5 5),Z1934,Z4775,(R (R Z7309 u75 75) u89 89)⟩,⟨(R (R Z931 u81 81) u114 114),(R u112 Z2485 112),Z6086,(R Z7490 u89 89)⟩,⟨(R u85 Z1178 85),(R u123 (R u107 Z3031 107) 123),Z6723,(R Z7708 u89 89)⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1643 96),Z3633,Z7010⟩,⟨Z386,Z1977,Z5089,(R (R Z7364 u75 75) u99 99)⟩,⟨Z989,(R Z2675 u114 114),(R Z6254 u75 75),(R Z7533 u99 99)⟩,⟨(R u96 Z1232 96),Z3208,Z6785,(R Z7783 u99 99)⟩⟩,⟨⟨Z188,(R (R Z1761 u97 97) u114 114),Z3756,Z7091⟩,⟨(R (R Z639 u5 5) u9 9),(R u112 Z2065 112),Z5435,Z7410⟩,⟨Z1029,(R (R Z2755 u50 50) u53 53),Z6350,(R Z7582 u89 89)⟩,⟨(R u122 (R u74 Z1353 74) 122),Z3320,(R Z6834 u89 89),(R u122 (R u74 Z1353 74) 122)⟩⟩,⟨⟨Z262,(R (R Z1865 u99 99) u108 108),Z3830,Z7131⟩,⟨(R (R Z773 u75 75) u111 111),(R u109 (R u105 Z2340 105) 109),Z6006,Z7447⟩,⟨(R u85 Z1122 85),Z2838,(R (R Z6499 u89 89) u99 99),Z7619⟩,⟨(R u96 Z1458 96),Z3395,(R Z6890 u89 89),(R u96 Z1458 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1572,Z3501,Z6967⟩,⟨Z334,Z1954,Z4800,(R (R Z7343 u75 75) u89 89)⟩,⟨Z936,(R u113 Z2602 113),Z6114,Z7500⟩,⟨(R u85 Z1187 85),Z3052,Z6738,(R Z7735 u99 99)⟩⟩,⟨⟨Z141,(R u96 Z1648 96),Z3642,(R (R Z7057 u75 75) u89 89)⟩,⟨(R u74 (R Z506 u73 73) 74),Z1996,Z5198,(R Z7371 u75 75)⟩,⟨Z999,(R u113 Z2708 113),(R Z6272 u75 75),Z7540⟩,⟨(R u96 Z1242 96),(R u123 Z3255 123),Z6798,Z7804⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3794,Z7099⟩,⟨(R Z665 u73 73),(R u112 Z2073 112),Z5442,Z7415⟩,⟨Z1039,Z2780,Z6378,Z7589⟩,⟨(R u123 Z1395 123),Z3326,Z6844,(R u123 Z1395 123)⟩⟩,⟨⟨Z281,Z1871,Z3861,(R Z7140 u99 99)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2364 48),(R Z6038 u75 75),(R Z7453 u99 99)⟩,⟨(R u85 Z1127 85),Z2865,(R Z6534 u99 99),Z7629⟩,⟨(R u85 Z1501 85),Z3445,(R (R Z6923 u75 75) u99 99),(R u85 Z1501 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1600 96),Z3555,(R Z6984 u89 89)⟩,⟨Z349,Z1958,Z4940,(R (R Z7348 u75 75) u89 89)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u113 Z2614 113),(R Z6134 u99 99),(R Z7516 u89 89)⟩,⟨Z1191,(R u109 Z3134 109),Z6747,Z7747⟩⟩,⟨⟨Z158,(R u96 Z1653 96),Z3651,(R Z7067 u75 75)⟩,⟨(R (R u74 (R Z510 u73 73) 74) u106 106),(R (R Z2024 u99 99) u111 111),Z5317,(R Z7387 u75 75)⟩,⟨Z1018,(R u113 Z2718 113),Z6298,Z7553⟩,⟨(R u57 Z1258 57),(R u48 (R u32 Z3283 32) 48),(R Z6809 u99 99),Z7836⟩⟩,⟨⟨(R u65 Z231 65),Z1821,Z3811,(R (R Z7119 u89 89) u99 99)⟩,⟨(R Z697 u10 10),(R (R Z2162 u10 10) u58 58),(R Z5966 u75 75),(R Z7434 u89 89)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z2787,(R Z6414 u99 99),(R Z7599 u99 99)⟩,⟨(R u32 Z1420 32),Z3335,Z6857,(R u32 Z1420 32)⟩⟩,⟨⟨Z295,(R (R (R (R Z1896 u5 5) u33 33) u45 45) u53 53),Z3880,Z7151⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2388 112),Z6050,(R Z7460 u99 99)⟩,⟨Z1140,Z2890,Z6566,(R Z7692 u89 89)⟩,⟨(R Z1515 u89 89),Z3452,Z6936,(R Z1515 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1549 96),Z3488,Z6951⟩,⟨Z300,Z1924,Z4769,Z7169⟩,⟨(R (R Z908 u17 17) u50 50),(R u48 Z2471 48),Z6070,Z7479⟩,⟨Z1167,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z6717,(R (R Z7701 u89 89) u99 99)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u96 Z1605 96),Z3618,Z7000⟩,⟨Z354,Z1971,Z5063,(R Z7358 u75 75)⟩,⟨(R Z985 u81 81),(R (R Z2651 u50 50) u51 51),(R Z6238 u75 75),Z7527⟩,⟨(R u32 Z1210 32),(R u122 Z3190 122),(R Z6775 u75 75),(R Z7772 u99 99)⟩⟩,⟨⟨Z175,(R (R Z1735 u33 33) u50 50),Z3670,Z7085⟩,⟨(R (R Z616 u75 75) u108 108),(R u112 Z2058 112),Z5432,Z7403⟩,⟨Z1024,(R u113 (R u85 Z2726 85) 113),Z6326,(R Z7578 u89 89)⟩,⟨(R u122 (R u74 Z1349 74) 122),(R u112 (R u96 Z3310 96) 112),(R (R Z6830 u89 89) u99 99),(R u122 (R u74 Z1349 74) 122)⟩⟩,⟨⟨Z247,Z1857,Z3824,(R Z7127 u89 89)⟩,⟨Z724,(R u109 (R u105 Z2327 105) 109),Z5990,(R Z7440 u89 89)⟩,⟨Z1095,Z2835,(R Z6494 u89 89),Z7607⟩,⟨(R u96 Z1451 96),Z3375,Z6874,(R u96 Z1451 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1559 96),Z3496,(R Z6960 u89 89)⟩,⟨(R (R Z323 u3 3) u5 5),Z1943,Z4783,(R Z7312 u75 75)⟩,⟨(R (R Z932 u81 81) u114 114),(R u112 (R (R Z2487 u108 108) u111 111) 112),Z6098,(R Z7492 u99 99)⟩,⟨Z1180,(R u123 (R u107 Z3033 107) 123),Z6730,(R Z7718 u89 89)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1644 96),Z3635,Z7012⟩,⟨Z403,Z1989,Z5105,(R (R Z7365 u75 75) u99 99)⟩,⟨Z990,(R Z2676 u114 114),(R (R Z6258 u75 75) u99 99),(R Z7534 u99 99)⟩,⟨(R u96 Z1235 96),(R Z3233 u59 59),(R Z6795 u89 89),(R Z7786 u99 99)⟩⟩,⟨⟨Z189,(R (R (R Z1762 u97 97) u106 106) u114 114),Z3759,Z7094⟩,⟨(R (R (R Z640 u5 5) u9 9) u45 45),(R u112 Z2067 112),(R Z5436 u106 106),(R Z7412 u89 89)⟩,⟨Z1036,(R (R Z2757 u50 50) u53 53),Z6362,(R Z7583 u89 89)⟩,⟨Z1360,Z3321,(R Z6839 u99 99),Z1360⟩⟩,⟨⟨Z263,(R (R Z1866 u99 99) u108 108),Z3854,Z7133⟩,⟨(R Z774 u111 111),(R (R u109 Z2345 109) u111 111),Z6010,Z7448⟩,⟨(R u85 Z1124 85),Z2839,(R Z6502 u89 89),Z7622⟩,⟨Z1466,Z3424,Z6891,Z1466⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1573 32),Z3503,Z6970⟩,⟨Z336,Z1955,Z4839,(R (R (R Z7344 u75 75) u89 89) u99 99)⟩,⟨(R (R Z957 u3 3) u17 17),(R u123 (R u113 Z2603 113) 123),Z6118,(R Z7512 u89 89)⟩,⟨(R u85 Z1188 85),(R Z3077 u59 59),Z6740,(R Z7740 u99 99)⟩⟩,⟨⟨Z152,(R u96 Z1649 96),Z3644,(R Z7058 u75 75)⟩,⟨(R (R u74 (R Z507 u73 73) 74) u106 106),Z2006,Z5209,(R Z7373 u75 75)⟩,⟨Z1005,(R u113 Z2712 113),(R Z6274 u75 75),Z7541⟩,⟨(R u96 Z1244 96),(R Z3261 u111 111),Z6802,Z7807⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z1789 u3 3) u33 33) u43 43) u51 51),Z3799,Z7103⟩,⟨Z671,(R u112 Z2074 112),Z5564,Z7418⟩,⟨Z1040,(R Z2782 u114 114),Z6382,Z7593⟩,⟨(R u123 Z1404 123),Z3327,Z6847,(R u123 Z1404 123)⟩⟩,⟨⟨Z292,(R (R (R Z1892 u33 33) u45 45) u53 53),Z3866,(R Z7144 u99 99)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 (R u109 Z2376 109) 112),Z6042,(R Z7455 u99 99)⟩,⟨(R u85 Z1128 85),Z2873,Z6538,(R (R Z7688 u89 89) u99 99)⟩,⟨(R u85 Z1506 85),Z3446,(R Z6924 u75 75),(R u85 Z1506 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z1601 96),Z3613,(R Z6988 u89 89)⟩,⟨Z350,Z1959,Z4942,(R (R Z7349 u75 75) u89 89)⟩,⟨Z967,(R u123 (R u113 Z2616 113) 123),Z6138,(R Z7517 u89 89)⟩,⟨Z1192,(R u109 Z3139 109),(R (R Z6768 u75 75) u89 89),Z7758⟩⟩,⟨⟨Z159,(R u96 Z1655 96),Z3661,Z7072⟩,⟨Z518,(R (R Z2025 u99 99) u111 111),Z5353,(R Z7394 u75 75)⟩,⟨Z1019,(R u113 Z2719 113),(R Z6306 u89 89),Z7556⟩,⟨(R (R Z1275 u9 9) u17 17),(R u48 (R u32 Z3284 32) 48),Z6810,Z7839⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z1822,Z3813,(R Z7120 u89 89)⟩,⟨(R u74 Z702 74),(R u48 Z2253 48),Z5970,(R (R Z7435 u89 89) u99 99)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z2795,Z6418,(R Z7600 u99 99)⟩,⟨(R u96 Z1440 96),Z3337,Z6859,(R u96 Z1440 96)⟩⟩,⟨⟨Z296,(R (R (R (R Z1897 u5 5) u33 33) u45 45) u53 53),Z3881,Z7158⟩,⟨Z883,(R u48 Z2409 48),(R Z6058 u89 89),Z7462⟩,⟨Z1147,Z2891,(R Z6578 u99 99),(R Z7693 u89 89)⟩,⟨Z1519,Z3454,(R Z6937 u99 99),Z1519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14427 ok14427)
