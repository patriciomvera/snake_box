import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s41179 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 140204578791611) (lf 7748542320551616135190) (lf 1106053)) (node (lf 34636696838159) (lf 7895918118056491204636) (lf 34636696838159) (lf 34636696838159)) (node (lf 499761) (lf 9150666036628746534988) (lf 499761) (lf 499761)) (node (lf 67626206978075) (lf 6051162634893771505672) (lf 67626206978075) (lf 67626206978075))) (node (node (lf 10403045515) (lf 3424565) (lf 8560172045895129923620) (lf 10403045515)) (node (lf 89464347826477860678565896) (lf 8043537107742221467678) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 40136939708425) (lf 1157555955245629448) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038159) (lf 1044909887589253128) (lf 14967038159) (lf 14967038159))) (node (node (lf 44531361898509) (lf 981891931620196380) (lf 9224317900536851087428) (lf 44531361898509)) (node (lf 3288719377) (lf 8855256902879259574312) (lf 3288719377) (lf 3288719377)) (node (lf 936861435992506508) (lf 1157552657516003348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 128108474212521) (lf 8559955861018387841038) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 819742003801809030) (lf 9298077826646756917264) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416622761) (lf 9371864822732938641460) (lf 12416622761) (lf 12416622761)) (node (lf 117661972979906) (lf 891803996489564198) (lf 117661972979906) (lf 117661972979906)) (node (lf 1153054011731804336) (lf 7305649324896429572116) (lf 1153054011731804336) (lf 1153054011731804336)))) (node (node (node (lf 13221798021) (lf 14093889002893577273406) (lf 9224110711864247484442) (lf 13221798021)) (node (lf 270361) (lf 9371720694350722990108) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 9372026969911710318676) (lf 2105521) (lf 2105521)) (node (lf 122610245066955) (lf 8781316786604770230280) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 112709673787531) (lf 3490125) (lf 945846088949710884) (lf 112709673787531)) (node (lf 8560118005452542083208) (lf 8043591150937750011934) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 891801246301208588) (lf 128106595147913) (lf 128106595147913)) (node (lf 1827025) (lf 6051225687487578062860) (lf 1827025) (lf 1827025))) (node (node (lf 114910844559497) (lf 5829855753602429288464) (lf 8781695123058330501190) (lf 114910844559497)) (node (lf 16174686353) (lf 9150503887250951602216) (lf 16174686353) (lf 16174686353)) (node (lf 131405666967755) (lf 909815645481811990) (lf 131405666967755) (lf 131405666967755)) (node (lf 1925323) (lf 7748371179367729233934) (lf 1925323) (lf 1925323))) (node (node (lf 7969822190145161576596) (lf 6198817661073102192664) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16845889723) (lf 9372062982216054931510) (lf 16845889723) (lf 16845889723)) (node (lf 14295916693) (lf 891820489163980868) (lf 14295916693) (lf 14295916693)) (node (lf 138555109966004) (lf 7748515297854340235284) (lf 138555109966004) (lf 138555109966004)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 7453376403172240179226) (lf 40134926016521)) (node (lf 125906229469349) (lf 7822257242551085383708) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 9372081032898448162936) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389369947) (lf 7231862342004387381256) (lf 8389369947) (lf 8389369947))) (node (node (lf 7527046280383705464964) (lf 3539297) (lf 7453376409769309945894) (lf 7527046280383705464964)) (node (lf 128655344124042) (lf 9371846796239801221150) (lf 128655344124042) (lf 128655344124042)) (node (lf 6040420427) (lf 738678859104550926) (lf 6040420427) (lf 6040420427)) (node (lf 1925351) (lf 9224110704167666089996) (lf 1925351) (lf 1925351))) (node (node (lf 99516339658901) (lf 7379409277394614468624) (lf 9224416987425234813010) (lf 99516339658901)) (node (lf 12148056213) (lf 8043618180232095678508) (lf 12148056213) (lf 12148056213)) (node (lf 8191291231262545068174) (lf 1157532866709061658) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 61580100878382) (lf 8560172033800502018062) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 120407194820747) (lf 9371720692151699734552) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685107373) (lf 9150566947541339553850) (lf 12685107373) (lf 12685107373)) (node (lf 122609976631495) (lf 1044943976006484038) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654621479094) (lf 8781695095570539806740) (lf 139654621479094) (lf 139654621479094)))) (node (node (node (lf 110511187370117) (lf 3375389) (lf 8781695098869074690074) (lf 110511187370117)) (node (lf 127005338443943) (lf 9298077833243826683932) (lf 127005338443943) (lf 127005338443943)) (node (lf 5772001351) (lf 725164211529007112) (lf 5772001351) (lf 5772001351)) (node (lf 14832738461) (lf 7748515291257270468616) (lf 14832738461) (lf 14832738461))) (node (node (lf 96217938927759) (lf 3416479) (lf 8781695105466144456742) (lf 96217938927759)) (node (lf 1433647) (lf 9372026940224896368670) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 1125988427059118094) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 891789699281633292) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836387863) (lf 8043564121643404345360) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282290327) (lf 8855337970971087274030) (lf 12282290327) (lf 12282290327)) (node (lf 16174948559) (lf 882795697723179044) (lf 16174948559) (lf 16174948559)) (node (lf 8855513644349823500462) (lf 1044913186124136462) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85837127663781805736280084) (lf 9371927857734559154200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341871) (lf 9371909869724328706120) (lf 8523341871) (lf 8523341871)) (node (lf 5973286937) (lf 1157552661676752978) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 8560027923010472411158) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1597575) (lf 1144052860663447738) (lf 9224317875248083648534) (lf 1597575)) (node (lf 86441664369572614550798358) (lf 9297870667660967264284) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564857) (lf 9372062994310682837068) (lf 1564857) (lf 1564857)) (node (lf 67626341195803) (lf 9224002615577585745928) (lf 67626341195803) (lf 67626341195803))) (node (node (lf 13624369291) (lf 3375425) (lf 7453376408669798318116) (lf 13624369291)) (node (lf 128104447402149) (lf 7527046288075924013086) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 1157503178955145228) (lf 57729796874249) (lf 57729796874249)) (node (lf 14966972575) (lf 1125974681821478920) (lf 14966972575) (lf 14966972575))) (node (node (lf 44531361882121) (lf 927848736225869854) (lf 1126007667170312260) (lf 44531361882121)) (node (lf 3288670225) (lf 8043618178033072422952) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 1125988427461771284) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 7231817309306648477710) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 963870386419851398) (lf 9372026932528314974224) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711622825) (lf 8855337975369133785142) (lf 16711622825) (lf 16711622825)) (node (lf 46734814781461) (lf 945847192018108454) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007699) (lf 8781388850795878055956) (lf 1007699) (lf 1007699)))) (node (node (node (lf 11208302727) (lf 17114718431) (lf 7748380193164053757978) (lf 11208302727)) (node (lf 1319065) (lf 7600842270470639566876) (lf 1319065) (lf 1319065)) (node (lf 1630403) (lf 9371927891819419615318) (lf 1630403) (lf 1630403)) (node (lf 138003407855819) (lf 9224047651573859532808) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 86321394720901) (lf 3539285) (lf 8781695104366632828964) (lf 86321394720901)) (node (lf 11745468555) (lf 9371765731446508404766) (lf 11745468555) (lf 11745468555)) (node (lf 128107132035209) (lf 88520082161676) (lf 128107132035209) (lf 128107132035209)) (node (lf 1810641) (lf 7748326142271943819276) (lf 1810641) (lf 1810641))) (node (node (lf 7674638256168252850312) (lf 8043465042451602014224) (lf 9224444002425929318470) (lf 7674638256168252850312)) (node (lf 1491124) (lf 8855364989270316662824) (lf 1491124) (lf 1491124)) (node (lf 131405666967695) (lf 1044923634303172630) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792233005) (lf 9224110705267177717774) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 32437673631771) (lf 7600770210677578252312) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845856923) (lf 8043699252721969889338) (lf 16845856923) (lf 16845856923)) (node (lf 8117540287063797563540) (lf 945863684692525124) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135043460841767092) (lf 7748524305053594992660) (lf 1135043460841767092) (lf 1135043460841767092)))) (node (node (node (lf 39585103085577) (lf 3383707) (lf 8781541976481743814682) (lf 39585103085577)) (node (lf 1026915284316102788) (lf 9150422815860589019164) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125907840311429) (lf 88521021857818) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241820701) (lf 8560027915313891016712) (lf 6241820701) (lf 6241820701))) (node (node (lf 1171471) (lf 3457393) (lf 8781541983078813581350) (lf 1171471)) (node (lf 59926403915789) (lf 9371864810638310735902) (lf 59926403915789) (lf 59926403915789)) (node (lf 113813212455051) (lf 1157532865903755278) (lf 113813212455051) (lf 113813212455051)) (node (lf 1908965) (lf 7748380185467472363532) (lf 1908965) (lf 1908965))) (node (node (lf 117110136316053) (lf 9297870661063897497616) (lf 1126027458379612264) (lf 117110136316053)) (node (lf 103915996881045) (lf 8855355984270085161004) (lf 103915996881045) (lf 103915996881045)) (node (lf 8781650092016033906830) (lf 1157536165243994138) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058031) (lf 7748524301755060109326) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 981886983952629915) (lf 9371765728147973521432) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058205) (lf 9298239979323086733370) (lf 12685058205) (lf 12685058205)) (node (lf 118211661586583) (lf 1126008769299300422) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693423836756508760) (lf 6051225692985136201750) (lf 1693423836756508760) (lf 1693423836756508760)))) (node (node (node (lf 110512261177481) (lf 3490077) (lf 9224443978236673507354) (lf 110512261177481)) (node (lf 127005338427527) (lf 9371900838335818137628) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023060679) (lf 1157532865501102088) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523604059) (lf 7453376393276635529224) (lf 8523604059) (lf 8523604059))) (node (node (lf 113810124955783) (lf 3539325) (lf 9224443984833743274022) (lf 113810124955783)) (node (lf 11879702671) (lf 9371720700947792756776) (lf 11879702671) (lf 11879702671)) (node (lf 100344237589254090412032012) (lf 1157509776561881108) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 9224281840953506480140) (lf 1908841) (lf 1908841))) (node (node (lf 47281013456919) (lf 7379517363785671557136) (lf 47281013456919) (lf 47281013456919)) (node (lf 12282290327) (lf 9371864819434403758126) (lf 12282290327) (lf 12282290327)) (node (lf 14027432081) (lf 1157536165915082788) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 1125977980356362254) (lf 1974385) (lf 1974385))) (node (node (lf 121506572181645) (lf 9298275989428408090648) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325087) (lf 9298239987019668127816) (lf 12819325087) (lf 12819325087)) (node (lf 16711885015) (lf 1126015366369067090) (lf 16711885015) (lf 16711885015)) (node (lf 8389615707) (lf 7305658333195195957270) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 10000343173) (lf 2072701) (lf 6125057707475405668378) (lf 10000343173)) (node (lf 122606218043535) (lf 8043537106642709839900) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548473) (lf 9298140911126400680014) (lf 1548473) (lf 1548473)) (node (lf 67626072629275) (lf 7453124191697502322696) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 42333143965709) (lf 3506497) (lf 8781541981979301953572) (lf 42333143965709)) (node (lf 128104447402121) (lf 6862972508620426952734) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 1157507577001721868) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 761945) (lf 7748272099076415275020) (lf 761945) (lf 761945))) (node (node (lf 82209907429036952849072136) (lf 1144021519950659638) (lf 909835983628353606) (lf 82209907429036952849072136)) (node (lf 11879702697) (lf 9371783751342576058408) (lf 11879702697) (lf 11879702697)) (node (lf 61029271330891) (lf 738678859641421846) (lf 61029271330891) (lf 61029271330891)) (node (lf 9150634525732254580904) (lf 8559982882616152113166) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 84628054252200188107210772) (lf 5829873772398985314328) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624193450011) (lf 9371873831031705026614) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311307530437) (lf 91270270517286) (lf 119311307530437) (lf 119311307530437)) (node (lf 16711983317) (lf 7453232284685629177876) (lf 16711983317) (lf 16711983317)))) (node (node (node (lf 13355835527) (lf 1056893) (lf 9224119719063502241818) (lf 13355835527)) (node (lf 28590255439909) (lf 6863008536317934354460) (lf 28590255439909) (lf 28590255439909)) (node (lf 46734412161093) (lf 9298239996915272777818) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029675210) (lf 7305604282303086018568) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 112710479126669) (lf 3359067) (lf 9224443983734231646244) (lf 112710479126669)) (node (lf 15772000395) (lf 7822257243650597011486) (lf 15772000395) (lf 15772000395)) (node (lf 8560226109437932765320) (lf 1125988426924900364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2105561) (lf 9224065668171392303116) (lf 2105561) (lf 2105561))) (node (node (lf 46731190542357) (lf 6862891436130552741904) (lf 9224317903835385970762) (lf 46731190542357)) (node (lf 1387141674337476628) (lf 9298140890235679752232) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 131406606491851) (lf 1071945232067444758) (lf 131406606491851) (lf 131406606491851)) (node (lf 68177036410924) (lf 7748380186566983991310) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 31887850700827) (lf 6862945483724127797272) (lf 31887850700827) (lf 31887850700827)) (node (lf 8389107771) (lf 8855364999165921312826) (lf 8389107771) (lf 8389107771)) (node (lf 52232641470487) (lf 141300398391364) (lf 52232641470487) (lf 52232641470487)) (node (lf 16711999671) (lf 9224263830953043476500) (lf 16711999671) (lf 16711999671)))) (node (node (node (lf 110510650499207) (lf 3457297) (lf 909811794372542490) (lf 110510650499207)) (node (lf 30239724216359) (lf 8043681221830785957916) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 137449759055994) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832853205) (lf 7305658325498614562824) (lf 14832853205) (lf 14832853205))) (node (node (lf 43433863667727) (lf 3408249) (lf 909818391442309158) (lf 43433863667727)) (node (lf 11879686309) (lf 9371873817837565493278) (lf 11879686309) (lf 11879686309)) (node (lf 8043708269824413548682) (lf 1157536164438687758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876133) (lf 9224119711366920847372) (lf 1876133) (lf 1876133))) (node (node (lf 117110136283269) (lf 7895963147455695224848) (lf 117110136283269) (lf 117110136283269)) (node (lf 1396149973103861782) (lf 8043708252224643252268) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 5436448841) (lf 1157552657918656538) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485263) (lf 7748542316153569624078) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15944730714125) (lf 7896107267041817853976) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 9372080998813587701818) (lf 16980091037) (lf 16980091037)) (node (lf 14430036119) (lf 1044946175029739594) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070709319761976) (lf 8559982887014198624278) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 7379454313395251101828) (lf 3490079) (lf 7748380198661611896868) (lf 7379454313395251101828)) (node (lf 1035927981128999046) (lf 9298140883638609985564) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7896134315035445444742) (lf 1157536164036034568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6376054815) (lf 9224263824355973709832) (lf 6376054815) (lf 6376054815))) (node (node (lf 7600770206283894702214) (lf 3441023) (lf 9224263857341322543172) (lf 7600770206283894702214)) (node (lf 11745419407) (lf 8855220874082240544808) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082829) (lf 1157516373631746068) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500509225) (lf 9224317869750525509644) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 100615985504407) (lf 7600896307069098344464) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639541) (lf 9298086850338686091310) (lf 8120639541) (lf 8120639541)) (node (lf 1728595) (lf 90170758889508) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184944) (lf 6051225691885624573972) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 8117414157133615890572) (lf 6420178592157042720796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325175) (lf 9372081006510169096264) (lf 17114325175) (lf 17114325175)) (node (lf 14564368537) (lf 1126027460996972648) (lf 14564368537) (lf 14564368537)) (node (lf 8523833403) (lf 747680008763654166) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 11074117765) (lf 16980599005) (lf 7748371185964799000602) (lf 11074117765)) (node (lf 8191210140627843072142) (lf 7527046286976412385308) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515697) (lf 9372026966613175435342) (lf 1515697) (lf 1515697)) (node (lf 104576584825608357357895706) (lf 6051198663690790535176) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 41783321034765) (lf 3490121) (lf 909817291930681380) (lf 41783321034765)) (node (lf 128104984289417) (lf 9297942726354516951070) (lf 128104984289417) (lf 128104984289417)) (node (lf 110514274869385) (lf 1157515273583230988) (lf 110514274869385) (lf 110514274869385)) (node (lf 729121) (lf 6124994649384040972300) (lf 729121) (lf 729121))) (node (node (lf 114908697059465) (lf 1144046259834699888) (lf 945864780647383110) (lf 114908697059465)) (node (lf 11879686289) (lf 8043681228427855724584) (lf 11879686289) (lf 11879686289)) (node (lf 100948774286038799349235726) (lf 882794047717539862) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 6125057700878335901710) (lf 16040943819) (lf 16040943819))) (node (node (lf 119307280507017) (lf 7526974227183351070744) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548475) (lf 9150566945342316298294) (lf 1548475) (lf 1548475)) (node (lf 14832804051) (lf 1125991174495322145) (lf 14832804051) (lf 14832804051)) (node (lf 16980418741) (lf 8781397857995132813332) (lf 16980418741) (lf 16980418741)))) (node (node (node (lf 7305658333200028598407) (lf 2105597) (lf 8560172040397571784730) (lf 7305658333200028598407)) (node (lf 99517413531813) (lf 9371765730346996776988) (lf 99517413531813) (lf 99517413531813)) (node (lf 5637767237) (lf 9372081016405773746266) (lf 5637767237) (lf 5637767237)) (node (lf 9224362949183415074970) (lf 693629116653715464) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 112711552835717) (lf 3440993) (lf 8560172046994641551398) (lf 112711552835717)) (node (lf 102266259734666) (lf 9150422816960100646942) (lf 102266259734666) (lf 102266259734666)) (node (lf 1663051) (lf 725162012908371982) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 7748371178268217606156) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 46181367611413) (lf 9371648630159615164432) (lf 1126010965705195594) (lf 46181367611413)) (node (lf 1515701) (lf 9298275998224501112872) (lf 1515701) (lf 1515701)) (node (lf 122609439662223) (lf 738678859909857306) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856700463) (lf 9224119712466432475150) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 102815008792731) (lf 8043537104443686584344) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 8043744288718243676218) (lf 4094009373) (lf 4094009373)) (node (lf 14564384979) (lf 1157562556342026308) (lf 14564384979) (lf 14564384979)) (node (lf 17114521783) (lf 8560235087493820203028) (lf 17114521783) (lf 17114521783)))) (node (node (node (lf 84122371432581) (lf 3424537) (lf 945840591391571994) (lf 84122371432581)) (node (lf 3624206375) (lf 7822338307344378200092) (lf 3624206375) (lf 3624206375)) (node (lf 47284235075655) (lf 1157503178686709768) (lf 47284235075655) (lf 47284235075655)) (node (lf 14832804045) (lf 747672312182259720) (lf 14832804045) (lf 14832804045))) (node (node (lf 42884040736783) (lf 3506553) (lf 945847188461338662) (lf 42884040736783)) (node (lf 12684992653) (lf 9150566932148176764958) (lf 12684992653) (lf 12684992653)) (node (lf 1679437) (lf 1157552657113350158) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 9224254819355742208012) (lf 15638257863) (lf 15638257863))) (node (node (lf 954862087250813060) (lf 8043555114444149587984) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416639143) (lf 7379508373079091216430) (lf 12416639143) (lf 12416639143)) (node (lf 5436416017) (lf 1157555956453589018) (lf 5436416017) (lf 5436416017)) (node (lf 131407143362735) (lf 8560235084195285319694) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 51129237069837) (lf 8855355973274968883224) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 8855365006862502707272) (lf 8523341883) (lf 8523341883)) (node (lf 5973401625) (lf 1157555959674814538) (lf 5973401625) (lf 5973401625)) (node (lf 16712016089) (lf 7231862349700968775702) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 9597722763) (lf 3391789) (lf 9224119724561060380708) (lf 9597722763)) (node (lf 57727112241189) (lf 9372062967922403770396) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 1157552656710696968) (lf 1646665) (lf 1646665)) (node (lf 14967070935) (lf 8560235080896750436360) (lf 14967070935) (lf 14967070935))) (node (node (lf 7600842271574514024582) (lf 918841536031588368) (lf 9224281871739832057924) (lf 7600842271574514024582)) (node (lf 16040452239) (lf 7379508369780556333096) (lf 16040452239) (lf 16040452239)) (node (lf 114912724033677) (lf 1157533965818052628) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 1125976880844734476) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 118209782161559) (lf 7896107262643771342864) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 9298276001523035996206) (lf 12416639157) (lf 12416639157)) (node (lf 6107619411) (lf 1125990077601628196) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074417) (lf 8559982885914686996500) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 52228882915351) (lf 7379409283991684235292) (lf 52228882915351) (lf 52228882915351)) (node (lf 516157) (lf 9371909871923351961676) (lf 516157) (lf 516157)) (node (lf 1794139) (lf 141304022384748) (lf 1794139) (lf 1794139)) (node (lf 139105067163867) (lf 8781532967083465801750) (lf 139105067163867) (lf 139105067163867)))))) (node (node (node (node (node (lf 1138821) (lf 140204578660539) (lf 8560199059796312801302) (lf 1138821)) (node (lf 52228882882575) (lf 8043492070646436053020) (lf 52228882882575) (lf 52228882882575)) (node (lf 466993) (lf 9298239989218691383372) (lf 466993) (lf 466993)) (node (lf 52232909905995) (lf 6124949611188743929864) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 1171595) (lf 3359031) (lf 882795694166409252) (lf 1171595)) (node (lf 97318121824421) (lf 8855193846986918133790) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453641) (lf 1125988426656464904) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114587351) (lf 8781695088973470040072) (lf 17114587351) (lf 17114587351))) (node (node (lf 26939175854089) (lf 878297595452440606) (lf 1044942872938086468) (lf 26939175854089)) (node (lf 7583703087) (lf 9150404808059149271080) (lf 7583703087) (lf 7583703087)) (node (lf 990906280989769868) (lf 88520619032596) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136905372803273) (lf 9224038647673139658766) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 963857191877664902) (lf 9371864802941729341456) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416622745) (lf 9372026952319524274228) (lf 12416622745) (lf 12416622745)) (node (lf 119860996235458) (lf 1157533967026012198) (lf 119860996235458) (lf 119860996235458)) (node (lf 1153054011731607728) (lf 7453223277486374420500) (lf 1153054011731607728) (lf 1153054011731607728)))) (node (node (node (lf 7231862348606289805445) (lf 115457138711704186097745982) (lf 7231871359099246788634) (lf 7231862348606289805445)) (node (lf 270353) (lf 6715398554930970476572) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 9298276022413756923988) (lf 2105505) (lf 2105505)) (node (lf 138003676356819) (lf 9224038644374604775432) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 95118293049483) (lf 3359055) (lf 8781596025174830497828) (lf 95118293049483)) (node (lf 8560118009301034123400) (lf 8855247890182446678046) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 909815644810723340) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105567) (lf 6125012663782550487052) (lf 2105567) (lf 2105567))) (node (node (lf 6493974569610265067656) (lf 6862873421732043227152) (lf 9224416980828165046342) (lf 6493974569610265067656)) (node (lf 12550856885) (lf 9298077839840896450600) (lf 12550856885) (lf 12550856885)) (node (lf 114912858300559) (lf 1157536164975558678) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 8560027918612425900046) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7969822190145161576584) (lf 6862900447727854010392) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1532059) (lf 9372080996614564446262) (lf 1532059) (lf 1532059)) (node (lf 14564368581) (lf 1157533969039278148) (lf 14564368581) (lf 14564368581)) (node (lf 138555109834932) (lf 8560172037099036901396) (lf 138555109834932) (lf 138555109834932)))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 7748524308352129875994) (lf 40134926082057)) (node (lf 99517413499013) (lf 7896044218846057807900) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 141296371245064) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241869853) (lf 7305649318299359805448) (lf 6241869853) (lf 6241869853))) (node (node (lf 7527046286980976582794) (lf 3375473) (lf 7748524314949199642662) (lf 7527046286980976582794)) (node (lf 1417261) (lf 8043699237328807100446) (lf 1417261) (lf 1417261)) (node (lf 6040436811) (lf 747686058359308302) (lf 6040436811) (lf 6040436811)) (node (lf 1892547) (lf 7231871351402665394188) (lf 1892547) (lf 1892547))) (node (node (lf 117108525703317) (lf 7526983229984559317008) (lf 1071972167417954386) (lf 117108525703317)) (node (lf 1482917) (lf 7527172396562072010796) (lf 1482917) (lf 1482917)) (node (lf 8781587041621250719886) (lf 891801247240732698) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203907735787) (lf 8781532962685419290638) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 120409073901723) (lf 7379481339386699038744) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 9298140900131284402234) (lf 12685107357) (lf 12685107357)) (node (lf 14967038163) (lf 1157552660871446598) (lf 14967038163) (lf 14967038163)) (node (lf 136354878636214) (lf 9224416953340374351892) (lf 136354878636214) (lf 136354878636214)))) (node (node (node (lf 110512261111941) (lf 3391773) (lf 9224416956638909235226) (lf 110512261111941)) (node (lf 127004935774343) (lf 9371864809538799108124) (lf 127004935774343) (lf 127004935774343)) (node (lf 118211393167559) (lf 738678858701897736) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980353181) (lf 8560172030501967134728) (lf 16980353181) (lf 16980353181))) (node (node (lf 113810124972175) (lf 3441021) (lf 9224416963235979001894) (lf 113810124972175)) (node (lf 61026049777679) (lf 9372080983420424912926) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 1157562552718147598) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892551) (lf 9224263826554996965388) (lf 1892551) (lf 1892551))) (node (node (lf 47832447000599) (lf 8855220860888101011472) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499303) (lf 9150485876150976970798) (lf 1499303) (lf 1499303)) (node (lf 14027448465) (lf 1157532867380150308) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762365821102) (lf 8781695092272004923406) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 85837127663781805736280076) (lf 9150666008041444212760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341855) (lf 8855419050058031251528) (lf 8523341855) (lf 8523341855)) (node (lf 8120901657) (lf 141301337915474) (lf 8120901657) (lf 8120901657)) (node (lf 8523849851) (lf 8781388851895389683734) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1597579) (lf 1144052860663316666) (lf 1044917584170647574) (lf 1597579)) (node (lf 86441664369572614550798350) (lf 9371657643955939688476) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564849) (lf 9372081008709192351820) (lf 1564849) (lf 1564849)) (node (lf 67626072694859) (lf 6051171642093026263048) (lf 67626072694859) (lf 67626072694859))) (node (node (lf 1663115) (lf 3408193) (lf 7748524313849688014884) (lf 1663115)) (node (lf 128104984289447) (lf 8043555122140730982430) (lf 128104984289447) (lf 128104984289447)) (node (lf 57730333745161) (lf 725160913262510092) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114587295) (lf 9224443968341068857352) (lf 17114587295) (lf 17114587295))) (node (node (lf 44533509398537) (lf 981891931754414110) (lf 9224444001326417690692) (lf 44533509398537)) (node (lf 7583703081) (lf 8855274917277769089064) (lf 7583703081) (lf 7583703081)) (node (lf 44535523139655) (lf 1157562553120800788) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052579048063176) (lf 7305604285601620901902) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1253401) (lf 9298275985030361579536) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9150485880549023481910) (lf 16711622809) (lf 16711622809)) (node (lf 51132995510293) (lf 1157540564095877158) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582629) (lf 9224110708565712601108) (lf 16980582629) (lf 16980582629)))) (node (node (node (lf 13355786375) (lf 9445881521099197104318) (lf 8560036932408750424090) (lf 13355786375)) (node (lf 1319057) (lf 8043564128240474112028) (lf 1319057) (lf 1319057)) (node (lf 1663171) (lf 9372026971011221946454) (lf 1663171) (lf 1663171)) (node (lf 120410684874907) (lf 6051225685288554807304) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 95117487743109) (lf 3359063) (lf 9224416962136467374116) (lf 95117487743109)) (node (lf 15772016813) (lf 7379535385880762466334) (lf 15772016813) (lf 15772016813)) (node (lf 128107668906121) (lf 141296640294924) (lf 128107668906121) (lf 128107668906121)) (node (lf 2105565) (lf 8559982881516640485388) (lf 2105565) (lf 2105565))) (node (node (lf 7674638256168252833928) (lf 9371630615761105649680) (lf 8560235117180634153034) (lf 7674638256168252833928)) (node (lf 1523892) (lf 9150512894450206359592) (lf 1523892) (lf 1523892)) (node (lf 122609439695047) (lf 1157552657650221078) (lf 122609439695047) (lf 122609439695047)) (node (lf 68177238007884) (lf 7231871352502177021966) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 50029859676187) (lf 7822131139562495524888) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124085) (lf 9298077849736501100602) (lf 4094124085) (lf 4094124085)) (node (lf 1761367) (lf 1044942876494856260) (lf 1761367) (lf 1761367)) (node (lf 17114800343) (lf 8560181044298291658772) (lf 17114800343) (lf 17114800343)))) (node (node (node (lf 39585103151113) (lf 3375377) (lf 9224263834251578359834) (lf 39585103151113)) (node (lf 1026919682362613892) (lf 9297996768450533867548) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412670172896167502018) (lf 141300800765985) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369933) (lf 8781388844198808289288) (lf 8389369933) (lf 8389369933))) (node (node (lf 25840603766799) (lf 3482023) (lf 9224263840848648126502) (lf 25840603766799)) (node (lf 59927477723149) (lf 8043708244528061857822) (lf 59927477723149) (lf 59927477723149)) (node (lf 129207314784459) (lf 891801246435426318) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638241477) (lf 8560036924712169029644) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339626117) (lf 6420223621556246741008) (lf 9224444021117626990696) (lf 99516339626117)) (node (lf 12685058213) (lf 9150503889449974857772) (lf 12685058213) (lf 12685058213)) (node (lf 5436465229) (lf 945844442769276954) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735759) (lf 8560181040999756775438) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 981886983818403978) (lf 7379535382582227583000) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16980091061) (lf 9372026955618059157562) (lf 16980091061) (lf 16980091061)) (node (lf 14430134423) (lf 1157562556476244038) (lf 14430134423) (lf 14430134423)) (node (lf 1693423836756508728) (lf 6125012669280108625942) (lf 1693423836756508728) (lf 1693423836756508728)))) (node (node (node (lf 110512261243017) (lf 3522845) (lf 7231871364596804927524) (lf 110512261243017)) (node (lf 819750800968704134) (lf 8043744272225569259548) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118210990497927) (lf 891801246032773128) (lf 118210990497927) (lf 118210990497927)) (node (lf 6376087583) (lf 7748524298456525225992) (lf 6376087583) (lf 6376087583))) (node (node (lf 113811198697607) (lf 3359103) (lf 7453376426261984362564) (lf 113811198697607)) (node (lf 16040468655) (lf 7379481348182792060968) (lf 16040468655) (lf 16040468655)) (node (lf 100344827939109294114947084) (lf 738678859507204116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 8560235083095773691916) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 47282624069655) (lf 9371765723749927010320) (lf 47282624069655) (lf 47282624069655)) (node (lf 3825655833) (lf 8043708253324154880046) (lf 3825655833) (lf 3825655833)) (node (lf 16174948553) (lf 945846092506480676) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 9224443971639603740686) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6936696433977169445004) (lf 9372062965723380514840) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325179) (lf 9372026963314640552008) (lf 17114325179) (lf 17114325179)) (node (lf 14564384921) (lf 1157562557281550418) (lf 14564384921) (lf 14564384921)) (node (lf 8389615675) (lf 7453232285785140805654) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 11074084997) (lf 68727732019261) (lf 7231862351899992031258) (lf 11074084997)) (node (lf 7010483411371519295630) (lf 9371702679952213475356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548465) (lf 9371927887421373104206) (lf 1548465) (lf 1548465)) (node (lf 104576584825608357357961290) (lf 7748272096877392019464) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 42334217707533) (lf 3522881) (lf 9224263839749136498724) (lf 42334217707533)) (node (lf 97318121808009) (lf 7600842271570151194654) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614661) (lf 725164211797442572) (lf 114912455614661) (lf 114912455614661)) (node (lf 761937) (lf 8559928838321111941132) (lf 761937) (lf 761937))) (node (node (lf 82209907429036952849055752) (lf 981891933633462330) (lf 8781560015069509140550) (lf 82209907429036952849055752)) (node (lf 11879702673) (lf 7527172394363048755240) (lf 11879702673) (lf 11879702673)) (node (lf 61028197556239) (lf 1157515274254319638) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150666052579047833768) (lf 693632415188598798) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 84628054252200188107210760) (lf 6198808653873847435288) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1414164371881811994) (lf 9371900852629469298742) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564368595) (lf 141298385125414) (lf 14564368595) (lf 14564368595)) (node (lf 16711983285) (lf 7748380189865518874644) (lf 16711983285) (lf 16711983285)))) (node (node (node (lf 11208417415) (lf 1056889) (lf 7305793443383040573466) (lf 11208417415)) (node (lf 2953117733) (lf 7379517370382741323804) (lf 2953117733) (lf 2953117733)) (node (lf 46184589230149) (lf 9372026973210245202010) (lf 46184589230149) (lf 46184589230149)) (node (lf 8191345281055680184474) (lf 7453178234893030866952) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 112711552868493) (lf 3490139) (lf 7305793449980110340134) (lf 112711552868493)) (node (lf 12550791307) (lf 7896044219945569435678) (lf 12550791307) (lf 12550791307)) (node (lf 8560262138234951729288) (lf 1157562552583929868) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1777825) (lf 6125057699778824273932) (lf 1777825) (lf 1777825))) (node (node (lf 46732801155093) (lf 7379400270195359711248) (lf 1044946171472969802) (lf 46732801155093)) (node (lf 11363464596172608667668) (lf 9371927866530652176424) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 122609439694991) (lf 1157555956185153558) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 8560036925811680657422) (lf 1957999) (lf 1957999))) (node (node (lf 49480036745243) (lf 7379454317788934766616) (lf 49480036745243) (lf 49480036745243)) (node (lf 4094074925) (lf 9298086856935755857978) (lf 4094074925) (lf 4094074925)) (node (lf 47834326425623) (lf 1071964474259128388) (lf 47834326425623) (lf 47834326425623)) (node (lf 16711868599) (lf 7748542319452104507412) (lf 16711868599) (lf 16711868599)))) (node (node (node (lf 92919001325703) (lf 3490065) (lf 8781559990880253329434) (lf 92919001325703)) (node (lf 29689901285415) (lf 8855337961075482624028) (lf 29689901285415) (lf 29689901285415)) (node (lf 8412670172895966150788) (lf 725156514947497992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832853197) (lf 7453232278088559411208) (lf 14832853197) (lf 14832853197))) (node (node (lf 25290780835855) (lf 3424633) (lf 8781559997477323096102) (lf 25290780835855)) (node (lf 11879686285) (lf 8043735266125826129950) (lf 11879686285) (lf 11879686285)) (node (lf 8634004080183119200394) (lf 945844441963970574) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15369543845) (lf 7748515293456293724172) (lf 15369543845) (lf 15369543845))) (node (node (lf 810733705035423876) (lf 8043537100045640073232) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416639143) (lf 9371900847131911159852) (lf 12416639143) (lf 12416639143)) (node (lf 7583965261) (lf 88521021685786) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485231) (lf 8560199055398266290190) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 33537051025429) (lf 8043681219631762702360) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 9298077857433082495048) (lf 4228341815) (lf 4228341815)) (node (lf 8191327264458147414166) (lf 1157552661139882058) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2040041) (lf 8781343815899115896854) (lf 2040041) (lf 2040041)))) (node (node (node (lf 7379454317793297612932) (lf 3522847) (lf 8560036937906308562980) (lf 7379454317793297612932)) (node (lf 1035927981531652230) (lf 9371927859933582409756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486430125394151096454) (lf 945844441561317384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523604047) (lf 7748542312855034740744) (lf 8523604047) (lf 8523604047))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7748542345840383574084) (lf 7600842263877932630150)) (node (lf 16040452263) (lf 9150368779262130241576) (lf 16040452263) (lf 16040452263)) (node (lf 121509793849541) (lf 882794047583322132) (lf 121509793849541) (lf 121509793849541)) (node (lf 65978214719560) (lf 1044912086612508684) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 118208171548823) (lf 8043618164838932889616) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825541145) (lf 9150666020136072118318) (lf 3825541145) (lf 3825541145)) (node (lf 50033618231379) (lf 141298250907684) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991998988336) (lf 6125012668180596998164) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1302559) (lf 6641539521041959993372) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 8855365009061525962828) (lf 12819226783) (lf 12819226783)) (node (lf 16711885001) (lf 1157562558757945448) (lf 16711885001) (lf 16711885001)) (node (lf 69827243499579) (lf 8781397859094644441110) (lf 69827243499579) (lf 69827243499579))))) (node (node (node (node (lf 13221601413) (lf 1153060609606779068) (lf 8560027925209495666714) (lf 13221601413)) (node (lf 1318945) (lf 8043555121041219354652) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 9298276019115222040654) (lf 1515681) (lf 1515681)) (node (lf 121510733439179) (lf 7453151213295266594824) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 41784394776589) (lf 3539273) (lf 8781559996377811468324) (lf 41784394776589)) (node (lf 6789194545579406164104) (lf 9371729702649489375262) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 747686058225090572) (lf 128107132035271) (lf 128107132035271)) (node (lf 106390194915959185433296928) (lf 8559964867118130970636) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 114910844559503) (lf 1135043458626453624) (lf 8781596043866528170054) (lf 114910844559503)) (node (lf 16174686381) (lf 8855337967672552390696) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929465358) (lf 1157532866440626198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958123) (lf 7231862345302922264590) (lf 1958123) (lf 1958123))) (node (node (lf 101715094446217) (lf 8043483061248158040088) (lf 101715094446217) (lf 101715094446217)) (node (lf 16845873339) (lf 9371927874227233570870) (lf 16845873339) (lf 16845873339)) (node (lf 121510330785941) (lf 1125991177113255974) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980287669) (lf 9224119715764967358484) (lf 16980287669) (lf 16980287669)))) (node (node (node (lf 1122313) (lf 2105593) (lf 882790196608270362) (lf 1122313)) (node (lf 95119098552453) (lf 7379535384781250838556) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747322053) (lf 9298276037806919712880) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224371956382669815962) (lf 8781343808202534502408) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 112711552966797) (lf 3473761) (lf 882796793678037030) (lf 112711552966797)) (node (lf 128655344124076) (lf 9297996769550045495326) (lf 128655344124076) (lf 128655344124076)) (node (lf 50033081294923) (lf 1157507577135939598) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892581) (lf 8560027917512914272268) (lf 1892581) (lf 1892581))) (node (node (lf 46182978224149) (lf 6198817656675055681552) (lf 9224444004624952574026) (lf 46182978224149)) (node (lf 12685058213) (lf 9372062974519473537064) (lf 12685058213) (lf 12685058213)) (node (lf 131405532684431) (lf 747686059164614682) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438094895) (lf 7305793436785970806798) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120407194837147) (lf 8855193843688383250456) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107757) (lf 9298122885732774887482) (lf 8389107757) (lf 8389107757)) (node (lf 14564384967) (lf 1157536168196784198) (lf 14564384967) (lf 14564384967)) (node (lf 15503909047) (lf 8781596016378737475604) (lf 15503909047) (lf 15503909047)))) (node (node (node (lf 92918464454789) (lf 3473689) (lf 8781596019677272358938) (lf 92918464454789)) (node (lf 3624255527) (lf 7896125283639350624284) (lf 3624255527) (lf 3624255527)) (node (lf 47284235075655) (lf 725160912994074632) (lf 47284235075655) (lf 47284235075655)) (node (lf 16980353237) (lf 8781397851398063046664) (lf 16980353237) (lf 16980353237))) (node (node (lf 87420906365063) (lf 3539321) (lf 8781596026274342125606) (lf 87420906365063)) (node (lf 97318390243469) (lf 9298140884738121613342) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 88520216379406) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 7453376395475658784780) (lf 15638257831) (lf 15638257831))) (node (node (lf 954862087519248516) (lf 9371720687753653223440) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819292327) (lf 9371765740242601426990) (lf 12819292327) (lf 12819292327)) (node (lf 7583965201) (lf 1125988427864424474) (lf 7583965201) (lf 7583965201)) (node (lf 140203773255855) (lf 945833994321805326) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 51129237020685) (lf 9298077831044803428376) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309023) (lf 9150512912042392404040) (lf 4228309023) (lf 4228309023)) (node (lf 8120901717) (lf 1126010968322555978) (lf 8120901717) (lf 8120901717)) (node (lf 16712016057) (lf 7305649325995941199894) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 10403029131) (lf 3506477) (lf 7305793448880598712356) (lf 10403029131)) (node (lf 57727112241161) (lf 9372080982320913285148) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 88519813726216) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967070927) (lf 945830695786921992) (lf 14967070927) (lf 14967070927))) (node (node (lf 1187857) (lf 878288799225069596) (lf 8560235113882099269700) (lf 1187857)) (node (lf 105015105872015) (lf 9371756729744811786280) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 909815645347594260) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388489) (lf 9224443970540092112908) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 100615985488007) (lf 8043681215233716191248) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639145) (lf 9372080992216517935150) (lf 12416639145) (lf 12416639145)) (node (lf 49483795300435) (lf 1157562554194542628) (lf 49483795300435) (lf 49483795300435)) (node (lf 132507191877809) (lf 8781343814799604269076) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 34636696870927) (lf 7526983236581629083676) (lf 34636696870927) (lf 34636696870927)) (node (lf 516153) (lf 8855419052257054507084) (lf 516153) (lf 516153)) (node (lf 51133398278219) (lf 1126030759531855982) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067163835) (lf 9224254824853300346902) (lf 139105067163835) (lf 139105067163835)))))) (node (node (node (node (node (lf 1597573) (lf 138004481663163) (lf 9224281846451064619030) (lf 1597573)) (node (lf 52231030431767) (lf 8855148809891132719132) (lf 52231030431767) (lf 52231030431767)) (node (lf 96718788214909369626001440) (lf 9372026965513663807564) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 52232909905947) (lf 7748263089678137262088) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 13624270987) (lf 3359035) (lf 8781532974780047196196) (lf 13624270987)) (node (lf 101716168335525) (lf 9150341752166807830558) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 1157562552315494408) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038111) (lf 9224416946743304585224) (lf 14967038111) (lf 14967038111))) (node (node (lf 44531361898505) (lf 878304192522305566) (lf 8781695121958818873412) (lf 44531361898505)) (node (lf 3288702993) (lf 9371765736944066543656) (lf 3288702993) (lf 3288702993)) (node (lf 990904631520952460) (lf 141297177165844) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905372803241) (lf 9224047654872394416142) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 963870386419859607) (lf 8043708236831480463376) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622837) (lf 9372080995515052818484) (lf 16711622837) (lf 16711622837)) (node (lf 119861130453186) (lf 909818394999078950) (lf 119861130453186) (lf 119861130453186)) (node (lf 9445818464106941382832) (lf 7748371182666264117268) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 9597689991) (lf 17114816751) (lf 7305658335394219212826) (lf 9597689991)) (node (lf 1319071) (lf 6862972507520915324956) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 9372081013107238862932) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 122610245066907) (lf 675614718144200712) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 112710479093899) (lf 3391829) (lf 9224317882944665042980) (lf 112710479093899)) (node (lf 8560118009301034107016) (lf 6863008537417445982238) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502109321) (lf 1044923633632083980) (lf 119310502109321) (lf 119310502109321)) (node (lf 1826977) (lf 7231817308207136849932) (lf 1826977) (lf 1826977))) (node (node (lf 7674566190327676371080) (lf 7379382255796850196496) (lf 1071965570348187718) (lf 7674566190327676371080)) (node (lf 12483739828) (lf 9371864816135868874792) (lf 12483739828) (lf 12483739828)) (node (lf 131405666967751) (lf 945844442500841494) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 738668411462385678) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7969822190145161560200) (lf 7379409281792660979736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2056379) (lf 8855337977568157040698) (lf 2056379) (lf 2056379)) (node (lf 14832804037) (lf 909834887673495620) (lf 14832804037) (lf 14832804037)) (node (lf 136354744402100) (lf 9224254823753788719124) (lf 136354744402100) (lf 136354744402100)))) (node (node (node (lf 21991843299337) (lf 3514795) (lf 8560181047596826542106) (lf 21991843299337)) (node (lf 810742502202318980) (lf 8043618171436002656284) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125907571875973) (lf 88520216551438) (lf 125907571875973) (lf 125907571875973)) (node (lf 6241820749) (lf 7453223270889304653832) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046286980775231620) (lf 3408241) (lf 8560181054193896308774) (lf 7527046286980775231620)) (node (lf 59926672416805) (lf 8855355976573503766558) (lf 59926672416805) (lf 59926672416805)) (node (lf 120410416455883) (lf 1157516373229092878) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925315) (lf 7305658327697637818380) (lf 1925315) (lf 1925315))) (node (node (lf 99516071190661) (lf 8043492064049366286352) (lf 1126015363751706706) (lf 99516071190661)) (node (lf 1482901) (lf 9371846803936382615596) (lf 1482901) (lf 1482901)) (node (lf 8781650092566125297806) (lf 1157533966220705818) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090799) (lf 9224254820455253835790) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 837756402579759242) (lf 7379508360984463310872) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091067) (lf 9371927876426256826426) (lf 16980091067) (lf 16980091067)) (node (lf 122609976631447) (lf 141300532609094) (lf 122609976631447) (lf 122609976631447)) (node (lf 139653413519542) (lf 1125981278891245588) (lf 139653413519542) (lf 139653413519542)))) (node (node (node (lf 92919001391241) (lf 3440925) (lf 1071941381092376602) (lf 92919001391241)) (node (lf 100617059360903) (lf 8043708243428550230044) (lf 100617059360903) (lf 100617059360903)) (node (lf 127007486189767) (lf 747686057956655112) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376087639) (lf 8781532959386884407304) (lf 6376087639) (lf 6376087639))) (node (node (lf 113811198713999) (lf 3473789) (lf 1071947978162143270) (lf 113811198713999)) (node (lf 91277957943850287122137102) (lf 7527046293573482151976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59929625468997) (lf 725162013311025172) (lf 59929625468997) (lf 59929625468997)) (node (lf 1892519) (lf 7748542315054057996300) (lf 1892519) (lf 1892519))) (node (node (lf 47832447049751) (lf 9371729694952907980816) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499287) (lf 8855355985369596788782) (lf 1499287) (lf 1499287)) (node (lf 14027432137) (lf 891802896977936420) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762097385646) (lf 9224416950041839468558) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 85837127663781805736230924) (lf 9298239960631389061144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325111) (lf 9150566955237920948296) (lf 12819325111) (lf 12819325111)) (node (lf 14564384981) (lf 1071972170840522834) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979483) (lf 9224110709665224228886) (lf 69827377979483) (lf 69827377979483))))) (node (node (node (node (lf 106661890015364) (lf 1135045110511911098) (lf 9224416954439885979670) (lf 106661890015364)) (node (lf 86441664369572614550765582) (lf 6862945485923151052828) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564833) (lf 8855419053356566134862) (lf 1564833) (lf 1564833)) (node (lf 50033349713947) (lf 6124958618387998687240) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1155085) (lf 3440961) (lf 8560181053094384680996) (lf 1155085)) (node (lf 101716168335497) (lf 8855211861385427648542) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877828) (lf 1157506477490077708) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 778329) (lf 6051171644292049518604) (lf 778329) (lf 778329))) (node (node (lf 82208726765350394861289480) (lf 1080971123556745246) (lf 7748542346939895201862) (lf 82208726765350394861289480)) (node (lf 7583703057) (lf 9150422822457658785832) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556295) (lf 725164212468531222) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150666052579048063144) (lf 7453178238191565750286) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13745439023113) (lf 9372062961325334003728) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 9371846809433940754486) (lf 1531963) (lf 1531963)) (node (lf 12544200349672429731860) (lf 1044926383820439590) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980582613) (lf 7231871355800711905300) (lf 16980582613) (lf 16980582613)))) (node (node (node (lf 10134610055) (lf 2105473) (lf 747682207786909722) (lf 10134610055)) (node (lf 1351717) (lf 6862999529118679597084) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9372081014206750490710) (lf 1728707) (lf 1728707)) (node (lf 138003407855771) (lf 6125012661583527231496) (lf 138003407855771) (lf 138003407855771))) (node (node (lf 112709673787525) (lf 3424599) (lf 1071946878650515492) (lf 112709673787525)) (node (lf 12550774923) (lf 7527109338470707314718) (lf 12550774923) (lf 12550774923)) (node (lf 8560262142083443769540) (lf 1071945231396356108) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1810593) (lf 693631315676971020) (lf 1810593) (lf 1810593))) (node (node (lf 1220629) (lf 5829873768000938803216) (lf 945866979670638666) (lf 1220629)) (node (lf 1523894) (lf 8855419032465845207080) (lf 1523894) (lf 1523894)) (node (lf 131405532717255) (lf 88520753250326) (lf 131405532717255) (lf 131405532717255)) (node (lf 68177238007852) (lf 7305658328797149446158) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 50031738724379) (lf 8043492068447412797464) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 9371864826031473524794) (lf 4094124077) (lf 4094124077)) (node (lf 48934106587207) (lf 1157552660737228868) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114800311) (lf 891794097328144404) (lf 17114800311) (lf 17114800311)))) (node (node (node (lf 84122371432583) (lf 3408145) (lf 7748542322750639390746) (lf 84122371432583)) (node (lf 1026919682631049348) (lf 9371783744745506291740) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7822338331541218279556) (lf 141302814277665) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241755165) (lf 9224110701968642834440) (lf 6241755165) (lf 6241755165))) (node (node (lf 43432789811215) (lf 3506545) (lf 7748542329347709157414) (lf 43432789811215)) (node (lf 11068316686594672459788) (lf 8855364983772758523934) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120410282221707) (lf 1157533965415399438) (lf 120410282221707) (lf 120410282221707)) (node (lf 15638241445) (lf 747674511205515276) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525670533) (lf 6862945479326081286160) (lf 1126030756914511980) (lf 117108525670533)) (node (lf 12148056213) (lf 9298077842039919706156) (lf 12148056213) (lf 12148056213)) (node (lf 7583965263) (lf 1157540563290570778) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735727) (lf 891790798793261070) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 981886983952621706) (lf 8043618169236979400728) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12684992669) (lf 9298276008120105762874) (lf 12684992669) (lf 12684992669)) (node (lf 14967038151) (lf 945866983227408458) (lf 14967038151) (lf 14967038151)) (node (lf 1693423836756377656) (lf 7453178242589612261398) (lf 1693423836756377656) (lf 1693423836756377656)))) (node (node (node (lf 6198790635083801870468) (lf 3359007) (lf 7305658340891777351716) (lf 6198790635083801870468)) (node (lf 1035927981531660455) (lf 8855419025868775440412) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 118211393151111) (lf 1157533965012746248) (lf 118211393151111) (lf 118211393151111)) (node (lf 6376054863) (lf 8560181037701221892104) (lf 6376054863) (lf 6376054863))) (node (node (lf 113811198828687) (lf 3383707) (lf 7748524331441874059332) (lf 113811198828687)) (node (lf 131403519221927) (lf 7600842277067709333544) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 1157515274120101908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642281) (lf 945832894810177548) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 47282624118807) (lf 7379535378184181071888) (lf 47282624118807) (lf 47282624118807)) (node (lf 8120639543) (lf 8855364992568851546158) (lf 8120639543) (lf 8120639543)) (node (lf 14027399313) (lf 1044925284308811812) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946257) (lf 6124994653782087483412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8117414157133615939732) (lf 9372080980121890029592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292335) (lf 9298276015816687157320) (lf 12819292335) (lf 12819292335)) (node (lf 14564368585) (lf 141302814310504) (lf 14564368585) (lf 14564368585)) (node (lf 68727731871803) (lf 7748380190965030502422) (lf 68727731871803) (lf 68727731871803))))) (node (node (node (node (lf 13221568645) (lf 14020102025499227422780) (lf 7305649328194964455450) (lf 13221568645)) (node (lf 8191210140627843104918) (lf 6862963500321660567580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548449) (lf 9150666037728258162766) (lf 1548449) (lf 1548449)) (node (lf 104575551798932480008470554) (lf 8559928836122088685576) (lf 104575551798932480008470554) (lf 104575551798932480008470554))) (node (node (lf 42334217805837) (lf 3547567) (lf 7748542328248197529636) (lf 42334217805837)) (node (lf 101716168319113) (lf 8043564129339985739806) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125765) (lf 1157509776025010188) (lf 119310502125765) (lf 119310502125765)) (node (lf 729169) (lf 9224011624975863758860) (lf 729169) (lf 729169))) (node (node (lf 79724190736521) (lf 1144026468625399884) (lf 9224281872839343685702) (lf 79724190736521)) (node (lf 16174686383) (lf 7600959370658021179432) (lf 16174686383) (lf 16174686383)) (node (lf 61029271330887) (lf 747686058896179222) (lf 61029271330887) (lf 61029271330887)) (node (lf 9150666052578913616040) (lf 8781343811501069385742) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 84628054252200188107194376) (lf 6862891440528599253016) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11585104751533025091610) (lf 9371909859828724056118) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 119311307530389) (lf 1071947981584711718) (lf 119311307530389) (lf 119311307530389)) (node (lf 16711852213) (lf 8560036929110215540756) (lf 16711852213) (lf 16711852213)))) (node (node (node (lf 13355901063) (lf 1056881) (lf 7453367395972985421850) (lf 13355901063)) (node (lf 3489988645) (lf 7527091322972686172188) (lf 3489988645) (lf 3489988645)) (node (lf 5100863557) (lf 9298276025712291807322) (lf 5100863557) (lf 5100863557)) (node (lf 9224371956933029675162) (lf 7748326140072920563720) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 95118293049477) (lf 3375457) (lf 7453367402570055188518) (lf 95118293049477)) (node (lf 15772115119) (lf 8043618172535514284062) (lf 15772115119) (lf 15772115119)) (node (lf 8560262142083443769480) (lf 725160913396727822) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2105553) (lf 7305649320498383061004) (lf 2105553) (lf 2105553))) (node (node (lf 46732801187861) (lf 7600761199080276983824) (lf 8781695125257353756746) (lf 46732801187861)) (node (lf 12416622757) (lf 9298239969427482083368) (lf 12416622757) (lf 12416622757)) (node (lf 131405532717199) (lf 1125988427595989014) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574799) (lf 747675610717143054) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 49481915793435) (lf 7822176175558769311768) (lf 49481915793435) (lf 49481915793435)) (node (lf 4094074909) (lf 9371873833230728282170) (lf 4094074909) (lf 4094074909)) (node (lf 12617996333166656897046) (lf 1157555959272161348) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 17114652887) (lf 8560199058696801173524) (lf 17114652887) (lf 17114652887)))) (node (node (node (lf 110511187370119) (lf 3522833) (lf 9224281848650087874586) (lf 110511187370119)) (node (lf 29689901285415) (lf 9371846795140289593372) (lf 29689901285415) (lf 29689901285415)) (node (lf 1630279) (lf 1157502079175065608) (lf 1630279) (lf 1630279)) (node (lf 16980353243) (lf 7748380183268449107976) (lf 16980353243) (lf 16980353243))) (node (node (lf 42882966880271) (lf 3449251) (lf 9224281855247157641254) (lf 42882966880271)) (node (lf 12684992677) (lf 8043744273325080887326) (lf 12684992677) (lf 12684992677)) (node (lf 8634058123378647646346) (lf 945833995731091470) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040927463) (lf 8560172032700990390284) (lf 16040927463) (lf 16040927463))) (node (node (lf 954848893111279748) (lf 7379472327789397770256) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12416639127) (lf 9372026947921477763116) (lf 12416639127) (lf 12416639127)) (node (lf 5436448785) (lf 141297579819034) (lf 5436448785) (lf 5436448785)) (node (lf 140203773452495) (lf 909805197302775822) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 51129237069845) (lf 8855337958876459368472) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 9371864833728054919240) (lf 4228341807) (lf 4228341807)) (node (lf 5973401685) (lf 111061479817290) (lf 5973401685) (lf 5973401685)) (node (lf 2040025) (lf 9224065673668950442006) (lf 2040025) (lf 2040025)))) (node (node (node (lf 7379454317793767399558) (lf 3457321) (lf 747687705345048612) (lf 7379454317793767399558)) (node (lf 1384489) (lf 9298239962830412316700) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1157540562082611208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6375989279) (lf 8560199052099731406856) (lf 6375989279) (lf 6375989279))) (node (node (lf 7600842271574581174410) (lf 3539327) (lf 8560199085085080240196) (lf 7600842271574581174410)) (node (lf 12819226767) (lf 9297942731852075089960) (lf 12819226767) (lf 12819226767)) (node (lf 112713566560397) (lf 1157532866306408468) (lf 112713566560397) (lf 112713566560397)) (node (lf 61579698176040) (lf 9224416948942327840780) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 100615582834823) (lf 7527172381168909221904) (lf 100615582834823) (lf 100615582834823)) (node (lf 8120639529) (lf 9298239972726016966702) (lf 8120639529) (lf 8120639529)) (node (lf 5839167571) (lf 1071946879925600292) (lf 5839167571) (lf 5839167571)) (node (lf 111225898279995991730552880) (lf 7453178241490100633620) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 17044242358287) (lf 6715326497336932417564) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 9298086866831360507980) (lf 17114325167) (lf 17114325167)) (node (lf 14564270233) (lf 141303216980076) (lf 14564270233) (lf 14564270233)) (node (lf 8255135803) (lf 9224119716864478986262) (lf 8255135803) (lf 8255135803))))) (node (node (node (node (lf 11074183301) (lf 2089087) (lf 738675008532152346) (lf 11074183301)) (node (lf 270367) (lf 8855211860285916020764) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 9372081009808703979598) (lf 2105529) (lf 2105529)) (node (lf 138003542139091) (lf 7748299118475156291592) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 41784394874893) (lf 3391821) (lf 9224281854147646013476) (lf 41784394874893)) (node (lf 8560118009301034123428) (lf 6862999530218191224862) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906183) (lf 882794047046451212) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827037) (lf 675616917167456268) (lf 1827037) (lf 1827037))) (node (node (lf 97316510998665) (lf 1144052856904466556) (lf 9224317901636362715206) (lf 97316510998665)) (node (lf 11879653521) (lf 9371846801737359360040) (lf 11879653521) (lf 11879653521)) (node (lf 100949364644900102929432590) (lf 891801246972297238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250187) (lf 7305649321597894688782) (lf 16846250187) (lf 16846250187))) (node (node (lf 6789122479188201341064) (lf 9297861658262689251352) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564859) (lf 9150666024534118629430) (lf 1564859) (lf 1564859)) (node (lf 14295916741) (lf 1125991174965772326) (lf 14295916741) (lf 14295916741)) (node (lf 15369674933) (lf 7305793440084505690132) (lf 15369674933) (lf 15369674933)))) (node (node (node (lf 22541666230281) (lf 2105585) (lf 8781532969282489057306) (lf 22541666230281)) (node (lf 125905692598437) (lf 7527109337371195686940) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 9372063014101892137072) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241869909) (lf 9224065665972369047560) (lf 6241869909) (lf 6241869909))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 8781532975879558823974) (lf 6346382602072256233604)) (node (lf 128654538801290) (lf 9371783745845017919518) (lf 128654538801290) (lf 128654538801290)) (node (lf 49483258363979) (lf 725164211931660302) (lf 49483258363979) (lf 49483258363979)) (node (lf 1925349) (lf 738667311950757900) (lf 1925349) (lf 1925349))) (node (node (lf 46182978256917) (lf 6346391609265000529936) (lf 1044950569519480914) (lf 46182978256917)) (node (lf 12685058197) (lf 9372080988917983051816) (lf 12685058197) (lf 12685058197)) (node (lf 131406606491791) (lf 1157516374034399258) (lf 131406606491791) (lf 131406606491791)) (node (lf 69276749652046) (lf 7453367389375915655182) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 102814874558603) (lf 9297915701458217795608) (lf 102814874558603) (lf 102814874558603)) (node (lf 8389107741) (lf 9371909862027747311674) (lf 8389107741) (lf 8389107741)) (node (lf 119311441649815) (lf 945864784204152902) (lf 119311441649815) (lf 119311441649815)) (node (lf 139654621610198) (lf 9224317874148572020756) (lf 139654621610198) (lf 139654621610198)))) (node (node (node (lf 110510650499205) (lf 3490073) (lf 9224317877447106904090) (lf 110510650499205)) (node (lf 100617059377319) (lf 8043699236229295472668) (lf 100617059377319) (lf 100617059377319)) (node (lf 5235081287) (lf 1157506477221642248) (lf 5235081287) (lf 5235081287)) (node (lf 14832803997) (lf 9224119709167897591816) (lf 14832803997) (lf 14832803997))) (node (node (lf 96216999387271) (lf 3375485) (lf 9224317884044176670758) (lf 96216999387271)) (node (lf 103915460010125) (lf 9371927861033094037534) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 141296774512654) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958119) (lf 7748524300655548481548) (lf 1958119) (lf 1958119))) (node (node (lf 1237015) (lf 7527055287578597376016) (lf 1237015) (lf 1237015)) (node (lf 12819292311) (lf 8043618181331607306286) (lf 12819292311) (lf 12819292311)) (node (lf 14027448525) (lf 1157562553523453978) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762366017742) (lf 8781596013080202592270) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 85835946946058649289785356) (lf 9371864807339775852568) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8523341879) (lf 9371873840927309676616) (lf 8523341879) (lf 8523341879)) (node (lf 5973385241) (lf 1157562556744679498) (lf 5973385241) (lf 5973385241)) (node (lf 16711884985) (lf 7453223278585886048278) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1155211) (lf 3506479) (lf 7453367401470543560740) (lf 1155211)) (node (lf 26940786647049) (lf 6862945487022662680606) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964805) (lf 141296371859464) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587355) (lf 8781596009781667708936) (lf 17114587355) (lf 17114587355))) (node (node (lf 9346855575561) (lf 878304192388087836) (lf 945863681135755332) (lf 9346855575561)) (node (lf 131403384938639) (lf 7379517376979811090472) (lf 131403384938639) (lf 131403384938639)) (node (lf 990906280989769924) (lf 945844442366623764) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132506789388457) (lf 6051198666989325418510) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118209782210711) (lf 7600977371862391160848) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 9371765743541136310324) (lf 12416639129) (lf 12416639129)) (node (lf 120410953392339) (lf 882796797234806822) (lf 120410953392339) (lf 120410953392339)) (node (lf 132506789224625) (lf 9224065672569438814228) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 52228882915343) (lf 7600770212876601507868) (lf 52228882915343) (lf 52228882915343)) (node (lf 516145) (lf 9150566957436944203852) (lf 516145) (lf 516145)) (node (lf 51133398278171) (lf 1157562559160598638) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067032763) (lf 7748524306153106620438) (lf 139105067032763) (lf 139105067032763)))))) (node (node (node (node (node (lf 1138823) (lf 1144052860663447770) (lf 8560235088593331830806) (lf 1138823)) (node (lf 86440483642843358226989070) (lf 9150296715071022415900) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564861) (lf 9298276018015710412876) (lf 1564861) (lf 1564861)) (node (lf 52232909840411) (lf 8559919828922833928200) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1269899) (lf 3506491) (lf 9224254832549881741348) (lf 1269899)) (node (lf 92919941079177) (lf 6862963501421172195358) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 725157614727577612) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587343) (lf 1071931485487726600) (lf 17114587343) (lf 17114587343))) (node (node (lf 26939175837705) (lf 918841536971112478) (lf 9224416979728653418564) (lf 26939175837705)) (node (lf 7583703085) (lf 7379535391378320605224) (lf 7583703085) (lf 7583703085)) (node (lf 990906280989720716) (lf 1071945231933227028) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132506789159081) (lf 6051225688587089690638) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 963870386017198214) (lf 8043744265628499492880) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416524441) (lf 8043618185729653817398) (lf 12416524441) (lf 12416524441)) (node (lf 1744981) (lf 1157536166049300518) (lf 1744981) (lf 1744981)) (node (lf 1153054011328954544) (lf 8560027921910960783380) (lf 1153054011328954544) (lf 1153054011328954544)))) (node (node (node (lf 10134560903) (lf 140204578824383) (lf 7453232287984164061210) (lf 10134560903)) (node (lf 1319069) (lf 7379481341585722294300) (lf 1319069) (lf 1319069)) (node (lf 1614019) (lf 9298140915524447191126) (lf 1614019) (lf 1614019)) (node (lf 122610245001371) (lf 8781325793804024987656) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 112711552835723) (lf 3424597) (lf 1044925280752042020) (lf 112711552835723)) (node (lf 12550791341) (lf 8043600158137004769310) (lf 12550791341) (lf 12550791341)) (node (lf 128106595131529) (lf 1157552656979132428) (lf 128106595131529) (lf 128106595131529)) (node (lf 1810649) (lf 7305604284502109274124) (lf 1810649) (lf 1810649))) (node (node (lf 7674638256168252850316) (lf 7895891089861657165840) (lf 1126008766681940038) (lf 7674638256168252850316)) (node (lf 12483739828) (lf 8043708250025619996712) (lf 12483739828) (lf 12483739828)) (node (lf 114912858267791) (lf 945838393777602582) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722466349) (lf 8781388847497343172622) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269787) (lf 7526983234382605828120) (lf 1269787) (lf 1269787)) (node (lf 16845856923) (lf 9150485882748046737466) (lf 16845856923) (lf 16845856923)) (node (lf 14295802005) (lf 1157536168062566468) (lf 14295802005) (lf 14295802005)) (node (lf 138553767657652) (lf 7453376399873705295892) (lf 138553767657652) (lf 138553767657652)))) (node (node (node (lf 39584029343753) (lf 3547567) (lf 891797395863027738) (lf 39584029343753)) (node (lf 1026919682631073957) (lf 8855274910680699322396) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117111747289221) (lf 88520619204628) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389369941) (lf 7748371176069194350600) (lf 8389369941) (lf 8389369941))) (node (node (lf 7527046286980976582788) (lf 3441009) (lf 891803992932794406) (lf 7527046286980976582788)) (node (lf 33538124849165) (lf 9298077834343338311710) (lf 33538124849165) (lf 33538124849165)) (node (lf 129206509478091) (lf 882794047180668942) (lf 129206509478091) (lf 129206509478091)) (node (lf 128658297356482) (lf 7453232280287582666764) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 117108257235077) (lf 8855148803294062952464) (lf 9224444009022999085138) (lf 117108257235077)) (node (lf 101716973625493) (lf 7600977387255553949740) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092566125265038) (lf 909815645750247450) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 7453376396575170412558) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 981871590655615114) (lf 7379517368183718068248) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685058221) (lf 9150666026733141884986) (lf 12685058221) (lf 12685058221)) (node (lf 14430134471) (lf 1157555959406379078) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 9224443974938138624020) (lf 2039929) (lf 2039929)))) (node (node (node (lf 110511187435657) (lf 3473693) (lf 1125984577426128922) (lf 110511187435657)) (node (lf 127005875364007) (lf 8043735265026314502172) (lf 127005875364007) (lf 127005875364007)) (node (lf 113812943986823) (lf 882794046778015752) (lf 113812943986823) (lf 113812943986823)) (node (lf 6376087631) (lf 9224254817156718952456) (lf 6376087631) (lf 6376087631))) (node (node (lf 96217938911367) (lf 3506557) (lf 1125991174495895590) (lf 96217938911367)) (node (lf 11879702695) (lf 8043555127638289121320) (lf 11879702695) (lf 11879702695)) (node (lf 59928551661581) (lf 725164212334313492) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 8560199054298754662412) (lf 15503777959) (lf 15503777959))) (node (node (lf 29688827412503) (lf 7379508356586416799760) (lf 29688827412503) (lf 29688827412503)) (node (lf 12819292327) (lf 9298077843139431333934) (lf 12819292327) (lf 12819292327)) (node (lf 16174948557) (lf 909817295487451172) (lf 16174948557) (lf 16174948557)) (node (lf 9372022478413690945710) (lf 1071934784022609934) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 86322065875085) (lf 9372026936926361485336) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325103) (lf 9371927884122838220872) (lf 12819325103) (lf 12819325103)) (node (lf 14564384969) (lf 1157555960211685458) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979451) (lf 7231871356900223533078) (lf 69827377979451) (lf 69827377979451))))) (node (node (node (node (lf 9463472261) (lf 1144052309766652090) (lf 9224443976037650251798) (lf 9463472261)) (node (lf 87421577519247) (lf 7379454319987958022172) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105535) (lf 9150566958536455831630) (lf 2105535) (lf 2105535)) (node (lf 67626072694811) (lf 7231763262812585050120) (lf 67626072694811) (lf 67626072694811))) (node (node (lf 24740957921293) (lf 3473729) (lf 891802893421166628) (lf 24740957921293)) (node (lf 128105521160359) (lf 9297933719155262193694) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877768) (lf 725162012774154252) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 778321) (lf 7453124193896525578252) (lf 778321) (lf 778321))) (node (node (lf 82209907429036952849072140) (lf 981891932425502760) (lf 8560199086184591867974) (lf 82209907429036952849072140)) (node (lf 11879702701) (lf 9297996775047603634216) (lf 11879702701) (lf 11879702701)) (node (lf 43435743043599) (lf 1157509776696098838) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855486620552901755048) (lf 7748326143371455447054) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 31337759301641) (lf 9372080975723843518480) (lf 31337759301641) (lf 31337759301641)) (node (lf 67624059232283) (lf 9371864823832450269238) (lf 67624059232283) (lf 67624059232283)) (node (lf 12544200349672429617172) (lf 1157552658723962918) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980582581) (lf 7305658332095684329492) (lf 16980582581) (lf 16980582581)))) (node (node (node (lf 11208351879) (lf 1056895) (lf 8781397861293667696666) (lf 11208351879)) (node (lf 29140078370853) (lf 8043591149838238384156) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 9150666044325327929434) (lf 1613893) (lf 1613893)) (node (lf 138003407790235) (lf 7231817306008113594376) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 95118293082253) (lf 3539287) (lf 1125990074984267812) (lf 95118293082253)) (node (lf 15772115117) (lf 7600896314765679738910) (lf 15772115117) (lf 15772115117)) (node (lf 7969930299079227113608) (lf 1157555955514064908) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1777873) (lf 8781343810401557757964) (lf 1777873) (lf 1777873))) (node (node (lf 29139004497941) (lf 6198808649475800924176) (lf 8781596046065551425610) (lf 29139004497941)) (node (lf 1482805) (lf 9150566937645734903848) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 141297311383574) (lf 113813078204559) (lf 113813078204559)) (node (lf 61579966644268) (lf 7453232281387094294542) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 50031738740763) (lf 8855148807692109463576) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 8043708259921224646714) (lf 4094124061) (lf 4094124061)) (node (lf 48934106587159) (lf 107762944933956) (lf 48934106587159) (lf 48934106587159)) (node (lf 16711999703) (lf 8781541973183208931348) (lf 16711999703) (lf 16711999703)))) (node (node (node (lf 92918464454791) (lf 3440913) (lf 8560199061995336056858) (lf 92918464454791)) (node (lf 1368103) (lf 7527172387765978988572) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 17247862817) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389369885) (lf 7231871349203642138632) (lf 8389369885) (lf 8389369885))) (node (node (lf 43433863553039) (lf 3375481) (lf 8560199068592405823526) (lf 43433863553039)) (node (lf 90673421238059478307602444) (lf 9298086841542593069086) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129207314800843) (lf 909815644944941070) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876165) (lf 8781397853597086302220) (lf 1876165) (lf 1876165))) (node (node (lf 117110136348821) (lf 7379454313390888255504) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 9371864818334892130348) (lf 1499191) (lf 1499191)) (node (lf 5436465169) (lf 1044923634571608090) (lf 5436465169) (lf 5436465169)) (node (lf 132507191861423) (lf 9224263827654508593166) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1286173) (lf 7822320290746845429784) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 9372062984415078187066) (lf 16980091053) (lf 16980091053)) (node (lf 122609976533143) (lf 1157540566511796298) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872528070709319761976) (lf 7748326147769501958166) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 7379382255801213173892) (lf 3408159) (lf 7453232293481722200100) (lf 7379382255801213173892)) (node (lf 1035923583082487942) (lf 9150566931048665137180) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489772093634) (lf 909815644542287880) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8523604055) (lf 891787500258377736) (lf 8523604055) (lf 8523604055))) (node (node (lf 6420178585566483398790) (lf 3408255) (lf 8560181070686570725444) (lf 6420178585566483398790)) (node (lf 12819226791) (lf 8043564134837543878696) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082885) (lf 747686058761961492) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 8781596011980690964492) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 87421443301511) (lf 7527109330774125920272) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825639449) (lf 9150512897748741242926) (lf 3825639449) (lf 3825639449)) (node (lf 16174948497) (lf 1157552658589745188) (lf 16174948497) (lf 16174948497)) (node (lf 62129722499121) (lf 8559964871516177481748) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8117414157133615939724) (lf 6346391615862070296604) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292319) (lf 9372062992111659581512) (lf 12819292319) (lf 12819292319)) (node (lf 16711885013) (lf 1157555961688080488) (lf 16711885013) (lf 16711885013)) (node (lf 8523833435) (lf 8560036930209727168534) (lf 8523833435) (lf 8523833435))))) (node (node (node (node (lf 10000375941) (lf 14020102025498287898684) (lf 7453223280784909303834) (lf 10000375941)) (node (lf 8191210140627843104910) (lf 7379472334386467536924) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 9298239990318203011150) (lf 2105533) (lf 2105533)) (node (lf 104576584825608357357961242) (lf 9224011622776840503304) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 24191134990349) (lf 3457353) (lf 8560199067492894195748) (lf 24191134990349)) (node (lf 128104447385737) (lf 8855220868584682405918) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 738678858970333196) (lf 128106595147973) (lf 128106595147973)) (node (lf 1056857) (lf 9224038646573628030988) (lf 1056857) (lf 1056857))) (node (node (lf 97316511015049) (lf 981902379597906006) (lf 8560235114981610897478) (lf 97316511015049)) (node (lf 11879686313) (lf 7896107275837910876200) (lf 11879686313) (lf 11879686313)) (node (lf 61028197523471) (lf 1157516373765963798) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846282987) (lf 9224065669270903930894) (lf 16846282987) (lf 16846282987))) (node (node (lf 84122774184073) (lf 7379400274593406222360) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751533025091610) (lf 8855419040162426601526) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510330785989) (lf 1157555957258895398) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980418773) (lf 747678909252026388) (lf 16980418773) (lf 16980418773)))) (node (node (node (lf 13356032135) (lf 2105599) (lf 7748515301152875118618) (lf 13356032135)) (node (lf 3490021413) (lf 8043600157037493141532) (lf 3490021413) (lf 3490021413)) (node (lf 5637734469) (lf 9372063002007264231514) (lf 5637734469) (lf 5637734469)) (node (lf 9224371956933029609626) (lf 8559982879317617229832) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 112710479093893) (lf 3408225) (lf 7748515307749944885286) (lf 112710479093893)) (node (lf 15772115083) (lf 8855274911780210950174) (lf 15772115083) (lf 15772115083)) (node (lf 8560262142083443753096) (lf 1157506477624295438) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1712289) (lf 7453223273088327909388) (lf 1712289) (lf 1712289))) (node (node (lf 28589181566997) (lf 8043483056850111528976) (lf 9224416983027188301898) (lf 28589181566997)) (node (lf 12416622741) (lf 9372026945722454507560) (lf 12416622741) (lf 12416622741)) (node (lf 131406606491847) (lf 1157562553255018518) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826572574767) (lf 8781397854696597929998) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 49481915809819) (lf 7895963151853741735960) (lf 49481915809819) (lf 49481915809819)) (node (lf 8389107765) (lf 8043735281518988918842) (lf 8389107765) (lf 8389107765)) (node (lf 119311441748167) (lf 1126007669787672644) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114652855) (lf 9224281845351552991252) (lf 17114652855) (lf 17114652855)))) (node (node (node (lf 110512261111943) (lf 3408153) (lf 8560235090792355086362) (lf 110512261111943)) (node (lf 3087335463) (lf 7600977378459460927516) (lf 3087335463) (lf 3087335463)) (node (lf 47834058006599) (lf 725157614459142152) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853149) (lf 8560036922513145774088) (lf 14832853149) (lf 14832853149))) (node (node (lf 42884040622095) (lf 3473785) (lf 8560235097389424853030) (lf 42884040622095)) (node (lf 11611185293) (lf 8855419026968287068190) (lf 11611185293) (lf 11611185293)) (node (lf 8634058124478159274122) (lf 1044923633766301710) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908967) (lf 882782500026875916) (lf 1908967) (lf 1908967))) (node (node (lf 954862087519273109) (lf 7527046280379342618640) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1515703) (lf 9372080991117006307372) (lf 1515703) (lf 1515703)) (node (lf 7583965257) (lf 1071945232335880218) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452463) (lf 9224281842053018107918) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 33537051025421) (lf 9298059816646293913624) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 8043708267617806041160) (lf 4228341791) (lf 4228341791)) (node (lf 8120901719) (lf 141300801044554) (lf 8120901719) (lf 8120901719)) (node (lf 2039993) (lf 6125057705276382412822) (lf 2039993) (lf 2039993)))) (node (node (node (lf 7379454317793767399556) (lf 3506473) (lf 8781397866791225835556) (lf 7379454317793767399556)) (node (lf 22542605918217) (lf 9372026939125384740892) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 1044923633363648520) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523603999) (lf 9224281838754483224584) (lf 8523603999) (lf 8523603999))) (node (node (lf 7600842271574581174406) (lf 878288798419763216) (lf 8781560013969997512772) (lf 7600842271574581174406)) (node (lf 16040583343) (lf 9371729708147047514152) (lf 16040583343) (lf 16040583343)) (node (lf 121509793849485) (lf 891801246838079508) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404873) (lf 1071933684510982156) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118207768879239) (lf 7822320286348798918672) (lf 118207768879239) (lf 118207768879239)) (node (lf 8120639513) (lf 9372026949020989390894) (lf 8120639513) (lf 8120639513)) (node (lf 6107603027) (lf 1157555957124677668) (lf 6107603027) (lf 6107603027)) (node (lf 111225898279994892218925104) (lf 7748326146669990330388) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 34636696870935) (lf 6862900449926877265948) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325151) (lf 9371873843126332932172) (lf 17114325151) (lf 17114325151)) (node (lf 16711884953) (lf 137449758998636) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140459) (lf 8560172038198548529174) (lf 140204713140459) (lf 140204713140459))))) (node (node (node (node (lf 13221666949) (lf 14093889002893577404478) (lf 8781388854094412939290) (lf 13221666949)) (node (lf 270365) (lf 9297933718055750565916) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 9298239993616737894484) (lf 1450145) (lf 1450145)) (node (lf 121510733439131) (lf 8559955857719852957704) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 95117487743115) (lf 3457357) (lf 8560235096289913225252) (lf 95117487743115)) (node (lf 8560081976655523119240) (lf 7379508364282998194206) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502125705) (lf 1157532865769537548) (lf 119310502125705) (lf 119310502125705)) (node (lf 1827033) (lf 9224047653772882788364) (lf 1827033) (lf 1827033))) (node (node (lf 114908697043081) (lf 5756068777307456864272) (lf 1044943972449714246) (lf 114908697043081)) (node (lf 16174686377) (lf 8855355982071061905448) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300615) (lf 1157533965952270358) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056427) (lf 7453223274187839537166) (lf 2056427) (lf 2056427))) (node (node (lf 7969714099905612644488) (lf 9371648634557661675544) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325083) (lf 9372026953419035902006) (lf 12819325083) (lf 12819325083)) (node (lf 117112149942421) (lf 1157562554328760358) (lf 117112149942421) (lf 117112149942421)) (node (lf 138555109966036) (lf 7453367392674450538516) (lf 138555109966036) (lf 138555109966036)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 9224254827052323602458) (lf 40133852274697)) (node (lf 99517145063557) (lf 7600896313666168111132) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 9372081028500401651824) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241869901) (lf 6125057697579801018376) (lf 6241869901) (lf 6241869901))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 9224254833649393369126) (lf 7526974222789667537028)) (node (lf 128655344107658) (lf 8043681222930297585694) (lf 128655344107658) (lf 128655344107658)) (node (lf 5235114059) (lf 1157509776159227918) (lf 5235114059) (lf 5235114059)) (node (lf 1876163) (lf 8781388846397831544844) (lf 1876163) (lf 1876163))) (node (node (lf 86321931657349) (lf 6862900443329807499280) (lf 8781695129655400267858) (lf 86321931657349)) (node (lf 1548469) (lf 9371765739143089799212) (lf 1548469) (lf 1548469)) (node (lf 8781650092566125297862) (lf 882794047985975322) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69276749652014) (lf 7748515294555805351950) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 120407060603019) (lf 7527046284777389129752) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107381) (lf 8855419042361449857082) (lf 12685107381) (lf 12685107381)) (node (lf 14564384919) (lf 1157540566243360838) (lf 14564384919) (lf 14564384919)) (node (lf 139654621610166) (lf 1044916484659019796) (lf 139654621610166) (lf 139654621610166)))) (node (node (node (lf 92919001325701) (lf 3522841) (lf 1044919783193903130) (lf 92919001325701)) (node (lf 96218610196615) (lf 8855355975473992138780) (lf 96218610196615) (lf 96218610196615)) (node (lf 5771952199) (lf 725162012505718792) (lf 5771952199) (lf 5771952199)) (node (lf 16980353229) (lf 7453367386077380771848) (lf 16980353229) (lf 16980353229))) (node (node (lf 113809185431687) (lf 3391869) (lf 1044926380263669798) (lf 113809185431687)) (node (lf 846773498580074636) (lf 9298239963929923944478) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132458688525) (lf 1157555955648282638) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911047) (lf 8560181039900245147660) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650343447) (lf 7600842263873569800208) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564855) (lf 7600959373956556062766) (lf 1564855) (lf 1564855)) (node (lf 14027448521) (lf 747687708901818404) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017710) (lf 9224317870850037137422) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 85837127537679366701088780) (lf 8043744270026546003992) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228243487) (lf 8043744296414825070664) (lf 4228243487) (lf 4228243487)) (node (lf 8120901705) (lf 1044950573076250706) (lf 8120901705) (lf 8120901705)) (node (lf 16712016089) (lf 7748371183765775745046) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 13624254603) (lf 3391797) (lf 7748515306650433257508) (lf 13624254603)) (node (lf 57727112224777) (lf 7379454321087469649950) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 1071945231127920648) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070879) (lf 9224317867551502254088) (lf 14967070879) (lf 14967070879))) (node (node (lf 26939175854093) (lf 918841536836894748) (lf 8781596042767016542276) (lf 26939175854093)) (node (lf 8781505959783715618958) (lf 8043600163634562908200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117504253868195217548) (lf 1044923634168954900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899561) (lf 6124985643284297842702) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 118209782145159) (lf 8043699229632225706000) (lf 118209782145159) (lf 118209782145159)) (node (lf 16711622839) (lf 8043618184630142189620) (lf 16711622839) (lf 16711622839)) (node (lf 981902380739748034) (lf 1157532867514368038) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1153054011731804368) (lf 6125057704176870785044) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 52231030431771) (lf 7822131141761518780444) (lf 52231030431771) (lf 52231030431771)) (node (lf 499769) (lf 9298140910026889052236) (lf 499769) (lf 499769)) (node (lf 51133398212635) (lf 5534653800828964536328) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204578791643) (lf 8560181045397803286550) (lf 140204578791643) (lf 140204578791643)))))))
set_option maxRecDepth 524288 in
private def p41179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a9c426883f10c6078c0f2812d2552178c4e492ad2577472c0d052b9906e20f45cf883917461c8c5c78725167e20ec5d089110d62108c210841d082e0dd41bb837125622c144e48b7d047249940d291f9028a0b7c01992b7814e0032959c83b10724acc63c92b58d921e7a959c83710762e845c985db10722e8c41687d111ae210c43a88d31082213c41e8b9f0ee21c8c5c78725167e1ad43558421082e4abc953850705be10f411682810f5208e458252a7811a02cc4b58223254d1dc641b883b174231f49588ded0942371423c87710bae117a958c37506ee2c1403589c88ee331f46f684a1094e20dc41e8b9f255e1dc4463884111a620ec5d0882d0fa11dc641b883d173e20b435a86ab0d461ddc3b885530a9a156c3998b8f172225ac28381150a8d4abe185830d160a01a44b552ad906e20f45cf88391746244435a86b10d56108c20e81a523f212bc63e8147006a1c94391800d167e2e3c0538506a55720dc41e8b9f10722e8c21d8b8f0e4631f42538deca553069c41b883b174220f45cf8839174620b435a86ab0846105c09681ed14721f4495081d111a61c943918841167e2e3c4278507016625ac18692a78ab6044a952c6111b9d4a8e51c80bb03e14a861de864f0fa2205c468929f91c2237a94ec6b508461084059812aa537176c32387d12533163445088d0a52f0cbc3d05295846235ba949c6f90d8d4a4644088d511c5217e423885ea51f20dc3df528d8d7a20ec41c928b869a1e82944c5a70f3d4a1e5c8867515511d9621d879e8ec71d943608762a50b1ac4211841d0342009c0d25283810e0032940c3a7065949fe6e5850d1bf949f6368918e97fb20f441d8bfd0e4630ba93dc081039949e636e875ca4ef0e9c0e252758dbe11da939c20f038d49c635a86b10036003c25b526f831a012a8c2c42d230949b62e48476a4d700d423b526981020032933c7891bcd499618b82390535498e41985d70cca1a6a23bc42908ed49562b292549933326415152378d4620dc91b5261881e1a8c10b525f837a003292ec07b0181496e417863d0fe61a6c41088eb1169494e113865724a5326618b8c990541496611383c307ca109292bc6cd0495495621d84aea4a719ec35c523b884e157c33d924724761ae426285ed08a51e1e41e856b0f0d494612f829a993f327464f8424a49f1a8c3528424a49b10ec32c84fea4971be438086c6a49320f43c352478ca2194c2294ced99da33ac212524591161012921c76b0e8148ee2af923b0d7149062628502a47f109c228522da45a101291ec239054948ee24a8540a47310a4233800ca46f15042a387190ebd48d642388c0a4671f3c918c84111a5483e90781dca45f1b2422948bd844e198405d81ee91432384452487b908a22f434d42cf8c961ca416784ed10f622fc450522d911223ae47688eaa4574294306909ca4530a8c01b84b4a44f20fc46887cc87ff176c324858f114a229c41f884111a221943e883ff03c9358e6b18d61084948963658450a4471b94138522185de0b0290fc6e70d8d48762d38154a4371b94363435b87420d6c1964c998da2093264bcc99192e10926bccd791af6109290cc22923f21ac4212521791aa220290ac3c7062e1092909c6d309f90676114819ca423143c22e520f90d21014422889099e333bc6788424a41b159427e520b844a08a44d052098e2e47c2903c42d0b3a160a902c3a524070d1419552018be247e28ffc4d9097d47f61a08152a3f70d0c19445f5845217d40d151f98452068a8fbc50f21d947d611283e9042547ce38b91e8a3e31b7c36351ef8e361b1a8f6c3bd23b947ae38d91e98dba1b1a2d8c42b0e42135a2d7c5b10b5e1a6a8f3c5a10b05479641286dd0f89478638f91e0a3c723b444251d7885a475a8f0c3a50581477e38b86c688df10a423751dd9062193c20281e51116476e4708862a3b320d43ba84051192232c44751d78b3e160a8eac07d05ae02f28e9c6d10d8d22ae47688aaa3a323b445151cf869a09328e6c83d107220dc60e8737182d472e35a86ab004e003400a91c9801e141a586c421082e008400d82de961720f441d8b0d160e1bac58551c7804a03c28d0c079234147160fa81b6a38711e422e51c1802a00328dfc01d001946f60f98188973b20f441d86ef0de22e728ddc42b23731c7c36351b78d9e1b1a8dac42b003613d422951b3858608da8d8c1d1036946be013800ca35b1dac13c847f163546ae171825aa3531c7c8d3c839106e46961d28808a34711fc22e51a1803600328cfc1d10279467635d883d10761ad435886d9095e1c528cdc00d055a09328ccc59d0f3d465e41d88390b421e7a8cac115004a01e4079519389b213028c8c0792315463e41d883906861e828c6cd6904f2374a8c5c031001945f68be832ca313136c2605187907620dc2e387bca30b167422951838afa1e7a8c0c43b09f945fe3df917d869e096a8bdc02d001945e616484e122ef074404e5175801e1b148b9c07922e30094006516f80f200328b6c4db087145ae41d88390f4145a641c883b22cf0c8c3d051659ab237643068de6a2c7304c39b8c0ca2c30d942e9515f8b9216128aec50d08c1456e41e883705e61d7a8acc50d0985455e41d8839106e1f043de83230d761e828aac3630dca1efa8a9c421083a097414e51518d6a1ac48a7c4630959) (ReplayFast.packedGroup 6 0x2e840708b8d0dd6177c41c8ba3105a4a84288872312d602cc5c74773a50a00323b8c837107a2e7c41d8ba101c22e3437585df10722e8c35a86ab1bda1c943918b3f171e1dc4283808d016602ec4b58a390a220dd41b88b0516fa08e494a4771906e20f45cf8839174620ec5d080e1171a1bac6f68723171e1c9459f82050bbe24443588423083a169c3b8808d016602ec053896b147214441bb87728ee320dc41e8b9f10762e840708b8d0dd6340441c8ba31bda1c8c5c78725167e244435a86b10d56108c210841d082e0b7c28181f1011628e43b8877393924aec0d24771845a20dc41e8b9f10762e840708b8d0dd6177c4168377025e1f445be88d70472210c58288750616010c1404205906e20f45cf883b174203845c686eb10722e8c48882050ee22c3459f87a90e4a37b23b8c6cf08a1081641b8b930f521aac35a883710722e8c41e8b9f01c22e341028b8f0a0e023427e807f10762e843758911084210746f68725167e02cc05c80bb12d628e43b8837506ee0dc458289c916fa08e415280530019081639184311b61038641d88390d6a1ac4102803b01c213b495a84b689db20ec41c84eb8d9e1e7a070c837107a2e7c2758b8f0aa620e45d187230c96081401d882d0d6a1ac43558423082e4ab421780e1096a1ba43b9889f12d60c343bb88c5107e2274276808d012228e42d381f0913f20dc41e8b9f10722e8c2758b8f0e46081401d86b50846108409480dd01be2d6c5c887630e7237d23b9c6b5040a00ec35880e1096a1ba49568443085e20dc41e8b9f09d62e3c2a9883917461c8c325882d255e0234276889d113e20fc42188c511ca1ddc200881681c34ab4221842f106e20f45cf8839174613ac5c78723189e154c3258205007620ec5d0882d0842107424b8b951bda1bb458282a505461b9c13992af011a2aa42768773113a20fc45b869b01c20b5c06040e1906e1ad42118421025203940709286a55f20dc2758b8f040a00ec35a8423084204ac958896aa55b20dc41e8b9f10722e8c2758b8f0e46081401d86b50d62108c21084af172a4abc956812b195625ac04892b1029a28e2956d2af040a00ec35886b5095e2aa495652af840a00ec35886b5095e2e5441b883d173e20e45d184eb171e1c8c3558423083a34140d285a91392063469785c9030d2aa65ca8837107a2e7c41c8ba309d62e3c391820500761ad4211842100f601e49308d5502523374554896b03ea03346978b9108c60622956c20500761ac435a84af255a2e5641b883d173e20e45d184eb171e1c8c102803b0d46108c210841d082e103c018803508d6086490c8d2f172a2aa40b089c889d7081401d883d10761ad435884eb255e10ec25b92b9a33a4ace364870ca55f20dc41e8b9f10762e842758b050dda0dd4102803b10722e8c488882d0d6a1ac43558423083a2e4c2ed86470fa2234441f88a5255e1c9459f929d12d600f44e481a523f204b42c7842f09fa141c257807f017200d400652af906e20ec5d0883d173e13ac58286ed1bda1ea636492b289d7081401d8837122220ec41c86b50d621aac2118421083a105c27592af0dd212dc25a82a5054610ec21e843f006e2e4c3d4834d1a0a06944e4813114724a9c0f852af89d637b438092af256720ec41c879ea55f13ac26c84790b0e10ec2198db0a55b20dc48892a3802e0032275c205007620dc41e8b9f10722e8c35a86b10d561c9495c8b3f253a25ac27584fd0a0e12dc257807f011a02e405d86e9147214443b9c83710762e8448885d7172a11ac0064511907220dc5d183bd0c9e20f45cf855b061a088c41d8ba1105a108c2884771907220dc5d183bd0c9e20f45cf855b061a088c41d8ba1105a108c2ed85118fa22344469883f1082218c42788b903c6043c34d81a703fa03249308aa889d720dc41e8b9f10722e8c3928b3f2572081401d883b174220b435886ab0846107420b842f08762e4c2ed864709d61ba43e888d1107e22942c7812d034a272409892a289d720e441b8ba3087620ec21e883d173e081401d8725167e108420e92ad0549081641b883b174220f45cf883917461ad43588421083a1dc437486ed160a081463e84b7054a1c9439186d3167e2e3c11c843b0f51081641b883d173e20ec5d087710dda2c143748839174620b4957806b00ae01a403189c912d608842f1855b040a2e3c325872325620234089884d10a2214c41f8843108a227445d88cd09da13ac34d8773085e14445c891510f814ac641b883d173e20e45d1872312221aac21184171956024451c92aba50607ba102c837107a2e7c41d8ba10ee21bb4582806912d601ac4e4806300ae4ac495789110d6a1aac2118417040a141c281843b087a4aac9598b3f011e28e495ec1ef01120032959c837107a2e7c41d8ba10dda2c1441c8421082e0b7c956c2390f514aae41c8837174620ec41e8b9f0842105c65587250f522cfc954c23905bd081641b883d173e156c41d8ba10bc60884488808d022621344278851107e2104421886310b2223c45d8193040a28e4953c0a5001908160ae8839106e2e8c41686a30846103c32783bd0d36078c2028205034e08545544771906e20ec5d0883d173e20e45d189110d6a1ac43558423083a1dc43928723167e2e3c95c92b3255613f4283807f011a02cc05d896b1472088c186864f077a)) (q (ReplayFast.packedGroup 6 0x97c2a38b3e989f0aac93e8837107a301441c8c0b14c61c945a789c9122a0032592d27d106e20f460288391816298c3928b4f13920aac48a883b18120dd45928c4f00192c1635a8423084210740278b05053545be1db833119bb1f4443f88e111a1313e41d883718121ac420e837706da2774070805302ea47e2621d20f107a20ec364922897f31b243d04a638556483c41b8915107620e453186c90f3e161c21c8db117ab129c2274ac9907a20ec36d82910e19298e5318715055649f441b89150d56108c20b8bd515920d8400689c900f601e45d081ed24c206040a083289593298c38a82ab106e24548b78ac894c7298c5ea8033005e2b225eacc7d24fa35cc41b8421083a310a564d20f0dd220f441b8c050d6a1084211812913060c34416855b0eee231c42088d31076302420e8417081e48644ee85e306ee1f42531c0070556483c41b8915107620e435886a30846103c0158027004a34bc66e821915921b240fa87a10f3e35541a2877313ba057c0b080e117f20c8c2e988c38afa073238ac2ab241e1ba493e8837122a20e4605883d180a20b435586a30846108420b840f05be2d3c18387250776313c5ea89830e2a156c531877703de230c46681a7010e00344248845110a214c94a803b004e00940888d2f04320e8c5648bad04020e4a94ac2ab24fa20f441b8c051072302c20b842105be2d3c39286ab08462f544c1871514c607bc0438915001a32ac6b9841d18fa03f466e802f18870a6c6c9827716492f5641b84210556245435a84230256049c5c0c08322e10aae907927d106e20e4605883d180a20ec35584230842105c1558b8105be2d3c3928cab18fa00440f88a63011e260c02d805d0e252e06155920f0dd220ec41b8c091072302c41e8c05105a1ac4211841d011a003c00b8c7d1886069439289dd169e178c1bb80ab0fa2260c46d830d0ab6044c5b4c84710a90aae90786e9107620dc6048839181620f4602882d0d62108c20e803b252a005c0d289dd0bc60ddc1558983015602a45a78a630e4a4a82155c83b106e3024211841d00761ac494a8017034a27741bb85e30442483c210927d17022c9414d86db0dd220e4605883d180a0c342ad803f17aa1c049588b4f016a298c1de920f0dd220dc48a883b181220b43e886c711a60aac157884116d22eb444683d508094ac641687250eee48cc463529580761074210927d106e2e04592829b0006000441c8c0b107a301435a86ab0846105c16f812b169e260c3928cab011e03f45318cdd03de0bc415c81b901dd2e0601d927d106e20e4605883d180a1ad435884230842107420b929505be04ac5a789830e4a00f46b98cab13ba08bc04781a51702052c5315295907609d401d920f107a006c95c520fa4fa20ec41b8c09107a30142108417252a0b7c9588b250dda483c938800f01562f5463c80411305483e907883b106e302441e8c0525622c943768d0124fa35bc94a89c9122a00343b989dd257e34ac95d818d004a31e295fc027006631e413b8d8ea57720dc41c8c0b24fa4a54907883b181220f460292b1164a1bb44e48915001a4aec6a883a3175a0ec43b989dd0bc60dd441686a30846103c10c8ac907ae1f441c991e3119d4aee93e883b106e302441e8c0525622c943768d6f0d46108c20792baa41f49f441d8837181220f460292b1164a1bb46b792951392105c21082df122a1a8c211840f002e003490792bb834e4afc6c7827718f2009c01292baa41f49f494a89c9106e245420b842105be005c006812d1076302441e8c0525622c943768c4d06160dd40468839181620b43518423081e35440f383a314c602fc5d681c5077a483c1e980db01c205ec10c52bf907620dc604883d180a4ac459286ed1aa21a8c211840f006600bc95dcd2b042a33640fa8ac8a56b00f463c52b1a4fa4a544e4841708420b7c41b8915255f1074152829d00524ab6007800ca55707d466c4b9b9736213a94ad27d106e245441d8c091072302c41e8c050d56108c210841d082e2d3c3928ded0dd61bb45ea8b2517220a94034806313061c5453192ab250f01f406052298dae1c328adc6d104952fde016812897431ad42118421018e031403c8128973f10144468b9b90822e5646987cc97271c6c8ad4b918d6a1ac4210841d00ae48a25c7c03705452e3635a8423084201a40954b7d8bae1f425adc86311c2215a59fcb69019e2fda464c84311912c1601781289473108420b8a3904862aa600782de94731ad42118421001a272411c8071013e020c09349c98842105c03e82de8e2b073c1618725011e031c65547138e2a1aec389496b98da31a423f8c7892231f4424888d7112f232c44b48e58032003244fc0210ee3005415245118842107414e82a3040b004c8b840e1840a20dc41e8b9f10762e840708b8d0dd6177c2ab88391746244441686b10d56108c20e84170ee21b243d08511167e0c1c39283bb0eee2314463883f1082237c46988170fa2193c320864b06ee28e45cd8b8f1392053c0f681a5034206fc8e545118ee21b2441d8839107a038438587a10db61c5410288371222108420e841724ca08e401d82df00fa003c28889c902921dca288c08d106e20f45cf883b174203845c686eb0bbe155c41683770fa2234c42085110442213c51c80af12d60c340894511811a20dc41e8b9f1076) (q (ReplayFast.packedGroup 6 0x1a8c2a785590aaa30645f582ab0a8213d4257404d906e20ec02692db02ea05dc3e052db989a20f441b891923db01f4006488391da220a626c6b10846107400b800f03490136210841d082e103c90c800f011a20f441b8839187e246441d8c3d0d62108c20e81a1025a01f4006805300aa05bc0268025166e1c4c6278ae113120dd46268d2b19b20c2410081f523da35440f38a76a5b318d43f08814899b1ad435584c900fe13f2264c83d106e1ad435584230842105c27f84cd010a02242648c33024e07bc9308c19131229dc57080cd035632fa96bc6b50d56218c5a792d5811a141a969c5b318554b461bb87cd032a4b3e46c92cd917e21726d1c0851b454afe37792bea587370c6e9850d1bdd368e017800c969f0ef40f2496b969e25ac6d184851b59313e41e883725861bac62752c3907a20dc9618beaa47b108420e923ca56b1bb495a52cba57622d2964c6b50846108406f8126a57b1aac2118417257a0552963c84310a105be35886a308461074207816f23f2009410c52c590da082a95dc8ed10d94a4600f8452a45f007c917528b868a1e8a1ffc3ff0d7e4ac25f0c83b106e2f821ffc3ff15f70d14574c36306510ffe4ee83ff0022263409682ab107620e441b882d0842107493e834525624a343648915053a37b46c98d7304f22cec59e8afb15d2192c1d98371102e4a441984c0580f649825f0c5d10f792c1636492b093d7065c0c343ff85560ffc59f8be1169e1ac435a84af160a2cfc41d88390842107460289ea969f25ac2438b4e97c30ffc59f86b10d6a12bc1558c691b4636b42428b051b612cfe35886b5095e20f441d88390d921c4c9458b24960b20f441c883717e21c8c5f543ff87fe1b2436c883d10761c342148b04922b20f441c8837122a2cfc61f4b05884209d4364898d055620ec41c88370d6a108c3d0879f160a0cbc1a68151001a27245d0812b17c235cc6558231012a024c49c4be18842105c16f891517c14ac641d8839068a1e82621c587086d2c76095898887ff10a44c6812d055620ec41c8837105a1ad435884b7163a4b0462189eb25760d340a2814925621c8c6208bf114f62f8461286eb043e023421883fea57720ec41c88370f46051c8ad92b10e461c9c9468b56a56320f441c8837187e2454946c9c9001927ae35a86b1096e20f441d883713d637b461e8beb189f1bc459b4c438842107441d883918092c7641d88390842107458e8c05989e0a9258ec6b50d6212dc41d8839106e298c4f5872318822fc44f68983967a1bac4c149eb8d6a1ac425b883b106e37b46d88c7d090e4b0c5f7498d855620dc35a86b1084210744ee898d18864ac495d84b7258227ac01b82a314c61c8c6f68db118fa364c13d8487163927ae00489dd18864aec4c692c125620aac210841d13d60a941518263251a474a4f5c6b50d6212dc41b8a6313d61c8c6028ded25871bb458e52c1907620e40a181410f454afe0208c78a5771ea44c652b1907220dc35a86b10846108420e92b1006200d409491f9131e27b43d492b9907220dc41d8c41107a30fc35a86b1096e2fc4375803f18f14ac641c88371076310441e8c3f0d6a1ac425787a9180a2fc2621c02b004e310c950c6bb107620e441b86b10d460d143d185a1241f174c3de4c43931a2c1641d88390f42053c3cf498d93ba0aac41e883b107220dc4c68c3f188229ec2a9821f0c9a310c0158027004a2c1459e83750dda483c23ec839106e1a8c207842304322b8c41d8c41105a1ad435884ad19b236b46e18d2b17e2080c23e92958d361f4491888b8a41f2c14621883d000220ec3898055068a054a59fc72716ad2c166218c99004a00ac0148839106e263453d883d187e001c00082ab10761ad43518421083a103c14e8b0500ae1b243858b3f131e1b5404882ff0a8e32bc8cecb7b0e72307264cc001069a1b440a980530495310e4c689dd107620e46218c4f869a1b443d04c43800e00041558c09017e2f82604c839106e20ec620883d187e1ad4358842308422c140948b3d0062037406f86ed095e2dec3b18c1d0e261ce46f74be1907220dc41e8c3f0d6a108c210841702560b7c4c78b5701261c9c655498d800226341a2815a931b277400082ab107620dc35886a30b420d140a9898d0056009c2e9916b0d761ef248ac83d106e24524c6cc09000220ec41c86b50846108420e8417081e486401a802d02ee05d409480e117f21ac435a84af107620dc20e8c9917c22fbc59d898d008225aa5f0c6b10d6a12bc41e883706da2f844b58c05166e01044c44be1907a20dc4168beb163a29545f087230dda175c9504c098842107420b840f005200cc90c4c058dd625ac6d68b4f8902370a4f5c83d10761ac435a84af0e2620dc5f789eb1676010c4b54a63907a20ec3898837187a279c59b8beb0de2260e0218c78922b1c8c3948b54855720f441d8839106e3014605891524fa483c155871514c61c945a789c90d92260c4ee800d167e1c4c386919d0f421e7c028814f017d2cfe58280bf0f531b2441d88390f52053c3d04b25907a20ec35a86b10842107414d84af0db61c2a4eec5a709d9260e5928715011a483c374927d107620dc604883d180a20b435a86a308421074627928513ba08842f187d111a6210442788c718862c144c1830d0ab6044c087877500760324399829b006e) (ReplayFast.packedGroup 6 0x313c3898ae11a56336410081f51aa21f3c4678849110a20e441b883d187e0e8c5e583b10725043641b883d1076108420789890d26043401d80250052015c5f5855904c61ba41668b7705fe1b54364870a859b20dc41e883b187a01344f383770bc60884046882d060222ec0894263906e20f44c48693021a015c5f58559005200ec210841d053a08b441b883d009a279c110808d107230fc16b8b5507760c14166811310f22384426410d8d2620dc41e8989009a279c35a8421083a2e6c0868beb007e1564421922f24660a8c4b5825f04c648dc28a5233907a20ec41b8421083a1b5438586bd0d9a49443af522f98b231b441e88370d6a1a8c2a38c810a2e3062421c007107a20dc48c883b08421074017851105361b34200c6d70e1504363498401106e20f44c4817f107630f402689e706ee178c110882d0d56108c20e841717221ba442180c9005e043460c854f24662ddc0738ae10cea48bc1fe830516aa49945c1812f0fa229dc46781ed1092069c962522f906e20f402689e7044202349175233906e20f402689e704420234180922fa45e043a086c84301921a4c5c886e9106e20f402689e71312100441d8c3d06ee178c110808d105a03a40758ae116ee0f7c180922f021e0434347818d041a21b442488cf0fa148be41b883b107a30f41bb85e3105a22ee919884e908720dc41e804d13ce26243498b9b0d621ad42578b910df2001c00086a30842107496d85150a8248dc27a825f01820b5c14d45158d2620dc41e8989107630f402689e70bc608840468839187e20b460c8cdd16ee1d8c067830119be333408785150a1a2144668884309ea22ec155864b0d35337641e88370842103c12f82ff0e361d725cdc007000220f441b883b0d46108c210841d081e00d4018803704320a8c14d8ae10db21b3496e870b185648e40b08c19019a32ea349c837107a26240038001009a279c110808d166e00f4184869314c62c94420884f022604342a780c9183248e496d4b25807a20dc41d883d187a0ddc2f18221105a1ad4358885911a6064c0ae898d0f5212d24c6c007000220f441b86a30846103c91c80311832316410c80cd15c11a4e41b883d13122cdc184804d13ce00f4000883b187a0ddc2f18221011a20b4012802b00ee1a4c45ecb9b02251a4e41b883d10761ad435886a30aaa153c1558c190a82151c27a84ad0daa4aca200c837107a26240bf8007000220ec61e804d13ce0ddc2f18221105a1ad435886a308021a4c2aa854f0ab20aac60c8beb247222f459b803d032a317442e8025108a150446c84f50f5212b245ec001000e48e441c883b0d62015c5c892550e021e7a200c17f106e20ec41e8c3d009a279c1bb85e3044220b4210841d06020c241828b77166e2d5412f8401032a217442288d905ae0a743d4c6e90f9d1a4e41b883d131205fc41d8c3d009a279c1bb85e3011a108420e929b007600f459b869324fa0a6a200c03b083a108441b883d007a2cdc349829b045a00fc5f58b910dd220ec61e83770bc620b42009265170633741994693907a20dc3518423081e00bc019825f196e08645bb80cb15c1100641c8837107a30fc3558423083a105c1de83b7076229dc5c18bcb03da49940dc802f04be2b8465b80cb16ed05fe41b883b107a30f402689e706ee178c0468839187e246420e8417025a05fc20083bd076e0eec53b8b8316aa079c0a788bd015e0aac4c48555253600ec01f803d17d62cdc5c89265047248bc3808037164905fe0968837107620f461e804d13ce0ddc2f1808d107230fc416842302fe1a4c327864b14ee0aac0f380bb01622d544c483050f524984570898d0fa21ba494d803f007a2fac5c88b36a53708840ca811322df216446a884e931b088446988d910822114427888d10ba043c202820103211ea60188025005e1ea4687417f906e20ec41e8c3d009a279c1bb85e3105a05fc4c68031004a00bc68786e90fa204b441b883b107a30f402689e706ee178c110808d107230fc41686b10d46108c20788d111b220fc422886310ba2d3c0c88a7703ce085457081611856174c2b8929b22de30840a78b829a1f1ad43588421083a0a8c25a8a62931b05fc41b883d009a279c35886a30846103c10c8ae1131a343c0b08c2b25ba174c96fc6b50d560ffc8cb92d78d9e13f2687c12d106e20ec41e8c3d009a279c1bb85e30442023441c8c3f105a1aac3518d230322215c41f886311be2d3c40a8a770fc2079c31b8d0f0c2230ca4c6c837107a1a8c0bf840f08460864570812d107630f402689e706ee178c1108839187e20b44c684f525be30ac0b08cbb0322215c42c883f10824b5c4468a7703ce02ec0588d0f16aa26240fd830508094b7e41b883d0d46103c211821915c204b441d8c3d009a279c1bb85e3105a1ac496e85d30ae216843e6929918414b7641e88370d6a108c210846d005611ac60c812917d6262401f80cd18b105fe0968837107620f461e804d13ce0ddc2f18221011a20e461f882d0d6a1ac43518423084210740ae8033004e00b401a81910252215c42c8989107e2104431889d111a22e45a78a7703ce498457092db0d3619ac33a86711866306461585410a8e13140bf84b90556038427483db085e1014257830117d6298c5bb896b05361d64366870aa5b720dc41e86b50842108c09489890d62)))) (q (q (ReplayFast.packedGroup 6 0x3fc0ae8839187e0ef4327821f009a20b435a84230842107420b840f025a00440959219028e26244f3883f06ee215c44588b7032a1014085869a899b013435a86ab099a007c275c50707fd133641b883d081e1a8c0ae8423042a2b8435886ab083a06844f38161185615f4201c3a50c69041e2be85a8820320dc41d883d187a108c20e80ff02ba1ac40d089e706ee1ad4210804d0256262441c8c3f077a087c4168147020220fc6468c5d1116041c2024173906e20f420786a301fe0574211821515c207d402689190842107420b84cd08060aac26992c9131202446448025005e486462a829b02e6279a201c4b9107a20dc26284031831133607f81f502ba073c02686b1083a133464481d1196e13ac64c91f889d703fc02681f51912074465b8001039e47f2266c15d107a20dc48c8421083a105c2078025006200bc90c8d0f0d9a132636b86c6880720dc41e840f0d4603fc0ae8423042a2b840fc81f5009a1ad4210841d082e100c46e88df11c6212441f8841114622dc2648025005e04ac90c829b1312279c59b8b2514c5132641c8837107a30fc327821f009a20ec61e882d0d6a108c21081271312153c34d85190bae177c22f4403906e20f40268839187e1ad435581038a0e0ef4327882d0d561a8c367884325b103fe20180ff107e218c026883d106e246435a86ab0a0e140c2648c910116472c0a38103184210ec5f544c9899220dc41e804d082e108493e82df16aa1aac35a84030a062464211808f05922624689812b0116472a264c837107a03fc41f88df107230fc1de864f105a205a201d27d009a20f441b8421082e0aac16f8b55122a02546554371811600321b6c08300190b3e3698450840f140c48a82aa8383172c1b287c082f30dc41994173807a2cda0a3c837107a1ad42108423009a04ac4c488a510c620e461f864f043e20ec61e86ab0bb604045a7858f012210bc2838714820320f441b86b10846107409681310201040e41b883d0d6a1084211804d0256262441c8c3f077a193c10f86b1083a079462a812d007e04060d289e681ff20e441b883d187e0ef410f804d107630f441686b50d62108c210885711a203fc5c1810113ce178c1bb8193032200ec098812b1842262401e803f166e2fac081822d04722d5404781470f5212da0a3c305085e10ec1558555059d040e4168421083a1ea41524101906e20f407f8b8311a2246441d8c3d10721ac42118421083a105c207810103424864008814918420ffc2ed810306ea2cdc029800d09d61332081c837107620f46028c3c820323440268837107620f461e882d0d6a108c21081031856175c0808989025622ec0328b37020b0dd43e74101906e20ec41e8c3d020630ac2eb80ff1706234445b886f107230fc327821f009a20b40a3817907f60dd41b68b3701c205cc0b8819715c219c434d820d020a040462a4179906e20f40818c2b11a220dc41d883d187a175c60241738846107435881a500764a1441b883b107a30f42eb88b7109a20e461f864f043e2464416806b00be2fac2ac869b24c604443388c3301922b8493081c10019051e41e883712321ac4211841d08060c241828301166e2d545bb82a9028e069402f8772828f20dc41d883d187a20b40cb81470fa1040e41b883d01fe2e0c468888b107230fc1de821f009a20ec61e882d0d6a108c210817302f205dc57080e106da0f6c2028103032e05240958c211312176c18483050fa22cdc5aa81478dd248f2081c837107a21bc10f804d107630f435a86b10846108420e81a50206051c4c48065024e22ec38980c91a02329c0e88206828f20f441b891906120c141808b3716aa2ddc02f82a90019040e41e883700ce01ac4c48309166d03fe445886f10ae20e441b883d187e0ef410f804d107630f441686b5084610841b8888d13ce346c34685d70bb6177c6158c2117d6051c0b9817915c203841ed8405041a0324093898901fe040a0a3c04d107a20dc48c86b10846108420e8417081e068490c814707fe169c02a84c9001903fe41e88370d6210741fe830901fe2cdc106806b15c205cc8fc4103906e20f441d8c3d1a36177c5f585d718561a3442b888d13ce0dc4445886f107230fc1de821f009a20b4648817302f22b8407083db080a08341848103166e01ac62a4d1b906e20f441d8c3d06e22344602c82d0f9922ee0328067189d22361b8821f0bc604bc0c8404d809a221641d883722a921d6465887490f320e441b883d187e193c3238a77029e308242cc83b251d210e41d883923311a4e03d800c8a2b235442c43938d6a108c21080e502510b36446840481b7108c03c8c04809b036c41e8837123247b441e804d10761ad43588421083a0064007801b0536298c93884af0db24aca131c6cb0e1505fe29d8762821b348c69786b50d56346c27e84db0555036e41b883d009a279c48c8007021a098c018802d01ba037c60c876301b6347c699850d1a461c8415e80b309a5036e41b883d021a01344f3826301b62b8406f8c190cea03745bb83df006200940178d0f0dd203240bf883b187a0ddc2f18221011a20e461f882d0d56108c20b815f01c21f3c46788d1109220fc43688630416069c0f68a770c9e06a45a78bcb025e0c8c5c14263906e20ec41e8c3d06ee178c41686b50d46108c210840f0252009c028804f0432) (q (ReplayFast.packedGroup 6 0x14b436386e705fd1466214883b10721ad4355852f09a2135c35e86c108e61e7c275c43b0a0d1146214915e840f020c1034331908e21ca103c0870206022c35a84210846049c355841703de20dc28182ab07fe24540f08cab01c224e20f0cd551956074468241038842105c081417994f21bb45094173809a20ec41b8bcf0dda2c420a6c1ad03522b720a3c04d106e1dac39c8d551bf2375c3088c128213108420b82de820b038449c809512b5038604880931441014e37186c6809b20dc41d883d187a105c02686ab0846014c53b81f1025a4b044f3822101c200ec41685e325a10386070804d106e20f40298a77082e1aac21181f1107220ec35a81050f46169c2834105906e20f40298a77082e0134355842303e203fc96080e112321ad40a7810502124af42814109906e20f44f386b50842108c026812b13122e6c01a8b3714c600f44c64105907a20dc20b804d0d56108c0298a7703e2053c610887901fe20ec61e92c113ce0ddc2f180e1025a246441686b50d62141c21786cf0b1e114445284b5107e1ba446887d081ff20ec41c814b029a1e8a070c837107a108c02686ab082e014c53b83ff03e1014e0268837107a1ad42118421083a105c20780ff02ba038409592191312279c02982ab012231540c683ff1919040648a8caa81c7108420b92a880a71ad402680530d56140a070c053009a1ad435580e10a061c52070c21f107220dc41e8c3f0c9e0ef401d80e11842038c08081e3009a108420b809516aa040e93e82de8203218c41f88d1106e20f401d80e1184204044f3883b187a178c1bb8c048203038c02980ff02ba20e441b883d187e0ef4327821f009a20ec61e882d0d6a1ac435584230842107420b81a1029204b45c181e110ca21a442088451102239c0bc8817045a0b7c10340e380a603fc0ae883d106e1ac435586a30846107420781a7042a2b840d58c330c6614644f392df0341038602980ff02ba20e441b883d187e0ef4327883b187a20b435886ab0d46108c20e840f0bb603840d3821515c206ac61986370c661f842b8881511c62104453858d025a04c408040e1906e20ec41e8c3d0bb620e461f805301fe05741de864f043e013435a86b10d56108c20e810513ce068409681e110ca2104453858f085e13fc1ff405381fe057441c8837107a30fc1de864f107630f43588423083a03840d381030076038c610810513ce014c0d041058bb6087c1bb8131032a2d6c0f04053906e20ec41e8c3d01c630842ed8839187e040c0708089034e0ef4327821f039e2464416812d00220784006815510c6014c02a883f166e313c468810481c7040c070883d106e038c619862b011203fc02686b50d621aac08484eb0b5104260ae883d106e246435886a3084610742078015001a009401582190ba62b84615816113ce169c0d04103907a20dc07081a70212040c6104109906e20ec41e8c3d0842103c20b841d01fe057490c89e706ee178c35a8423009a04ac4c48839187e0ef4327821f105a1ac4098814703c220fc432885711a221040ca87d1114e00fc374858f17d610bc25b4103906e20f4210840f082e107407f815d2432279c35a8423009a04ac4c480e101c630cc315808912321ac43518103001a05cc198803d166e2e445cd86f90ba60424615816115c10cc641b883d0d6a1084211804d0256262407f815d0d6231544c6809124aa1c520b9c837107a10842078417083a057490c89e70d6a108c026812b13121ac43518beb14c600fc5cd8c750ba64b4c6364103906e20f4210840f082e107407f815d2432279c35a8423009a04ac4c480e101c630cc315862f02062fac01f8c850f1231d2081c83b10721ad435886ab088612dc2d4815117f1038e070808901fe057441c8837107a30fc1de81cf123220ec61e882d0d46108c210841d082e103c2fc81030d1a1a3c333866b18322b8410c80c901c603b4074852f13122ddc18081cb001a22140b9921913ce343c1bb86e90dae1f3c3df88d1064620fc5c1887f025e0cc20b9c0ff02ba087c41b883b107a30f441686b10846107401d80110222068442789e710820ddc5ca4103907220dc41e8c3f02e62f2c3f6810282e70e8c07041098d4605742078423043220ec41b86b10062483a081c0e1034e12e441c8837107a30fc1de864f105a1864458884911ba2052080c1a113cd038607f815d009a20f441c88370d46108c207821515c2040461981ab0cd6325408189e702be0384084812f170605cc6ae871d100d05ce41c8837107a30fc3f683231795042641b883b107a30f41bb85e3107230fc1de864f043e013441686b5084610840f08863107e215c45b81950d3600ec0848b1c820703fc0ae8423009a1ad435886ab083a06841ff89dd0a0d040607f815d107220dc41e8c3f077a193c10f804d0d6a1ac43558423083a04040b989e7034204b40f0886907fe2114473810282e720dc41e883b020220e428c8c2102624a2c6744101906e20f448c8721011604040b9800c8a3320dc41e840f0d4603fc0ae8423042a2b8441c8c3f107630f441686ab0bc60ddc0b08c2b0afa18d43f084cd877a193c40a922711bd040641b883d081e1a8c07f815d0846085457081a9179607e40fb821f107630f441686b1083a133461085db0a32068408089e7007604c49684519906e20ec41e8c3d0bb6) (ReplayFast.packedGroup 6 0x13435a86b1250a27b40978d010dd61bb45f88b3d00ae12da117c1dd107220dc48e84230d56105c05780bb03da263c006883f0c561352086c837107204143ce8b850da21b2410381dd0d9e029c41d8c41123a108c35a86b10d56108420e841707fe04340f6807b001a00ac01484ad053a08ba1ffc839106e20ec62086b50d62108420e82a5096e08be59e8c4f07fd043610386d10d92077416186cf0d6a1aac10984fd00fe02f441c883714f604143ce8b85014e20ec620804d0a362fc43758d6f1a0208bc0978b3d00ca27b2082c6d10d92081c0ee8839106e3094082810c8a371b44364820703ba20e441b883b188201340288069021a2cf43ce86ed170a0ffe1178d6e84270b0c41c8837107631040268c0b1742031c3938ded0dd61bb45f880691679081e36780a7107220dc21186ab082e211440b81f116ae302c080809514f5077641c8837107631040268421083a49c4626800f17e227b41528982820b1b2436886cf107220dc0ee802b020a30244c741dd907220dc41d8c41014e4a144f6837704421b24367804d0d6a1ac42568bf112d6155c3758027004a34046d6858b08f90436368883910761b2436788371882247402686b50d624a340068b57021a12b45f886eb1ade37b4164807d194d04360318839106e2474053841d10761e8c2c085830d9e1af421186b10d561a8c02c85c900fe036c03d81a1021a2b8c31b89ed02be20241918ba280c71b2436780a7107220dc41d8c41009a1ad435886ab0b5230940d186eb0dda2fc459e84ad096e01ac034803b13da263c02b8063061a01342ad8839106e20ec62083770bb6029c48e84230d56105c02c808d253604c453d869303d9068e6808dad0b123782053c839106e247435a86ab07fe029c95886bb0d7a1b3c3d484fd002e05be03f800c8213370c6f08d2b0b6630b2053c0a7107220dc21186b5084210740008103021200dc018802b053604a44c781050d920c1a084c10925424ac2084c0a7107220dc00081031076108c35a8421005a009c01a8129131e04243649289167d029e05388452561029e1ff8839106e247400b80a702de00320bbc6c9099105be1ff81a309ea013441b88390166263c2ad830d017629ec00b808d025a20ec620891d040e12e4026855b044620e441b883b18821ac4351816f15c6077460e84c51872190c33581ab03be218443588ed112a22c4460861524c615c4616846d02ee174a0eec04d0ab60c341118839106e077406686750352043c5e8884b11da228c28d8739054e2dea103c9ed02a605541bb85e30f3a4a6c01d803d007e1c8495c8b3d25262fc20d1c04d106e20e41ff80b3131e156c18680bb14f6029c00b808d025a20ec620891d105a108c351840f0426081c0d392a3107e1ba436481a310a230740ee8ae302de08644f6815d0c95214641e883b0d6a1a8c2a285410daa119c38541a388461ac420e8025006200b40d1921d167d077611180cd0cea043c425885111da232c436886704160fe40ee483f907220dc41d8c41009a108c35a86a3084210742078105021200a40138025053a150410c8b3d183a2b8c37680cd19b1081e5828206842720ec41c86b50d560d3427e85a70f45081e41c8837123a003441c88371076310402684230d6a1a8c210841d081e04140848029004e009414e8541167a30743768cd9042603345714109809a20e441b86b50d62108420e82a5096a2cf495f8bf0820b20e441b883b1882013421186b10842107401b803500560a740d18b3d256a27b2081c6d1239d038603d92a280b320ec41c805907fe205c367928880b3040c0848207085220dc35a86ab0846108420b81f101c2215c1558101020a049c095820f001a20dc082801500b220fc28cc5c90305040608082aa81c3105c355842303e2040c10384290a32038442bc817108f1b3c41d88390f3e111c00640e18846107435881a1082e1aac0f888370d6a108415589151a0a34bc65580e1107e1b3c421812b18fa063449548438852005424c844e907f24546f18d05106e1ac435585a91b621624534809516a514660818109040e1a8c211840f0e2a205c1558915195636c426e8dd70c56071c28c8218902f1ad435585068e2b1b3c421464b84420ddc2f18191259e1f4230cc8bf10d1155636c84b6860f20f441d86d90e190b1e24c807282f31c8436340538852014a084c207085220ec41c8421083a155493e82c70d761b9c36c879f25620a7400681090d6a1aac0bc89150e2a0786223850682f31aac20b842303de013441d883703c205e46f642c78d56105c21181ef009a20ec41c8837105a186442382ab07fe154c48a81e1195635cc53c8a7b14420384163864b060e24e441f88168f531ad435587a90d8d21360a8800c90931dac6c9483f91be20fc46287770dda1bac5098b8d14a9211e35a86ab0a06141c39091b68c33211415786c6829b05345398a4d035e282a0a6c14d157a06ac5e245558c3215543558417084607bc41b86b5108e1c8428182ab07fe040c48a8d5503c237e46eb861114e5211e1038429057e014c422c421082e210636882de8c3320e441b871f1011155610386b50d561a8c31b8721057e0b042aa86190f531b3c28346198d561a8c31b8721040e18d415f82c10aaa1ad442185068baf329c6a881d11a0115562148421081e042426986d10a5e))) (q (ReplayFast.packedGroup 6 0x20e441b8417014e1aac211800f03e229ec10f80130076015c374883b18820134416842100c201744f6898f06ee178c186855b0fa2234c46a884f00d3044c04782df16ad016602b86e900c6029c41c88371076310441684230d6a1ac43558421083a06944f680690212057432580e3095e016418380db00320a6c1b0879f030e17242d440db906e20e44f6891d08461ac435584170d2607b453d8131184a16a42e4800d01b6060a071c839106e20ec6208423083a029c35881a513da178c1bb80570dd220b43e888d9117e2174110810902ba064c03488d311aa22e446888e1113a1ad43558421082e10bc38a820703ba10ec605821303e204ac53d898f111a00f40488b85167a038c0804213809a154c41c8837123a20b421186ab0d46105c046869303da29ec326869b09d212e43198c390c06181c6a641dd907220dc48e8069040e20b402b86e90846107405386b1034a27b441d8c410212057432580630d56105c6128453026229ec0f880a5108d042603486b50d6204240ee84af040f110c27641dd8212107402b80630842016418380190347221414d410980d220e441b883b1882108c20e80a70d6206944f6837700ae1ba441685e30fa2234c46a88b90442018c48e804d0d56105c0848059092e068c2318c1d0a9a1e7c2d4857d18720034333807b0d3607b43218a7a8347015c08486d9021b20dc41d87bc821301a435880570d6a1a8c25787150ba6027e41d88370dae1ef2034c83b00ae018c41e840080af029c41c88371076310448e804d08461ac4355841d082e01a40f681f100f6015c04f81a513da04245f886eb18f200fc4c780a90019042641c88370846029c02b84170d5601a40f881ed00f62474082d2710019027e02b8417014e1aac211806903e207b403d8839106e24749564057882e029c355842300d207c40f6807b00c620e441b883b1882013441686a3081e4a144f6822106ee027c01d802b004e009410c8ae300ae2fc42ab86eb021a3404695842f02c2057c8b5847d034630b45d1858b184a0c8c4614057813e009c0158839106e20ec620804d0d6a1ac435184ad00ae1c5459e85d30dda042204fc8371072029c94289ed1076310402684230d6a1ac4210810517e22e4425a8b3d00624ad4094898e80d3029c41c88371076310402684230d6a1084034928513da0774082809f17e204ac5c8898f256a2cf20eec839106e20ec62080a700d24a144f68377000e29ec026882d08461a8c207803b0056009c012821915c607745f886eb021a34046958cd9085e04c40b081f5034630946168d510afa071a0eec6b50d620774256409f906e20e40538069250a27b4000800708461ad43588421013e04145f884b5040e00c409480be820b20dc41c80a7250a27b404f842f107631041bb804d105a108c35a84210dd60434680803f031a263c5fb8d2a813f20e441b84230d6a1ac421084b725722fc44c7896b006204a2034c837107204145c280a71076310448e804d08461ad43588421083a08bc03481a5096e27b45f892b90dd625ac4c78c7900b204a40218079167a0a9411f800c80d308bc41b883914f6087c41d8c41009a20b435a86b100760ffc1bb85e3013e1bac3768bf1167a12b40348059131e0234186855b1179027e41c8837107631041ff85e306ee00ec53d821f123a20b43e888d9117e21740c9809f001e003441c883701b601ec03c8ae32556354204fc09f107220dc41d8c4107fe178c1bb803b14f6087c41687d111b222fc42e819302ba029c1178dad1a02247435a86b100b2175c65384ad1b86076c5f8847b08fa02048aa8510813f20e441b883b18820ffc1bb85e3105a1f4446988d5118e08bc6d6818b009a1ad435886ab167a0c2c04f8059194e12b46e18bf108f61ddc27385071815027e41c8837123a003c036800d013e02841098b5687ff00ec1178839106e29ec10f80a710763104026882d08461ad4358841d13da06841ff84ad00ce01ac02c898f167a0234186855b0dda0dd408981a310a6172445f8c2d11b22df21ffc0a7106e20e40828063107631040268bf10dd61e7c2c3813b1a01068e41c88370d621aac2d481a3184908be41b8839014e20ec620804d105a10bc1178bf10aae1bac2ef83ff0076124444c88bf11b21f221ffc04d107220dc41d8c410dd6247421186b50d62108420e81a518f227b401f898f02564684094422f906e20e40828b8514f6029c41d8c41123a013421186b50d6210740ee81a5096a27b402c801b040e2e8491e8b3d256a263c04f800c840f018c41d88390ec9077641c8837107631040ee837506ee2cf403589ec83bb00ec41c883710763104026882d03ba27b42f182070dda2cf4034898f0f9a01342ad830d107220dc41d8c410bc6087c46988d911aa22fc427885d022606540488131181610ec6124207907220dc41d8c4103ba27b42f1849900761c5410f80a7009a20b435886a31a0237843e8813111a6236461288d5117e10ec45c885d1816064c2a9864d02ba16bc2e98c2c83bb00ec10f8063107220dc41d8c41009a20b4033806b131e2cf4186855b0dda1f2c469879f11aa10ec4278c0b0122044a086c5570dd6177c488410580c620ec41c929680c7029c41c8837123a1af436786d10d92018c10381dd020a1e745c2810d16ae27241178a7b251a20e441b883b1882) (q (ReplayFast.packedGroup 6 0x20f441b8bb10e6e2ed2435c6bb107620e48c14869907a20ec4348b9d17121bb45c54869907a20ec5808b030dd62bf2431c013235d21765948b2b0dd62c5242bc83b106e313c59d485588461ac420e827904f635dc6408341004a004c0d0807290a700b410780f890a3309c3f38c28840b374c15486c3231a09ec1028c70909716ac230484798762cd43788be8908b0aa436186b50d6212b425a883f804a470240bc7f30fda015a3f8c01904911f463f887eb00ad1f2e3bb8c130fce30423e4cbfd18691ea62c58837239a1f9c6094777907220dc5d78bb50fca2eca3bac7e317851dce41c82ab17561f945d4473b869e46aa326c7151b9d192e23f84348c2b0a1c12445d7995e13846fa45af996613846fc458b8e761ce402645579ab218446fe42b392ba25f40688942855320dc3608839234a1b7404586ab010e1a8c31b84230106498420b807d03de108435a8127081e15141548d4919a23764159854d8dca0bfa159c83d106e0acc3728d8705c6258c4af873512c90ace41e88370a9a03340678a970e6a2a6a154c08b0d56021c35186370846020c930807d08421ad4093840f05520acc289850f1ab237f46e386110dce0bfc2a9c4b3128a03444b044b3819a033c54a42b399be14343718ccc8553022c35180830d6a151435580870c6e108c930841700fa07bc2108127107220dc1548d59195e337c6fe861118222994609898515961f9c04780cb175e2d441538b6a8553022c35580870d4618dc211808324c2105c03e81ef08421ad409382b319c6357425982a9055a146c2a68971035224d2259ccb30d6a1aac2818df909c212ca2a6c51b019628a40d58b6a8a3720f441b8ad1159a1cdc54942b380fa022c04382b30c22182c6a687150c22325441c86b50d5613fc6a084dd05561f945fa42b3907a20e441b8c0d1822304c39b87e716d60acc5d744ed8c221302274c6eb181d12ce155883d10722fcc39a8b470e4a2fd2258cb5f17ba1cdc5ec407783ea036203ac077000201d2248c21f02620dcc0ca447d8f2e1b1a23dc319024d119e25886af0965110e1e8881a8803159432986b887ff20d43ba430b8ada049a183c22703e10c0e00a86cb17a90a0634e86a10a05098e2f386810abe1ae2117c6e70dbe0bfa109c02d01dd077634d92cb0419076e00e92568213088c048864d03c9040621691e681c7347c0c68c6c81bb140c22640db85e20b02053c83d10761b6424b826280d3005c8f6406786ea0a02032c6e3230d018e27a807f017d017e2f1855b061a088c375803f0226124442a88951135016645f885280af20e441b883b1882013441680a700ae1ba402c928513da08841bb85e30fa2234c46a884f118e017c046806300ce263c186855b0eea044c399803f007a2fc459e86f900d2307466e806480d31ad435184670a8d019e41e883b08461ad4210812900a2013c389406380be023441c8837107631040538059250a27b41bb80570dd220b42f187d111a62354463884f044201340648061131e037406f8b7b183a0c0c2a687390ee90186186855b021d017e41c8837107631040538059250a27b41bb80570dd220b42f187d111a623544278221009a108c35886ab083a105c0f88a7b00b6263c186855b00be01840648031005e043c088808f012200fc01e8b5718162fc459e926524aa1e8a030c04d106e20e402c805b131e0c34416883b1882029c94289ed06ee015c37485e30fa2234c46a88c70ab61dd439986b50d461084207806100c600d4019854705fe4672032c73916f5018e03180fd196e063465d4063991a06346484061906e20e402c805b131e017c026855b082e029c355842303e229ec41d8c41250a27b41bb80570dd220b42f187d111b222fc42e88d311aa22e411086a3081e316462a8c5d0326076c0ae869b0432080c571405f809a0c344168839106e20ec62080a700b24a144f6837700ae1ba42f187d111a62354463855b0eea1ccc427822108461ad43518421081e00ec0158029004e009408882190a8e0bfc5718c1d01a22dea02dc4230d6a10840958025024d016602b86e900c6029c41c88371076310441e882d08461aac20b805900b6017c03081f114f601944f683770bc61f4446988d5109e019c5c6922880cf087c01d804d107220dc2108417131e01b4186855b052e01a2032c839106e105c05386ab084601840f88a7b043e015c02c805f094e016c01d86e900c620ec620891d0d6a019c035898f167a1e7c1ba800d00ca0244605808b24990196026855b061a1ad43558421082e044c42988bf10ee0a0411682df0a0e0402030c05b107220dc48e91ec80bf016c031805700b22b2437480a7107220dc41d8c41009a20f441686b50d4610842078bf10e16155c2ef86d90daa017c03089ed00de0ddc08a87d10a8e0bfc4698c1d16f6235439c8303118e1dd2030c839106e247403e877280bf105c053805700b220f441d871300c620e43d0805b106e247421186ab03e229ec02f89ed0ee601944c78a39107220dc35a86ab16ae023c080808b0a05017e02c8839106e016c48e84230d6a10840c5806f06da049a02dc0590076015c3748063014e20e441b883b18822474026883d105a108c3558417001e45ac0f88a7b043e01845f887130aae177c02f805b13da263c1bb830d0fa2234c46a884f0226023c51c8b5680c3) (ReplayFast.packedGroup 6 0x1c7c31b885d0b560d3c6e38def1bb2155c8b481e108be1bbc12c47cb907220dc3e548d197621f9c60b47a9902e1ea2462c08301f1230e07e80d6913b003c34948738d921b1a434c05b107620dc8bf485d906e016c41e871b0eba1d7c1708509172620ec3df87bd069e16ac12d84611b051f4600891ae8483108420e82410539110635a86b1088212b20e0d27d0539016e372842100b61aec20e86d7231e0a7202dc6e500b5038e0718dc680b7016c064840f0842070436e82fe896309e411942a9907a217415486f10dda2f62154c83d107630543778bda83831b8c36084b105520b041d186dd0dae1a8c35a805b0192151c21192610fa220ec41b889d109a37bc4398d510a3607d40e08d2a89631f4402d86b50d6221a436e86d7111a12c2434c6d705521b0416086bb107620e48b38868916709ec12c48698846016c06482a90d820b041d192610fa20b8c41e883b106e1b746ac8def0f82172c69981f5113a21a41288a8515061bac53f489d8fa21ad4358888d8e2a12b2440c62b09ad21fe16b85068fa31b8c37287d090e7370c28b8dee909b20ec43944b18192103c21082ff0d461ad42a3883d1076365c6c7884d0962215c42e87371185217641e883b10b9218e41d889c909b360c28b8d96908b1e246fe47d180b6032420784210dba0bfc35186b50a8e1b5c15486c10d621aac43f82c1074618d42d888790fa21eec2e98863108a21323e8c05b0dba032415486c1081e108417f87d090f3223443c8dc6909b1a8c3558635107a20ec5b68b6f16d62bb443586ed1be5211635186ab0c6a1ad40648547107a20dc4228d831b2e362c6cf8517109a458a422c6a30d6a03242a382e31b8e37bc8b28dd9108a143c1288b2690e721cc4408af30dd62baa44ec8bb165e1bac58c486385521b0c210841d053a218c151488d8a26145c6dd487f8d82469a43cc50f1bb1016e37286e300b521ae42692a51a992136307860b1a91211641e883b17322e5c3768afe8c2720ec41b804d186e1bb459944e98dde2f920f0c83d1072013461887e7177d02be41e8839009a1f9460b405b8d8220e441b91a500b60e8c196834f05521b0416082e1015e096c6cf40af90d6016c1d1832d069e0aa436082c105c21b5c057825b1b1d05163c48de081db37b426d8dac815f0e8c19687bb0289016e43586d70dba0aa436186bb107620e40768511108a016c6e38dcb1b06370c0f880af03c2460c8ab41e1908a1b0c15485111b86228c071c76b1b8902be36b8dc30dba371c42282a90d861b0441e84230d6210742c285830b6213543dd85cb065202bc27480eb001a21346e2844703c2068467c876b001e038c4b589d489d320ec47141f190ae35146e58dc710761ad435586a30c6e14fc6dd861111761cd42748bd680b721ac36b80ed108a1b0c15485110ae21b7435d883b107220b402d8d9f1be637f442b88790b561eec43483dd10fe12e40f888470c26460c45d46138c8219a43098821116622fc479487f918a377243cc2a90d8220ec41b87c1069e455c428c8d30581016e43580ed0d7620ec41c805b23061b5c41d88370f820d3c0a28d8f11a60aa436087d1a2ae0b020a2c6d7028908163f18846828b455c3e8405b81da1b0c2c285ab00b60aa443b40af90ae2274434405b81da1b0c2c287bb06520cb42e585ab0dae211415485110dba016c15380af08c24b0c42b873511761f9442340af907a20e46ec887f1bea155c5968b310e4a2b9a02dc6b50dba1a8c29f840f084603b436185850b9608543dd83290dae211415485110d820af407c80f511a2016c05781450962237c2868879040a361a0a2cdd910fe155c58c40ed81da22346e540ed8d461aac31a883b106e03b46f581450b5616cc3e083651a6d051636e82a9118a21dc6ee40ed8dae211436182a90a221b7435886a310a216ac3dd85d3065200b400688e101da1184961885724ce143439a8dcf1a92183c45d40ed8d860aa4016800d0d82108c358841d0b62135407691cb030205140d248e185521b0415e824311c221de43b85b091c721e4440887291c30aa435a86a30842105c29f80f3111702ac16f485185521b0441d88370f820d3c1b2915705822144170888a91bf20f441b88df17c61cdc5f348df906e237c42b8a55158206ac6a848df907a20e439b87e517d1234e170825a896320f441b84b091a30aa436186c10d760af407c80f50002009494e844f12d5214641c883710a2205c5de87e51775078635a86ab03c1232e07d80f0918f1c8c15548c5a4fe118245ec611098521ae15486c10d6a1aac3518421081e338c66686dd05fe337c2a382c1074632fc45e915710d618d2461c6f1182922f615486c30d8220f441b84d719a21434308916316d5214641c883710a22ee209fcc4d08461aac20b813e917720f441d8be3185e1bc45964873907a20ec43947d18fa20aa4361883b0a22211458588a30dde1bb45d3486f805a21ba452c5b308c1228e42b883d1076211c3f38b0b178e1bc45d24847907a20ec41c8846913b20f441c82510e6e2cd43f28b2c90af20ec41b804d189e215c3778bee913716a43cf488d8f1236fa445c25b1a2e16cc6c548818dda1bbc5b1487f9b2e21546f74879907220dc57b8af50fca2bba43bc50908c121ce5b98af10de22d82437c20f031107c639a8460827f04fc0f8486d8b16))))) (q (q (q (ReplayFast.packedGroup 6 0x12fa531c18d02d529564088730949b0e6c1954a298da623b21a4c3490499284e33183d1060d27b694f881489f713ec22949eb87de08624f3c4db08692776240845e93ab2454239498f89b626362c48438931309d4119498384fe08ca4bec5ab0a1211da4b8c23712d70e34460496581fa026a4b1c07b0036109c0064961884e46da4afc71708521b7c8e9495d832e055249ac87b11e524ae40887690e552476369845292331b4c0108452922b142425f4911874e0caa476c0210499238e040917a91c312fc23c84d9089d1a4e214869291bf1264015806e91ab138425f48d1865e08da460c32f06551a4e01a8692917f143c23048b98b4e1b3c44648b787b2496a06ec42701b9133641884cc843f087c8ee488181122202248c5dd09210b1e00a82c690470e0490a47cf90661f3a0f1c21f03c5077e10f81de83cb087c0f24821905e208240fc82f10451f36417881e844720cc3e641138446044a087c223021d06561108194832308840c841938442064a40ac8311029226645f889890e322fc43848ad91aa22b2453c8d5114d22c647688b08d37230434d48b591721a6a451c8b70d35224645a869a880b2244202488f911e101244ac83d00b620dc3ae4893884e4682104c21d0411082e10e820a8223088c088420d843a0832221c839088511ee115847a861708ac18540638036018a167c021059d040e00e810280c3088c030488d884e4a42444c03524d921e602d8be090ef109c923486987024992431c01923a921762139224825708ac095412584560492091c22b024504a6115812883db089c0f6444f884e113a093c22b024d07ae11381ea83df089c0f744d38856134a10cc2250431085611282148f0b20f43c24783907a1e0a3c0c83d0f011dfe41e877e889b109c2264453884e114a2c0c42d0b0115fe216857e8897109c2254475885211d2238c42908e111ce21484728b0710b42c14585885a161226bc42b09ad069611481a4833f08a40cf41a184520682268c42b09a1135621584d4842f089410b482b906e20aa40dc83910350c0e213830290b3016c42c45b1811616c2429c6e11725214601389ea9093101434d923511250e56202839523c622223bbc88908091c5620288951125175e10780f08a9301e408a80c08a87083c93d40e38102214a057c5490d42150a04fc885013e20ec02d88370f7e0d3c057883d1b06038c35e870d0aaf09d412c409f828e02bc216809f0a371c840bb45118172003204fc88510ba20ec02d88370f7e0d3c057809f0b5620f407186bd0e1a09d412c8d9722ba361a274c6cd05bd038e0a3842d01c5111627a82de888310ac0bb40e3815e016c43940af815e038c4428d82840b007c00640af81c6217435a86a3040a1c7c390853f107a1aac35188851b2e363c6cf8d931b0e1dac28685d7015e0e8c31b8c0c840b469c102442381060bc401780f881b7020c06d4205828e20ec41b805b0f7a172c071885d08461ad43518421081e22146cb8d9f1a2e08142a382ff198a086428b851b03ea34f4120c08707460b02102c14700b6038c42e8d971b1e10b436380830a22081442b87e31092211a102c6b50d6212b425a844522e1043602d810c83830bc4017827281c7038c0e091a91b950706071885d00b620ec41b87bf0f7a0d3c2d591a9088237f20a3c83b106e016c3de87bf0d621a8c8b040e39076051c02d883704821efc3de81c101161afc35e824f10ba1ac43518421083a103c1b285d301c60a74288823d05fe0af2071cdc30d6a1ac438a80e3095a081402642418382022c0a386bd04821dda220c4610b16096a120c83b00b620dc3df83230d621ef435183650ba616ac0e0883903e215f43d141f1811621da0e0c83b028e016c41b87bf069e1ef435e824f0d621a8c1b285d303820cac1208557010e21420e0c6b1028e20ec41b805b09d21ef435187bf06ca174c42e8dc30fc21afc12786ab084210741d186370b0611040e081f089d3051c35e84e9010e0e8c3bbc2c105c221a2274c6b1028e20ec41b805b0f7a1a8c3df83650ba616ac42e87e10d7e093c35586370b0611042308879258613a42868cd10106144442b87350409155e35a885d0d4614fc3f081470d7e093c35586370eee160c43c92c30882228c274c6ab0d4618dc41d8dd90aae337c041851110c622ec37684e890db09641a7832890ab10ac0bc47cb875220e441b88088eef1ddc40b87ca8f531e246e74147849e217402d883b106e1ad435886a30f7e1ef41b285d3085a1b1c38f87210a7e051c6ee8dfd1be649fc43482e319c6020c288888d0551175e026883d107223420a3c83b00b620dc3df834f06ca1ef42d586b10d46174c21686c7028e021c1d1832b0bae1ad442e87210a7e20e4434886d23061ea22ebc7210d6a217412786b10d56371c6f78dd908c221e466f851110aa00948ba800d0bae140c00980151aee12b46da827908fe2c4a42acdef0d6a1ac425a885504b1051e42e86a300b61ac441d88370f7a1efc1b285d3085a1b1c390871f11be1aac35186370d6a14fc358883b106e016c3de87bf06ca174c1278839084210743d0871524fa0c8c256829d028e35446e992c30c221f2a0a3c1471147215c39a88a2828f1aac3518637107a21a48e681470e6e1f9460648df80b61ac441d88370f7a1a8c3df83650ba610b436387210d56) (ReplayFast.packedGroup 6 0x1dc421a8d628ee31ad435586b10d4609e421a8b7d05e235fa2edc4351b59139691888b489c7205c2c58509013e0784368814700b620f441c8c4b1ad22f2402b87710e6a19cc5ee8b3508e611e460a8da7107a20e435a81470d5613f460184e309ca20ec61d8375188620e441d883d187620b460f85db184321ec46c8222982b051c36584991ba609fc6384bc98d9e2f225d0c05b08e62f745d04bc983c2205c0a386b50d5613f45e488c78e6a231a5f0c0651b9d2f2602681470d7a20e441b87e31bba1f2c4034bb58e4612fa0f0c1e1013d2dc623c8436923700dc13841e1828e1af40328de30f1207846fc48858d7a051c03281e0908b01ec0f380c4902f027c0a386bd179201943c481e11bf91cb6210841d00562ed20a3c6bd0e5a205c0a391a91089205e0a3891b0d7a379c396cbe1013d051e60a81470e5a22143928816910b20ec02d8837123622143df87bd0e5a0b0c60a86bd0d9e1b243688c210ed61cac26c808b057a134c8a99151108d1dc602b883d10721dc45b8472d828e305448d872d009a1dac3c48c218d923782396c91b182a051c442872c97f3005c0f3815a8e5b1f8c39686c90ed63782442c789028d1446026872300ad051e36881470d7a022c26a85b1013e20dc35f805b1076108420b87bd08da144435e8147013e16c4297808b0e66108420782bd110a0bfa0a3c91b0d561a8c8d486350112246c41d805b106e1efc1a78885028e367c5fc91ab19c52fe635f86bd00b61ad4355852f00622fe42694c1d80b620ec41b83650f7d30661d181cc982b246c6f18789235237e2609c27704b130463648df2981f1afc0064c0b80520032604c08b09a930165598aa502c6268a5fec7e515792fe600684730892141c5fbc6c924e12fce04582be8a23144416f4bf181160b025f7c07f09ea134a5e4c0651bcd2bc62d5845e81bb037404f41e1907220dc35586a303c1037623c80dd17923774214805b15e21424239803119c61b1c289871b1bf92bc623c80dd17922bc425f8ddc90b30d3c42c4af19bba37e426c8b8315e216ba5f5c03708e91fc616b87f0979310a45e4485780b610a48ef42a98dd2215c1544be7806a174423a4be589b2210c5c14bc980b646e25d3c9ed11452e3e35a86a310a60bc42a246158026185242bc05b0842107442b4b839bba136c6dc485788e600ac5c740dd81ba01343f1885694731ad4355923f0896006c281485781ba1f8441e88390d561a8c48d8631174a30c240bc7e30099037623c86e90842107406e87e310ae49f4326c8850539037632686eb08f22f2406e88171237019404f48178fc220ec41c86ab0d46378c318860b1869037641d88390fc21ba402d88370d6a1aac3b5891b180e13f406e8ba5186a205c3de491b89b2136c48d889f089d246e6da88391076246c02d91ee8c9b1bac3f084790dd2016c41d88390d6a1aac3268ba71b4e13f4214848718e200ac23a8a39180e10c46118817174a30d251ccdd70fc220ec41c87250e462d2c15587e517fa205c51c87a2913f108420e889e81bb109c5c180dc8c9b1e243264be384f2095a5e6c5f909852f2623c883b1072211c37786eb16712cc63c48df28f97027c03286ab0d4618c43e58632902f1aac351857d0c61184e1a7832f065107864048807074e18ca0b9c1e102e6205c3094b0f80564ab20f0c83d107620e40f088170fca2f245e686ed161d078641c81e117c61bb459887e716112f8e41d8839186a1f9c5e04be180b620f441b852d0eb92f76210840f006200dc17f4bdb84f209625ecc2e304ad2f5e015847497ab00ac5e8c01100192f3e23187bc97970b0c1194bc780ca18c2121c24306552dd6015800c815302040e280a901dd1ea63d48ddc8ee31cd45ba40dd8d6a1aac210841d059e1dc406e4bbd810e0ea41604bbb81de15125dac03705352ec61b4827297470a1c5d14ba79ba636ec23f8da6974b1fa43f78056974700a41374ba1909a162c1544b9d990237bc13d8d96973710849574b99800e000c0938125063a01ca5cbc6510c6d2e56042800c97270d041954b918042113a5c6c3150f052e2e01b8272971317b42f2846e970b1b3c2d184951707006c91f4b7d998e332435c4b7b8c5a160a5bbc4790e1d2dce189812a96df143425f4b6d9a5634a42124b63902a4a7c9224b6189b610e42608b5f8b0e17e42c14b578b562d562c3858096a71b543634a77858629da5a8c3c7061e10925a7c6df08e52d1e6a68d4b08492cfe2b39248967b138426d8ec2967717c40d04b3786361e0a595c6db16552cce1a78258965f15842394b2b851209ba594d22d103d2c9e24389e6964b1fec3d34b1d806e00c478c4b158d7611ca579c03700623cc2542c4a7150927562e4888908ea157c23a8585093a2bca063c9d50869030e063800301852c4e17080769623143c4704b0ba47e2c1623c845e91c3238422e4b038b3a48fa580c6cb092e113a57fc5870871166e2cd858295fb1b3c8c249d588f2275257bc5f915eb16ac2c24af38c3a188c35c4af18036113a577c6cf089d2bb62ce858095d715843c14ae78e2e2582570c76b0de92b4601b88869593005424c923e9583124c2394a9b8db2125c2394a9384ee08ca542c01510b9221e36c8a8490e321c44434a85892e11d2541c4270d961b1a53dc5f9098129e6242845e94ef09d41244a698a1e)) (q (ReplayFast.packedGroup 6 0x1ad43558503112613f2058d27d016102ee0ae86a3081e085410c808100ad02c60ae86a3081e085432781a7028a2054473861903c6176c19791a90bbe05146bd805f859208da02bc09f08520434006404d82ba1a8c207804d00be086435a86ab0bbe0aac28184fd021a224a026c6b50d56177c15584fd0a06006c046804d00ae1c940a2809f0852043407688370d62108420e8417081e48640d08499025a28e40a180bb077a193c05881e481774adc510405f8d6a1aac2ef82ab0a06023402b8145106e1cb402f82030176267a101c05f0e5a1ad435585df0556140c046804d00ae1c940a28837105a08841bb85e30e6a1cdc10082030a221d941de864f03c618648ed84050ede228a3b2ca21016624e2288c3930bbe144406684be8e6f023405d8a0a8e6b017c39685e306ee1ad435585df0556140c046804d0e6a02cc3b280610e6e213a3b2c5e306ee1ad435585df0556140c0468057106e24e41de864f03c6219439bd23104451cd635a86ab0bbe0aac281808d009a015c3928145106e288405dc3bd0c9e078c058c61911ce205202fc6b50d56177c15584fd085e140c046804d00ae1c94076883b107220dc05d80b11382256c02f876516891cb635a86ab0bbe0aac27e85030036027c214810d254e069c3558057028a027c1c988370d460194319872d0c1a29cc4f083770bc61332396c09f0d6a1aac2ef82ab09fa029c026814501da37ac6f088570ed6379a378c839106e18b41d3880a8bbf027c0328de3028a37e402d80ed106e20ec3de85ab1072177c40585f90f3e161c2bd45df80b620ec41b87bf01da45a2155c5110555068e3518bc6828b20ec41e805b01da051438684210e16027c250841d24fa068a2edc0ed22d5051604f8065028a176c3c4809f085203b402d91ef1bcd176e5d286ab0fc21a8c318883d10721e246f1876b009a1f8c61845d785c2095a235c4db097d0aa6286845c821b027c2eb80ed00b620f441d8037021a11b4235870b1b1e03742ef82a88baf03b441e805b1076176c38682750bad176e04f85db08d604322efc71b1129176e03285db1bc246a459845db849e0434236800901da016c06e86c70e360aa61548421083a00ac15180310d46103c01a821917ba2e844268b9d19be034453f45d790b209622c5c0810bad0e4e1c9809e8aa3142422e4393a3520e4a0bfc83d106e05fa2a4c71f17790e4e2c58be082e71ad435580b70a05051e5e181a914e1041604381cc81db176c02d81470a92027c07681050aa20e4c000801b0c9a031c6dc410581da1af441b88391012304407686bd107a20dc02d81050ebe214c6cf81730842107420b840f1af20b845f14393828e1ad435592d7072505ce2a4807d028e1af435a86ab02e503b62a4807d028e1af435a86ab01da05ce909801905ae0e4c15f40ed8d7a20f441b805b020a027c3ae883b01da11b43de40ed813e21e4210810510a610742a4872d001e0a6c00b86cf0de201f435e883d106e016c3af82f9013e1d740a3883b10721ac435586a3081e08640b984630e261efc03287cb0b5230643d1886b064603b42ef41738a921cb404f805b17ee11d2076c17301d91cb635f91ed0a910e4e2a4807d013e1af441e883700b604143af875d0d7e0a9c9438b7507251bc60a386b50d564b5a326cb831bf110f621e8c008bbf20e41558bff0fce1dca2a8c83710721af440381470f9515262a486cf06e9152635e883d106e016c08289150eb90dd6210841d082e103c1ba84e1193e136c1ba41058da204121bacdb109ba32aa082c375083a041421087010c99123e1b0818086eb04141ba823d0d92123a1bac09f028e041435e805b0d6a1a8c36885490e5a0dd4239454988421074364829c89c7003c2a4448f820a105c21082df13921afc5cd448d84ea08d2224c58722d910f641d8839180e1c945a543758a8a2e3c0f0c083057904160f08551020a205c3b585db09b61b243678dac820b138c082809f00b620ec41c883706ea10f45e78bf4887b051c35a86ab087a13f21bac4e300ae205c2a88737020a027c0a3883d107620e435a86ab0d461c4c1ba8c1b180e2ce45bc8bed0a8a13f42248bdd01ca01c495f898a86eb138c0a388390d6a1aac1ba92d717a50dd640b81e10aa21dac27180570e6e1db4082809f08aa051c2ef848d11322364367814710721ad435584fd16460dd43e7448d90721ad435586a3091a123c21784fd17ea2d9c591854501ca01044c0455189c6041404f845503c2051c02d883d107620e441b86b50d5630ec60b8b3506ea1ef4231871317d2211c2ef8dd30f9e235c44b855125ae300a2a8c55109b61232271c1e109c604145da85da89c7027c44285db0d9e041404f81e1009a1b2435a81470d5613f441e86a300ca18c42718dad1be6136c3f28bfa89c71aac0a386a300ca18c402d883710761ef402686b509fa20f427187e51b722e0c6008b1f0de210d2271c83d09c630322edc09f028e019444287a88b171e246ee44e388c622ea082c6cf102e051c41e88390d6a1aac27e81050556162c39a8c02820b1b2435a86ab102e138c2898509013e078435f86b10d46108420e8417081e136c2708b7d1b5a327c0188ba100f204122c5c81703c21ad40a386ab09fa231c36886c909c6144c2c58509013e016c41e8421083a105c2078b1f16ca2f7423984790bb6) (q (ReplayFast.packedGroup 6 0x171c3e24879890210d2435c029051a09aa42cc6e71715215e38482a490a719ec426c6810b09211e23f8436907b1b6c439483b8c52161241cc2c107820af241bc71b057d20b62f3817890471b9c01b826f0582205e15e83e50f970dec3b747c985821dbc15e47a987de05f434282188ee7144c26147718e422fca3b7c317078203b23b6c26f04d61b041f282c08ecb00bc37b47499a22317c396c22b045200a439647459936123c64747379a760744677472d80261cb2247c2250452123a39ac225044e0e8c0e2472d850e01b2394c22b044a1bda37dc01d044e08a48fe46f785e203ba02bc6e300ad1bc623c80748d7309dc12b46b5844a08a4230825902c605944d046b1803e0552355c6e708e51a8e2b5877e8d331794326c6810219185e36e88250f79177e1b287c110060cb22edc62909a916be1f4867f03860852288c3191115116e03c8115001e138c05f81e1879a07b2092c12b024a0c4c0f0443d8e2e109636a887288431a4434b86990fce0f645b1441d8b96160220bc1710341103e39082c1057a0f0418c82de88030f3c40d43bb8bee0e2c0d243938726024404a89548727285c049893286eb0cfc19342ab85560bf436386f70e921e1217ec7450f050aae37d9248851f49243c1881b0dee1c5c4394057806a015a131cb5b0321081e1e586c70e2e206a101c6c30d7e1c320f1c07d057a0f9c15f41bf8ca619642c141bb818a02fc18c812883730a3c1ac8270809b01345a841a3809a27520bcc04d080105ce026826282a3013491d4145809a494a0a1c04d104504fe0269258821b013435c40ed809a1092070c5ab08b503760a38ada814f06ac525405b89961b1a026c04d085603b402d8178813f1bd453b872e80cb14bc26b404d809a05148d48c1d1a6d015e2e88476809b46a402b84d9009a05742ef8145013e10a4086839301da20ec41c86b10d561a8c20e864d0b5e2f9400d91f9190a114c032818d1a1603842cf8d5d0c6e37ac30687c880cb20f441d883913c61c8c4f44057a4fa013402b80650d6a1aac27e801b013e10a408691ec80cb051404f80ed00b620f441d91a900ca1c2c0538479086a36e2032c1452352027c0768065108636e46f980dd08690196210804d1076051404f842901da016c20e82a5164246e46f98c8504fe35ea02bc5df107a20ec35a86ab0842105c28182df087901360ae809f0d6a1ac43558421083a013403280a7003e2c3400d80150042015c0d08503025604fc0a191a90bbe051465982c91af5050e41e89bf12ae2d2495a8ae4827f0134032801b072605148d485ae80cb013404f806501da20ec41c86b10d561e7c3d081510b51015e053889e809b013402b40bb94ba2b0c0d48ba8814718b40e3404d809a028c03e91a90d6a1aac28185df028a0e4c41e88390d46021c6ae86370b5e020c67181f513f62b0c5628ac7035a1c9455682ad151102d64f78a8b035a2a1a058c60d2389028e07686ab0d46105c0518057016206fc0f691970c6502c60768839106e1aac20b880b037a4ac40f640a38d56105c05881ef016a028c02b40b58d5602c420b81ef028a357402685df107202d405d805700f2029467181f5151e1c9c56340bb816a1aac058841703de05146ae804d0bbe1c8c392805700f2029467181f5151102d635580b1082e07bc0a28d5d009a177c41e883900ae01e40528ce303ea2b7c5628729151902c60438056809b057404f8429021a20e441b86a3081e086410a8081009a02c40dc81bb101600340a288390d56105c0b9813f016a19340a189db060e342c0c6800f190902d63558417003e006c18340b182ba1a8c20782150432020404f8429021a02c405a800d161a03fa05ac0b102ba1a8c20782150432020404f8429021a0814058804d02ba1a8c2078219028a1ac420e81a11a1602d40c68c85002a02ea0bfc11500dd02d6076809f014e05146f980dd0bbe20f441c8421083a27944eb86ed0ed612644de8dfd05460bf40bf40b181620574351840f042a086404080570d6a1aac27e804d02ba1a8c2078215043202040a288390d62107405a864d1b72050c0d08d0b13b604c421c41438bbe051404f8429021a20e400b91bf034632cc6bd82c9169902d60ae86a3081e085410c8081016a068c07fc71f07520afa05ac15d0d46103c10a80ed107620e435886ab0de2226a058c04d02ba1a8c2078215043202042ef809f085204341c988390d6a1ac4355841d016213f453084db06ea038400681a119ea003c4ce818d18d102c6026815d0d46103c10a8219010220f441c8a750bbe027c214810d001a050c5868a610e4e287a026c15d0d46103c10a82190102177c41e804d07760ef402b80b5028602c45868a190e462872058c0b101fe0e8c0e540b181da20ec41c86b10d561e843cf81510de216a2026c15d0d46103c10a82190102013404f842901da016c0588057028602d48dc8145013e0e4c07680ff03c6029c00d82071be616bc06e8a4e83c7069c2ef8145107a1ac4355864d1b72297c52e87250cd2190450c881511ba22c430b85710346342c2d4858914b1068e04f8429021a108420b8017237e0b7a07fc09f0d56068a05ac15d0d46103c10c82150102015c0a185df028a043441e8839106e1aac20b813f01fe06e40dd83071016224c00780b51a161934642818d13b21c944df4143821a) (ReplayFast.packedGroup 6 0x89c0e3862b19f617e411489a5019a130a4b4c003044e089411f801704ce339c0e281c70452265c3a286b30d4a1ab42d489cf0c92077c30c88e7138a25a431849c58fc21ff44eb896d877a20524b4c267044e08fc00b8cfd0006089467381c70c5e1e246844267847e1d141338229044a26941138997001e0064000800312d225b40e289cb035227124b6c0010032003c4b649c59a7227144e9496d92d208a4113899712da271609a843692db08a44e2832312da09d44e98c632446357c13d89671ad9274e1158227086a08dc26c89c78586030a4b6c04b046a318a4b4cc671ac2012c13a827704fe35f458f8daa84cf08fc007874500020894114826718ce063401e8d1903020d3c24782591af9259e36b8b3884cf000c000823f0032003c4b38266909f1f3c918884e92cf08ac113843509b210dc06181332365099e20d822b044a089c20f822918c6063401e8d110302099c4fc8a0f05360974077894f144d099e114822518c606346888181007a106c115841f025e099c57c8a9f053609740778b59129f032c6604267845208940c0841b044e107c2478323053607145838a7f035234e211fc745044a089c64e8267047e27e45a5822b044a08fc4a08267138e1d1464e841b082a107c2068b45191508fe1338745193a106c1158227082a107c2068b35047e274c4998b21138e314c0098b0c847f2cd4133822b044e08fc499896d129e04bc4b38968847f099c59189c715ca326c11f8a33169b0d3c1294b0d9692325a572c267166a1d1464e822b04522b94629807516962c3412e8a3295cb093c59a8ae504cd2cd61338745193a322c0088c531642274c59a89c7081a107c20d8415168b00745a28c96966b322c0088c531642253c115896912da2cd44b3c32312cd2cd63a28b3519392ce63648b38969310dc0998234938f08ac1148275007a01d46294267800208ac1128227045224944cb89a5047e253c59189c71386099c1b48c8f02d616ac23a8ca108ba0004001822b044a142406680f1190d274e0018225044e0e340d481c51925253e11f8001069e253c13a9222929f00041148225069e0604647894f047e274c143801d18a649bc64549d3800208a4112834f0302323c3a28c9d0836105420f840d192e2d24629801119162d2c4d289d302ca274408389cf026a08d25a5c131086d2d263a28c9d081a107c20d8415192e00ec0118b45846a2cd61148227065e310c0ab494f844a08a453f815f136508fe000841b0456089420a841f081a08a464d823f00ea314c59a8c8b003a325c13b894f14fe26cc5918253069e057c0c08c8e96470004001822b044a2c8a59ac22b045208fc03a8c5319361d140968023166a26cc13d8ca50d9a1b5c59cc7d30e21041e35986ad020d274e1148225134a000c11381c713a606ac6494b35847e08ac114807518a6326c3a2812d00462cc40008225026206346478183166a00f412c4b358d6608ac35689770b9616a2598c34f23f508fe64d80050d4a106c20f840d0aae0d3c194832d047e0a7436b86c902ee1f4c3df870b0e862006400882a96470b8406580ef190d2c861158227045224cc4cb803d141e2c341708a33069e09741298c9a946708a41138997044a27e400081811466057c6474b0d844e08944fc822b1266000400180ef1646289a3a2c0150036314c206841f083610540108c970e8a09d413b8b0d19351d1600a801b18a6007c6458b21031a1d12591c0cb190d1d160008229044a006c6478181069e09643a24b21802a006c0258c52961b006c206841f083610540108c97003e093c0008b0d04fe329458fc6db06c609c2572c00115c92c36645822913662b960c68744958f121c23f8c6a958b0e6c40441db87020de413840f78682076a07ac0f5000e03da547c1c50cae0c1a546c4a1005611ca545c3bf06592a1e28b91a294ef0024005831d062203ca101c311062a080a53ac30d0ab60ffa539c3770bc6064c8b7811094bf032c1ef820c8cbf109c215865f09f929661bd831104ba0a8a51cc3770445062601381888b8b29641968217a3ea0fa410b85c5147129661f787a9042e28e633f858494431b0450fc27304e20ca419683e706220e0419f80ec85bb17b42f2847485b70b6c16e80ec943b021429784d2943313842604a178e3214d426949e9831a04da4f2c27107da0de402649e38caa206a4f0c001047e09ba4edc2bd0006001c13786bb0491276617780ec8fe30b5c3f849d58d9a1b5c8dc47f1857a0afc0f187f08803197c20049c98d3a141a4e0c72107da0f945f848c780421b4c0458721118e093412482bf077e255a200c40110360f1415f491d81161c8448e85048ebb1d744dfc76712730c54924491d80421b4c48e84d5172217b433d86510abe043244fc7210a0a16c42398477105b19e441647f180320b5c3f8889f127209324dec087057d267e17082bc92ab001c00082bf057a092412688c7077e255249cc3bf1271267638d82bc93171b7c3b0495b89ba10e24abc7210ee20af44aac3e712730c4407649158cc20c1a46ec65d060d231e126838104910a560098295049122ee0098295049522c62438434913f0b5c00c87f107020932355c0370d55226e07e8048912f004c143889691331964086489784920f1c1254895806e11da282c08b09a5140628286a90a01222e343882a910b)))) (q (q (ReplayFast.packedGroup 6 0x1764338836b07b61f4c9248bbf061a156c424410b8fc21a94206882b0d5a105440d8225043608a4300860f0c12299444780a71062042c0d58995180a2acc2ec8193916a22b42da410b9062089411481850456086c11389f7126228c4521815f06d60f6c2ec85b51a5a22bc455881310be1ddc448810b03252996112822714d50e3e06e86ad082a1f8440d8225044e0e3c5328a6b835e06b43f68a0894cb1f84352840d105608ac113899b14ca26540d589310ab6153c523874b147d299644785e306ee1ab420a87e11036029c41886090c02292610d8c20934708ac112893f061a2ada4cdc225044e2ae40d58a48814f089411380a6932b08ac112893f0ab6153c55b874b155d223e1128227045226540d589a2871f1f843568415103608ac112821b0d6e107c114888f2492266c1c78ab512e62f0c4e68bc1177e20c4111c3bd06ee178c186822316d2217c38a81fb03ee288e03081d103210e3e115822504360e3c1c88ba103522b6456d894514462b5a4cdc22b0436089c1148a4514e229bc49b899b14da0e3c1c88a2390620ddc2f188c9861a2e7a111c8db0445223e3f086a5081a037441586ad082a206c11282270dd2223c1c78391177a232453781a915b123265d0822b0436089c41983770bc61f3c46788d711b6220c4648715178e2e7453a81a90cea19c40fc893714ca29ac1a883010eb61ee45114a758e6608ac112894514ea0c0456b874d15292f1e399822b044a2f1c0d4894514ea153c56b874b15952f1e399822b044e24dc53a854f14da1d2c5324bbd8d5a10543f0881b044a089c5d28901176b1c6c0bb4ba58352193c56d4ba1844a089c11489ad0352266a5cec833171f0ddc2f19294911f1ccc11582250436089c1148ab512e62f0c52289cd178220c432783770bc61f3c46b88d9119229d45df874b175e19d42a7887a8e0b1adc20f870524910376112822701ba05323bac111258e223a06ec6ad082a1f8440d80dd171e1dd206ec225044e1fcc3f380dc971f089411387e5014f029c55d4b8b8d4a1adc041808b0a892b161158227082a107c16f807d003602fa403cd47192613846a942ed86c60ca41b18717104a2b1437087bf250247941c28b8f1716201c1d086790f261b1c2158009085a18cc13986ad05da03b25cdc7930d8d2e3e370882506c61e3c3df4b8b86c61efc193878f10112b161cd8ac507960c9a5c1c4f500362fbc26a8a1d02a2113a2a6c3f50eae15325bec30f05bd2de632b81ec83c3195c0f04b6787320caa0a4c383029217c40d24b6585e209ba5b1c71b0ec105f60be868504291416390850496b70c640954b598b4616940864b518e360be41604b4b88ea157c23b4b4589aa157426b4b39802a113259ac49917ad2c8e1d18b929643161c0ad4b1f800649ca586c3a30ee12c1e0098b8095f30bd417480ec89f7006c27d47cb89ea13422aac69f0d4211dc2aa84708d330f9412687cb22b506fe2ae81bf0b0a1a642c14ae58e32135a167c427059d2a7e007917294ff1b04282875917e128ce36b8a8290e30d5c19c8326872f00c4078420b87ae0e5c438820a944f1b6424b86cb0e1d283e164823293af08ac1138019017d274e3c48dc8939f209493c49cb8686456a4e3cd3f0c5e1e246db49c580ea01bc009829c93871ab435b86a50d662df4046800f096e315c2438106934b08ac114800f021e01ba4cbc78919c125ee23c897784ea1c424b4c22b044a471a4a0c9b302c229fa499cc73090a377a492c6b304561adc114806d00ea005425648a78456089417c853501e9219e115822510cb00c429780f090c3334c3158cbc821f00ac359822b0d6e08a4256810f00e91d162e3846e8def1b24387469598ce358435c8d7c8d1b350c2408c608a331204083427d98be09dc6884267844a08a428c4263883608ac20f8229001e01b4037924b053908fe3e987a0840336146378a931acd077e1158225044e03bc07a8001098a02fa0c7c6b30d4a1adc3568b7d0b12334a087c41b083e0a94014829c820f08ac11282270452000c0008745047e005c0878933124a25040c7813112ee077c08381c712f606ac5a58d3e83bf08ac1128941045224941138933030625e40b08b4b1a31063e115810f045224941138933047e003c00b80190e8a0004001841b082a107c2068c5b188e33cc67682670402041c0c789770c921774131822b0452249411389330436077c4e9837304fa0ed40c883f98a2a0b32131c3f907f6098c0f24201845608944a082271266071c4bd81ab19cd063e000841b047e005c20a840d083e0064676800f18b6000c087874519e61a3413b8cf104fa08ac1128941045224940c78267188e089c499821b020e25dc32489d3076a079430c840504021bdc65a4267845608944a08229124a060c4bc816119c9043e11f8017001e099c62d810f007a105420d8019083e1034676874503be33ca346c4150836107c2068ced03bf08ac113843509b2271c119410f847e005c133874519e608a41138997044a269408781a91396000c00081df04560a9c06184d90869077e1148225134a08ac07789c3019632d2087c229044e265c11f801704ce1d140ef8649021d077e21b8cf2821f099c1148227132e077c43392c710ca229c43092bb12d215c411f801719ce08944d280030b1a1a3434a89c504160ff408749c5844a) (q (ReplayFast.packedGroup 6 0x1c542a78301175e1d3c5ae41138d6e107c3c1822b12e6089455a821b059a1d2c5ae8baf060219d42a7884880c31054356843d103501661148067139a02d45e085e306ee042c4898227148a08ac4b98225156a106c10d84150d5a107c186855b0446051c40d806100b20ed41dc81d303ae2dfc5a0929b0f3200ec01e8b09047221a415286db237101864898229139a08ac4b98225156a089c1f181fb03ee0f7c1ed814d14e62d745c38305007600f452c8b0880b3044c2ad830d109210140ea81d900b24b3403081f50321044e18681ff03fa07e42028059259a288a05ac10b00ce08a44e68227045625cc1128ab501ba044c05a837306d60dbc5848b8716fe1c143d68bbf029a156c33b8229139a089c5228225156a086c3ca878f176e051c32485dd174d042e0338913044a2ad406e82270d6e107c41a882f106231445df814d028e02ee3fb878324921d1c43940b580ce065408980b5045227341138a45045625cc1128ab501ba086c2029245259a4a7c0858b09007a124405d8bb68217019c0ca8113016a08ac4b980dd0e0a042c2ad8bbe832b089455a822707c60f6c0a687ad170d044e1138067148a089455a83b5077a2dfc3c78146821708a44e68227148a089455a821b080a4914966929f01762edc32485dd026221240fc819081771e340a3864f102902d6115897306120c345848705177d019e06e822b044a086c5d0810b03520ebc4a280670d2e1a442ee85e10bc62b4c55f8ad9016a02ec089871506120c3454083d715ad044e112836f0f2a2a8205dc22511d21e341fc40b5844a089c1e983d9154e1eb40a64067844a042c0d4822b128a0ebc5d080dd0436089c05d8a81007a0c241b981e5029a0fec56b88350ab609841e98aa70f5a2b643768067109e044a033c373061200f41128227082a107c046808f03a202d40ca82df10b608b443a806684c30dcc184803d080a0eb402c826087f708ac112894504361adc20f87830e960b3456580f5152a153c25983d5188a1dd20f2cba106e608ac11281a9128a0c2401e83af04361adc20f882f07b20eb438a840503a223d402c81130d1e156c40f8ad70e661e0a05dc225021606a411589451742037410d822703ca02ec1fd836b06ee0dbc5538ad915421c1456b855b0f5a05343d98ad50cde2084479887b0f1e2e9205dc10b0352089448580dd044e02ec1ea83d307b22a54553814d0a2a2b6c11287ad099a2b62219c6a5081a10ca28ac25d08361054356841f10361fdc182829d0f6e474a219c82b05fb1c7c40642cd8d6e107c3a687828177042c0d481e5045608944a280dd0436089c20a86b70d5a107c05d8301061a2a5456b82fd0f060f5c399874f0e9a2afc565814d101e1564339881b103e2e9449a40bb821606a411280bb15422e841158945043607941d782cd0a2a101402c83330c321c5445488e908661e6c5698649021102ee10d810b035207941d782cd0a2a2e8409780bb032904260988109086a163a219c10b075e06a406e8225174a0fe640a8ada87af1adc20f870724910cce01f8559032a09860e8811283cb089441a883315ae1c1456c40bb844a042c0d4822b128a242c5d084150d6e1ab420f803f157e02ec41a883115ae0a3c56d40bb821608940d48ba10456251401f8abf007604bc48583af01ba1acc10d82270d6e1ab438a84051152186408480bb03ca2b4c219843b1b6e12dc27e87010df21c7436341e58d6e1ab432481e5011a141c217858e82172e8420d822b044a086c113841f0452280c49b83d7021629c4130878f0f1a28bc0ab8a6707560dbc09985dd188e0eb4508870514da0c341668515242e0654199803b007e08b442b8a50875b00f418483f9032909863568415044e042c538881b044a280c1eb822b126e24045d086b7083e29bc1bb85e30c8e4924536830d0ab619c43fb8777075a0eac50d8a2f0f321b1c1308a11007a1bb43e788d706864b1c16f808d0225098620d8415083e08e416f829d00fa09841604777844e08ac49b830d0bc60ddc419821b0e2a236c51c4671844e042c53886ad082a182440d4647844e1ab420a881b12020c14304c71f101d0c163fb8176821708941138a0307ae2e841d8810b14de0ddc2f18831044e08ac49b80dd044a086c35b86090dd21f3c46788db11d61c541828301061a286c5158a6d166e1d3439987cd029918264188227045624dc10d86b7083e49244648a6c8b6b0cb43dc858482170ec44188811044a089c50183d7045624dc5d080dd04361adc20f810b101605346fb85b5249237c4536876b061a1f3447788f5253e1c5440a836f0c8e28bc3ca8a668b6b03746fb8227045624dc1128a030b6a29b439187250176286c3008c83007e00f452887091421180611586b70d5a08a430086090e12129c8e4806c8c1308ac20a841f045201d4037829715511806012802719c207d469a45b5844e08ac49b82290e0a1c0c508838f80ea00f464143518e2e2032085c3b1106208941138a0307ae08ac49b8ba101ba086c35b841f04521eb43d58a37030a057c1b58d35104a1e0c536830d0eee220c1a840dd8d4a089c20687e101ba20ac36e838f0f5a1eac08585b50c1206a448086008c1308944858601864e1c6c5cd45b5844a08a435684150fc2206c115821b044e1adc20f8ab512e62f0c52289cd17722e1c418864f077a) (ReplayFast.packedGroup 6 0x86c3fb86c708fa1e2c4ff8157140e18f40998d03173a1dac68340b580b2019c0d78227044a06b447d86a5081a199433486070c0a199c500814d13fa02d441587b90f6a044438e86c7101a1e6419340b5844e016403381ad035e089433389fd0cd2053447d86ad0eaa02d41d883ab141227cc05dc799040d02d60338059035e06b411282270cd2053433389fd0eb627c41ea8733045226443328a010f56281c1bb822b125a029c502855b061a037410d91d90dd627e4231882508b23722053c05900ce06b40d78225044e1adc20f8783014e19a4333814d0e9627f2053c05900ce06bc0d680b5014e089411388fb0d6e107c3c1924900c228241d886411062037410d8ba6816b08941148227132217842f189f90212281a053c067044a01640d781ad044e23ec35b841f0f0649240308a09076220c4399822b125a08a44c880dd04361a3c2a7855913fa27e4085874f021205344f88a0707b20c041bb8b2880cf016406e822b044a086c11384150d6e1ab420f888f00ce24144fb893f017602d44cd837702261a3c2ad854f0ab22adc5578aab0f06042c3a7828f0e66053454880a707c20c041de8b28822708940338059111e089c4fb80b51336178c05d86430436044c0a6866910f6236451c411380b2223c05a899b0bc60ddc05d8225044e019c4fb86430436308402c80b513360894113806713ee190c44780dd0cca181c302866715662abc08987510eb620945f88dda8227178c112822713ee2414352840d10561ed4088871d101a1b1c3cc8797153a28e4558812f2531044635286b70a7e171c6e6410b8d6e107c3a58782816b02ec112806700b2089c0858111016a19943348ab30f56053205dc22500ce241406e82270d6e107c41a882f1062314455b814d01762aea088c22500ce089c4fb8059111e17742ec85e115622acc55587ab029a04244d181110f2a1ecc3c68a9d154a029c1db812f06de0f7410f4111844a08ac49f822713ee1adc356808d012213ac55641098d6e107c084410b844a08ac49f86b7083e156c2ac8ab7155604263819248816b0164112822700ce27dc321822b127e223c10d86b7083e21ec451869b11ce476c4508b6910be02d455b92490e0a1c0c53e8aab06120dcc19940b580b20894113806713ee190c115893f111e03741868225045624fc11389f712da2aec3c6878f15622a741b783b506660422033c059111e08ac112821b044e10543568229035619ac49880b5029a20bc0858a470ab6019c40d880f0e3a04444cd878d0f1e290451681570c7a177409988a319f62284306858c82231ab420a8067103602d4407871d0d7a1b04115822700b206ac498810b148e156c112814d105e19ac44786b706ee178c0c881950dd628ec088822700b206ac0858113148d065610d8dd10f9e17fc27241918f8e08ac1138931148e156c10d86b70d5a1ba438587cf11b221ec088c63f0c7a28f48c08a4080cf019c115822700b206ac498810b148e156c11280b5029a20bc335888f01ba086c053880b0c8237dc6fd87250e461dac50a8a3d1be204445c7899a822308ac11389310c02320c01f803d14761c2450640678456089c02c81ab1262042c523855b044a02d40a6882f00ce19ac44780dd043610543568733103e23cc0a3881b014e190443d85e30222266a0a3c717101d0446477929f11e6086c1138641102a21ec1db85dd145a1e54520410b844a089c05a814d00ce08ac02c81ab126223f4335888f01ba1adc20f82290f06492439986e900c2207c40588f12462042c4cd87050e060e3c506410b86ee178c3e740b58456089c02c81ab126223f406e82250d6e107c05a8a470f064924166874b144a03d4065843d19c102d6033822700b206ac44780dd044a08a405a81110216266c3d687ab146206140af88251a69042e399822b044e06ac4988a250196156c18688350cd6223c10d85e3021621ec448887d119a4aec17283ff14be1bb40af82588217089c47e86b30456089420a86b70d5a190431e85fd1496290440d80610fee042c36f875501ea335c66986eb0b3a12b451d411180b206ac11380b5144a08ac498866b111e1a94206882b0222266c2f181130c82292c3fb810b14721ed43db88cf148628c495d816514bd02d603380590cd606ac44786a5044e107c20680b5105604444cd85e30226190452587f7021628e43da854d0f6e233c52180c914624aec0b2820c8227016444785e306ee08ac11381ab1262156c41a866b1491044620682270356223c20d8225082a107c11487ad0f5628c40c2815f1a5a34c43b587d316d902d61158227035624c42ad88350cd6223c10d87330ea61d5c3ad8a3f019a042c05a899b0f5a1eac5188a4302be17640ee40b58bc602d2085c22711fa190431e8a4b08fa290205ac22b044e24c42ad830d106a1acc10d86b710f6224434d88cd23a22da41ff851d02221ba43758455007612d451d40678456089c02c81ab126223f444780dd044a0ff41f181fb03ee0f7c1ed814d144a28c416687ad148e266c2ad8a73007a283428a825d04a610cc4128d9a80b308941138067156a01645df80b507c60f7c0a682cd16b902d61138067148a089455a89130d6e107c02c8bbf0f0649240308147077a193c3998229139a02d45e085e306ee042c115897301ba086c089814d0cee207c47988f510f6))) (q (ReplayFast.packedGroup 6 0x1ab416180c3192604440478a5d147a01843f087ed10362982030c061016a089411381c900b2019c089822b0586030c6498111011e29743358a3d1aa60b2c6ad820b0e3e203c06682bf0576295c3ad8b8a8223089411381c900b2354c05a822b0586030c64982c91a720b2c033811300c21a9435b896f12fe19ac0d68d5b04160444064854112be15120d6c22b082a1ab43f087ed10362602088c061044a089c0e4805900ce044c05a822b12fe19ac47c896f1aa60b0c0618c93059234e4165841f1ab6082c38f880f0192044415941958da247a2088c54d23a5042e112822703920164033811302160bf46ad80b502221fac3f48ba883231b243e9870a829b1b243e9870c8223042c17e8059044a089c0e48d5b016a019c0898bab0fea2ffa085c225044e072402c8d5300ce044c52a40b5844a089c0e480591aa6019c089822b0d6e1ab428184fd00fa006c05e82c3016a356c52a82fc816b1ab403386b709fa089c281801b045601f405e82c3044a072402c8d5302261cc411282270392106c20a841f081a1e243f587e90fc62d1c2da8bc480cf089411381c900b216c4045872109aa019c6a98d570e422fc4170850908561a9435b80b51a760bc42a386e70d8e1b249218d4e816b355c35b841f0f0613643908bf10a121dc4045842b1aa608ac356840d0452093c17f886701d6350c05a86c7021621fc010845d08f201bc63084850dae353a085c24f085608ac1138415083e0b7c03182631a7e1a3421a40b59a86093c359841b0d6e107c36886cf0d9234e414e8d3f095a46b46a740a78ed62c6a033c7210116135426c8bf10b6210ac1128227039201643ac852d1a861b1c36786c91a7e192c6a7406180b2089411381c900c2019c053810b016a10ac4128d531aae1dac1828d4e816b042c053806700c2089411381c900b2354c35b8113016a355c3b58d4f02220c12089cd471aa608ac11384d9100e136c0618863158a34fa05ac0b500cd044632f890682170bf403340dd8a2612fa05ac825014f1824033c059044a089c0e486a5081a356c0538067105602d43f687e715b902d65fe8ab480cf089411381c900b2356c6a980a700c21c8c35b86ad00ce037455a8905155a2a443f280b51579037611286b70d5a1fb43f3890b15862a5456e80b58eae1d4c3ad86c70d9e16c427e4067844a089c0e480591ab6354c05380610e4608ac35b86ad05c203743f687e7121625145618add00ce02d456540dd85c2089411381c900b2356c6a980a700c21c8c11586b70d5a2ad4482893f155a1f940338abd155e02d63aa87510d8e1b3c5f884fc814f089411381c900b2356c356841510362b6c3fa8aba80cf0b8411582250a1202d2030c059044a089c0e4822b082a1adc356841f00ce206c6ad80a70f06037456d8abb12921fcc57182cd0e96018405a8a9881bb107c35b82250d5a1054033881b00b2089c0e48d5b014e49243c1810b156a24143f280dd1579042e11287ed0fce242c56e80dd8e8605da053cab715ae1fb456f40678c1203740338059044a089c0e486ad0452044438b80a700c226bc4868acd15be1d540854061844a1adc20f92490e9624240308ace8223182406e8059044a089c0e48d57103a1cf206ec06700b2089411381c901ba1824284822b044a1adc20f81110f06492416680f5197a044c4a480cf1531044e11582250226033c47b80608227240c21e41118a1208ac112894715be1fdc0888a97016b03d405a41118d5a089456f890d045226bc40e822705c21cfc6ab8757021702ec23e8aa302ae04bc67340dd90220bf2053c81106a1019e02c8225044e072411586b7083e27dc50188fb125a019c50287832492018450487ed1ab6202c166874b01b9019e1128227140627dc0e4805900ce28243f682fd1ab5019e1128227039201646a980671aae1dac6a7822b125a156c18688fb0452264450189f71892086c20a86ad10360c143f08a0b07b219a405389f30f1e1e6c50389ff0bc622da053c3ab06de0e52033c2270456089449680590392105435680671412206c0a380a70eae1d5406ec9f101ea27f405ac0cf1979029e356841510361c5c113822511f608a44c880bb08fa27cc4ff81570266339a033c225044e280c4fb81c900b220443f683511ab501661128227082a1ab406e805900ce06bc0d680b502161ccc053814d028e0f6440d881f141223bc32083b113d9029e02c8067035e06b4088810b016a089c1158225125a029c502855b106a037410d84150d5a209440d8a090c820ec45d3410b844a089c02c8067035e06b40538a0511f608a44c8810b0d82044c3da81770f6e061450089f502c634c4696876b1a51044e08586c1044e016403381af045608940d6892d014e281418688350452264406e821b082a1ab40a6880f07b2206c6fb8dfb14121dac32083b1102a37c447486db0e2a366c1b9836b04b104461138225045226442ec85e314021eac503410b816a089c02c8067035e08ac11281ad125a029c502855b061a20d4114899101ba086c0858a090c820ec440a88e710f617742ec85e313fe280450387950f5627cc0a6836f0841042e113805900ce06bc11281ad11f61054356881b02161e648dc410b8d5a105440d80b5044e016403381af044a06b40538a050c12089c11289f30d5a105440d822b125a156c47d82291322) (q (ReplayFast.packedGroup 6 0x1da43a0490b89ba3b32450c6e31141242630690d4920f137474e474784f21d1a482c6831055240e3e988f30f42196c2d4490183ea05b21fdc47307f611da381c7030f7923f63e981910e220c7c57548fb8e3a135a1a4c2d5069123e63c490d491ef1e247db42878e5a0a1a04fc76b013d23d63c4902091e71f4c3d243fb861a14bc1fd8a1c91e32cc412c48ef85ae0932475c71f0581225e3c490b08c2b1e2484e42638f4a098c3d04287912e2e8c143861504e2092c18783ed03b603b2474c7d30f790a2659582890496279412448e78e3e474a46dc71b0fe1236627b857e91af1c7c86a48cf8dc646e2466c50909b2141243ac6d110e9232613c8bd8918b07d40d848b788f2310a451c8a3097d22d62438550915f121c93748ad8d923d82455c1150cbd22a61c681b08a73173429c84769147144c88d48a18b9a14dc23b48958c5e1352146c2e70519224623e8232911f1b2488f428d85de0a323ccc7991011206640488190c65220e28987409103142417092428c731b247d545bb89ae18e426a449f8b76127c23a487d8a5e0c3444f486589ae2194269481190221e8a43dc6c9221d21d6364908c90cf16bc46247038e061f0a432c4c50d5620b40fd449d893a217e2dd847490b70b244b2475b8b761d6a42bc27b04ad213e27084168f031e043518321063e01c2422c3e904291e1e28787088dd70ec4375877b0f0d20d63678f2a8e9b1b3c3a648338a1e01da418c6c90d9e43d2417c6d10d92406a3fbc6d10fed208e364900a90431b2486f481f8d9244f240ec6c91f7d205e3649132902b1b2482748138d923ed2403c6d10d9e404a3fbc6c9214d1fce36890a08fdb1b44367907e8fd71b44364909e8fcf1b3c76b47e58d1208523ecc6c90d9e43ea3e7c6c922911f36364905e8f9707443dbc4e7059202723dac4e708710f360f583c3079a0afa185c06d061601ca3d5c4e708691e5e3688ebc8f1f0c6c924478d89ce192a3bbc50900ed1dd628b876d85c601da3b2c62f09ad1d6e35d87d50f791d6613b82348eaf16cc3aac51708c11d4e35e86bb0a6a0ccc17c84d710061d9a3a6c6c922051d2e13c86bd0e8f08cc23e8be28e7f1b2485c47358d9236aa394c6c90d9e3e8a393c11501791c961978234876b09e457041c18d7a1aec17881c1076a205c06d472388fe3922252c4a516711c5624086968e270e9415f470d890a1172384c60d09850a3e14780708e0f120422e470584f209fc72a470386be222a380c36303811be62c482b28ddb121433746eb8d7a1aec41289bf07611a66242855184fe49ba165c55105951a5e2c484368d230fcc10a468f85f246522bdc60d0af50b2e16584348cef09d4570467388fe08cc32587270de919c623f864b09b21544269466f8b66117a335c5b309d519a617982728ccb17942d4465f817a030433081ec8c9f03b492786b30ba5193633d8b968c9309e413b8e148c8f01fc1fe810d0a3e134a321c6bf161d190626d80c68c7f1af41ce832d07da0b0231ec399078e0afa31dc4d709a619e432986348c7314ac1fe4619870617ac8fc4609844e08ac05e460789a619ec31a426d86c609b2302c6a90a8d150635d85408c030fb402641e983d203122ffc5cd0a89178e26d88788bc3136c20b43f587ea1efa1fec4f107f9176e1f285da8b6f1aec2db45db87ce21622dbc5b705ba16022ecc4d7168a1932146c0ed06b20a322dec02904e10a3614682708b1f0df40d0458d87e608622adc229044e054a2acc3130251153e1a7826c8a9b0fd44154541904a1efa28ec3610651145601a849d0b7a11d227bc6510cb21352272c18b09c913ae23f845e89cb005c0ac44cd80fe148427884d289670e9419544ad8d7e124600791ae88fb0b0c4cf44438c520e3c0dfc1bf09ad10ce328810c884300ac2508474882f1834260440f87460caa202c7d90e250ffe240843687fb13dc08643fb905a135a1fcc1532402056a1f1c1cf058603121f0c4d907bb11e421a43db85a60bac15e42ab862a0aaa054c0010151068e36c81a287b301fc5c143d78036270a1e9c6d10d310f3e0458956877b022c20743b990462162111c55d0445077e03f81de876f0bbc3b6412596b604920bfc00f02fd064636b8190829b1b5c0a643b5805e2d92150c6cf003e169c91f429f8542106414f43b18e2e273a1d7c08510c90eb600b8844875701fc3e5439586fa105a0dcc6d703710e3e38e85da86ef020c394437381061d92082c3a302090dae2168880858f00ac16343518e423022106c033041907fe1f581fe82fb0fbc0be433381062d42133c03504cd0c36042886686131b6454643058dce2faa180c0870e6903fe04380fe85fb1c845f842e58da62e42166c66308850b2e26c84d28567121c21b428584e209cc142828313b10a3e1c381a084c70f3c130c65b1035094e214921e8447157c577421f87322be210dc63b0d3a18e2106c6e51761082e1b28328840f3d2c7b1850d1ea507fe40181fd8cfa20aa0fdc6e3112907e637287c283ef01fc26a41e5895a01ba0ecc2e101e9075e115822712b2024450d41d58daa2a0a0e9c50f098506be1158225159626140658b6a835b171c2c241478a6a2b92088c3630659042e4128146820f21e46a140b59a7e1acc35b868d00cf12bc0834061852e092202cc10b016a089411381c900b2019c089822b082a) (ReplayFast.packedGroup 6 0xc0469c40d3883e106c14d85f904d21d9c6608d11238a07d41c6843505820b84069803f0082482a3b3c22b044a08a421a8a930466330c68a8041008607d449042698bf2318c62b8c5f12e24712083c2c304560894083837303be0a9c1348c630def230411b42698dee1d9a083c269020d1bf61808c6084d3022c215800d049e00e416182690def2a4c43c8d6484d30b0c631825f91a2082a083c08b085600342fc8721020e315c6358c650066317c1808c610dfa471463f838d0a2e2c4c16041078602041c35b808b085600342fc841f0ece00cc37e878304be0bf41c688791996471468e425f8d6e10bc35984af04be09a421a86f7158d1bf617986fc8ecf21e46c046fd8e4210ac35282250d6e107c17e8767100629048f586dd03121d8401c92490dfa09b23b6c42f08db1adc35684fc855b016415682af15c602e426c8225044e071c215800d15de16c42848059071a2b7401b80350a5a11b41d285851612265c3b68d250f1234d24cbcd5b0f12352a3b6c99719a61db46f24997932e1db45058dfa9613330c68a8d3b1b12282c6cd4add8d4a1adc2a3842515b92bbe215830d02ee2b72571c42f0d6e1ab443f8adf882a107c16f4add958e10d256dc27f04f6357a56cc6a50d6e1b6436a85468f5f1e7c3d78580959b10ac5664ac7958e31dc2408dc095af17e41c6805895ab1b743b04ad381de03d4018853e852f1b3414b4acf862e0a8a566c02517292b2e2f8819e95870cd41944abf8d5212d255ec6cb0e212aee2d386cf0f490dde1f48376957317ac0d04a8b86c62a2c574426d8dca09b255bc6e506c62aca55ac34315d12ace138831104e52ac64f18a8110352abe1c183288bd717ac2f88580955b179c8a74aab9e5e3cdc2868f2c80c31b340304aa78bca196c0864aa58e2e2baa551c02d030d2a860138180926b2a74820893522192a7654e911d0c22410a54ec60d0c16412a54cc31100d92a5e18982bc952b0b44149824894630d0c5184a9189320a820e4c5ab0b01053e19185850b06053c0e481cb01021ea2546c3c9060d23761e488dc950316642c1417582ea00320f4c07f0c1204341fe81e8943f1b0c0048a1e8c030de44fa860123c129f635e807d0c7a2d9a53ac357066e0ca21b4c369006609c232ec6c90b4223ca0a9c15302b219740f74a738db21b1a538c32f144929be328867d021929b60908299095201d2175c2f705d529ae5358a6d0c1a183c87c4a6da20218448794a6ba07e40dc305903494cf299c81090190c16405a533d22b0c22183c84a4a65a162407c308909a90d70d4c4354a618e42022c1ce922094bf434485a84e71d8d288e2e185849213242486e90290c224332484c9090c1e182c8134909921240c23a7c4f7144515862b0874f1719297604587210579295e1ab832894ab194c31b42478686091a528c3650f89062620e85cb06ca082c0c48a4b82920612524c6dd16c52906520821a948f0d4c0198a430651091e368824685070b9c1414a4586c61b943e24a4386aa0e0c0c04a418c6a194c28247678ece1d8c36a924886ef0fbc196433b86760caa141c28306ed1f9607787e501e528f62b787849477198c0f749db8cba07b21bbc2d113b61b0435e837684d700cc1b0826a94730e8c04382b893b70b4417389da946f00041a1832914630f4c1954a2f84ee2d240254a2d8b020004367882c94570fb418a80ec837702fc2b180df037528960c6813a837f1b040df84d4944717942ec4a1b8ca2179433c810c905b20b491f4a1589ba1302508c37906fe1e82416c453105a160a44cd23f089e179444c4a0d89362cbc3854a0b8c1e47124f0c30f13c1282636c8872940f09dc549847d04ad281619782bd06520b845a64a0383ea034a500c07f01123a824ffc275065e456a4fcc6e323a524561a6915a81d303a40e640b7816e052c48a48fd8dae23f2146c6e50519265636489948b7701fc2dd42ab8ad60aaa0d1c03503450a1e014828691b701f446d475381161d4a221c71d08850f5e37483d6847f1b2411f42fb8dca0bea380c6e50e0125663648958869300741a449f7885a46e229cc0310a71127e371849e8cd31b84334449d8db212724fac71f0e250f6e03e83da82ff00940bf48df802a237a44ac08911291d9604487648a2b1b6428a44cd8e321332210c6d9084127ce3718be6891f00cc24749f1801e0454012807093db0b8406b49e5885600c45ca49e1839a0fcc17f49d983ce07124e7c5f903990dc62158370939b10a48c842eb85d603b2475c2e111d5270e00591b8937f141c268489b890e09fc44d493987621d9c2b38938935f022c35e86bb05f214d415e8b630a0a0c6c59f49a38a5a49d22dec56b166d0dde12389e104910706017837703810a26366828885231b6c14885bc8fe301f43f8499f88522f524cdd1f90d4e07ba14bc2970026092a4cac6d70612128447e499181060afa0e0c08303810fee042852f00620fea4c2c3150299244e2158da290fb00c443e490d921a11744898256912b1c7444a47658e3a1d92218c5b3082e15ec218866e9303178486349738e42426217dc36705f609ca4b7c721222125b60c8871112bf0c7c3c142898db60a224acc7d30f3d255e1a7890092931c648f449478a1a1c224a2c50d114924fe36b8854926f05dc89049358c1e4452498c5130e11244e13a8b76921b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab420f81e513ee0ab44928231053a0e3c43186d30a0d0ab60f289f7044a06a4021896904560dcc20d841f04520ab4009829d00ea118c2c0879d096507960f28429061a46e415683a515510ab60d48043004a08ac11283730836107c114806d053a08f44fa41e58352010c012822b044a0dcc359841b0d6e107c11489250c9e0a748dc80130da607920d4c1a904cf1c7c0d5c4291411010e38f8043085228241158225008600c407782e101e214241568373080608ac11283730356010c01882ad01de03c4284826712ea175a133c2e104ce100e6ca8d8d24863642133c2e11662096a0eccd1510ae2db2021c1ab045608941b9871f030a106c20a86b7083e1034133847d008634540d482a316da123c242827b1a621e1458d876b1a5906a632784028087193c13381ab045608941b9871f0836107c0d48481008628cc6be89d50536358413b81d88c9f10ac004823083b3120438f8a33030a106c20a841f081a07643278da90b661ee20ecc6d70e3e28cc24084850e6a27da021c1ab04ce06a4115822506e6106c20f82a3149e010c11582250d6a095c28481d891e3167c2c047b9845608a44a8803f136d010e2a9871f08fa061435986a50456089c35b86ad0082010c4ba8863059e0b9428187b90b3a174a3dcc22b0452249c2d9883b126506a638f847d035608ac11283730836107c0d482a30f720e944fa88f1123e25d412189ca923f0894114894091e308ac114897913a200f458b47b98e3e061435986a50ba610b422287bb0f720e9425987992371123e38f86b7083e0be441286dd24921d7a0d4c71f074a01640d4817688fb1acc35b84b5146612ba222c3a50659099e13381aa835310ac21682690351100e38f817684cf08ac11283731b020c041d291e100b20b840d4825704f609dc6e089d51ac908c6352822b044a1adc0788b2f01dd084e1d2805883571c7c1d2822b044a0dcc63282c105c245f20c2c185044a08a41b2818915420cb463983a5167106a635286ad085610b4319418588fa123c18086a50456089411386ad0452061469d82130082010c201891f1242099c11881ab0352360439b89291246120464d83a51afa018c31b4213891e061423e8479042611141508d7c888b0614247847d08f212044f98d80846311f424782670d6208c2109c47d083e123c20d803b04260a6c4978301030a357c6778737193611140978234888b11f4497848f060234ec352822b044a089c3568229134206ac0d489b913620e9431a863704ce018c118cd81090235f2109c48f0602061401d847d08f208ac11388630df6326c6778737125e23c46c084811afa0b9416784d90b0e026401f8138830b08c401d847d0602089411484451a861a3424282131a7e353c65e86cb06ca06142d5893f117e351a497c22b044e08a4497803f132523c61128229006a0604133842908fa11e424783010d4a106c11586b70d5a107c14d82a30db21b3423991b90c6a0164191919b10aa1b1c00182b50e362eea201c47d06021a941158225044e1ab411480410086247c49081ab035224a42018922846311f418086a50456089411386ad045208c40208043123e24840d581a912522d244914231883e123c20d803b046223c414d423184620c04352822b044a089c356894f125e24ec0d481ab129a254c5a4c3a5031218d24a7c47d045608941138229007e264c4d0894f10c61bec12b82130196321c0e88cb4929f095c109894e846311f413b841f091e106c01d822d05360c04352822b044a089c3568b49007e24bc49d81a903562534118895296930c043528225044e1ab41148993134206a40d589b1137208c61d286370e42022c12b82e1057a0b0c1188b43865e082a23ec47d088a2d0a033c08d0d661adc00d8066968708941b28189065a36f41d289d2888b00d42224b418b42160259fc71b03a9084e1128229005a020c109834f03012ce63c48c8288fb08941b2822915e20612070c50901c1025e06b847d012d2cde1158227001e02fa597c2f90a7d2cae26e84be95df16243da4adb99ee0744650497592ea2b6c6c64a4f9b022bbc632497584ee09ec6b642138456089446982128a331acc35b8455095e14621c9c22b044e0e4c5278975011e2d0a594c6a50d5a021c1b8863696271e0c0c84b09844a089c04381c68d63089c114859f0d61111e223858295df12146c64ae398ce35f45038d6090bb125c42e49778d9625da56ec08903892aa600186a5044a089c3568059038a18ca4c4c6dd0f7e1d0c3854445844a08a422248c18836105420f840d18a632842408c9e90ff31bc0c68cfa8aa7154c5638da08edb32e462b8a6319691bf613a823910d9154e5638dab090a319a222c36503010e5e2149208855b08ac112853b072d06be11582250aa606ba134c6a5044a089c35681c7038a0ea4318410f882a107c2224107845608a421a8479131201d2069c0d30eda1c8421581070d8d034e21786b70d5a21fc069876d011610ac20a841f05be02e400686c9021d041e08380d3085e1adc356887f0836107c36b86e3021e0a744924107885e1adc356887f082a107c069876d0856022c5548c0a81a710bc35b86ad10fe105420f82df0eda0ab42628721011610ac21786b70d5a21fc16184d9017200340838037006200d406986fd011610ac006803704d22a4c1808d3a84d3) (ReplayFast.packedGroup 6 0x1a94356830108ca32740eb83510a0a17e431a8509060234fc118830d1b4211848d885ab168233ca0ebcd3f1b6e1a9411582250d5a369431b861100b208c426184c1036a142404a80f5054e075a232c3011a7e36dc07586a50456089411386ad018601f405f800108ca369431b861100b208c415380ee88cb08ac113807d166e218c11283510bf208c41b981df05c21a521c9c22b044a089c54489ef012224f2156c5f914290a8e6de84031a850a7666586b30d6e12bc62b8481072509766608c63061a14646b241e596c232a2075c38d00b203ac0018007165103ae1c6832b068a1a94356838d00b20894113822f038a18dc196834f01d6141417e825d05c2096c6be40eb8d4a1ab41c68059044a089c11781c50c6e10b420d841f081a1c84282877105fa097413281e505fe03ac006824302ee0a7449282a3004507963b887210456089c8f58a7f10e6079432782a3017d099620f840d061a0ab212ec77105860bf41128227038a0614196834f06560cbc2168059032a1a9411586b704520dcc132825d05e600342a3824308ca16ac23180750eda240411b8d3888cb00dc373858108ee1e74267825285472b1c033427d83ea06ca117c0590d4a089411386ad0c6a2b7431841af8d4a1ab42b8860b0c6206ba0f2c415083e21020ecc011181506560f2818503b234840ca8d1909b634b20f2c18503b234840ca84d90456089c0f28d2d158a138439a41e5830a065426c822b044e030c64784e11a590766117818503ca0a8c2d38587191e065426c81d9112a123c19784b283b3061469a8185045e09f40ec42a384fa1b3c0ca84d908a6112c001846506020a8a232c479032a13640c2871d2376134c284846508ba3472151c19509b21a94356863510aa1b0426a427d8d9e065426c859d15da114c225801510aa1b04234847c845f06140f28c8f032a34642738d2c83cb065426c81850456089c046807f017e275c59b80c300c6344462f82c30bae34744c1878b1a5107663c48d24832b06143898d210e4206140f28c8f045e32e413e8d190546259462f8107030a076469887131a4210ac0ca42a3830a076469887131a4210ac1518195832a3442151c18503b234c43898d210856022c1518d150e8e109469442a385860bcc4ce427d830a1b3c0ec8d310e26348421591e883b306141178cb903ca323c3898d2103b20b841718d1501160af41618adf045a25943a441d98e6606141178cb90e2634842158d2d03b2347428b924304f907660c287131a4208bc65c808b03ca323c115841f081a08a40ec8d190d9e237c62f896505860af412982fe83b306143898d2103b2022c0f28c8f08561adc356842f0a0e0034282802b0a12230c62f422f845608941b981850e2634841868d1d010a10ac0ec822b04520a8c0128969045e01ba151c1851a2a08ac1128c5f0546142407a82e104ae09ec13e42a3830a1c3413e41d9830a1c4c6908721011610ac11582250002076465c837301de0c3407888a71a2a0b8468e85091a62095c22e87410dde09f60bb8d2883b306140ec8c5f0022339400a8d19087209f42c48d2484fb06143898d2103b2317c0098d11002a346421c858704fa0e343b882c3020d09f60c281d918be004467281e5191e0c0468685830bf246c20ecc18503ca323c07e803b0192106c1158415083e103413e81d91a3a1b9c36c86df1a2a2db41518d3105fe0b8c13d894a83b306140f28c8f01fa1c4c69087210116106c20a841f081a259416182bd05c2035c28b8d310dc21b540ec427d830a079464780fd00761c4c6908721011610ac3dc8d1d12ca0b0c15e82e101ae145c69882f31a2a095c8e9827c8f7306140f28c8f01fa00043898d210e42022c3dc8ce5003e346421a896508f20b0c23982bd0a1227b23dcc18503ca323c07e809903a20c0468641e5830a1c4c690822b044e0234031807f1a32193c33b85d71a3a10d40f2878b8d921b6442a46778456089c33b464f801e193c59b47858456089403c80f10002182239ac863191d1c4e0c284c10bf21c4c02c83a51a691cb6214871b23e11c4e0c285f90c222c2468646b58b8e2912247c185091e3392201c225044e100a33bc0bf0c9f034c30445d7830a323c68c800f0a32317a247d19f1a19010e0418042880718ac155c089038d09c623c82ce845f14248e140bb8086107c20691e1045e10a48f080bb05560e94021841f081a46e420182ff091e09c43c58616891f118c1d84403a3c20bcc01b84292372099c4fa80bb08f21c7c359822b082a1adc20f82290da2258416f84b7166e003c069806d1b5636bc33b8db2855b14b417f40bb8e3e06ac05d427180861c7c20f840d0582202441282fe847b471469d8c61152634e2118c1851a7e331c8e28d188177010c35284150d6e107c05d80370dce1aac4fa91e105e615141b1827104620b7c373872d0836107c152871f055a08f438942ad885246e2118c41b0456089c20f886300c6269415240bb8852010c38f86ad083e10341d291e105fe1b7c4128809017612ca0f2c1850836105420f840d18be2db42438d188353106c115841f04520a8c14e802b002601ba021c41b0456089420f822906e6010c0128969035207941188465138908c60d480430456009411283730836107c492829d03ca1b0c58341e58352010c012822b044a0dcc20d82270d6e)) (q (ReplayFast.packedGroup 6 0x15c40ca81850d661a9411586b704520c346d085d30b66261c4ef8a9f18ce12bc01f8bde816b1bec67940a38456089c4318095098a01fc215822b044a028c66381df153e03c4170802f0d29028e4e38195012a35842b8810703ea47141c68771058602e411b832f0ab61acc11286ad045233cc2d4812f026a26aa04ac195016a028c05d871d112a34fc0848cc7012a327403f81f709a617e428480ea812b02ec04a85f906a102560518109198e02d405d88951a7e02541618107046207441c68cf30df60cac4688d608213028c05d80b50212065204ac0a3016a02ec44a8d3f032a02540fa8cc7021302141868505071e368428488a51b5102ee05180b50176010c66340bb816a0e9402c819501460c0469f81f5012a0b0c05a85f909660cbc05d8c9d020e074467986fb046e358205dc19501460c0469f8da5016a01f405d80eb0a1e368204ac0a30456089c06180951939041e0888194814702d405188950d4a1adc1a8808b0a0a010c2fc86290a12041c1d280bb23c20cb42a382e105e60d3c12d8cc2820f0654045841b082a107c20680eb168e041c4528d42820f022c05d40eba38a01dc1c688ea814703ac08380a31926351c03e8677166e044a051c0b5044a089c04380a304d1041e3468106812b02541c94107816a03ac083821314f6351a083c225044e021c93b40eb816a06541128227045203ac021810902ae13740838165196a074447f89fb133205840af88e714b61eec51a416589ba0654112822703ea27ec0e88d030bc22d8467e4157832a33ec66781d1022307d40d88ad704f9041e0838cc1196a333c8bc8cda820f0654112822703ea02544fd896503a2316c0838cea821302d408480ea812b08ac1128227012a27ec0478942812b08ac1128227012a024c4964109808606540848ccf03ea044408183931baa0b246b34111811a1bec56f41098086023420a841f02121bec16f410989ba089c1148103087210d42c38157065e04246b885e116c235aa084c479032a08ac1128229046e08d4164827519b601d40fa8c7b134e00fc4a140eb81d6065405a822b044e010c08488630221042605a804301d6065408481118222321a084c0b500861c7c075807d0cee0014084816507ae20f466b4165832a02d4088d1c50bf2084a084c07d0456089c0618b370586010c08883a5021104460c28ccf1982336c62b84db0ecd03ae05a822b044e0e3402180eb0212321c66180c300fa218c1618b3708c9042602c86a50d5a069c319822b044e044408480c300fa0b0c59b816516c208020b2cc7b1ae22a4c6c8410982221c7c02c86a50d5a069c31985f9082a107c6518773195a042417082df057504260ca883300ee328428485c707621b74412846f02121ef2088c0590d4a1ab40d386330456089c4318ca30456089c43181e481d70e3408840b58d4a08ac11282270d5a03ac0eb8165016a069c11e863700b20974061807d0cee193c1538001002e03bc35286ad034e18dc0ca826508d207d427485850b0616ac2c38169087221fc26d86111bed11a6667861119c109960ca91c5199e462466d425d832a08ac1128cb1194618448e28c87010622f428480f501e20be40188cad0a1a328211ec23d03ae059405a81950a0a14241a885f901d608ac11491c5190e0c341518ca108c2117423f85ab08f2230465280750dae24fc37f8702847b075c0b280b5032a0d442fc8505011603ac11582270186218c33b864f238a097400082c3046e0cbc1958233054e09d40ef8c5707ae2a4c66b8cc315b209ba05ac30102ca09940eb80eb032a1a941158227081a11a46498571018601f443186770c9e0d4428282c3016a17e4186852d10c220ac35a823c84cb05940eb83011926351c03e86770c9e044e089800118c202d445880c70db2353a0b2c6a50d5a0594180863703ae1bbc6a38d5b09ba130430582651a951bbe0b2830103ae1a9435686370d1a1bbc13284ed082e37a2377c1d702ca0c0435286ad0c6e376c3c48dcd0b06161c3da8dd48d1b13742738dd48baf182c26044cf899e13a60ca84e91b9a123c6f444e9832a4714505860d1bb5133e670878919a5123e30891c484cb2bfc2c14165860209941518165045608941b944698d4a1ab431a83508547021450b416584ca141428480eb03ae1034352882b05460c341a885f9036a059439b8d8108ba1204632801115990596282850902ca09641328351011a03ac0b288d3010a08ac11280ef004a03d41868415083e17e426781b508d211742a982bd09d224fa234cadb18d61bec13b8d6482cb0654132830d011a03ac1a7832906a217e40da81b702ca11841a28ada85470c346a18d3b0a0a1424151834f08ba118423f85ab1a9e1b5c3e242a3861a350c042822b044a096c17080ef004a1a3422e42658d4a1ab42068265197a0d442828635054614b44158d570d6a34ec8d5834f0dc62212151c2650d4a1ab41a886350ae20a8c35b85050a8e142439081d70856117423f84251a9d0a762fc91c484cb065421581d701d61a94356835101161c8428285f90c6a14248e28265199646c465a86fb036e33042348cc303b22ba414e832f236511a60ca822b04521174503847908c2315c03a81650aad09960ca91c50e42022c352840d0a5a20ac35a8cc304ca0af48d882c3196a1bec4cf846599822a4c62b41d781d6) (q (ReplayFast.packedGroup 6 0xf441642eb807a0baa16dc03d11310ade01e8aa6855700f451542a7807a1d3a146c03d0bb10a2601e8a2c837f00f40df4285807a1802134c03d14dd099601e8a1a84bb00f4144423d807a236a118c03d0fe108be01e8864845700f41464229807a16ea113c03d0885089601e83fc843f00f43234213807a2d62100c03d050907a601e83d883cb00f410f41df807a0b6a0ebc03d15f1072601e83d2838f00f451041b5807a1f220d7c03d079d06a601e876e834700f44aa4195807a231a0c7c03d1239061601e889e82f300f41dc404d807a01320b9c03d0345059601e817882c300f40b94151807a05420a1c03d0285043601e810c81db00f4076415f807a1aec23b867b169616042db8432828f13bc0a381578006134a0a3c49309de134c2278007162904be1b2832c822702140a340b381662d6a088c12708f62a5a087c6e30f7904263718042820f1b3c1cb403d860200f2075c5f9071a06d2069c0151599010e38f896080831b64541403d8082010c01e80d3007f1af4576859d0b0620143fc803f0659034e021803d240e00f40218aed0082010c2be803d0d9e25843d787bb0ffa0cb2031c2c91305010e020803d00c61c7402180b98dba2582021c04100c6010c01e871d012b1b944b040438e3a107c2068043074a022c17f82c0811f001c037406380821a9435686330425016e21386cf23e5010601e84270d4a1adc047805b045e0e348f580630d8e215415a82b7008215142678d5b1a96351c0d78cbc80c700f4213808f00b647ac37286e30dae265c35286ad0c6a00f4213819500c602546c48ddf1bca37a43ba8cd3014637342d885090e1a31cc05ac0151701028e28688bc812b065445285b30a121e242d88dfb22ba376a031c9d31b79016e01e9207011e1a94356863700b61b9442a405b807a109c04786a50d5a18dc4a4822b044a107c206806310aa1c8404586e308fa016c17f80a3098a025407840a3811e1a94356863700c62154371872108fa00f42ce844a812b0004581405b90aa1b8c0458721007a061435286b7057a016c01c854706e21414010810e80c7023c35286ad0c6e025401e822b002a2b341138063084e105420f840d23d61c8404582ff057a0d0c16f4095845200f411588df002a1a943568637159a089c03186b1011e109c20d84150d6e107c206832910aa47ac390808b0f760bfc2a38581057a141421d82c305be136403a86fd1a76326c8bb8cf0811f1b3c01e40678b8e268a02dc03d0456089407a8085011e03bc262800108fa113a02cc5c715d90106352822b044a1adc569403f8f661e7a01ec30100b2019c2158095007a034c26c86b30d4a1adc356850700fe028c32784390b0e00fc6738c610b1222c46a58d4f0d92160c36c805a807f00f402c86ad0d6e0254283807f0d66034c35280a300ce0c3426c843508f210e43048001032a02d445880b919fe32d436c81f508e60104284803f01a902e623c8195031a01040fa80b8808311e40ca822b044a08a40b489210b56010423a830524161b640d440b98b0e01641868095031e335c2c186d9098a11ca05ac09509b20164359803d01a61a9435b86ad0a0e028c03f864f00ce0c3421c8587032a316c62b858903ea041c6398131039205a2033c0590856025401e80d309b21acc35286b70d5a141c046807f0146193c3048067158e02e428c843918b6161c2c480b518e502e601e80590856025426c8cf70872161c2c48dbd016b160c265817680c3004c03040a3802e07a2047c22b044a0094077405988da025201ec0950d6e1ab427e803d0a12028c2fc85b0807b1ab435b8095007a13fc64e80a30bf208941138059011e36a41558195016a331c18688a51b4102d605a8d3e811f016435686b7012a00f427f8c9d080634fc0478cc7016b041c0e880b4811f1ab435b8095007a13fc05185f9061a368457a846080b31ab435b8095007a13fc05185f9032a023c02c830d1b42118445285ab0b0a36a2047c0a30bf2089411382aa80b3331c6b0803d193a065420a82291a7e041c0fa81d101aa33cc04780fd18ce00444688152807b03ac6d2807f014617e4112822700b200f40e38d3e80b301fc35986b7083e0c3402c86090f0a003c0338535095e2c4c2a9405980fe028c2fc805904560894113872110c60dcc15380ef004a2b8a01ec0eb1b4a025405185f9032a08ac1138229198e01dc0fa82e101aa042416180b910c616c46b0823304ea00f4633806d00ea00ac23c845d1b4100f613a819513062a4c01e8dab1afa059c56c854e8213025403f8195044a08a43048017001e33cc633818d1352131c15e40eba3fe0252051c09508da04440848cc7061a03ac64e80a31b5210b4359841b0456089411386b7083e218c1b988a71ac235f43c18a9f18ce12bc14d82770322154c58c41118212331c0758c9d00f202541158225044e13140ef80f112d20b840178c671afa095c43182771ac104260758c9d0456089c4318d6101d63274084807f0222182416180a31b52100c0648971046104460518da90212100c69f819503ea03ac64e809500fe032411282290172005c0078cf318ce06344d6823109960e3415f4109812a13642608da481d71ab435b92d5012902ee2d083450f4d028e04a86b70d5a4b5404a846d193a0894113807f014601641c680bb038e08c205dc0a30856) (ReplayFast.packedGroup 6 0xdb6018836c8377001c0dd48fd8d9223f22f7c52d0bdd06f62d381bc83f700dc0fd465b8d92196a33ac0350ce91196329846483930d340e4492788562522492c55f1559248e1a28aba9243004c54a433b87320cea143c013050d23ce36488f286630dec19848998a7622623fec3c50ff911a62f684688a731b8c29c449f8056127a1edc71b07b5247e3e986c90f3e0f2c47946838f861a0c3df449b8bda171c24d867704d2161248ec6e30dae119a48dc027005a16042e28a4a840b109c10249178056004c1b843cf8db20f3a48ac44f0dae159c0c887d30d42257c55e4265900a0992483c7891f4924163c4907891ff1e247e145d789c2175a27ec31303c60bfa056c5690a0613f4056923e8a7b179c2b6810c8a5303c429e852886430c8451e45298a520432476c83d1cc609e472748eb92b224ac0c847458dc61d12474c3650b96238a473cae906c61b9422848e3865216142c087950f8118f638d8379064618f417582c090171114142c2850965154e04383a30482154c15f46a5806a10a41b2812f0dc61a94363436786ce0d661ac80ec8f370ce419f80ec8c5b003c4e645b58c5a2dec48883a70f3616d440548d98902176e2ed845e8bdf1b8c04587210b8e20ec38185ef0c3623622f7c52b0a3e04342f7838a91b700ac06348c789020aa20efc0ed03be0a4e14982448f73109c7f3842b1fd61ee48b68ff091830ce452b47b9885a3fb43c48ff5084e3f9c35f85870b1215d42bb8f6d068a1ee419583290f4e1e943fe87b3122d229e1d18270913f0be404182bd016603ca44cc031169d1d7635087190eb922260128079022a1f92442c613046909be01b86e704dd21fe18d814c879f125c1e7469181e21a44079486f80060ec636783b090cb027421c81cf1641218e16484e112c9023e001808e90c31e248434841884e10a4242848720f51d76298875c907b3904840827b20d520b61f780ec901341ac839847f20d9106e404841b1cb5202613b82791d051ff63fe89e2816f0f2405b456f8ade0c8492486d50f050976010825c900b1a8435785d288fb1fe423e480182c2113a3e0c32d0f861f0436e81fe85371f4c35e86c103221c4418f829a8fe3114419446818c421a8434e85850d0226fa0a3c51f028d1f263e187bf07d624123e2c6cb06011ee619e8a4c8f5f021411341e1817e078406044158ffa10523ccc6bd0f491e16010885c8edf1aec3d2476d8abe15b40784567a47e06442b382128ecf1aec3e1879306511d3e23f85db09d51d2629184d2879f1b2c23a8473079e1b2c34647378d9e16742258447247d1cd62f582248e47179c2c04713a36a13d403f86ff8d7a134a236c46d0a860f0c18346fd8c4a288a37dcb43046914de0168892881b14dc20646ef804200f2072c56301c91ade1a2820a8d6b0d14194415582aa2d0217dc6e5005e0bec55980ec8b7f00bc17d41f98a2e490a0d2c36303f1060643781810b7e06921a9c35315850cde07e80d4864b0d5419b832480cb021403246b380021ac637185c70b0a1604356c477169619ec32882dd02191a9637184770f8a1a1c1f5875110011a56924843d0f051a3634082da8cb31b2c00a8421150a210c18485e50cb21a041e7810c8d171f4c36486d70e06118c47e465b8fa623cc32d87a08d0b10a453946778dae23a233ac5cf0a5611c2327c47924dd17c655c85f10b1e2aba094c6dd025115661d282718656193c196424980421b4c4768249065e09d4512926f0b0e09c21c5c5830b02186c2dc810c837b1b3c3d287a7084e007c150815906560ca40ad838b078a28ec0de925f02ea0152072c0e50ab1198e2898b2a8c9f0de417e8771138201321aec35d073a0c92326c01d0692092c126831701d9033e06782568c8f1b9c48d4633803a2452091c31d024518664128717127118262b284b48c03022c113459b8d7a166c14645f789b6241a2fac27f0469176e2d58b55086d172613c8234854f18ac15385848b7717242dd415f82be16120aac61902a90a9e35e862b01120a9a067c0cf009117668fb8f3e8b77161401a815e8b531af419187988a830d9410587930a81156e2c0861b02c115562c282a7854e160a0e1c1c30b8a06222a9c32b10e201322a7c08725020a142074525863e14661bd80ec8253209438b875e80a315b402881288a2b05ec4f5422b805208aa27fc3a1101e0fc419644e98056210c24c8b14899f165c2c144cb8bce0432263c3e501d90cc61f281a8807b00f48fd4209866208220eec67503b911f635e879e88f70e2c2fb91f880ab01542fa446d963e238a234c6590aca0432059c569016511962ae924088a309cc55981db065a110e1df83e701d90c3636d803306c21b240e3830d0d8d10ce26e864a85131674144441f8826101c15f82b90e360bfa20dd0e104fe41da20ac57d0f4d104672187231c811036292810c88070e0c0ce4301803e167c18043fd8cf615520fdc6e703f62d2c33d810c838706242e5812f038616120b9c6d9006a222422885c902e6145433d83b91696187c08643f78cfe1a142c243d98d160fdc1ebc71f0e3620aa1e9c3a306590f4633183d103d90f3e2ae84a3089d0ee62c0864d0b090ec62ce8300839300740e4439388220e040a9430186021602002c0050d8d0e3e19683290bb60efc076403d807a28c21b9c03d146d0c3601e8a1e8603)))) (q (q (ReplayFast.packedGroup 6 0x22431581be80cf14b42d8808b0dbe16dc2cd80668c271c640bb453f91da20f429f827f2171173e3c48f048b771e2481f44ad8d42141a182c32d077e0ca2033c52d0e32134c3298067095a0c1431a45b78e3211022cdc67d0eb915ce34f8679096e11ba2adc6211271019e29687190ab6134c00380668ab714b436f85c7134611bc003856515ca1884234838a860b189c329842b060a47aa256c52d095a14b436f8719085611cc21e86eb0d8d14fe13b883c897b09ec37a44ad8e3210ac00384d3087a18620e3c361038d115e46888f284230e7407640f9810a0a8c08985350ca6038c07c82110c690fde76983598f123b62182c9990ab218d217ac6bd10a614fc17a855b0b050bd627b85ed02190bce17482f5009a110c4c842e787ee2112092c05d02490b2e1cc83c705750ab607681d705590a4e00982d1052505c60b880ee855b009404181170fc909a6173839901d907ee01b81fa84a3173c33d926a83ff15f4522814f03fd08be0458554837b06f43f341d98aea0aca0dec1bd1dc202440ec874f1dd90766048847f086e15d427541bd8f2e02440de832f12963b3413c886c819b00ac06641c18f36250a0dec7970122252c2e48ecc830716042c286d7085a1b240bb867703fa1f4c2c9874304d212a438541798cfa19da0b3c345037902de00183a71222225431780b70395057e3c48ef4829f0d8c0a791eb001219a20a7c2f30d7a0d8c136866906520cb41c08007073a06d206cc583065a0cac0e5814f11b9035e90385f903a503362e3815e8123024440b80d9115a0334447850f098617e406c88ad019a223c04888170a1e11842d585790b0a207a066c0d7134a1af435d80cd104201f40bc82ef05ce29f41ac8948819b035c4d280cd134e01f432140d78122205c3a684dd02ce060c003802b006e269c06b88208307024440b874d09ba060c0b3c167111d060e3a68091102e13743a68091102e1aec06341678122205c06c88ad0e9a143c45f84390262207c2b984bc826322fc5ab843881b303640e0882081b3024440b874d0d7e03344d38a9f134a13745c08011087220742c38589103e0ab42c140d793521fda066c7f7019709dc04bc613046902464cc808b0d7a1aec3e68091019a223c1fd802b0c86267c4568185134a207428481d1012e032c03b88230b762622066c7cd0122022c3a686bf0d7a03344568a9f004a2b344d28011103a074406b850908c216ac07091b10bf213542c284d9131a207a06bc08b0b62134c2fc84d9036602640f988ca819b1f34048808b0fee1d3435f86bd01ae0b2c23c80cd103a1f4441180d90a1216c42fc91c501c30e3413840d981c2224403b40cd8e9a1af404582cb08f202444cb80cd08c216ac0708823004e12b44d281d1012e032c12d80d9069e46f2070c27503ea01dc06a825101f6059c0c58074819b1d34048808b0d7a142422b85b109a617e426c8439019a2694256882303ea09f40988168819b074406640d78f9a024404586bf0d7a20840ec8c0b103a003c4d281d101ae14242d884d30bf21364066c1b3019a026206bc09101161afc41081d9103a302c00789a503a21af404b80cb00ee268441140cb85c2032c45482c08123022c3a686bf0d7a269c4d58821038222b4070881f01ae223c2408879086e13642c48505103a142422f88a50b56208c0198069134a03f4048804703e6062c0c140d7838222b404586bf0d7a00dc182822f02f2207428482e100d2035c07e89a481c30704456874d01c2223c01b83050b6e166c40e40e1890221e421b84d90b0e141407085809357269c3fb808b13531af4503499781161fdc35e8233046a0b0c50248a1801e05ba182c0370e9a228440f8589086e11e44ba8997060a0d3c41185ab14c5228615385bb02be1f3441185ab1141184e3098258934f1b2474049a58d923bca4d0c033132f0d844ba49899312265c40b49998d7a021c31f8552932f1b2489e87890ab245224c4c74d0d9244f440e858912b525e62c089790651261e1a2810116821684194832b0ffa25e63d987a292eb1aec3f840f9805a03e24b4c37b07020ca22f3c1430651174e2f385d290bf102c42f45af8116044c151853506660be42d7899d016702cc07a409189b2135426985f90a1206cc04880d492bf01ec4ec416f885605ba4aac39d14ea03b23c7c6bd01160af441c831b0f1e133416f49538b620a761c6829c92a305b4230894f81a2096a4a6cfdf20324714790494b8d760c4a4a4c03715660e3c0ed8328928729341ac832892830cb4406832b07960de407645338a6604322bfc5930b7215fa49ec789215522860fa818d02d1217e18e87e4892b125442f48198a121c22085c6bd02150fa61f480ee821722844128819021524ee1b1864684030d9c10044238f1242fa06dc7210b62108c2d780da8b8309ec5ec415582aa056a2cdc15f0b821aec04581850b36147c49cc61b021924ce26d916d11d710d42c3847911d507f63e986770f860fc40fe488385c6220a198c6e3062700dc187cae906c6114216ec30f0626197a0fdc65105ba07ea07bc01d0d9a0d045c980f706520cc4126492f8fa61b2436b814d0e2215ac257492d806e1b9c00a8b3509321a36111868d08e5088e1118ac09257137445849298d7a2622481c6c91205246e48d8328913f1c6c44f441b845a106a30cc6dd0c31) (q (ReplayFast.packedGroup 6 0x644388831f0a4a1e6c52684218f1241521f5c08f082a3dd42c48329065a211c82788150dae1f4c3e187bf0b560fac3cd8299160a1c4220ac34514ea1ad4901834f06be2f6c82788150dae1f4c14b823f086e0f1423c80ed05321c420ffc08f0ae207fc1a7835f082a10845ed904e8843127c37187d30d921284481871105321e6a20ac02b0dc60d145ed904f102a1f4c21088f3047e28342e682b683ff0ca4196832f03fe172482741ff8dc61f4c364830909421a1449487110e161f2414c8aa4830f0cbc2c388f2830738cc0479035204e15c40c18343007a0dcc8fd801d069e3dd42c488b307fe413c820849d1205060e719902703060d3c0c390271c66405c14b83ff208207fc0d5426191e6098411f4297811e161c2c488f3068a3dd20ffc277011e08d41978789065608fc3fd9054830738cc04783290d6a0ce47ba858907fe0acc21b9041209e11e414d81aa8293060c2c2408f8292023c0b9c0130079023e826808f0b02161471988e303fe0d3c8138173030f22cc8274173a09a023c0a4858506860cac3fe823e82930524826808f0b0216142c3817320822bb481a8187030710b40c181770ffe19da0a4d04d011e16042c281ff202e38cc0a482971f9907fe1b181ff06590a5e047904d168210520a4c58104160d9448d8148830f211c82741498292061a047c08f06c647ec14b48078512239a14bc297202d14a632b8636852f0ca4197808f052e413c2fa86611c650a5e826808f0db61b242e187d30a51023e14b808f209e409c41e8807202d20f6813808f209e0a5c5ed4807807a004c4598e328ff300541d84297869e47ec14b4529885a1e9c3634297a04e023c827834f202e09e43928328811f023c813417d88be25ec12c408f8dae16ac047817d202d03c62cc80f082fb05cc8208343007a0a5c0108e3313ba40d2078c4a90219023e82685cb1f9a1f4c2e185b90d9210b436385ab02e6410431685a10b3217c408687a7069e05f460989511c663c342548a6d004a04640c8808f01e214a457547a7865a19763df83eb07ad18b64ac85830caa1fe431b4541868a19720b9d04d02e6016481a417382e641342a086e3209e16042c285870d5a00ac1598e328a83171c8264173a09a05cc296902682e741340b990170db2171c2a04173a09a05cc7e6824f0b8e10842c08e330b4210522a0c5810b0a0dcc35644159eea409c8268c13069e1604194858714e10e2e367859d240e2bb43d38679082a195431b42318da208c2066c0cd202e20f480a862d203e0e2c80c87890a824082316c82f100e033480b883d202a11fc80e87ab105e0bb471580cd202e20f480a901d0d7e3a84500800f153e302c783901103f30b8c0fc40cd905e033480a862d0d570bb4715438ba03a1aac30d8621105e201c3c68ea1099a04342c9838a8d5720bc40386ab0b0918b64178807203a1afc3fb8f07153e1e347504541905e201c23f866f0a823f22066c62d203e033480c882f05da38ac01584b90f1240841d2810a819b20bc17680cd1c55187630e8a808c5b407440384db097e407441788070d761424289850d1e0e4054018847305da11e4715862d0f563a8241ec82f05da38ac06690190f12156481048238b5616cc2c090189043404c00a85ab100e2c2a400c47905511bae5e685848d5716ac27546618052239a176c66120321e2481086eb06c611441768fc9203e1aac57d8f708d570634355804b0cde09d432390148d5711e4242901510b21aac440901c8dd7198480c87892042404437585ab10423f242e888009043208c4208485090e405440388ce8dd7198480c87892042208423c8841090a121c80a880720261b8c23786c70dd646ec28484d9097e405a410c8211f92208e13d926f1ee21ad41a788b29043198480c87892042207e1d2812e900329e480a466190024054330881d8b5629e240bc0831e0d20062e386618b02161c57682b320250a3e1d1812e83df40b42a790e680df0a3c03740a58cc202940f746658afa19923fbc47f2421081e10387f7226a143c89047f78a2e144c88744cb8cf2132a391c7891c7914762c9856288b3143c22c445186c61b9401984510a391bfe3c48e6689a717ac0cf41478926147c0a384d30e45164672a8e7904f2391a2b1c38b0c42160a2afc01b03c109861e282608757007c1d5444d803603121d5c8f10b3e0584226428d80fe165c2af859f051a1f9c0f0856d0ac61bfc227428d8b22165c2c2828d07560584391c6bd089d157e31582a70b0a20041d542f5889a114c2af82f48a67148c29944d38002000c26986c108e517b62f68722899f186c26741518a0a05441a844a58b2212923b7c71909a61354290855a8dd71af436086eb08e90f2e3b783cb0f3d162e016858a86ef03cc07a802d06ee0852238c03108e11f9e2c8855a87970f2c40d47cd802a302a039c02700e50b6e00082da8f2f06d415e883908160b7a3bdc01b02dd1d8600c816e8deb1bd41384749821a13dc1c547438586259237ac96907320e740d481ae8dd7000422742e589f20b9233ec0ed05d61dec3b046698b1e2abc0d046439f6a07448274627810a1d220abc44b08a6157c0ab4135943a194c03241338b0e04b4197813502661e943d383bb1426264a30cc4c10aee45b22cdca7b035907ee373858103f61612296c6e5035a171c0fd8580837f) (ReplayFast.packedGroup 6 0x2bb400a830d096f170c2dc84b50d5218da0cfc08f021605f421386cf00b2108417d9057053e1c140ba819f07eb47ac82d419f80b23f3c36782fb1c6a3ddc0c690570e6641643b58a0f1d52006c5c2819f13761a8c3bf84f9089d05f680c901b11d23f2402c9015085e16745768821104629e4715410b8066023c0be810b02f20fd459f8789209641a44a28fd4896300c454d44918d961674186895909462bb42c18655099505f60478179084e1b2c363810b006605f482187d3167e416c286847b069e117412c847912ed11ee3e4832c87eb04bc1b2847a82fb16749038aed0cf218b20bcc659092e127a085c6cb084e46e2047c08f021616ec0bc810b011e00cc47a878920c609e40be904b08fe10dc2c4831f1ef905f6831906709b622c446d8e3c82f3023c08581790b75015e3e9805702f905e604781790215015e0d580570ba21d4433b417d80ae1744381417991ea00cc3c486c90fa6419c1ad82c305923ac403e84b708ae3f540bc827504ee1c4471e8479094219bc825417984ae0964170834f0f920ae2085c17d011e404c0858179206640e481b842d20760ed481e91eb07ea3a9416484b087eb01f43a543b584f2283c5ec8ea51e122a7c7178485076905e62199036821740dc216803302f240cc36491eb207a042c193c5ab22b905f6019817d064e415c82c84db07ea192c82143f589b62c9c46d8e34864f05f4047832716c200ca0e0c2790ed6283c4418b2703810c9e82f843307e905f6019808f02fa4064193904320b21b241ad82c305923aa425b849120b512de03e86c90fa61c6c1ed82bf03c61e6c1cc87a10cb6206a248c07d09b61434486887905c20b8c71a82bd082b45d4787432788521f4c36481ab23d6265471a827704b20d3c20a832c860701f41ed8a7d0c7e03b20bec08f064e05e40198303092210b43e986c902ee47ac08585ab0b8605f41a787a6892310b43e986c902ee0d6c8f582c92092042c2e187a7069e46ac12c827703810c0e474842d0dd200cc82380910fa605dc8f5810b20ca170c2dc850d0c5a1e9c2c385a1069e0ffc22e895b0b1e46ac71c847906050c9e80e8327202a00cc26d842d0dd220bc8f58b6f203d0c9e193803288eb120451741798b8e16142c08179172d115e09783650f9110ce2e385850b020ee45cb86ad0e8a2e24350802b096d0fae2e3810b83fa1612047c08f021610cc10183ea8867023c08580330406076c0d2905e884317441b287670d490e2600b89cc84071b240c1410ba02600cc0d2901c811f00cc101808f206e042c82190570c96136c82c410b8852042c8dc408f840600cc047838907d7076c81c43898066080c1c483eb16c20fd63a7904687d72d8482f439b8a1a468a1c4c9f70b8e16040d6879d0f221ef4401832a811f404c80d8389202a11fc04743898b8e16042c285870d5a00ac1598e2a86d301f42198ea0821711141d2834f050a001c041810b1e1e46ac82d432789b6166a101c0330fa61b241939037203241648dc871f00160d6c16182bd05c2080c12b825b04ea0d3c0a687110f7e15ac41287828307060c2224367869e05f21adc4db15fe115a193c6c913ed0c362ce873715da112c33c8a5486073c4c0bf8eac85f7005423a42db89b629a214bc07d092109be16182ba83b70e9419581c7865e17220e0cf0b1c622a7c75341a589b618620c1c9c30509023e21682a9019a477c80f403380662ad40c14033806609bc829403383820694047818303b6410404a80331f9a16cc1b186e50f1241543aa8f0d005e16fc55b879b064e0e6c20a87d705f500ce01981c683b70d8c3728427006e252c3238ab7125a486c15281db07121054193426f829e060a0d2c1c103061b2c0478571012a07fc3e986e506c60c340d28683100a174c494896c841b1b943df87c30d0615341068273100a174c16d41ff8fa61b2c372803715a207fc50681b90b9a0a2c1818213123d07fe01b8a9b04de158451341c1a02e40d4828829706ce41040e08673209d07060c181ff0516060c047878920aa0d6c0e043678662060a181c6e506ce03b41fa8858852f060c372808f04ea0da47e68297208207fc335904e83ff060c37287d30d9207fa14bc18304ea24ea0ffc71108f20a5c21b41918f360caa0c1c1830dde0642035c34d054201ac0ff40a58d9e005421381970fa2169c229895d02b20f24052419183061b3c1f5808f06063f3424e90410b662c14181808f03060fac3678421204e405c0c8904f04f20054213923f089e16942d1878920aa47cc8298bd91e1a00940378569022a140a24ec0150dc611d624c802b08e9108681390170322413c13c831f96661ad2181d027202e064482782790df5064636b81830d96109c1f584a70606005404787d30ace064455e86a1063e1a5421043eb893a3f341f5904f1c66023c29286ed2081149604784210212060a23ac68d08e90fae24e8fcd204e405c719827703060fac7ba864f093f1f4c36586d7084e1b1c14d8abd06f61054438449da02e38cc81382770df511ee51986d70fa61056341865c87d705d40c143c38b4e0d140ac435d86820d7432641ff8042169c0ac4175803e109c36789230d6a0d1490185a702b2056c1e1888d08f602940ba4183a04e060c0b99035202e07fc820808f082a3dd41f5835f06ca3f343358697209e205423c86d70fa6))) (q (ReplayFast.packedGroup 6 0xc44434647884e20fa30bc5890c2e10da317c29910fd18b61a288f2894f1b242538015122918a62ce8b7a8c3309d430bc47912cd17ce0f989ce839b2a3c0e64549810e0ea42a489e101fd13e621384f88ba716cc4a845d1a0021dd489745cd878a3d2a206c40d0e8905f61cb85c702f916fe5808001153516ee21681768b5f11e457845a98a1e0f0a25bc923096e1ad43d889608b4b0e9422281830b520caa2d0c6df12c1075638b81d48b3f0f14895459b878a3d4a2c7c2d301d915fe365844a84df1c7c1374565823a197a2b0c51705c624322a6c575086d14a62148b0e84df0e94222832b069e0cbc12d823705c209ba292d1ab02f70d3c22240b7816e05ea151c5af005a0a8a074c5b302d902de3178765010a10ac05b83a701d249a20bdc765011218bc38e817b074e1494343880e8a4b4a041d389eb039905ee044862f085602dc94083a7001a05ec0e642a38a6a227c15145038a2e117227cc015235d12d67f183851c95123626c9176814f115487e90fb21fe119c24280a687c7142438641f789b20f8a06fc07f09ea2fbc0fb889301be157a229c3c51e81100e3149206819f09dc3838481019d0fee27e82bc87eb1b8c1fd4071802201c20b7c01702dd0dd638e842b06e90f1613c8096877700945e843b5805622821cdc27717b10e1601388a086eb1d4c363428581060be44ce4175850a05d41158032862702ec021848c850b05d405d803f0dc6140a0bac043061e00fc80c838520ae1b0446482850e8d015602a817483b71b8c01f40bb861e00fc189837501761b740ed906086eb1b7480f4313806600fc1878313008608ac80c8375070b1b94814437583b6415a189c30f007e0e141ba81db06250dd6371904486271b8c80a42eda0661b7c81e41c1a0521b8482d410186ea40bc373904881771b9436e902e80870404019803f0dba1b8c3728313061e010c812902f0a1a0eec8d19022808700fc3718101061e0eec1878101007e1b8c02180bb05da1b7418986c3207a0ed481d40bb877640ca021c31305da09e4474803f0dba040418786c30d7600cc0e0847f07363f4c23e80bb0c9619a47bd84dd078a484402141c18dc61b7436180332092070482343c5885e1b9401d8487031a247414f89b285db23a401f86dd0dc60c4c080830f0066405480f82ed0a1a38ac37583bb0b561eec809832d06520c1423f8459073a0ce41568f0687771fe41fa4101807e1b74019803f061e040418983bb078a1aec37286e3204a40bc81183011ee6167420e8fcb0d3238b400a8801247d0f1637286e3204a192c26d902c87770c4c019803f061e076c08043698b562bb2189c30f006600fc37190450dba0c4a080d01b1016040480a836910de404a080c6e70dbe4044080901e870b1b94371902486eb1b8436f902486270a84830430f8dae00fa142c0831e1d0406222834f050a46ac40b40a592b6161c05240bb8176040490183c513c50ad627c920684e721bc405422b8a1a130c2bc8460814b13e42c1403f807e053c01f80a508060c4c1dd8029884e0d8c136802912ea09cc90d822b056a0dd2136c363061e0ca4196847b000e00041c28795073a09a413681b50d7a48fc22985650be612d2106c3630d960832246c48d204108363e9820c86270c4c01f44f98bf24562248c6cf060112363c49018882b1c7c129c94b04a5029601f80a507760d8c0a78329065a11ec152c32f073a0e1413482a4871f182c26142a5891a09b2052c0a5077623d2148c30f0012486a0dcc60b0ee502961529037007e06e482b803306c6053c380844520b63c3c82e90590ed602920dcc0330372410c1b1814f0522416c4638e34837300dc0dc8363156e0e3a152c03f054a404c201903915d2239c19780290bea38ba152c3bb080600fc019836315d210cc473832d065e00a401782a5029e11ec1c2826904da09d411a901b202a1fdc78342a58812102c1f382a504d9100e1dd803f05170d8c545814f065a11ec1ce87db01da09a4145826c8787069423043bb821600fa150c50d22ba069657b84c282170d8c22240a589b6144c39587e30e79023e03e92ac80873abc20a8e3a807f023c02190310f12023c8148043014a124401f40a5811e010c8188789014a40a2021c0430216023c0d242038106202a0d2d02300660694816410b811e042c814820320521ba401fc059007e2582101c08f014b0294811417d8b021e4430b40a5814a00ca085c08f040640aa052cb612059023e04783bb02fa042c21386cf0086100c47a91eb04f200542138b810f1241a45ec8f1680ab00542138a750542059c1e180a500aa01a225bc6cf0b4e0d145929202877705f4085808f00660a7c1dd84b7008613e439145038f12412a27cc4270d9e010c3c4904b090a0aa48f59068896f010c201c78920c50eee20183bb00861b3c13c84270f12419c8f59069141e3ac400d89cd11923c5a1ddc571006638dc13b80430436418c3058e370d9e10840ba8fd107763de2201c6ab20350eee0c689b90776100c56587a482ab007c2cf91d7083a16040aa85c30a5111f6353869f0c6e15fa1fac6cf061a481c25b8aec833f15fc3ea847c82fb042c047817d033e0fd220aca9f1e290fd621380330d9e1b1c01f90572086416427c83f504f2283c5ec84151d5113e636784271c6a121415483f4807f1b3c1d8803f240e) (q (ReplayFast.packedGroup 6 0x2dc722406f811201bc84581f92122405478e81c31fb60b8c8d58077069e14244a9832c83f34234042907b097a390c39082b30bbe22c20abc39d055903ae27a801b051a0bd438940858e42167436781570ac501be04480eb213e428c037907f010a2a1c7904085810a427c04cc7210ce101be851909f00de3c840fc90a080df428c84f842b010a02dc7238025077600548bd8781153e42843b58f85002a303c80c85591d72074439083cd10aa0da423c844f247e13642d1809901f601ba1b4c72108ba1bcc52985090f8e135c282887708760f2a075c0eb0111076627a801b15f903ae07585c703b210443bd87f908220764437820506d103ae0ec80850822081444985e520363aec0758f868bcb0764042841101a6081444983688b2f02dc72643698d560da42428e011c3203ae0e8827101d608ba208c4110b2e171e80d8f23053b0a740e18fe08b2f165c0e185e48b2f05742cb44118822171c8544411882242042ed84811c9212f647484bc8823104447485e58e9e3f62208c41102ba12f61388399073a230415641d985120762223cf2903f242ba0ecc1d9097a111c724901b1e46009c14e8fe08b8f1d3c84244d18002001c2684447888e009c2cbc74f20263f6414e8f1a89a309c411784ff023a0b4c31084d0853b09c414e822e89a301d439a80c0897b00ec223c1c30071076601281d91c92236484041d9804a111c72581d92109111e0128411816e390420885da816f09ec242845d016e095a0ecc4850bb502de39c84bc811341bc83b81d9016e41e4044878920e10226044842b20e641b431585830b0a16ac2f287551e32171c00685ef088e165c29984d08bdf41b4404845e8b8f009453c8e3e83b341cc83685c703b200940168e3f1fae12142f7866f20e117be012828920e638fc24285ee8bbf13642c386270ac507662e3901120ee41b42f9907103b241c404285df01a638fa2efd0730e1a142483a876b090a29e433785ab0f123f5c37990790f8e177c47d41d9a0e641b440481d920d5195e101890483b310ac042866f1fae082c19781d91c7e0eec4508f7f1d66182e2c4919e83b3076422f45f3a0e641b42f980d31c7e12141b4c36908bd17ce83688090bdf176c83545c7a0ee41cc8368f190bde171c83885f31c7e009c3ab8fd68be741b478c85170e19171e78c828920da145c2e345efa0ee41b478c851720e617bc3868e3f002a0dc22f7d06d0b8f202422e40bf81f602fa128c543041e09442e343cf8006001c1e745c78c62195c0e2452d9266451227dc21309f50c7619b85f309850b1e21486c923d62652093c015093200ac54885a300de15a40938419063a2cec1634101807e05d4080449b8c162852237c17520b50bb601f817505d910ce1b6826f213d0c2e15b830a881b2cf4485405980b200c435843eb83a227a21ebc6c10aa5046608c8690854f006447741fb89b613b20d6c0310e21043e21489f880b31acc02c810e82fb18ac0448554821f11bc087817d081a05f436f86bb07ad043e0e181fb0b8e06b4087858083f7126c02182a721363c7c7ee81fb20de171c39d88e283f71b9c0fd42a7893614b415384930dc60fac1eb42a7854e1b8c3a285c708650a9e87b90b50d620e6c0158e5e837f0a9c0df885488df1b8c2e381ad0bde1604310850508de2e240b247539fba09bc7f544939e5e09bc78f42e589260b923a8c02107611d2e1258acf04990286214802b0932210c46f800d0ad202845cc462588521b448f5449b8e8a06b42e385810dc612e420683d7021f1894087440d8b8e16040d686510b8e07f424d8593081910ce1dc84328e8b1ac436dc00710151aee38d85528867160445b846e87af0164219410f8aa6103c1e9879506be0f5c08746b38d6600f233ec0190079199626e84ec83f700dc0fd87f10b56255a2b9c67b0ae518ce38d867c83fb1b5c0fe428b8db60a2a186c6cf061905460a8844e851b006c14643cb8d760f2a27fc39912a913be27f894087270c4442f42dd88260b7215bc387072507fe34e82b680af1b6402b419f8b26067a0bcc1ff02f10a46372829082af13bc0ab426985de09a2092c56d024915f63e0858487fb19e41fe41bb800206ea24ac6510cc901ae0358632819b1b44066422f8e4208ba132c6e3092908762be8264828f13bc0a341dd843a07722b3c6cb0acd017638d805c8aa70f4c2a983ed04811cae30887728b7f22f4276850909b216fa1f5c6d907d519561a783d2856f195415b85828e47187c540456b9166392a29dcebf109e42b21b6c26f06da1cac851436d84de1c8c21491f30dbe1fb43f98b2709b6236c723405d8dbe10a41b6853b1132020c17c803116c603cc15e856b00ba02ac5ad473d8f360ca2391c26f0e46422c83f847f0e6f10d426d90a08e4709bc845805b0e46428a395c26f0406111439d8f208e4709bc2ac8203088a153c790836501760b8c4198fde8e23149c560470b81060be48d9899c8e07063402246eb858645da370c28911251a5647486948d5b3b9c54f8e748d4b16ac52846a38102191a34ac3c51ffd1a3613a85bd92ce16f40a6468784ea24ba2bac48108be15d41ff468384ea1a0c38846858852462a341c4790d2d15de26e84390aee2852339c01b07610f761ee817e8cbb1e6c0768a110651196e26e80c6837b2d840de864f89ba28545af84388c9b) (ReplayFast.packedGroup 6 0x8bc37a82710aa617e410b901f099a0e340a582690129035e0a5802f016e421401480d721362d8485640d7829602dc7c48f27210a00a4390822f04e2154c2fc838d203e46c48e28ebf11b212d2017c029130e00ba04cc3a3240500be0a58f89005e426c05b9085005210b4856864f1d7e2a7c2f18e4a805f052c05b8029085a1c84117802f04e2154c2fc838d203e46c475f8a9f013102de0148273016d0336101871f080e104c165810b05fd02de0a58029019a02dc06b80cd016e12e401480830c8e04dc180899902a904de0a58029019a02dc25c813714ca130485684e102d904de0a580830052191c7258f89026e3f8c1e9840f069e0cbc0b5416d8ce63afa0b5c18d02d62d5c5124137829600a406480cd016e12e48588d7502ba14dc0548ebf203e29948d881d1071a0e44261832b0a16130419781370366137c09e85dd03b902de0a5802908aa426c0448721045e09c405b87c50aa617e41c68ebf1f1246c480f414b8052052c2da8559008605b4150855904063c7c085906f0eea1d4a0b6c0290296080c2ac8445069e0d840b68f1f235641ba0a5c3cd051502a6041842d22f60e8c207820f10e2150c0e2814b0c3e2a341e481d701510a2e22a828b01120dac228907d20de00a436b87d308f60d3c2ed84098c320962055c4090155114622a828b011200a41f8c42d0a350a461b183d285170dac380826b20fa11ac14591a3212d09ae39086e506c62ba4148879308f509a61358a4704d10dae014827306d60fc40b6802887e3115406680890d960dac36b893f20de158478f40cd88aa0a2c33080cc86d70dac1e6c2a100510dae380802908aa02241aac59d240e247c4f1895885e329940e942418c22074a06dc72101b50696278862682db143425c81a508c104ae00d91ec81b718ac1b58b45109a151a014c02902d902568e28fe280df1204025402980de025484a83f1005102ae20c83550e7901be04a80ab0406129403740ab8156025406d87890799036e28686148157025422a815d00de0d941e98175128e114204ac55904e21c8425c842b08aa177c14883630dca0ca43c987c8805f1c840458a61012a00bc48982f101b6297412088390fca148c18c80ab025621ac076459586a216c45a289c90a8d00a6014816da14605b47f185b30b2a3c9c3c490b1088a153c1a78901203d05b61b2816c8b2b080c44b416d888a225a014c02920fe05b483e85951e361e243c390870a9e404a2cac20310c105b6014907f0ab2218204aca6105e20d8452e85e704d500a6014871f012a080c40584450a9e15642358f2100fa05d484a8eb902da3f7c0fa83371c8e1984519859482db0d3c1b091ab20e102560148203088a153c2ac834f02ea01bc2d9894702da07d478f406f8ab2153c0ba844506ca251c7ee4029812a429403790950bde3c8401490710e5605d42f9c73b07a517be84a90a50bde028c0ba45ef8e0241c404186471c8e0f4c1a7825b04b20b8413a827b147216f484f406f812a115425c806f0e42022c21384550f9a1b9454180cc80df01bc2f2c6cb127d129623588a4812b12942d9915d012a1852014c45500511296252809506ca0f4c53391590c29083684e90af11aa3b02014c6e5041a00a204ac42708aa12e439080950bbf05dc04440958e4202522e3c24116fa2c322d1c559086642522cbc6d70e1d165684f836d20e11476390808b080e104c17f88388a0719ec302863488d7143428b8f1e88c31d54230850d1e3d0fc6286846b2141026683b842d08aa12e404c86d70fa60fc423d85b9069e1a1c12c44cd8a82022225ec7b5215d12be578858482970cac0a581c487e31b5c0bb87d3118219dc23d829b07e220ac350869f095d12963c48fe488a31144075808888af120428140d781ae3c9a223c50d11c10f364528fe4851b1f7c4b6426d8fa61f22075c6d70fa6115a066c6e504d902de03f80ea8113022405b90890ab2424c066878921150336146907b0e3205f480a80e106d2261c75a908f1f02139c21c8b5f236102de04480cd212e02dc84a83cd20fa1b743c4909d104a19ac7ee86a509d50f3684a8789088d02de1e680b7212d0f361e69096888f016c84e43cd8ff22bb440e8e44819b0f34066443b8f123b02208c60f23610f362ac87190f1242ac05c908708fe1e242ac88c10e3202e484390af124e0c0c3d58ec0879712943b743698e3201fc2668555053b14742ad40cd819a427c38c817d2036249c14e89af1e450a76064829c85eb15542ad85950ac5033617a828d019a41fc38c808b0ce10336066836908fe176c1b4c42b1e3626bc8f540cd819a0da423f80cd0bb60da611785f904e20e3406481c3238a3f62066c0cd124d0bd638c8552851b1c6405c4089811201bc04c909b0f12427410184450e763c7a04cc06f0ab224f42ac806f112e156403781f9011201bc14687890ab2421c0458098851b0a3406985590f12111a146c5590f12165a0c0c20b06ca00b41078a43068a06020fcc789212502065b9858a80ef1e24794406f811201bc03b842d051a422484b909b03f23c7c040907d0aa60f4c4b9834f1166391454f878d1d6d020604086471c8a121413d855315c225ca0fcc2e310ae39143fc81f8851b01bc0df8077914e4252037c08900de01dc84a41f9950e41f203bd089212e01dc05bc74f20f901de84d90970ff2))))) (q (q (q (ReplayFast.packedGroup 6 0x263c83a42bb808241dc38b85a120d906de902816d805224140aac1d502aa05b40fc85592112088c7c0908f0e2e263c05c907a82db07540aa920503f105560b68155036e01042ac909b0a9e202c05d807d0a7506de902815582da042c0db81550d6a0d3c15d8721011606ac4cf91ab0ad642a215dd1ab213506de0aa84b924061ad41c683a3069e0c4c53381b70e1105b603386df02da2b9c15d907d0a9e0e9440580bb0656480c03e832f1f06182c75b42bb82da1b7c38d80670a9e0e942d280bb0656209c19f83390f360bac15d831b1032262a0b6c16d00ce1852212c6cf0e5905b6085871b00ce154c396831314ce1b3c384816d24061ad41c6834f036f253c0db4331885200d403441d5821600a41989071084a00bc2ac90950866075483f82db214110960178455084a12e401786bb14ce074a21fc4ff2405109684a85b701110d8e212808886630b2c0148331005e115404486c90daa060a198c02f08aa00a404486c9124e18520a7c6dd10521d72013c02706e1042e0a7810b00b2124411186cf054b10b48f541698a6216c20a7c05902d200a439084b9029d05a6085805902d242220a7c42d0bbd042e017842d00521c6c0bb80590b52022201bc8cd086900a601b80290216053c152805915f6088a152c331211500de085814f005d00a6085814f0ae200a41b188e7006e11140fc410b829e1b941b1832d02161f241528ae8882b1ea408244078f123da21fec7891ead09ae0a7855904d50f363c48e7687231e247b5436b8f12385a1b0c9071f410c861708a38843319fc10c430189c213b2178c74f01210b2e28784c30af222fa148c1771ec90a363e9879f123e2ac2145c6bd060109ee8978241228d09ce38d80b88257109c09542698b7224ba04dc2c909ce026a133c7210881099623c87aa84a701047c44251885a21ca111c0412121085e020909a841b143446a41eb8082428a0f4c041216107060ba906882d700a484541558082225a0a5c175038200fa09bc115001e01b2066c49503f90256364828c80831ccc0a5804100b23e0404a85b5202a111430084b31016080c1a79089019a01f478e85c5015e07ac75a851303a246ac4fe906d03ea0d847ed40e393b6160a04ac7330296010402c9093012a3c7409b8155202a1cac071415580820164399814b012a3c7409b85f320d904de02080590e66052c04a8f1d21260a4480a85c5026e1cac844413780b209c437a822f071a09a42fc91c51fb5025602080590e66052c849842d01060254012808f0c8e3ad483d8701026e405433280e38e66052c071413780b20e8c13881552111025602080590e66052c8498f811c861c0404a901511d23f6c0718611026e3ad43708169a0f605565b0908e826f07448d8896b13d1038e02c908901121ba443a893e812b010402c87330296390c7c083d3081e02a41a7832f02d63f6a020c73301c6010409b9071012a035e13385a2812b01048528095212a035c80c81550e563c820aac041012a425439980e30062055483f86e30c8242820aac0830082025484a80d72032299c10d90a5026e1ccc0718647006241c43998e47098614242df909f053e09ec42b82e10e7203cc1908b2c81af010409b907101ae17cc79040d78e660f5c04383a301c601047c28095212a04dc8388429006209447ef80d720fe055444e865b1d710556020873301c63e1409b9071012a42541eb83a3010e09447ef80d7006210a493481310045035e1d186a31c8e063406b909f0caa22ca06bc0310c9a2a6c2d5850902d2130c0f985f924f50256020813720e21ccc0718721114e40640ee8f2105c606ac84f85c11c8e00ac21086e3030a1ddc7ef40418e66038c04a82670a9e035c0ba8203008210a40f4802b02aa18343b98f1b011e285474640418e66038c04a80d70e3e0104101820d03d1055604a80d702aa080c1278525092507a604a854f01ae05d40aa820303d224c47918e0b02f622ca0f4c24f0926425c2e08e4482ab1ccc071809501ae153c0ba8203082a3c6449880d7012a1c7c39980e304a641ba06bc559012b1ccc0aa81e9012a035c0ba40958e66038c04a802b042e22843c48f8b210e3b042c484bc812b1ccc10b872101c606ac3c480951c99085e39980e3041f1b8c367885481af1e2406b420d802a126401586e3166a088c2ff8472826f1ccc09b41e982aa038c0ee817503d218543c490870bc242ba0f4c15501c607740ba81e90f1200c4371853904ca06b408690af109e3b0436784fa83d318540eec72107e905560aa88a70c2a05b63c4816c82630e8c19583d310e20d7c098416d9f16421c4c790ae82ab038c0b681dd13320f5c17d824f02aa1e247948e4d213a144c171874110ae095c3b490ab04ea289a0eec7890062224c45386a31c9a0f4c1a7820d1166142454d90aa82db04dc48241558746266428e8721161a0bf40f48b7c826f0cc4071c02f2116038c09b90890a9e405430682030ee63c7209bc55901c504c619f879b03ae0b4c51c40e3805e07e484540db810e016406d40d79e5224c484e40b7810600c4390852f00ca287431d8a4108e20ff421f89e4812b421c7c586f92155020604080e2805f00a40a580b7210a00bc101880b0ab23c9c03e909b1d7e1374098402f81ae02640a5802f1e4e025425c82f0812b035c0a5802f1e4e00a422a909b0e42) (ReplayFast.packedGroup 6 0x2f6412b913b228e3f1c77d860d0e12074406844b7841e11842178525091a2f6489d8e8b1df6218c8a6448d84f209dc742446185a205e222ece6700aa388a1bac27906e9116e0ca818f05861232202c2d120f609bc878437584ee39b2089c2d1211a09bc8914037806e117207cc2f906660dd41518535022603e4012886686eb022c151853502260be41ba802510061d8c2b780f280a33e3c3a78f94809f047c08e8051009e04343c1840488a3181c26a444188260c5c32f443f8f1239721eec789131e3e6a0ccc6a708b6066426c83dc85ef05dc87142f19e72397444d90e28447053c17889270a8e09cc17b843f04e20e6453a82eb0dba13fc52e831b16c61424045842b0e3609bc3c486130d6e0c0c338822285ef09cc17b843f811610ac2b8871b04de184c3a3849485ef249c1388399011610ac2b8871b0d7609bc3c488c10c260bac52e82c305ee0c0c338815f0f9e11847e1430384de1d1c88342f784de40fc338906285e3053c139830305e108461ed8210857f0f6c03e871b14ea13fc15f82c106560bdc02643038e361b741ed807d04de1e2487c88c1087e0c0c7db8747226e1f4c341809685e309cc0a7826f0f123ba487c809704f244dc2209138829f0bc44938547029d0c1e2dc8748829f249c1388399011610ac38d826f0dba0b4430988c1029e0bac52e878f05862d8c3af852106021d1c11b80910fb2057c19784e70f6a0ca439885870f5a2042180c5630b261d2217ac92704e20e64045863f0e361b7453a82f50a4218ca178c2f1221a1c6c12283c510f50bc613982f1130e10fc1ed83070d92167a178c27305e201f41808451096e44aa108c28506660b6410844b78fa61b7404b827504ee259c73984790956117c48185ab0c7a1f0a228c07d0e361d1a178c2d10dba1aec01f83070d9211441e2912b1f6a0bc47734451878a20c2183c71b23d6091400590f31dca1d1c228912a85e307443db82f086031c6c2a38244837b09cc36e84b905a21aec01f871b04de06f403e88c1060609143a38a07060212dc29684ed117a090426d85090d1e3d6a180d1011cc222f4284868f0bb106f636e84b905a21aec01f826f0e36025c13c81bd06020c1c296c52d22810c1e2768665060d06f636e8245037a261c128874d0e5245e476a41bd837a09122b5c3db050a0ccc16c839d0acf2304076454791820c0a2a1c0c709b612d229dc649012d14c60ba90608a4b0b44843805503d1059e0b38e6e86d70dac709450b9cfa1e24745426984d207f227dc42b2282184c8a344df9df61e24777415f82be3baa266cfc70f123eea25ec27507c112de73d89331cf10f864f883e109c5101e2038f5a896b3bb43c48ef8894b230414d4497a20e1e2487d4495a22e1e2489142e585ca44621e5c4f500fe0f2a249c0eb007111ae36e803e84db1b5c13643478f123b8a172c789224d0a9e13782d100aa016c0db4147865a0cac3d9833f15621e7a093c14710862b2424c80d3068e049a140c7d50b261e7a11ec6d105021e1424b82a7047a0b943ca896c8503008424b8b010502159a230c4e722ed1146220912c888b139c896444189ce23ac21c40278026009a14ac921002629743b88295088609320b4c62102d110ce041917a80f301e439340058dba1b4438b800500790b461a191fb06560d3c1ce839911820b42183c4db1dd90c0687e8ed3060244020d9c69d0cfe0c1c1fc40d181a206ca206c3a313790fee1d183d310e220b21fcc3a3010e072a1d5c78921f10cd619a88ba874f0d0c20742d181da0b442ab8246873f1c6c5a9413d83a216042c285870bf204f44b591b086bb1c645a9434986be0d22071cb7901c50d261cf832c868f19d410942278006089a15bc5cb03fb07f42c24081810215a42c54245885a47a20efc01d0682077c5918349056e0d740a941df854e0b5c03e8a7d0d7a1b3412281e3057a0ca41bd81df14b1054e1d38152856f00741a382b704950e9e4cd83f886db1ab47a94313874a2e4a039c47900e50a2e267828b09ea0eac5f742bb8e42171a111c8a5201907fe041868483f705d471d41679e9a2a7c77040558b4e059c1a28bf900a902de02c80b6812b1abc04a41db885e1032050c01501410756014859083831a842b940bb817607020a5c043029506de0178222826f009409b416d8d5207fa0aac05915e5042e0149070814f00ec053410780fa0fea06bc7891cd501de06b80771e4200a402c8f1d005e10b40838f1f0e320d8a083c0d71e4a035c0838f1b01ae01dc5b08f20820f035c03b8f210b3a160c33985f914323a3203bc0d71e4a00a406b80770ab2124c0838f1b0216263c77e410ba40a01da083c0d7020e3c74017805b00ed041e06b802900ee156424981071e36042c77e898f1e49042e03b80d7020e3c6c01485590926480c1d38f250bc23c1a083c07701ae12dc02081071e4d01de03b80d78052042c0ea815520e2422c21480d703d6019c36f909502da055408580d703d61c6c0ea908b00ce425485281b720fe154c85081fb03b506de845842503d505b68ef836d0fd5035e08581d502aa422c014907101ae00a4085815520e20754845816d212a019c85182e30e42022c4cf81ab1c8e215c84f416d82aa042c0ea908b0972480c1c683a314ce10844a6415583aa00a40aa81b702da0aec835906d008241dc033906f1efe)) (q (ReplayFast.packedGroup 6 0xb244b841378db604aa094c009153d04760e58219038902fe0cc90cc801319f400440b1809a430428990c8809b145c28790d2801700bc8364009809a2304005800880f31b1417981e50655002e1a788d300161b141608839057a0f942c740738f0e173a004c8c107160cb418283290012002c362800f073a03b408e82d30cbe02f415e81411531013621586c3071600fc1438427001e013403c8077043a02c405f8129216a082c35b832f1f2208d42c4813b04ea10dc0c58072825310ac361838b007e01e4143821d017e109c214860d0252074c8594129817e0a1c21487871301045626d90c6817f10b41438427085210ac85b90c3219a0b6c86c40b1843a0e342168429001610ac3dc81f50162430c866850f0362073c25f80d509b202fa058c42b0852109c216838d0f72045417080b1216a43042d9878912021d5486a834f21a60e84335873d02521de48674115822a02c486085b30f1224040bd90d4822b430c41990cc80f301341c5813f0816104c20c80790646045409b81d702e1045620c840b022a0024005800f08820e4c18881a914ee065c07784e30d1205fc234815880f3013409f8413081604541c58009084e002c007832903ee050c220839314ee0a6403c8851124a05fa0fbc413001604dc16980788333136c86c4079822a003c03c81410cbd05c608a8009001605c4444413f83320ca409f837d06f604da09fc3e5001e04fc07683c100f1066608a800900160efc0cc844307d203b20ccc383070204da026c38b085a0a1c007832d06560de40fb810b07de087408a83ed009a03b41e383c900f10136216828707de0874196811507da109c85b832b06f20024005819911120e4c02683e0833304542168287084e42dc19680090016003c90182dd033211041ca80ee87df10b4143842b219a10a4861850f06560cbc216828700161b14215800f03a608dc2fc8909058612fc27784d9023a03020fbc32b065e0cb421586c3071600fc143800b001e0fbc306812f0f7212f4251821d04fa105c0fb823689470de408a83ed094622221f6c00900160fb225ec28706560cb4214800b20da18f401744a38d8a0bca1cac395026d0fbe21586c3071600fc195832d050e41bc0978287085610a48608379069e002400587b90b66240410e811509460fb61f683ef01dd128e2158287084e42d41978889009a12f411a435786ae03b21d8d0b7218611fc86b438b8d8a154a143c6bf0d860a1c01442b588520b442548e54843b0e2c795821d1e5e0ec4798878905690e2e1c584a31e5912a60098b748947128c10e8f2e8947128c1d88f310f123ce436e8ae7056a3caa251c3b109463cc21c5c38b02123ce2251c22b1e6d0e2e1d887891e610ad679c82b5240a3bfa15ac3b11e6216248b68f3484c31b5c3649203068a46ec130421d87623cc43c485591e71051e1138059085a051c36b81c3056a0ec416886c90fa624fc1cf847b051a15040fe835f0b0e16642c9859d0be2170c10e87a9021a0414021838b09462d843da8f471d1e2364708845314da0642251c147085a1b5c0e180590d92089c146839f03fa08743e9847b0f52041449f82b507620b440218f691e9a3d540518f6688a7003c03e8399073a0e8c558865d05a615921c5c22700b23d0c79d8f4501463cf20b6c59d15da481c251879f02da132a103c0850e4a0786207838b0655051e15a83b105a201dc0a381e10ff219220f0c2b507622ccc15a83b105a201dc194832f03c2192411a41e18ff2051e0a382b50761051e02c82d100ee1734168807708a60b4403b88d9078a38540e188c1028e022c1388721045e1bd41cc839d0c4203b418085db0d5e048423c8075130e19a20a3c2d100ee0f141138f6503c23c4402c8571028e22f40de820683c30b4403b83c51182070c46c8e150e461aec1d181e1114e0d247b1920304ea051c0c880a515723a4c00782d3023a4974906807483c30b4403b8725081d051e168859b00ed04d63678aed0b3a0e8c0a3404f845e188430d86f5114e1c84045842d011e003c02781350e92089425484d103c1146e2fc822e876301641d88f2b085a1b3c903808523d617e47978aab09850ec61d88e0d00b22364796409d839e02721d8c3b10ff23cac79a842d16c2146c79743b18ff23cac02c8f2d0e9e3cca113c227056b2ad40144227876214b41138f2f00b23cb42168f2b106a0ad48f98f36876314b41138f2f16c23cd2113c0590a5a3cb4216871d044e20ec0bb83b10b563ccc2758f2a8a5b0b4413780768a4301ec472447180ee0a8c18543e787ce0c4417f4387a3e63e62125c383070e092a1dcc50910960ee20b2c08b0aaa188437a84710d5e1dbc0b2856900ea070c17a866888e3022c2aa8111026a156a183c5550ab60c1c3ee83570af90ebe7dc87d1200d04d637a85ed0bd601d205bc8a7016d049604181350a5e0194453863b0c6a11c433f8125075d0ef6012808305f214d41de80f289ab29740f287708617010483b419b802210640cd830a899310b426444b78c96435a12bc077211e017485640d188c210bc29280d104ae01f4294853a84af1184217852504ae452c1cd86cf093a3a1212bc42f078a1492068c461085e14940688f651d2a09e45078f6881a30154168820f08c210bc2928059085212dc0158015250602ec06882792282452c498913681a3) (q (ReplayFast.packedGroup 6 0x20c19d834323f6091c195820b081e0f941c98518824706a432b80048207001432b80310852040a002c077000a10a41b98103821e0ac415782430019001603b81e1043a040c02680050076016401e86d10686091c001872d065612cc207812307ce242410d82bd027e076c4bf841701fa3a8a081c721021d0016002804d122e156421f40058206086459e8173098217841ee85f91c5a00142a4421982e639620f0c67d00ed06a60e28059035242da0e2c059216e078403e81c483c301347618059216e08640f090228433016485b884f2175081e0428e4e8403422c16890c283ef0a0c0fb824d06960a0c372820083ef1b94103416b83ee05aa10bc07700ba085a032c7210a5e05ec032420785aa08020fbc0f900ed07be3908a0683cf11ac23741e38e8e3bd20f0c54f08450716405842283531564211419f8dae42e20ccd0dd0b1242fa0c3c0190182031407d81cf0e0627fc4f44037890200da0c1c50708a105fe04587210b2a140c0bdc5051482194c256416d8f621e820b0c1611e5a1c84117827102fa17e41c691c5204905860b088e91fd105864c38f8f010a42cc0948e5102ba063426990c702c20fc45b0804c82c342cc728822d218a0a7c233827f090e26ca0a5c4dd14d104d619a839d124203b2056c3c7077e107a042c0ad0fc2021409a814b0b3a160c2c086790ff202b43f08059061a18dc23e8abe8297201c3a887f90d9e127c3e9816c815b201c0bd80ad010a0132056c17b015a1fe472e80592196167490385810bf216ac53c915921c602c659f90e8815b05ec3fc84030b3a2dec367849100b215c40568227016211e4167844b029600a433984d9009a29a40bf40b1830605840568227030e136420186cf00b2109c25f91f30161061e0568227080616745bd849100b215c457e8aed1232006c2d5814b0052013422c817e8307100c02681618d9e16741448059084e00a490d825d12320b3c0cf8608815b19cc2ce8b7b10de0a2490385810c3a188c05681610a7a060a056c6cf240e188c3d7859d16f618744378289089602b42328183883a1a420bfd0c71d8a3e3c8bc906c82f7016415382d100b205ec84980850ff20784738832f04ee0b4411a909282f70d540bd87f9091a081a0bdc17b05a21fe4726417b82f609dc103417b8b3a1b3c2c185f905a210bc21385250b0216ac53c845f215611e41ae857f232642720b8c159071a436c0bd8f9282b3436c7c9815902e205ee8bb82c316de1dc4026417189b211547c981d1034e46c42fc8351009a242425d871f101a0f4451f8203015d05660d38f93074a056426c91b10bf20d4448440618e3604e419780b9041642dc03084b68273017c86c401382ba018486b8fed1f2645dc16186d10686091c1268a2904ea004c85b88af1ca901867f68f9303a2018472a83eb030e04e2030cf9300c2042c0acc15322ed018637580608273063409c4153859243620a1c055216e1c8404582610ce2435a0a0d0b724060e8c814804d0146436c15f86651d9104fe3908500816702cc52e40e7930e079c1d183f9027e257c33f8b0d05fa05bc16982d901ce16341f9832501d904fe0f3854f07460fe44af867f0c6219443298bf9075a0cf416983fa803f016486c878921ce1b8c21491b910161b2403e80831d9a108486f801f027e1e240f7413f8c1a1c2420b8a150a12136427490ba803f3fc410e808d1cb209fc49585f501fa42ec1978703081e3e5c00f8a7516ce054a09ec0ed02770b4c26a409b80120a5a049c0dd043901c6007808b0e42103452e877103c60b741cc88ab05fd016e42d821c809b016c86680592182013483780d900e205ec85a404d812601c402690b48127016c8668059218201c409f90b480e3016c03890cc80b7016c0a090ce80b7024c02d90c08127024c0a190b4812704ec364809b01b241bc04984a106121e2486a839711f9026e09d80d920de430404d8170827704ec83790cf02e6394c159813b20de1b442c385891f2200741a6815904961d2a09dc09b0125036606c8141219901c609d90d0809b01c4860809b219a10b4026874f02fd03663a88059218242d40b9813e8127394c4608171218210a4371813d068a03642c388f3219e121c13f843513060124049804b09ca3b1a06cce53045a0acc06c413d80b2433446086e30852394c1168f910b121be406cd0cf10e62dc414d404d80b2430409f8059218205ec02680592182261c7c881291d8e020c09e842f01b200cc0e887b721a1036636483a301b20334146404d80b24304869821d009a468c3aa90cf0b5605220bfcbb5219d05ee3a790ce827b261c7c885b5006610b43a790cf027a10f410185ab21a61d5410e41719ca6120434b8f9107fe161c35b83451fd623cc37690ce827f2364729408f8012023a04dc09b1fd61e2440f90d4813701c409f878904064352038d0d100560164866842f0852023c7638a5f0f56026c507898d08f203ec13a80711f21050e371878911ae258202dc78921aa207c7f5866b216a016c86982030eae08720a0c6c90f12435436b8182827f43040a0813f07fe394a0a0c5891f22161c335862d219d04fe10e813f1d8e00242d9866b0eaa433c869843d11f104fe3da90d0827704ec02c90c10d9e167457687f90b56394c53c828d219d04ee3398ec7092218a490387511f2200cc2fc906f2362) (ReplayFast.packedGroup 6 0x3e4c36980270076077a013c06304d601ac72a401380c601fc085808104d604b439088a72052004c7f680271caa116c85b8879021e430a040c06304d6436426c84e7031e42da03fc12d00c609ac390807f114e40a40e88081218610841fa82711fda08741c688c48103018c13580e102b101fe031826b21b21c8403f88a7205101fe164917709ce02e485b407ba362062474c406f84e20e741ab832880c709ac045880b00af1e240044047835242ca022c32f027100b676480e71f25002602290bf00120164865802d009a011c76880b1009f16a410e4047808a42fc016804d0c9e0022022c0850013002402286ef20f101160048427005a013402290cb0412087405a90dd00120114865820d1fea397406080d4808b08b400490dd0d9e108446080550dc605e424e8ff5033a3e6c871829f1cba063413f806f043a091c0d68539042626d409985f48013437401690bf00123e6c2c4804500f6432a022c02d009a040c76880b105960872004d0bf01324374016804d206224240228ed10012432c3c380b1043901160168a15009900b6023811f009e3e6c02380451da210ac02b84d909e6439c03f8e5d005a41e4164885b22ee0874818808521ba08347fa8081098a11b2016c07f1cba022c02b84d9008e0114768842b0042003406c8965043a00b403140d98586065203fc08b008e13e4031c0fb1fe9015e11e808b008e08347fa84f91cba179428283e321c5013e0278055217d013e07b8047a196016486e8047217e03642c480571f35011e0228047024e3972023c24d0486011476890e700c617948714045808e432c02c800921ba011485f4047823e011c72e8123008a43741458f9b00de013c10e404780fe14a402390ca808b048c03f84f5048e087402290cb041a22e47fa8f9b09f201bc72e4047870a011c7fa41238cfa41e2023c047043a013c08fc0f7217d013e123811e808f057422a80c9009e397401c876102de41e40238f9a809f013c09190bf041a0f2c86e4123809e1c6421583690246437208fc1d921b9013e094821d21d2145c1c28ff500fe1d5445285ab21ba16143158581009e42fc14584f50abe047c3f3404f8252087487483851fea145c45290dd150e013c87141238cd60bda081c04d09ba10bc21c864f0331015e865805900ae437207bc45503b502c609480b11cb9036686580091da21ed4873407b80123b444ad804c80af002476892030746439c81884e70092480c35a81c920f21b8c0048ed1011621f4130899f05e1002600490e300ae01ea004c0091cba0364159400981b2016486e802b00120ed4818804d0dc6092a06cc05921ba16247cd8389043a039c81880170b0e0d14901815b071a073c19888c51fe901ee02c90dd0852036403d858900d23e6a06cc0d9009a03dc8b690e681ef1ba402c90dd0852161c2c482f71f361f4c1a2879881b3016486e90e701b2040c07b81231f3503660158e5d0062087403782611f3501ee06c807b20f1036636c805921ba10a43b0852101b2092c818407b8432397436c807b009a05bc7cd804710fa087203dc22d00b24374125903101ce01ec7cd424b8e1225f42bd421980b243741848009076a14248188709009902ce059850481a314b406841e784de12320f0c30f0a61049e36781268087010c0f340098012227205dc46b0175040e58e80fd819201da058c481043101be037804d016203f486540b18192040c058804521c6092c768410380b2437401d822d020642fa07ec2090a1e1c1c85f406f83c2437403790cb01fa438c0588715217d078603790cb01fa078487142518daa09420f0c8d9016242fa07ec047018309fc37d406f8842011e064842b008e3b440378059008a066485f82b303c101be0238ed11fea0634064803b219600e43bd90bf00de030413f90e2818310ac22b861321d1011e7fa818d01fa011c06090cb090242fc07dc20d047903067fa80fd0e0609fc3c590e2808b0114818824d0d26039c4b18ff51f3600ac72e80c10b0e2894197840e81831b3c42e923f21c611e42a84045849a08740608e5d008a035605890e281830934873802b00b243740608ed1109e0dc402640c1805604aa022c05921ba36646ce827f130617d416183b304963b4412e8007006a3fd487382c5008a136427a8049882e0132022c1f50182113407d81cf0092011450180d504fa06c4245848906de199c2fe83d510910976125812b1da1093600d801500423b4472e90790162438c125c06321cd091e00d89cd0a6e432c1068ff4841308243678b108413021486e820d0a1e36646ce801b002a1c2426188bf24223b4472e85fb0c0616b419b88c309061a6c1ef8208848700f483c420d841a397400a84270d9e2e048f5821d0eae43a2106c6ef20f201547cd80b10d32438a058cb3f21d202c4865820d0bca021448490dd2062013426189310a1212c410e40b18162021486e85e5009a08344a39030847b021486e4227a36a13d427b8450841b08f4519871b041a04ac253813109250836113804d047a432c519871b21d2439c1068ed0847b089c36c823d02f1089e39084270dd20bda10cc9e721cd076e21590cb03b6078639082f683b71d3c275847f0a9a4372091c58922da1ed40268ed106e61d8203dc07b0a523974081c4290d2e11e424390e30db2129443940058352001408181230062)))) (q (q (ReplayFast.packedGroup 6 0xb40a98232803b002c0268017002600740aa86db001213b481480dd0091007600c800b009a003400b801302160074101880b096608741e7832f21ae17d472a8499097e03742848b4f21b50076004800d0026042c00c812b1d92004c005804d21b2017c276832f081e40a200cc00b009a003400b80130216071401b9029008e006410184ed0011006600b800b009a07140098047043a007400980170016071405f80130dba005c006810b001601340e28019018d00de00c800b038a011c01b40498d76436a023c013001602fa01bc00b009a0f5c0634019801607142148013009a00d401581550db63fb472a8009003240a404c89991f2622d486b839f017e007606e90da8033004c005804d017e13b2006c0170032004c00581c5045a001405f804d001a3e4c00e81ff043a00dc72a804701ba1cb486d40478d9a10d424390d6806f00740ff8429095200ac03e80870682066c194829306560cec263401982e6005c01081ff043a0034009800b009a00640238f93126200dc7b940478da6077a01bc21d001601342898733071e013c3b94019802e1b4c00680130032077c7c94019802e1b4c00684290f1200241898386801b19f4005804d045a0064002802103fe0874312800d0092011c01b8ecf0ee606e4027c5f90a92002201bc00b009a00dc8728ff309c21d0c1244037810e002c0268513037200dc18e4049801604b41168019000a00840ff800d009e0874312804d0092037472d404f8da62b240508335167500361168019000a00840ff821d0c4a10a401a800d010e011a024c22d00320014369800b009a13644218e5909c2380a023c00b009a011c02484e11d9e24c47514049a1ca24c4816404781ba105c817401980260064764800b009a189486d8047004207fc10e851311aa4362023c01300323b24005804d038a02fc023808300620ad445890d70db2196a023c00b038a004c00c8ec9009a189486d866304390066312801321b610a4005804d00fa0b5c00c82b50d0a003410e80351fda037426c8186806f0ea400440178026430c02b90c7006e011c00990c30016013409b8ec509c20124812808701fe0ea400b8a7b039501260058048806f00dc7c780132186002c026898f218d00de005804d00aa42cc08a800b009a02648128013082e430a00bc2c30139004e0428059002642cc0098059001601345b090c68027021401b803b002e004c02786c90da242e4835853f090a2f2c005804d050a484410e404f854a004a01bc00b009a013c00b842d006e2c1c1034037802e081c041842d004a2e04009828506660f0417c871b0a2203bc2a988e905cd005e00b80130e36094200bc017043a002c026874f006e395c094864f1d9500de005804d0902279c86f4017801616a4026401380260214005804d217a2d84872401380160134286800b07860132007c2a302520ef2005c26b001e0164390842b02fa02140059023204a05dc3a7902a801709ac00780590e42004c042842b00163e340bb8050801709ac007822f0c421c840be8271011600dc2fc838d11d221141ce83990016005c01282ad060e148c08c4017843a471403d400b84d6004c0078037002e016402d800b04e20e6403882c305a608dc197806e802f003c034805b006e022c117827100c618fc3fe83db002e164c3cd897880c71c841de816480b700dc368829505aa04d413840378e42016c118805b04d6003c3908037043a069411782710ab61ff41ce85930b0217a43d1879b067204ea01bc26b001e016c02c8063006e23a40b08fe8806f01ac135800f00fe020439084c9006d0206135800f00b6004c06480db0a3a02040238e4f217a145c386819f10a901fe1358013001e016c03580c901b61474040807f008e393c85e85170e1a1cfa03fc00f00fe23a404f40378e9e00dc72b409f801e09ac02c822f04e217e41c691c50d923fbc3a78fe880ff003c009805b00d6032406d826b0a3a020402c9025205e408c28b807e81031c842678bef09ea04ac0f681ba80ff38b402c8707204901ae02d8369001d01a600787210489018e009826b08e1016e02d826b0116003c390842b010a155431590231d4640b471684e702ee22c4815405b84d6016c10e800f0e42022c2aa8621034e09c41ce88e90602230410a852303ca02ca02dc1a704d6004c00780c9045e09c42e285f9071a471403d81c31ed9005e0458169044a1dba009c987001f018c135808b0e4210ac0098ec9001e039c0348017028640a4861806707120cc40aa8fed03ea09c41c684ff03620b4c0e781070179003e031826b00263b241388399073a003c1698566801f018c13582710732229c0098ec901161c8415e805b09b214141a88b79018a030c00780e480b7022c39082bd00c609ac138839900b642dc0098ec9085623040bb82eb21ae01c44588e5480b7018c13580131d92009e045880b0e42229c36782268027018c13590d900263e4c01384d909ce22e485b402780c609ac86c80270216004c7c9808b1016050c861899f016e016c72a402780c609ac0098f9321b21c84215822d0102007401390b700d603e458389e521b6395410084810da205dc04f90d680d709ac10e806304d6009c85b90d900263e4c215808b237e007404087210da2068c16189650f56219415a847904721cbc1d887690b2d009e031826b0026) (q (ReplayFast.packedGroup 6 0x35a01bc08b0e42000c2ac803721e2034c5038e70806f156488e82710b121ed477180359182002a016c029004e09c41cc839d045e18840d3802d001a1e6c037402d853a08ba010c08b0e4200b411782710bf218841c691b100423b82016c55905c900a60048559005a44a47a787210aa600a4825402d80060b440db800901161c84215802d0e8e24da016c789001200b40148026805b051c7a44029800a09c41c6800305a206dc00487210ab210ac1278bd92356232413b834f06520cbc11b82c3005201c401682c92362146c172402d82ee3b7a014c1771cd9009e390855300060b440db8009085605dc1e290448013229c0044021834a0c1c005c399073a04f2004c27107320e740048721000610ac1278177118203b41698a5d09aa01c427e82e10016000c168802f05a2025c35c81e70f120752009c6a909e21142005c27107320e7446080ed05a6022c390822f01c6188406184f106010026005800500060b44017808b0e4210ac2a98271071a0e741cc80130d0208bc2fc8177118223a418080ed157200340a38009238a46c41e28e9a80131c842a9800300420f140048eaa8043022c39080030e8e40e2006c6af045e186c08d800c801309c41cc839d01da1bd439085530006022c21583c503de002471b812104ca01d2009c00300161c842a98455002609c41cc839d071a0b44017842b02ee230426a82c304be1c8404581d7036a002c00f86a90efe000c168869d005e15640028215055a02cc284802104ee1c1c4c180a70f12441a010c00304660b4413c81d503ce381c2088e36803f022c390855908a2060c2ae817b168900761cc82708027000c2ac82d1049e147415d817e8017002c390808500060b44017808b002628cc3a3913c8027004c390808500060b44017808b0592007c503801c803f1b3c390842b0d8e022c2ac80d3002a054411b8401065e05b4194401d81161c84001842b002f05dc3a38e7880270214013872100060b440178a33078a3baa005c6cf0ae2009c42a800b0f12000c168802f01161c842ac86d703c5002e36788550e42154c002878904e20e3400591b10bf215e40f8400b80060b4401785590dae0f14831400982ee417a002c0090016000c168825304de23dc004800500060b44129826f04ce23fa004c00b001200147dc82671f65002e004800305a2094c13784cd00161e24009850d001200147dc80171f421c1c70e801f08f2259c13a801c803f0aa4009401d80060b4412986d7001208d419789030956025200bc00900060b4400980051f72143412784a72386127a009c0130012001400182d104a609bc7dc8fa90dae1f4c1638e1d08f609dc59940138f12002e25c8009000a000c168825304de3f0c7e38fbd00163ec42308fa51f8a136c1ad80dd082e0b24781817502623a5a005c00305a2094c1378fc7001208ac7de4009800a000c168825304de0164004800b00263f0c7e38fb11c463edc1938148802700240018059000a0b44129826f00263f047d78e210dae052436487d30b560d9c23d401380160164002800305a2094c1378013002e3eac31c8fa7051a11247d6401780160024002800305a2094c13780171f6a204c70d81fd056e1b5c3e988c1051a170c2dc847b15721664086835f14da03b400cc3990321005e00182d104a6004c042800504de005c36086bd00321f4c14680cd08f612bc1a7840880332d847df40178a1a000c168800b000a154c45e81e08027002c0428059000a000c168825304de3e8c7ce8f9f064e07f2005c42d0e4205dc005400d81160ba42998376801708bc3158003001201640028fc11f56387c7bc88c104e223a41ce83991ede0ab43ba8f008013021402c800500123eac7ce8639127e3eb45b08fa68013000c168825304ee0214002826f11b23e8c3e986d7166611ea002c00305a2094c13c825900060b4412982791109000e00183730011000e001800b001207dc00240038002000c002800905060d4c19d80ed05de0e741db823b0571002e3688009805200160048005068612cc02b4005801200740048005001601340068787006a0872004c013002e042c00c8009096604dc19781391d9100260048013000a1154005804d003e40a404383a30d76436c2868021043a02bc1478349023a1dcc16687f50fd22eca010c013003e40a435d840f067e0e8c4388019010e005c085864703ae395451c82c310d2260c2de90d6803f004c00c86cf000a109c005804d014647ac86d40198026001400590b7003248140a080088033004c002800b009a0064764807d1016007c48481d3043a04a472a80bf10f1007e00980191d920014005804d0d76011c86d88791caa04a404940198026005c08580050016013426e801920520114207401980c205c200bc013001601341d3803d0cfa0d0c81480211d9212cc85b8665001100360ba846b205d001600280190f121b6c00440058016013400b8019001a00b40808037038a00142f0801e806f006400b87890212002201ac20300ad001600c800d002e01dc002808300ba0814185402d803200762a780568033004c005804d00320074016812b1d92138486c402d803a136400c800b009a003400b80130216001c00080350056055436d8b011fda395400490d70e0a00b48148909091e1dcc4c1838d21b60b0c41b402d80262664227847924de) (ReplayFast.packedGroup 6 0x1e24202404580120034168838d0746010c53591b08073020c1d18333000a0e2c1dd4037909e00fa011c3bb003b002407c8000801b080c2964009885a000c0068037003a01140a38083010a002438d8bb511d21d1c7fb400991d2003400484b9010a01140a3801d000600e401b826f05a215c47fd8ff90146010c20783d3065e0de419f81d70b9228e47fb868d0469007601c8009003a16a40a3401d8046000c006801d081e0cbc11a8275067e0ce4023812d006e0024168842d0152075c0948b81157228e42fb85110de210d2011c01d0d7600e446c8037001201140a380a90046389c0528dfe808b00e42d48008804704c400ec00300722364023812d085e00dc00482d1085a0a845b085a9028e007471284330156008c1088e86803b00e40068009000612e42d4814704de0ee4094804505f200745244047800600341e28037085a261c0028bb511d23dba01cc039006e000c00680590d2900e601c834f00060034137842d065a2ed413640398b761c6c0018557010a000c006826f00b2011a01bc00d001e00e40048037010a000c006826f00b2025c13a8049008f011c134404980b243bc1509104808f000c006826f0d9207f414689670b8616e40784039806e0214001800d001201642168571001e47ac0de86c921dd00de001815d001a09bc00484b9006e0f1401c871b0d762d841dc85a9028e020c17c8333050a20e41ce82e7058603d411b8319065e03b4194837f0122098a01cc039008b0024327803716c20a842d4814702523bda01cc037001223645b082a11d0d00de0428003001a00dc01c809700060034137805904ea09a41ba4039806e000c006800900b210b45b0800f012e02441cf8374806f00245b080030012193c01d84b905a201642168571006e010c35d83d3069e44948d58166806f00ec004800d001e0244001826f00b210b48f59127224a1cac0b3400f878a000a006c00305a201640068987036d003600182d100ee080c00484b900b215c435d8043001a424c84784ed09b6021483d400d801a1c6c00182d100ee0be435d800f15aa007638d808305f220e4142800305a20c6c16f400f8006002416884b900ee080c1dc400d80060b442b58076801300dc390808b0aaa18840df830104e20074460839d01da00340e18039010a0bd41b4800305a20004007824f00b2018c004403da1f211fc89b4037806e000c168824f00b210b401e802f0e360d8a01ec987010a000c13782d10ae223a44608ab9007a010c35d89990746103c1e9872306921bf40c8832f067e0d3c55885c9046a1d641408275021a01143be814c808b10b489a90f5226639d4090807508f21eac8d5836c807b000c04b800304ee09e413a80590ae2053c474826f006e011489a90031cea00f43ba8129028d01164b385af03f900f60d38987010a43d477386430f6e44ca01bc059006e000c168803d21120f1443d84c9221d00f601e86bd00b200dc4c3800305a24224137804506520cac1a7839908a62ac4734823f1166443a022c059006e000c1689089130e00f4137804511821c6c88986bd065e0cfc023832d04da114c88785f51cd1011e00182d1006e01644749089069e0d7c3ac91ab1cd20ab40a3404580060b4484483a3081e0d240c8832f05a6172411a8a39221e09d44c2403d80b225bc01b89871f4e000c16890890ae23b6c164808521d6139c8bb8043081e0cbc02f4037930e016400180010446000c168805900ee00dc01cc987000100de00182d1001e422201ad1150eea44ea016c561227500a60a78000803f01f4001826f0052007c4c7911d0a52032c73f401f84de449c00f91448053000c137847500523a248a28129013610c40394029931e0b6c73f81291ebd00863a38112803f14a434b809708f209d44b381e6802705dc7424009804600e41b8400180060b4400481dd00ee002400080130006093c39081ab0836025c00140138e4200241da8059024e06ac00080050ab2004c26f878922162bbc8a6401381161c840018747227d0006004805901161c84001855905a2093c010820f00020ed40158371024a147415d801f0d4e1aa4088801304e206ac029842111820e740d080ed005a01d401482e31e2e1e24787402d862e06ba014c4630ece0d3c8d5825504f23c42009c55902f616c2000c009000600842ac824f016e14740148003049e1474004805901161c842ac82710aa60e7400980530dc6230407682d314ba041c16e8001030a14ac445875b045208940a280c28053000c2ac805905a20aec06580279c7a1e2471a40218012083c01381a70006002402c872108560b440108029076a00b45ec878904ee05dc0ea402d8006016404587210f12281c70940298012009c0028029034e00842ac80590f12101c79f87cb1d2100a60018027001201643908559235623243c4834f06520cbc11b81ab02be0b2489e4027834e001400480590ab2083c0108027076a00a47a28f691ebe2bbc74a4029801200140d380030ab2083c0108027076a01640458721119206ac1818ef522822bbc8a4402780061564107872100b206ac0f38bd91e8a3d7c70b86f91ec9008602c8559016e04a40324009800a002400182d1036e00a40138021005a00dc01e803503a21e243db90ec806b09c43c480351db900f600181a70e42034c06f803d0f123b7201ec2c91526))) (q (ReplayFast.packedGroup 6 0x25c3c48279058e44da01ec02b011e000c00682d10dc600f4027803f082e136c26e8046809f021c35d899f0009011e00484b4807b00242c4895b0056023c001800d22da12d2016c01f00121b8c016802b011e000c006865b0a8500b600482c7001e44aa012c017002600b4094803d008e0024147802500060b440218455001a013c11180eb0b3d013e22a8003037a018a012c009009d004609780250252020c00182d1077600440cb8a7509fe1b1403c81170f2e01b2023c20b065e0d940978003001a1e243858009008e15dc11584de808f17241369136807b004c00b802d0252015c01e802d0252000c0068039081e16243c4832f108e08d413a80470c2e44da023c0090aee263c25a403d80060034168803d0aee1e2405d84311d3d00f6001800d085e1e2489c8ee9200a139c33780470079015e0048013002e00b409480571dca003c8958445008d015e0048013002e00b422a80570252000c16881bd001e018c021840f065e08d413a806509ba017c5b7914280cb00241e9834f00063bac2de832104b5018e0048611014628547774057801204a4027c003001a44c477884dd00121154001800d16de06f48a3402d80121154001800d05a200b4027804300ae44c47af81bd0012000c8a387752012026c0a58ef080af00b400182d1009e010c02b806300ca090400485d080cb0024001800d005a0b44027804300ae018c0978365048244bc13682e317c644aa031c00308aa088c016800308aa06f202bc00908aa000c7a880a3037a3d72027c009005a000c127808707461aec20783d310e20cbc05685c9046a09d402780571eb1013e00483d3069e1aec001804f00c346ac89f404f87a60e8c43886bb00ad00b6001800d05a2093c3c4802d0176021c1d186bb081e0f4c438832f015a0d3c2e4823504ea013c7b28057829a16f41558a38809f000c00685d3009608ac147900e8097000c006828f200900b63c484550006003404b827900961e1c89b86d704461b24016404b80121e247ab8f651266101a00bc00305a2004c011807701161c843a380170f12229c01380230e4212e4215804b02ee002400f800305a201dc7ac90570eea088c89f404b804e000c168802300ee022c25c842b04ce012c0968028802f022c00182d1004601dc3908747085600342a9801702ee418a00bc009011610ac02787d100060b4401180770e42009c00f8747001a005c8048f5f0eea13ea027c00100121ccc390808b00060b4401180770e8e003400b84fa804f022c4cf8052802f000c168802300ee022c390842b001a005c3a382908047022c2158022802f000c16880fd0972005c0338222802f000c045842b001a00044cf86b50fa2007c1a791ab0ba6403a009c003001a0b4400b87891c9a009c73b842b0e42022c00940278006003400b87891d1200243c485771c12263c26d8e23082e039c01340138e8e004a00bc00900060b4472380570106013c2158721002d013e0048003001a015c73f8e73009e016c276802680b7002473d800305a2391c2078131065e017c70240578012000c006836b00ae1aec1e9873b1cf9015e0048003001a015c7398e7f004e013c27640598012000c1688e4703aa025a02bc00900060b44723842b0e4205dc1e28e7880a7019c000405188d607ea027c0091cf6136c739404b80120eba024c00305a201dc094828506660f0431782de80770134024801f00060b4403b80310dc600ec006804b0f12427432090ae809b032c001403b80060034024801f00760b44390808b016e281c03b404b8006032c0048049003e000c168804b212a01dc02e81eb07123ae40048003001a0b4450a809914cd012e024801f00060b440ee80768093002400182d108aa12042ba804902d61cdc84a40498e0e1204001857507fe10d4322854b04ee117c067804b04b216ac2ea866d031608840b1834f0326002466a8aa31a4d011e00180970c3210d200fc04700060b4400681f90012000c006801f084e012404b86cf04f247ac25384948093000c006804d0f12011e0048003049e0804023800f222d011e004800305a2093c00f84270d9e47ac02a84a7093e11e41008e6b04ee09bc7d480eb24de3ff2010c0550e4202e4000401f8012007c0018021221a1c84215804904e2011c000911b14ea002c7a48009049e08040bb88c9222d011e004801f004244341388399073a01241ed85668043002400f9119001212e400f8003049e0804137911d008e0b4426d84ed0086002400f804902621aec4518f48803f012403e800305a21e2400f842b0ab21c8484981770041007e3c480490006007c094804f00060b441019092809f1e24137804d819639c200fc0090f120124023800305a214b403b8f4f222a007c894893102ea039c7d8898f05c9007e00491150092011c00182d1057e1aec7d8801f08d605d48244049808e000c024804d001a0d1a026c04d00060b44027807707460ccc90181b6809f0134004800304de103c197805f05c901360048003009a013c13789350f12285488a404f80060b4400681f8809b000c168855903f21c84001842b0f1205dc1e2811280930024024910d08561c840bb91170012000c12783c5040101260048edd008e285400480471dba1374001824f040209bc88e85f9153a1fd43f781050746154c09f83d91759011e00490ed0006) (q (ReplayFast.packedGroup 6 0xb441e280768003002400880130002001487d800305a2003c83f400580120044000800305a2004c83f800501963982002c0090002004c008800b000e1b6443e90f3085243f40018015206e00c404182d120fe0eec047800522f23b4a003c009002200040098f3f0012000c0088013000243fc00582d1001a440422a80070db21b2442a90f30e560074176400780120044009800121fa000c87f82e3001a002c87d92430a12144c37190f30e42022c01388a709ae070452040018022002c001800d00260b440038027000202dc09680770f123d14885839b08b9001e0088003001a004c1d5800b000e004422a8003001a004c1688789210e442400b82ed002a103c0e39106802f000c006801305a20044843884f012e3b6413b81291ccd005601881ff0106000c00682d10746103c438833f03ae28e4288868b01e5001e00a800305a201dc003801100161154006801300361bfc00f82ed002e09e400c401f8056023c4cf801e80330054008800b0006003400980188037005400182d100ee00440058455001a004c04382ed002e09e400cc01b0f120b1c883401780060b4404b8076802b000c16880770022003400987891e8a0e6c88540078012000c168800b002a00c403b802b000e006422a801100261a8400686a90c62005c17680cb0022000c00680131c1e3994733872b1cbd006e0098e0f1cca24c472f401980121abc35086a900060034168824f0e42147428f8b45043e0aec5204017820a14541e9401580161b8c00580150106149c239876d0ada03cc1f988c10032075a00ac0090006003435086a90016005c3188b4b0022115400982d1002a0bb43c48f4521f224c488540178a3e061200ac41507a50046005800308c2002c0088273002e002c0ff801b002209cc00182d100aa014c22a800d0026005410b85250082095c2eb8ebe802b0054001878903ce025a00bc0170005007e0298003049e0e8c1eb840f003e02b42a281cd08ee1ea41e9401f8006093c04383a3081e02b40d981cc802b000c21480151702005e3c480d08023002c001805500a60b440088043084a00241eb899905f6000c02a82d103d6103c1e9832f069e1d6473e91ab00b6384a008c00b084a002400881ff0036020c323800300aa0b440f58017009a38140ea8a0f1cf5005e23080028023002400182d100aa07ac00880d11ea2003c2df8f5880230024168805503d603240688011225e16fc1e2913e80230024464839b0e5644ac32c8e7280170024001800d05a2007c00580770022109c01086cf23d6005c0128043005e00a401688c92256028c8a0402f80123d447ae80a31ebd00b601485610d8205da014c00904f5009600182d100ee109c36791eb081e0cbc012800907a60d3c001840f065e1724030840f065e08d413a83a3069205342de8191062a28e2012c00900060b4403b85c9001a3d643ac8024802f000c1688077001a005c1fe800305a201dc00b801f001a00a44a3839080531e24004800305a201dc0068f17081e0cbc2e487591eca0096253836a802f007c1658003003e005c01983d3069e174c3c4804a802f1e24001800d227600d4464900501d644da008c00305a2002c03b800d002600443c4801721f210ac390817700470f14883401780060034005801300221e247a2801f0972143c3c38025051e22947fd40118012002c0098f3f002243cc00182d100ee00a411180170d690046004800b00263cfc001800d097200745358010803b002400980030d760f4c00bc73b21fd0046004800b00261764261400b8022002c00b801e8033104c00c4017884e1b3c00182d123d6032c017400b8022007c00580170012000c00982d1003a41fc017907d21061b7435d8036803b00240468003001a004c1688277003a0a1419986bb05860e6410d8a6b05be0c5c4878bb51306125a00ec00304ee00740168004803b0c7c001401780120044001801f05a2007407c802f04ee0c7a005c0090026005c00e802300163b4a011c003001a004c1ac801d001729d4005401780120044001801305a2005c065907e802f007c001800d00261e2446090f91db20844098910b128e0092008c0090106000c0068013002e191c094802300220d841fb802d8006003400982d1005a1e2487c90872212017c427832f081e02ea016c0090006004c168907f21fa011416486f6804b004c00182d108d605d481e4011810604b400883ba802f0024001800d0026005c004801f004a000c0068013005a007400f80830006003401d80390746060420783d300b60cfc1a78789039a38a40f980e88077002401e40398012000c16880510d9e109c8f5802f001a093c04b8039093e11e4154850a8073000c168802f049e01644a3841a804b0024001800d004a007401c803b007b0f34739403b9182002400d8003001a084436784470a1500e60048003001a004c016c6ff1cc10096004801300aa039c15f8a751cc238bc73289471cbe002e0058270802f04b402a845d0f123982008c01114ea1b1401c80791072055c16040138076005c0098003001a0b441278025005a007c017803d0092022201ec00900060b44006802d003e00bc38d855314ce01dc094803d142a3ae201eca15087500b6004800305a201dc094808300ba267c0f58217008207a424d8ebe804b005c0098025003e00b4001800d007a) (ReplayFast.packedGroup 1 0xa000c168800b0002017403b871b0022003400987890356008a002c00900160004009872d0fb20004001800b00ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41179 : (runProg 6 (evenMask 217) (s41179,get4 s41179 0) p41179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h73 h85 h89 h118 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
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
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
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
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s41179 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3146,Z7370,(R u65 Z19 65)⟩,⟨Z741,Z5067,Z741,Z741⟩,⟨(R u32 Z1633 32),Z5811,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2305,Z6717,Z2305,Z2305⟩⟩,⟨⟨(R u65 Z231 65),Z3566,Z7525,(R u65 Z231 65)⟩,⟨Z1015,Z5203,Z1015,Z1015⟩,⟨Z1822,Z6016,Z1822,Z1822⟩,⟨(R u112 Z2432 112),(R Z6869 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z357,Z4172,Z7753,Z357⟩,⟨(R u32 Z1209 32),Z5359,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1973 u118 118),Z6212,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2670,Z7047,Z2670,Z2670⟩⟩,⟨⟨(R Z559 u73 73),Z4874,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1450 96),Z5624,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6414,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2888 u118 118),Z7206,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3234 u59 59),Z7410,(R u65 Z71 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5101,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),Z5849,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2332,Z6760,Z2332,Z2332⟩⟩,⟨⟨Z277,Z3677,(R Z7547 u118 118),Z277⟩,⟨Z1039,Z5242,Z1039,Z1039⟩,⟨Z1854,Z6066,Z1854,Z1854⟩,⟨(R u112 Z2474 112),Z6932,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z398,Z4734,Z7783,Z398⟩,⟨(R u96 Z1247 96),Z5387,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2006,Z6262,Z2006,Z2006⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7088,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z614,Z4921,Z614,Z614⟩,⟨(R u89 Z1505 89),Z5706,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u122 Z2172 122),Z6534,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 (R Z2994 u121 121) 122),Z7250,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩⟩,⟨⟨⟨Z160,Z3333,Z7453,Z160⟩,⟨Z924,Z5141,Z924,Z924⟩,⟨Z1752,Z5872,Z1752,Z1752⟩,⟨(R u48 Z2351 48),Z6796,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z296,Z3764,Z7597,Z296⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5276,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6114,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2511 113),Z6958,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z497,Z4774,Z7822,Z497⟩,⟨(R u89 Z1341 89),Z5459,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2025,Z6312,Z2025,Z2025⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7131,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z659,Z4965,Z659,Z659⟩,⟨(R u96 Z1547 96),Z5744,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2226,Z6578,Z2226,Z2226⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7279,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z182,Z3451,Z7475,Z182⟩,⟨Z969,Z5163,Z969,Z969⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5970,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2389 112),Z6841,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z334,Z3875,Z7619,Z334⟩,⟨Z1148,Z5309,Z1148,Z1148⟩,⟨Z1934,Z6166,Z1934,Z1934⟩,⟨(R u113 Z2614 113),(R Z7004 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z519,Z4821,Z519,Z519⟩,⟨(R u89 Z1400 89),Z5547,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2064 112),Z6362,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2836,(R Z7158 u118 118),Z2836,Z2836⟩⟩,⟨⟨Z694,Z5050,Z694,Z694⟩,⟨(R u32 Z1581 32),Z5778,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2260 48),Z6632,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3105,Z7314,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3153 u121 121),Z7382,(R u65 Z27 65)⟩,⟨Z747,Z5071,Z747,Z747⟩,⟨(R u96 Z1644 96),Z5815,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2311,Z6730,Z2311,Z2311⟩⟩,⟨⟨(R u65 Z238 65),Z3614,Z7531,(R u65 Z238 65)⟩,⟨Z1019,Z5213,Z1019,Z1019⟩,⟨Z1837,Z6032,Z1837,Z1837⟩,⟨(R u112 Z2436 112),(R Z6877 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z366,Z4224,(R Z7762 u118 118),Z366⟩,⟨(R u32 Z1218 32),Z5368,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1977,Z6230,Z1977,Z1977⟩,⟨Z2674,Z7072,Z2674,Z2674⟩⟩,⟨⟨(R Z564 u73 73),Z4900,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1457 96),Z5668,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2145,Z6422,Z2145,Z2145⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7211,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u123 Z3254 123),Z7416,(R u65 Z117 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5107,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5856,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2338,Z6778,Z2338,Z2338⟩⟩,⟨⟨Z284,Z3715,Z7553,Z284⟩,⟨(R u85 Z1071 85),Z5257,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1863,(R Z6082 u118 118),Z1863,Z1863⟩,⟨(R u112 Z2478 112),Z6939,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z404,Z4746,Z7793,Z404⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5393,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2013,Z6270,Z2013,Z2013⟩,⟨Z2754,Z7094,Z2754,Z2754⟩⟩,⟨⟨Z621,Z4929,Z621,Z621⟩,⟨(R u85 Z1512 85),Z5720,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2184,Z6542,Z2184,Z2184⟩,⟨(R u122 Z2998 122),Z7258,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3341,Z7457,(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R Z932 u81 81),Z5145,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1757,Z5895,Z1757,Z1757⟩,⟨(R u48 Z2361 48),Z6800,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z300,Z3829,Z7601,Z300⟩,⟨Z1114,Z5284,Z1114,Z1114⟩,⟨Z1901,Z6132,Z1901,Z1901⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6964,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z501,Z4782,(R Z7836 u118 118),Z501⟩,⟨Z1350,Z5477,Z1350,Z1350⟩,⟨Z2029,Z6320,Z2029,Z2029⟩,⟨Z2820,Z7138,Z2820,Z2820⟩⟩,⟨⟨(R Z667 u73 73),Z5001,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1557 96),Z5748,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2230,Z6598,Z2230,Z2230⟩,⟨(R (R Z3073 u58 58) u59 59),Z7293,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨Z186,Z3456,Z7485,Z186⟩,⟨Z981,Z5177,Z981,Z981⟩,⟨Z1799,Z5992,Z1799,Z1799⟩,⟨(R u48 Z2404 48),Z6848,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z344,Z3879,Z7629,Z344⟩,⟨(R u85 Z1177 85),Z5326,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1946,Z6176,Z1946,Z1946⟩,⟨Z2628,Z7015,Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4839,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u123 Z1406 123),Z5558,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u112 Z2071 112),Z6372,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2840,(R Z7166 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z715,Z5054,Z715,Z715⟩,⟨(R u96 Z1601 96),Z5784,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2274 112),Z6650,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3111 57),Z7323,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3158,Z7398,(R u65 Z63 65)⟩,⟨Z768,Z5083,Z768,Z768⟩,⟨(R u96 Z1648 96),Z5830,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2315,Z6740,Z2315,Z2315⟩⟩,⟨⟨Z262,Z3618,Z7535,Z262⟩,⟨Z1025,Z5224,Z1025,Z1025⟩,⟨Z1844,Z6040,Z1844,Z1844⟩,⟨(R u48 Z2461 48),Z6894,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z378,Z4512,(R Z7771 u118 118),Z378⟩,⟨(R u96 Z1232 96),Z5372,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1991,Z6238,Z1991,Z1991⟩,⟨Z2678,Z7076,Z2678,Z2678⟩⟩,⟨⟨Z588,Z4904,Z588,Z588⟩,⟨Z1482,Z5686,Z1482,Z1482⟩,⟨Z2164,(R Z6430 u118 118),Z2164,Z2164⟩,⟨(R u122 Z2986 122),Z7219,(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u48 (R u32 Z3280 32) 48),Z7422,(R u65 Z127 65)⟩,⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5127,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1723,Z5864,Z1723,Z1723⟩,⟨Z2342,Z6784,Z2342,Z2342⟩⟩,⟨⟨Z288,Z3733,Z7563,Z288⟩,⟨(R u85 Z1078 85),Z5261,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z1867,Z6098,Z1867,Z1867⟩,⟨(R u112 Z2482 112),Z6945,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z472,Z4757,Z7802,Z472⟩,⟨(R (R Z1330 u25 25) u58 58),Z5410,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2017,Z6278,Z2017,Z2017⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7100,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4941,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1523 32),Z5728,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2202,(R Z6552 u118 118),Z2202,Z2202⟩,⟨(R u123 Z3034 123),Z7264,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩⟩,⟨⟨⟨Z174,Z3395,(R Z7463 u118 118),Z174⟩,⟨Z941,Z5152,Z941,Z941⟩,⟨Z1762,Z5951,Z1762,Z1762⟩,⟨(R u112 Z2375 112),Z6809,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z320,Z3859,(R Z7607 u118 118),Z320⟩,⟨(R u85 Z1122 85),Z5291,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1919,Z6140,Z1919,Z1919⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6970,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z505,Z4793,Z505,Z505⟩,⟨(R (R Z1383 u25 25) u59 59),Z5483,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u48 Z2041 48),Z6328,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2827,Z7145,Z2827,Z2827⟩⟩,⟨⟨Z676,Z5015,Z676,Z676⟩,⟨(R u96 Z1561 96),Z5752,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u123 Z2235 123),Z6606,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R Z3078 u58 58),Z7301,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩⟩,⟨⟨⟨Z190,Z3465,Z7494,Z190⟩,⟨(R Z986 u81 81),Z5185,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1813,Z6000,Z1813,Z1813⟩,⟨(R u48 Z2408 48),Z6855,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z348,Z3883,Z7740,Z348⟩,⟨(R u85 Z1186 85),Z5336,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1954,Z6184,Z1954,Z1954⟩,⟨Z2648,Z7021,Z2648,Z2648⟩⟩,⟨⟨Z544,Z4851,Z544,Z544⟩,⟨(R u32 Z1426 32),Z5564,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2083,(R Z6382 u118 118),Z2083,Z2083⟩,⟨Z2862,Z7188,Z2862,Z2862⟩⟩,⟨⟨Z723,Z5059,Z723,Z723⟩,⟨(R u96 Z1605 96),Z5788,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2281 112),Z6670,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u57 Z3118 57),(R Z7327 u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u122 Z3190 122),Z7404,(R u65 Z67 65)⟩,⟨Z775,Z5093,Z775,Z775⟩,⟨(R u96 Z1652 96),Z5834,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2319,Z6750,Z2319,Z2319⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z3658,(R Z7541 u118 118),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1034,Z5233,Z1034,Z1034⟩,⟨Z1848,Z6048,Z1848,Z1848⟩,⟨(R u48 Z2467 48),Z6919,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z386,Z4720,(R Z7777 u118 118),Z386⟩,⟨(R u96 Z1241 96),Z5377,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1999,Z6254,Z1999,Z1999⟩,⟨(R u113 Z2719 113),Z7082,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z600,Z4912,Z600,Z600⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5699,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u122 Z2168 122),Z6445,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z2990 122),Z7223,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩⟩,⟨⟨⟨Z139,(R u112 (R u96 Z3306 96) 112),Z7447,Z139⟩,⟨Z920,Z5137,Z920,Z920⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5868,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2346,(R Z6788 u118 118),Z2346,Z2346⟩⟩,⟨⟨Z292,Z3760,Z7591,Z292⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5265,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1871,Z6106,Z1871,Z1871⟩,⟨(R u112 Z2487 112),Z6952,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4767,(R Z7811 u118 118),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5415,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2021,Z6294,Z2021,Z2021⟩,⟨Z2797,Z7106,Z2797,Z2797⟩⟩,⟨⟨Z647,Z4947,Z647,Z647⟩,⟨(R u32 Z1533 32),Z5738,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u123 Z2218 123),Z6568,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u123 Z3044 123),Z7272,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩⟩,⟨⟨⟨Z178,Z3434,(R Z7469 u118 118),Z178⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5158,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5960,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2385 112),(R Z6813 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z3863,(R Z7613 u118 118),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u85 Z1129 85),Z5304,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨(R u113 Z2604 113),Z7000,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z509 u73 73),Z4808,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u123 Z1395 123),Z5511,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u48 Z2048 48),Z6336,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2832,Z7152,Z2832,Z2832⟩⟩,⟨⟨Z680,Z5025,Z680,Z680⟩,⟨(R u32 Z1576 32),Z5764,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2249 48),Z6616,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u123 Z3086 123),Z7310,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3528,Z7500,(R u65 Z221 65)⟩,⟨Z993,Z5191,Z993,Z993⟩,⟨Z1818,Z6008,Z1818,Z1818⟩,⟨(R u112 Z2428 112),Z6863,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z352,Z4016,Z7747,Z352⟩,⟨(R u85 Z1190 85),Z5342,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1963,Z6200,Z1963,Z1963⟩,⟨Z2664,(R Z7030 u118 118),Z2664,Z2664⟩⟩,⟨⟨Z548,Z4862,Z548,Z548⟩,⟨(R u96 Z1440 96),Z5584,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u57 Z2095 57),Z6398,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2873,Z7196,Z2873,Z2873⟩⟩,⟨⟨Z737,Z5063,Z737,Z737⟩,⟨(R u32 Z1627 32),Z5806,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2295,(R Z6688 u118 118),Z2295,Z2295⟩,⟨Z3139,Z7358,Z3139,Z3139⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3147,Z7371,(R u65 Z20 65)⟩,⟨Z742,Z5068,Z742,Z742⟩,⟨(R u32 Z1636 32),Z5812,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2306,Z6718,Z2306,Z2306⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3572,(R Z7526 u118 118),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1016,Z5204,Z1016,Z1016⟩,⟨Z1825,Z6026,Z1825,Z1825⟩,⟨(R u112 Z2433 112),Z6870,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z359,Z4200,(R Z7754 u118 118),Z359⟩,⟨(R u32 Z1210 32),Z5360,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1974 u118 118),(R Z6214 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2671,Z7052,Z2671,Z2671⟩⟩,⟨⟨(R Z560 u73 73),Z4875,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1451 96),Z5649,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6416,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2890 u118 118),Z7207,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩⟩,⟨⟨⟨Z87,Z3235,Z7413,Z87⟩,⟨(R u48 (R u32 Z797 32) 48),Z5103,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),Z5850,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2333,Z6763,Z2333,Z2333⟩⟩,⟨⟨Z281,Z3680,Z7548,Z281⟩,⟨Z1040,Z5243,Z1040,Z1040⟩,⟨Z1856,Z6070,Z1856,Z1856⟩,⟨(R u112 Z2475 112),Z6933,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z400,Z4740,Z7786,Z400⟩,⟨(R u89 Z1281 89),Z5388,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2007,Z6264,Z2007,Z2007⟩,⟨Z2748,Z7089,Z2748,Z2748⟩⟩,⟨⟨Z616,Z4926,Z616,Z616⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5707,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u122 Z2176 122),Z6536,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7251,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩⟩,⟨⟨⟨Z161,Z3335,Z7454,Z161⟩,⟨Z926,Z5142,Z926,Z926⟩,⟨Z1753,Z5874,Z1753,Z1753⟩,⟨(R u48 Z2352 48),Z6797,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z297,Z3826,Z7598,Z297⟩,⟨Z1095,Z5280,Z1095,Z1095⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6118,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2513 113),Z6961,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z498,Z4775,(R Z7823 u118 118),Z498⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5464,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2026,Z6314,Z2026,Z2026⟩,⟨Z2815,Z7133,Z2815,Z2815⟩⟩,⟨⟨Z660,Z4969,Z660,Z660⟩,⟨(R u96 Z1548 96),Z5745,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u123 Z2227 123),Z6580,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7282,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z183,Z3452,Z7478,Z183⟩,⟨Z972,Z5164,Z972,Z972⟩,⟨Z1796,Z5974,Z1796,Z1796⟩,⟨(R u112 Z2390 112),Z6842,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z335,Z3876,Z7622,Z335⟩,⟨Z1167,Z5312,Z1167,Z1167⟩,⟨Z1936,Z6168,Z1936,Z1936⟩,⟨(R u123 (R u113 Z2615 113) 123),Z7008,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z522,Z4822,Z522,Z522⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5548,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R u112 Z2065 112),Z6364,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2837,Z7159,Z2837,Z2837⟩⟩,⟨⟨Z695,Z5051,Z695,Z695⟩,⟨(R u32 Z1582 32),Z5779,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2261 48),(R Z6636 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u57 Z3106 57),Z7316,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3154 u121 121),(R Z7383 u118 118),(R u65 Z30 65)⟩,⟨Z748,Z5072,Z748,Z748⟩,⟨(R u96 Z1645 96),Z5816,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2312,Z6734,Z2312,Z2312⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3615,Z7532,(R u85 (R u65 Z239 65) 85)⟩,⟨Z1022,Z5217,Z1022,Z1022⟩,⟨Z1838,Z6034,Z1838,Z1838⟩,⟨(R u112 Z2437 112),Z6880,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z372,Z4236,Z7765,Z372⟩,⟨(R u32 Z1219 32),Z5369,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1978,Z6232,Z1978,Z1978⟩,⟨Z2675,Z7073,Z2675,Z2675⟩⟩,⟨⟨Z565,Z4901,Z565,Z565⟩,⟨(R u96 Z1458 96),Z5669,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2154,Z6424,Z2154,Z2154⟩,⟨(R u122 Z2983 122),Z7214,(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3261,Z7417,(R u65 Z118 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5110,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5859,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2339,Z6779,Z2339,Z2339⟩⟩,⟨⟨Z285,Z3716,Z7556,Z285⟩,⟨(R u85 Z1072 85),Z5258,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1864,(R Z6084 u118 118),Z1864,Z1864⟩,⟨(R u112 Z2479 112),Z6940,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z405,Z4750,Z7797,Z405⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5394,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2014,Z6272,Z2014,Z2014⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7097,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z622,Z4930,Z622,Z622⟩,⟨(R u32 Z1520 32),Z5723,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2189,Z6546,Z2189,Z2189⟩,⟨(R u123 Z3031 123),Z7259,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3392,Z7460,(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R Z933 u81 81),Z5146,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1759,Z5922,Z1759,Z1759⟩,⟨(R u48 Z2362 48),Z6802,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z308,Z3830,Z7604,Z308⟩,⟨Z1115,Z5287,Z1115,Z1115⟩,⟨Z1905,Z6134,Z1905,Z1905⟩,⟨(R u113 Z2551 113),Z6965,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z502,Z4785,Z7839,Z502⟩,⟨(R u122 Z1351 122),Z5478,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2032 48),Z6322,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2821,Z7139,Z2821,Z2821⟩⟩,⟨⟨(R Z669 u73 73),Z5002,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1558 96),Z5749,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u123 Z2231 123),Z6600,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R (R Z3074 u58 58) u59 59),Z7294,(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨Z187,Z3458,Z7491,Z187⟩,⟨(R Z983 u81 81),Z5178,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1800,Z5994,Z1800,Z1800⟩,⟨(R u48 Z2405 48),Z6849,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z345,Z3880,Z7733,Z345⟩,⟨(R u85 Z1178 85),Z5330,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1948,Z6178,Z1948,Z1948⟩,⟨Z2645,Z7016,Z2645,Z2645⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4848,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1419 32),Z5561,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2073 112),Z6374,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2841,Z7169,Z2841,Z2841⟩⟩,⟨⟨Z718,Z5055,Z718,Z718⟩,⟨(R u96 Z1602 96),Z5785,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2275 112),Z6652,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3112 57),Z7324,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3167,Z7401,(R u65 Z64 65)⟩,⟨Z771,Z5087,Z771,Z771⟩,⟨(R u96 Z1649 96),Z5831,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2316,Z6741,Z2316,Z2316⟩⟩,⟨⟨Z263,Z3619,Z7538,Z263⟩,⟨Z1027,Z5227,Z1027,Z1027⟩,⟨Z1845,Z6042,Z1845,Z1845⟩,⟨(R u48 Z2462 48),Z6895,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z379,Z4536,Z7772,Z379⟩,⟨(R u96 Z1235 96),Z5373,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1993,Z6240,Z1993,Z1993⟩,⟨Z2679,(R Z7077 u118 118),Z2679,Z2679⟩⟩,⟨⟨Z590,Z4905,Z590,Z590⟩,⟨(R (R Z1487 u21 21) u25 25),Z5692,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u122 Z2165 122),(R Z6432 u118 118),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u122 Z2987 122),Z7220,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u48 (R u32 Z3283 32) 48),Z7444,(R u65 Z128 65)⟩,⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5128,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z5865,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨Z2343,Z6785,Z2343,Z2343⟩⟩,⟨⟨Z289,Z3739,Z7588,Z289⟩,⟨(R u85 Z1082 85),Z5262,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1868,Z6100,Z1868,Z1868⟩,⟨(R u112 Z2483 112),Z6946,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z475,Z4758,(R Z7803 u118 118),Z475⟩,⟨(R Z1333 u58 58),Z5411,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2018,Z6280,Z2018,Z2018⟩,⟨Z2787,Z7101,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4942,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1530 32),Z5730,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2204,Z6554,Z2204,Z2204⟩,⟨(R u123 Z3035 123),Z7265,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩⟩,⟨⟨⟨Z175,Z3397,Z7464,Z175⟩,⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5153,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1763,Z5954,Z1763,Z1763⟩,⟨(R u112 Z2376 112),Z6810,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z3860,Z7608,(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u85 Z1124 85),Z5293,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1920,Z6142,Z1920,Z1920⟩,⟨(R u113 Z2558 113),Z6994,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z506 u73 73),Z4794,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1388 89),Z5493,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2044 48),(R Z6330 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2828,Z7146,Z2828,Z2828⟩⟩,⟨⟨Z677,Z5016,Z677,Z677⟩,⟨(R u32 Z1573 32),Z5759,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2237,Z6608,Z2237,Z2237⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7303,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩⟩,⟨⟨⟨Z191,Z3467,Z7495,Z191⟩,⟨(R Z988 u81 81),Z5186,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1814,Z6002,Z1814,Z1814⟩,⟨(R u48 Z2409 48),Z6856,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z349,Z3885,Z7741,Z349⟩,⟨(R u85 Z1187 85),Z5337,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1955,Z6194,Z1955,Z1955⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7022 u118 118),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z545,Z4854,Z545,Z545⟩,⟨(R u32 Z1430 32),Z5581,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2084,(R Z6384 u118 118),Z2084,Z2084⟩,⟨Z2864,Z7189,Z2864,Z2864⟩⟩,⟨⟨Z724,Z5060,Z724,Z724⟩,⟨(R u96 Z1606 96),Z5792,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2285 112),Z6672,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3121,Z7328,Z3121,Z3121⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z3208 u118 118),Z7405,(R u65 Z68 65)⟩,⟨Z777,Z5097,Z777,Z777⟩,⟨(R u96 Z1653 96),Z5835,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2326,Z6756,Z2326,Z2326⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3660,Z7542,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1036,Z5234,Z1036,Z1036⟩,⟨Z1850,Z6050,Z1850,Z1850⟩,⟨(R u48 Z2471 48),Z6926,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z389,Z4724,Z7778,Z389⟩,⟨(R u96 Z1242 96),Z5378,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2001,Z6256,Z2001,Z2001⟩,⟨(R u113 (R u85 Z2720 85) 113),Z7085,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z605,Z4916,Z605,Z605⟩,⟨(R u89 Z1499 89),Z5701,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2169,Z6446,Z2169,Z2169⟩,⟨(R u122 Z2991 122),Z7226,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩⟩,⟨⟨⟨Z141,(R u112 (R u96 Z3309 96) 112),(R Z7448 u118 118),Z141⟩,⟨Z921,Z5138,Z921,Z921⟩,⟨Z1749,Z5869,Z1749,Z1749⟩,⟨Z2347,Z6789,Z2347,Z2347⟩⟩,⟨⟨Z293,Z3761,(R Z7592 u118 118),Z293⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5266,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1873,Z6108,Z1873,Z1873⟩,⟨(R u113 Z2506 113),Z6953,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4768,Z7814,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u89 Z1338 89),Z5416,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2022,Z6298,Z2022,Z2022⟩,⟨Z2807,Z7128,Z2807,Z2807⟩⟩,⟨⟨Z648,Z4948,Z648,Z648⟩,⟨(R u32 Z1534 32),Z5741,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u123 Z2223 123),Z6572,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 Z3045 123),Z7274,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩⟩,⟨⟨⟨Z179,Z3436,Z7470,Z179⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5159,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5962,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2386 112),Z6814,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z331,Z3864,Z7614,Z331⟩,⟨Z1133,Z5305,Z1133,Z1133⟩,⟨Z1930,(R Z6150 u118 118),Z1930,Z1930⟩,⟨(R u113 Z2605 113),Z7001,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z510 u73 73),Z4812,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 Z1397 89),Z5531,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2050 48),Z6346,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2833,(R Z7153 u118 118),Z2833,Z2833⟩⟩,⟨⟨Z689,Z5027,Z689,Z689⟩,⟨(R u32 Z1578 32),Z5765,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2254 48),Z6626,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u123 Z3087 123),Z7311,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3533,Z7522,(R u65 Z225 65)⟩,⟨Z999,Z5192,Z999,Z999⟩,⟨Z1819,(R Z6010 u118 118),Z1819,Z1819⟩,⟨(R u112 Z2429 112),(R Z6864 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z353,Z4124,Z7748,Z353⟩,⟨Z1191,Z5351,Z1191,Z1191⟩,⟨Z1968,Z6202,Z1968,Z1968⟩,⟨Z2666,Z7033,Z2666,Z2666⟩⟩,⟨⟨Z555,Z4863,Z555,Z555⟩,⟨(R u96 Z1444 96),Z5586,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6400,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2876,Z7198,Z2876,Z2876⟩⟩,⟨⟨Z738,Z5064,Z738,Z738⟩,⟨(R u32 Z1628 32),Z5807,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2300,Z6698,Z2300,Z2300⟩,⟨Z3140,Z7361,Z3140,Z3140⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3151,Z7376,(R u65 Z23 65)⟩,⟨Z743,Z5069,Z743,Z743⟩,⟨(R u32 Z1642 32),Z5813,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2308,Z6724,Z2308,Z2308⟩⟩,⟨⟨(R u65 Z233 65),Z3589,Z7527,(R u65 Z233 65)⟩,⟨Z1017,Z5205,Z1017,Z1017⟩,⟨Z1828,Z6028,Z1828,Z1828⟩,⟨(R u112 Z2434 112),Z6873,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z360,Z4212,Z7755,Z360⟩,⟨(R u32 Z1215 32),Z5362,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1975 u118 118),(R Z6216 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2672,Z7067,Z2672,Z2672⟩⟩,⟨⟨(R Z561 u73 73),Z4878,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1452 96),Z5652,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6418,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2891,Z7208,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u123 Z3248 123),Z7414,(R u65 Z115 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5104,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z5852,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2334,(R Z6774 u118 118),Z2334,Z2334⟩⟩,⟨⟨Z282,Z3708,Z7551,Z282⟩,⟨Z1041,Z5247,Z1041,Z1041⟩,⟨Z1859,Z6078,Z1859,Z1859⟩,⟨(R u112 Z2476 112),Z6936,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z401,Z4741,(R Z7787 u118 118),Z401⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5389,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2009,Z6266,Z2009,Z2009⟩,⟨Z2749,(R Z7090 u118 118),Z2749,Z2749⟩⟩,⟨⟨Z617,Z4927,Z617,Z617⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5713,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u122 Z2179 122),Z6538,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7256,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z3337,Z7455,(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R Z930 u81 81),Z5143,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1754,Z5883,Z1754,Z1754⟩,⟨(R u48 Z2359 48),Z6798,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z298,Z3827,Z7599,Z298⟩,⟨Z1108,Z5281,Z1108,Z1108⟩,⟨Z1899,Z6120,Z1899,Z1899⟩,⟨(R u113 Z2516 113),Z6962,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z499,Z4779,(R Z7826 u118 118),Z499⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5472,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2027,Z6316,Z2027,Z2027⟩,⟨Z2817,Z7136,Z2817,Z2817⟩⟩,⟨⟨(R Z665 u73 73),Z4981,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1549 96),Z5746,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2228,(R Z6584 u118 118),Z2228,Z2228⟩,⟨(R u123 (R Z3051 u121 121) 123),(R Z7286 u118 118),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z184,Z3454,(R Z7479 u118 118),Z184⟩,⟨Z979,Z5167,Z979,Z979⟩,⟨Z1797,Z5978,Z1797,Z1797⟩,⟨(R u48 Z2402 48),Z6844,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z336,Z3877,(R Z7623 u118 118),Z336⟩,⟨Z1173,Z5318,Z1173,Z1173⟩,⟨Z1941,Z6170,Z1941,Z1941⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7009,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z531,Z4825,Z531,Z531⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5555,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R u112 Z2067 112),Z6366,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2838,Z7162,Z2838,Z2838⟩⟩,⟨⟨Z697,Z5052,Z697,Z697⟩,⟨(R u96 Z1599 96),Z5780,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2269 112),Z6638,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3108,Z7319,Z3108,Z3108⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R Z3156 u121 121),Z7387,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z749,Z5077,Z749,Z749⟩,⟨(R u96 Z1646 96),Z5828,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2313,Z6735,Z2313,Z2313⟩⟩,⟨⟨Z247,Z3616,Z7533,Z247⟩,⟨Z1023,Z5218,Z1023,Z1023⟩,⟨Z1839,Z6036,Z1839,Z1839⟩,⟨(R u48 Z2457 48),Z6887,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z374,Z4240,Z7769,Z374⟩,⟨(R u32 Z1221 32),Z5370,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1989,Z6234,Z1989,Z1989⟩,⟨Z2676,Z7074,Z2676,Z2676⟩⟩,⟨⟨Z567,Z4902,Z567,Z567⟩,⟨Z1466,Z5671,Z1466,Z1466⟩,⟨(R Z2159 u58 58),Z6426,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z2984 122),Z7217,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3264,(R Z7418 u118 118),(R u65 Z125 65)⟩,⟨Z883,Z5116,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5862,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2340,Z6780,Z2340,Z2340⟩⟩,⟨⟨Z286,Z3719,(R Z7557 u118 118),Z286⟩,⟨(R u85 Z1076 85),Z5259,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1865,Z6086,Z1865,Z1865⟩,⟨(R u112 Z2480 112),(R Z6941 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z459,Z4751,(R Z7798 u118 118),Z459⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5408,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2015,(R Z6274 u118 118),Z2015,Z2015⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7098,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z628,Z4932,Z628,Z628⟩,⟨(R u32 Z1521 32),Z5724,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2191,Z6548,Z2191,Z2191⟩,⟨(R u123 Z3032 123),(R Z7260 u118 118),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩⟩,⟨⟨⟨Z172,Z3393,Z7461,Z172⟩,⟨(R Z934 u81 81),Z5147,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1760,Z5930,Z1760,Z1760⟩,⟨(R u48 Z2363 48),Z6805,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z309,Z3831,Z7605,Z309⟩,⟨(R Z1116 u21 21),Z5288,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1906,Z6136,Z1906,Z1906⟩,⟨(R u113 Z2552 113),(R Z6966 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z503,Z4788,(R Z7845 u118 118),Z503⟩,⟨(R u122 Z1353 122),Z5479,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2038 48),Z6324,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2822,(R Z7140 u118 118),Z2822,Z2822⟩⟩,⟨⟨(R Z670 u73 73),Z5007,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1559 96),Z5750,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u123 Z2232 123),Z6602,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7299,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨Z188,Z3460,Z7492,Z188⟩,⟨(R Z984 u81 81),Z5183,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1809,Z5996,Z1809,Z1809⟩,⟨(R u48 Z2406 48),Z6850,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z346,Z3881,Z7734,Z346⟩,⟨Z1181,Z5332,Z1181,Z1181⟩,⟨Z1950,Z6180,Z1950,Z1950⟩,⟨Z2646,(R Z7017 u118 118),Z2646,Z2646⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4849,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1420 32),Z5562,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2074 112),Z6378,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2843,Z7175,Z2843,Z2843⟩⟩,⟨⟨Z720,Z5056,Z720,Z720⟩,⟨(R u96 Z1603 96),Z5786,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2279 112),(R Z6656 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3115,Z7325,Z3115,Z3115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3181 u58 58),Z7402,(R u65 Z65 65)⟩,⟨Z773,Z5091,Z773,Z773⟩,⟨(R u96 Z1650 96),Z5832,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2317,Z6742,Z2317,Z2317⟩⟩,⟨⟨Z267,Z3620,Z7539,Z267⟩,⟨Z1029,Z5230,Z1029,Z1029⟩,⟨Z1846,Z6044,Z1846,Z1846⟩,⟨(R u48 Z2465 48),Z6900,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z380,Z4620,Z7775,Z380⟩,⟨(R u96 Z1236 96),Z5374,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1994,Z6242,Z1994,Z1994⟩,⟨Z2680,Z7078,Z2680,Z2680⟩⟩,⟨⟨Z591,Z4910,Z591,Z591⟩,⟨(R Z1489 u25 25),Z5697,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2166,Z6434,Z2166,Z2166⟩,⟨(R u122 Z2988 122),Z7221,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u48 (R u32 Z3284 32) 48),Z7445,(R u65 Z129 65)⟩,⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5129,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5866,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2344,Z6786,Z2344,Z2344⟩⟩,⟨⟨Z290,Z3758,Z7589,Z290⟩,⟨(R u85 Z1083 85),Z5263,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1869,Z6102,Z1869,Z1869⟩,⟨(R u112 Z2484 112),Z6950,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z478,Z4760,Z7804,Z478⟩,⟨(R u89 Z1335 89),Z5413,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2019,Z6290,Z2019,Z2019⟩,⟨Z2795,(R Z7102 u118 118),Z2795,Z2795⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4945,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1531 32),Z5731,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2212 u59 59),Z6556,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u123 Z3042 123),Z7266,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩⟩,⟨⟨⟨Z176,Z3399,Z7467,Z176⟩,⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5156,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R u112 Z2377 112),Z6811,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z3861,Z7611,(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u85 Z1126 85),Z5298,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1922,Z6143,Z1922,Z1922⟩,⟨(R u113 Z2602 113),Z6995,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z507 u73 73),Z4803,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1389 89),Z5505,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2045 48),(R Z6332 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2830,(R Z7147 u118 118),Z2830,Z2830⟩⟩,⟨⟨Z678,Z5017,Z678,Z678⟩,⟨(R u32 Z1574 32),Z5760,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2243 48),(R Z6610 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7306,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩⟩,⟨⟨⟨Z192,Z3512,(R Z7496 u118 118),Z192⟩,⟨Z989,Z5188,Z989,Z989⟩,⟨Z1815,Z6004,Z1815,Z1815⟩,⟨(R u48 Z2410 48),Z6857,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z350,Z3886,Z7742,Z350⟩,⟨(R u85 Z1188 85),Z5338,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1957,Z6196,Z1957,Z1957⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7026,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z546,Z4859,Z546,Z546⟩,⟨(R u32 Z1431 32),Z5582,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u57 Z2086 57),Z6387,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2865,Z7194,Z2865,Z2865⟩⟩,⟨⟨Z735,Z5061,Z735,Z735⟩,⟨(R u96 Z1607 96),Z5794,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2286 112),(R Z6676 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u57 Z3124 57),Z7331,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3211,(R Z7406 u118 118),(R u65 Z69 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5098,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),Z5837,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2327,Z6757,Z2327,Z2327⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3672,Z7545,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1037,Z5236,Z1037,Z1037⟩,⟨Z1852,Z6062,Z1852,Z1852⟩,⟨(R u112 Z2472 112),(R Z6927 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z391,Z4732,Z7781,Z391⟩,⟨(R u96 Z1244 96),Z5381,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2002,Z6258,Z2002,Z2002⟩,⟨(R u113 Z2724 113),Z7086,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z612,Z4919,Z612,Z612⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5702,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u122 Z2170 122),Z6447,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z2992 122),Z7248,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩⟩,⟨⟨⟨Z158,(R u112 (R u96 Z3310 96) 112),Z7449,Z158⟩,⟨Z922,Z5139,Z922,Z922⟩,⟨Z1750,Z5870,Z1750,Z1750⟩,⟨(R u48 Z2349 48),Z6792,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z294,Z3762,Z7593,Z294⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5267,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z6110,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R u113 Z2507 113),(R Z6954 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4769,(R Z7818 u118 118),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u89 Z1339 89),Z5417,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2023,Z6300,Z2023,Z2023⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7129,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z652,Z4950,Z652,Z652⟩,⟨(R u32 Z1535 32),Z5742,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2224,Z6574,Z2224,Z2224⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7277,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z180,Z3437,Z7473,Z180⟩,⟨Z967,Z5160,Z967,Z967⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5964,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2387 112),Z6817,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z332,Z3873,Z7617,Z332⟩,⟨Z1138,Z5306,Z1138,Z1138⟩,⟨Z1931,(R Z6152 u118 118),Z1931,Z1931⟩,⟨(R u123 (R u113 Z2612 113) 123),Z7002,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z512,Z4817,Z512,Z512⟩,⟨(R u89 Z1398 89),Z5537,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2058 112),Z6348,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2834,Z7154,Z2834,Z2834⟩⟩,⟨⟨Z692,Z5028,Z692,Z692⟩,⟨(R u32 Z1579 32),Z5767,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2255 48),Z6628,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u123 Z3088 123),Z7312,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3542,Z7523,(R u85 (R u65 Z226 65) 85)⟩,⟨Z1001,Z5197,Z1001,Z1001⟩,⟨Z1820,(R Z6012 u118 118),Z1820,Z1820⟩,⟨(R u112 Z2430 112),Z6865,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z354,Z4148,(R Z7749 u118 118),Z354⟩,⟨Z1193,Z5353,Z1193,Z1193⟩,⟨(R Z1971 u118 118),Z6206,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2667,Z7039,Z2667,Z2667⟩⟩,⟨⟨Z557,Z4868,Z557,Z557⟩,⟨(R u96 Z1445 96),Z5597,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2110,Z6410,Z2110,Z2110⟩,⟨Z2885,Z7201,Z2885,Z2885⟩⟩,⟨⟨Z739,Z5065,Z739,Z739⟩,⟨(R u32 Z1629 32),Z5808,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2302,Z6700,Z2302,Z2302⟩,⟨Z3141,Z7363,Z3141,Z3141⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3152 u121 121),Z7377,(R u65 Z24 65)⟩,⟨Z745,Z5070,Z745,Z745⟩,⟨(R u96 Z1643 96),Z5814,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2310,Z6725,Z2310,Z2310⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3595,Z7530,(R u85 (R u65 Z237 65) 85)⟩,⟨Z1018,Z5211,Z1018,Z1018⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,⟨(R u112 Z2435 112),(R Z6874 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z365,Z4220,Z7758,Z365⟩,⟨(R u32 Z1216 32),Z5363,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1976 u118 118),Z6218,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2673,Z7068,Z2673,Z2673⟩⟩,⟨⟨(R Z562 u73 73),Z4889,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1456 96),Z5658,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2136,Z6420,Z2136,Z2136⟩,⟨(R Z2892 u118 118),Z7209,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3252,Z7415,(R u65 Z116 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5105,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5855,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2336,Z6775,Z2336,Z2336⟩⟩,⟨⟨Z283,Z3710,(R Z7552 u118 118),Z283⟩,⟨(R u85 Z1070 85),Z5253,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1860,Z6080,Z1860,Z1860⟩,⟨(R u112 Z2477 112),Z6937,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z403,Z4745,(R Z7790 u118 118),Z403⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5392,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2010,Z6267,Z2010,Z2010⟩,⟨Z2750,Z7091,Z2750,Z2750⟩⟩,⟨⟨Z618,Z4928,Z618,Z618⟩,⟨(R u89 Z1511 89),Z5714,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u122 Z2182 122),Z6540,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 (R Z2997 u121 121) 122),Z7257,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z3339,(R Z7456 u118 118),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R Z931 u81 81),Z5144,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1756,Z5887,Z1756,Z1756⟩,⟨(R u48 Z2360 48),Z6799,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z299,Z3828,(R Z7600 u118 118),Z299⟩,⟨Z1112,Z5283,Z1112,Z1112⟩,⟨Z1900,Z6130,Z1900,Z1900⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6963,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z500,Z4780,Z7829,Z500⟩,⟨Z1347,Z5473,Z1347,Z1347⟩,⟨Z2028,Z6318,Z2028,Z2028⟩,⟨Z2818,Z7137,Z2818,Z2818⟩⟩,⟨⟨(R Z666 u73 73),Z4992,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1556 96),Z5747,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u123 Z2229 123),Z6588,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3052,Z7289,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z185,Z3455,(R Z7482 u118 118),Z185⟩,⟨Z980,Z5173,Z980,Z980⟩,⟨Z1798,Z5990,Z1798,Z1798⟩,⟨(R u48 Z2403 48),Z6847,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z343,Z3878,(R Z7626 u118 118),Z343⟩,⟨(R u85 Z1175 85),Z5322,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1943,Z6174,Z1943,Z1943⟩,⟨(R u113 Z2617 113),Z7010,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4828,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u123 Z1404 123),Z5557,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u112 Z2070 112),Z6370,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2839,(R Z7163 u118 118),Z2839,Z2839⟩⟩,⟨⟨Z702,Z5053,Z702,Z702⟩,⟨(R u96 Z1600 96),Z5782,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2273 112),Z6640,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3109,Z7322,Z3109,Z3109⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3157 u121 121),Z7394,(R u65 Z62 65)⟩,⟨Z761,Z5078,Z761,Z761⟩,⟨(R u96 Z1647 96),Z5829,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2314,Z6738,Z2314,Z2314⟩⟩,⟨⟨Z261,Z3617,(R Z7534 u118 118),Z261⟩,⟨Z1024,Z5220,Z1024,Z1024⟩,⟨Z1843,Z6038,Z1843,Z1843⟩,⟨(R u48 Z2458 48),Z6893,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z377,Z4296,Z7770,Z377⟩,⟨(R u96 Z1229 96),Z5371,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1990,Z6236,Z1990,Z1990⟩,⟨Z2677,Z7075,Z2677,Z2677⟩⟩,⟨⟨Z573,Z4903,Z573,Z573⟩,⟨Z1476,Z5679,Z1476,Z1476⟩,⟨(R Z2162 u58 58),Z6428,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z2985 122),Z7218,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u48 (R u32 Z3274 32) 48),Z7419,(R u65 Z126 65)⟩,⟨Z894,Z5122,Z894,Z894⟩,⟨Z1712,Z5863,Z1712,Z1712⟩,⟨Z2341,Z6783,Z2341,Z2341⟩⟩,⟨⟨Z287,Z3724,(R Z7560 u118 118),Z287⟩,⟨(R u85 Z1077 85),Z5260,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1866,Z6088,Z1866,Z1866⟩,⟨(R u112 Z2481 112),Z6942,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z471,Z4752,Z7799,Z471⟩,⟨Z1307,Z5409,Z1307,Z1307⟩,⟨Z2016,(R Z6276 u118 118),Z2016,Z2016⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7099,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z634,Z4933,Z634,Z634⟩,⟨(R u32 Z1522 32),Z5727,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2193,(R Z6550 u118 118),Z2193,Z2193⟩,⟨(R u123 Z3033 123),Z7261,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩⟩,⟨⟨⟨Z173,Z3394,Z7462,Z173⟩,⟨Z936,Z5148,Z936,Z936⟩,⟨Z1761,(R Z5934 u118 118),Z1761,Z1761⟩,⟨(R u48 Z2364 48),Z6808,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z310,Z3858,Z7606,Z310⟩,⟨Z1121,Z5290,Z1121,Z1121⟩,⟨Z1911,Z6138,Z1911,Z1911⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6967,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z504,Z4789,Z504,Z504⟩,⟨Z1360,Z5480,Z1360,Z1360⟩,⟨(R u48 Z2039 48),Z6326,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2823,Z7144,Z2823,Z2823⟩⟩,⟨⟨Z671,Z5014,Z671,Z671⟩,⟨(R u96 Z1560 96),Z5751,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2233,Z6604,Z2233,Z2233⟩,⟨(R Z3077 u59 59),Z7300,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩⟩,⟨⟨⟨Z189,Z3462,Z7493,Z189⟩,⟨(R Z985 u81 81),Z5184,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1812,Z5998,Z1812,Z1812⟩,⟨(R u48 Z2407 48),(R Z6851 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z347,Z3882,Z7735,Z347⟩,⟨(R u85 Z1185 85),Z5335,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1951,Z6182,Z1951,Z1951⟩,⟨Z2647,Z7018,Z2647,Z2647⟩⟩,⟨⟨Z543,Z4850,Z543,Z543⟩,⟨(R u32 Z1425 32),Z5563,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2076 112),Z6380,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2856,Z7182,Z2856,Z2856⟩⟩,⟨⟨Z721,Z5058,Z721,Z721⟩,⟨(R u96 Z1604 96),Z5787,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2280 112),Z6660,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u57 Z3117 57),Z7326,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z3184 u58 58),Z7403,(R u65 Z66 65)⟩,⟨Z774,Z5092,Z774,Z774⟩,⟨(R u96 Z1651 96),Z5833,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2318,Z6747,Z2318,Z2318⟩⟩,⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3656,Z7540,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1031,Z5231,Z1031,Z1031⟩,⟨Z1847,Z6046,Z1847,Z1847⟩,⟨(R u48 Z2466 48),Z6916,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z385,Z4676,Z7776,Z385⟩,⟨(R u96 Z1238 96),Z5376,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1996,Z6244,Z1996,Z1996⟩,⟨(R u113 Z2718 113),Z7081,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z593,Z4911,Z593,Z593⟩,⟨(R Z1490 u21 21),Z5698,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2167,Z6436,Z2167,Z2167⟩,⟨(R u122 Z2989 122),(R Z7222 u118 118),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u112 (R u96 Z3300 96) 112),Z7446,(R u65 Z130 65)⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5133,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5867,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2345,Z6787,Z2345,Z2345⟩⟩,⟨⟨Z291,Z3759,Z7590,Z291⟩,⟨(R u85 Z1088 85),Z5264,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨Z1870,Z6104,Z1870,Z1870⟩,⟨(R u112 Z2485 112),Z6951,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4763,Z7807,(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u89 Z1336 89),Z5414,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2020,Z6292,Z2020,Z2020⟩,⟨Z2796,Z7103,Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4946,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1532 32),Z5733,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2217,Z6566,Z2217,Z2217⟩,⟨(R u123 Z3043 123),Z7271,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩⟩,⟨⟨⟨Z177,Z3433,Z7468,Z177⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5157,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1770,Z5958,Z1770,Z1770⟩,⟨(R u112 Z2378 112),Z6812,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z3862,Z7612,(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u85 Z1127 85),Z5303,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1923,Z6146,Z1923,Z1923⟩,⟨(R u123 (R u113 Z2603 113) 123),(R Z6996 u118 118),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨(R Z508 u73 73),Z4804,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5508,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R u48 Z2047 48),Z6334,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2831,Z7151,Z2831,Z2831⟩⟩,⟨⟨Z679,Z5019,Z679,Z679⟩,⟨(R u32 Z1575 32),Z5763,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2248 48),(R Z6612 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7307,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩⟩,⟨⟨⟨Z193,Z3514,Z7497,Z193⟩,⟨Z992,Z5189,Z992,Z992⟩,⟨Z1817,Z6006,Z1817,Z1817⟩,⟨(R u48 Z2411 48),Z6862,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z351,Z3984,Z7744,Z351⟩,⟨(R u85 Z1189 85),Z5339,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1959,Z6198,Z1959,Z1959⟩,⟨Z2660,(R Z7027 u118 118),Z2660,Z2660⟩⟩,⟨⟨Z547,Z4861,Z547,Z547⟩,⟨(R u32 Z1432 32),Z5583,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u57 Z2089 57),Z6388,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2866,Z7195,Z2866,Z2866⟩⟩,⟨⟨Z736,Z5062,Z736,Z736⟩,⟨(R u96 Z1608 96),Z5795,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2287 112),(R Z6686 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3133,Z7356,Z3133,Z3133⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z3233 u59 59),Z7407,(R u65 Z70 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5100,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z5848,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2328,Z6758,Z2328,Z2328⟩⟩,⟨⟨Z276,Z3675,Z7546,Z276⟩,⟨Z1038,Z5237,Z1038,Z1038⟩,⟨Z1853,Z6064,Z1853,Z1853⟩,⟨(R u112 Z2473 112),Z6931,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z392,Z4733,(R Z7782 u118 118),Z392⟩,⟨(R u96 Z1245 96),Z5386,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2004,Z6260,Z2004,Z2004⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7087,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z613,Z4920,Z613,Z613⟩,⟨(R u89 Z1504 89),Z5704,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2171,Z6448,Z2171,Z2171⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7249,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩⟩,⟨⟨⟨Z159,Z3331,Z7452,Z159⟩,⟨Z923,Z5140,Z923,Z923⟩,⟨Z1751,Z5871,Z1751,Z1751⟩,⟨(R u48 Z2350 48),Z6793,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z295,Z3763,Z7596,Z295⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5272,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6112,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2509 113),Z6955,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z496,Z4773,Z7819,Z496⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5453,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨Z2024,Z6310,Z2024,Z2024⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7130,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z653,Z4957,Z653,Z653⟩,⟨(R u96 Z1546 96),Z5743,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u123 Z2225 123),Z6576,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u123 (R Z3047 u121 121) 123),(R Z7278 u118 118),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z181,Z3439,(R Z7474 u118 118),Z181⟩,⟨Z968,Z5161,Z968,Z968⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5966,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2388 112),Z6840,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z333,Z3874,(R Z7618 u118 118),Z333⟩,⟨(R Z1147 u118 118),Z5308,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1933,Z6156,Z1933,Z1933⟩,⟨(R u113 Z2613 113),Z7003,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z518,Z4818,Z518,Z518⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5543,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R u112 Z2061 112),Z6350,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2835,Z7157,Z2835,Z2835⟩⟩,⟨⟨Z693,Z5042,Z693,Z693⟩,⟨(R u32 Z1580 32),Z5774,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2259 48),Z6630,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u122 Z3092 122),Z7313,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3564,Z7524,(R u65 Z227 65)⟩,⟨Z1005,Z5198,Z1005,Z1005⟩,⟨Z1821,Z6014,Z1821,Z1821⟩,⟨(R u112 Z2431 112),Z6868,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z356,Z4156,Z7750,Z356⟩,⟨Z1199,Z5358,Z1199,Z1199⟩,⟨Z1972,Z6210,Z1972,Z1972⟩,⟨Z2669,Z7040,Z2669,Z2669⟩⟩,⟨⟨Z558,Z4871,Z558,Z558⟩,⟨(R u96 Z1446 96),Z5603,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2130 u121 121),Z6412,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2887 u118 118),Z7202,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z740,Z5066,Z740,Z740⟩,⟨(R u32 Z1632 32),Z5809,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2304,Z6715,Z2304,Z2304⟩,⟨Z3145,Z7364,Z3145,Z3145⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41179 ok41179)
