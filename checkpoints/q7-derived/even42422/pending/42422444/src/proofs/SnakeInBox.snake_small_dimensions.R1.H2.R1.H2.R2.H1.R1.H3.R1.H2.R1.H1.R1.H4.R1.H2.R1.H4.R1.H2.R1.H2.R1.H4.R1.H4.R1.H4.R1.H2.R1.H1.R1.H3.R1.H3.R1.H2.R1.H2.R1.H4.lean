import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s11104 : Store4 := (node (node (node (node (node (lf 2113540) (lf 5839167571) (lf 738671710534139924) (lf 2113540)) (node (lf 12819095703) (lf 1827037) (lf 8560036937906308562980) (lf 12819095703)) (node (lf 7583703087) (lf 3162371) (lf 127550328750148) (lf 7583703087)) (node (lf 12819325111) (lf 3391829) (lf 12819325111) (lf 12819325111))) (node (node (lf 13825851550) (lf 14497259668) (lf 81371645755412) (lf 13825851550)) (node (lf 12081004709) (lf 132507057627309) (lf 1071946878650302500) (lf 12081004709)) (node (lf 12685058213) (lf 3293463) (lf 130849266286662) (lf 12685058213)) (node (lf 1515697) (lf 3252619) (lf 1515697) (lf 1515697))) (node (node (lf 117658348617879) (lf 14564270233) (lf 1044917583901933590) (lf 117658348617879)) (node (lf 163830319906859) (lf 132507192107185) (lf 91267250307110) (lf 163830319906859)) (node (lf 12416639145) (lf 3227943) (lf 129750157590602) (lf 12416639145)) (node (lf 15638077641) (lf 119860995244116) (lf 15638077641) (lf 15638077641))) (node (node (lf 119857371906203) (lf 16980353243) (lf 84667898871834) (lf 119857371906203)) (node (lf 12684992677) (lf 8523833403) (lf 1044928579018309674) (lf 12684992677)) (node (lf 16845889723) (lf 3162439) (lf 16845889723) (lf 16845889723)) (node (lf 52232104534087) (lf 93467146076202) (lf 52232104534087) (lf 52232104534087)))) (node (node (node (lf 1376408) (lf 1744981) (lf 765693305211404308) (lf 1376408)) (node (lf 270361) (lf 1810649) (lf 765702104391434276) (lf 270361)) (node (lf 11879702697) (lf 3260675) (lf 127550328815684) (lf 11879702697)) (node (lf 12819292335) (lf 3375457) (lf 12819292335) (lf 12819292335))) (node (node (lf 1220629) (lf 47834326425623) (lf 738672810045767702) (lf 1220629)) (node (lf 100617059377319) (lf 1957999) (lf 1062939679798427684) (lf 100617059377319)) (node (lf 846777897163456660) (lf 3277083) (lf 130849266352198) (lf 846777897163456660)) (node (lf 1459208065542299652) (lf 3416479) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 10330573028833030774806) (lf 50033349713947) (lf 1044917583902031894) (lf 10330573028833030774806)) (node (lf 12483657899) (lf 958547) (lf 1044926379995054118) (lf 12483657899)) (node (lf 16711622837) (lf 3195179) (lf 127551134302290) (lf 16711622837)) (node (lf 181425459003467) (lf 81368424128532) (lf 181425459003467) (lf 181425459003467))) (node (node (lf 10537361557) (lf 16980353229) (lf 1071941381092163610) (lf 10537361557)) (node (lf 1433647) (lf 139654822838458) (lf 1125993373518938154) (lf 1433647)) (node (lf 16845856923) (lf 3342663) (lf 16845856923) (lf 16845856923)) (node (lf 16040845519) (lf 10805133380) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 13758734493) (lf 64327135158293) (lf 81368827068436) (lf 13758734493)) (node (lf 1319065) (lf 2105561) (lf 1125990074983940132) (lf 1319065)) (node (lf 12550856885) (lf 3350935) (lf 137447141425220) (lf 12550856885)) (node (lf 17114325167) (lf 3514795) (lf 17114325167) (lf 17114325167))) (node (node (lf 116560313417877) (lf 5973385289) (lf 765694407810039830) (lf 116560313417877)) (node (lf 57727112241189) (lf 139654084812974) (lf 765703200681836582) (lf 57727112241189)) (node (lf 12819292311) (lf 3178789) (lf 130849669234758) (lf 12819292311)) (node (lf 1468220762757857351) (lf 14630469648) (lf 1468220762757857351) (lf 1468220762757857351))) (node (node (lf 14564139161) (lf 138003542139035) (lf 747682206042079258) (lf 14564139161)) (node (lf 33538124898341) (lf 17047683286) (lf 1044928579018194986) (lf 33538124898341)) (node (lf 67623924883483) (lf 3457325) (lf 1126029657402867794) (lf 67623924883483)) (node (lf 51132458688581) (lf 81371645354004) (lf 51132458688581) (lf 51132458688581))) (node (node (lf 14832345243) (lf 6376054863) (lf 1062934182240288794) (lf 14832345243)) (node (lf 16040468655) (lf 17114816751) (lf 1125993373519216682) (lf 16040468655)) (node (lf 12685107357) (lf 3260747) (lf 12685107357) (lf 12685107357)) (node (lf 5436465225) (lf 7785185313) (lf 5436465225) (lf 5436465225)))) (node (node (node (lf 13892968607) (lf 51132995510293) (lf 81371645640724) (lf 13892968607)) (node (lf 1315079681179164676) (lf 1621361843598065704) (lf 90167738712100) (lf 1315079681179164676)) (node (lf 1482805) (lf 3490065) (lf 130849669234756) (lf 1482805)) (node (lf 1564857) (lf 3309935) (lf 1564857) (lf 1564857))) (node (node (lf 1252047979033067543) (lf 14564384969) (lf 1071939182068793366) (lf 1252047979033067543)) (node (lf 128105521160357) (lf 111225898279995991998988336) (lf 91264968589350) (lf 128105521160357)) (node (lf 1499287) (lf 3309861) (lf 130849266352202) (lf 1499287)) (node (lf 1646665) (lf 119858042454056) (lf 1646665) (lf 1646665))) (node (node (lf 1270064576834273307) (lf 137453719216282) (lf 84667898822682) (lf 1270064576834273307)) (node (lf 11611234469) (lf 16711884985) (lf 93463991861290) (lf 11611234469)) (node (lf 16845873339) (lf 3178821) (lf 1126029657402933356) (lf 16845873339)) (node (lf 15906611405) (lf 84671053053978) (lf 15906611405) (lf 15906611405))) (node (node (lf 10671579287) (lf 14967038111) (lf 747687702660694052) (lf 10671579287)) (node (lf 16040583343) (lf 1056881) (lf 129749620408388) (lf 16040583343)) (node (lf 16980091061) (lf 3457359) (lf 16980091061) (lf 16980091061)) (node (lf 14027448521) (lf 675621312663830548) (lf 14027448521) (lf 14027448521))))) (node (node (node (node (lf 2483200005) (lf 6107603027) (lf 9224110708565712601108) (lf 2483200005)) (node (lf 8191210140627843104918) (lf 1827033) (lf 9224119724561060380708) (lf 8191210140627843104918)) (node (lf 7583703085) (lf 3195139) (lf 129749620441156) (lf 7583703085)) (node (lf 12819325103) (lf 3424599) (lf 12819325103) (lf 12819325103))) (node (node (lf 1225023082331373585) (lf 14765695124) (lf 1125981278891032596) (lf 1225023082331373585)) (node (lf 161631296618535) (lf 139104127393965) (lf 90167738777636) (lf 161631296618535)) (node (lf 12685058197) (lf 3408153) (lf 7785234502) (lf 12685058197)) (node (lf 9445588753034933305504) (lf 3449251) (lf 9445588753034933305504) (lf 9445588753034933305504))) (node (node (lf 117659959230615) (lf 1794139) (lf 82471157284886) (lf 117659959230615)) (node (lf 163831125213227) (lf 132507192074417) (lf 91264968638502) (lf 163831125213227)) (node (lf 12416639129) (lf 3309863) (lf 130849669234762) (lf 12416639129)) (node (lf 15638143177) (lf 131955623329876) (lf 15638143177) (lf 15638143177))) (node (node (lf 119859250954395) (lf 14832853149) (lf 84670180573210) (lf 119859250954395)) (node (lf 15906218149) (lf 8255135803) (lf 1062942977796227114) (lf 15906218149)) (node (lf 138001528610971) (lf 3211591) (lf 138001528610971) (lf 138001528610971)) (node (lf 61028197556295) (lf 93466273333281) (lf 61028197556295) (lf 61028197556295)))) (node (node (node (lf 1638552) (lf 51132995625029) (lf 765693306016710676) (lf 1638552)) (node (lf 270353) (lf 1810641) (lf 90164920090660) (lf 270353)) (node (lf 16174686383) (lf 3293443) (lf 129749620506692) (lf 16174686383)) (node (lf 12819292319) (lf 3408225) (lf 12819292319) (lf 12819292319))) (node (node (lf 10182981059645284720644) (lf 12617996333166656897046) (lf 747680007018823702) (lf 10182981059645284720644)) (node (lf 12215189671) (lf 1648379043718479918) (lf 9224434976534976888868) (lf 12215189671)) (node (lf 1499191) (lf 3293467) (lf 7785300038) (lf 1499191)) (node (lf 1459212463588810756) (lf 3383707) (lf 1459212463588810756) (lf 1459212463588810756))) (node (node (lf 10330573028833030774804) (lf 67626072694811) (lf 738675005847797786) (lf 10330573028833030774804)) (node (lf 12483674283) (lf 1007699) (lf 1062940778772971558) (lf 12483674283)) (node (lf 12416524441) (lf 3244331) (lf 1126027458379579474) (lf 12416524441)) (node (lf 181425459019851) (lf 81368826781716) (lf 181425459019851) (lf 181425459019851))) (node (node (lf 103914386186389) (lf 14832738461) (lf 84670180638746) (lf 103914386186389)) (node (lf 61026049810471) (lf 139105067180221) (lf 1044928579823796266) (lf 61026049810471)) (node (lf 9224227824150619963546) (lf 3162443) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130856783577295) (lf 5503483937) (lf 130856783577295) (lf 130856783577295)))) (node (node (node (lf 1409180) (lf 64327403610181) (lf 81369363939348) (lf 1409180)) (node (lf 1351717) (lf 1712289) (lf 90165456977956) (lf 1351717)) (node (lf 1491124) (lf 3482023) (lf 127551134302276) (lf 1491124)) (node (lf 17114325151) (lf 3309929) (lf 17114325151) (lf 17114325151))) (node (node (lf 1237015) (lf 8120901717) (lf 82468338696214) (lf 1237015)) (node (lf 11879653541) (lf 131957436039342) (lf 765703200816054310) (lf 11879653541)) (node (lf 1564855) (lf 3195173) (lf 137447141703750) (lf 1564855)) (node (lf 179225630408775) (lf 16107044880) (lf 179225630408775) (lf 179225630408775))) (node (node (lf 7969822190145161576596) (lf 138003676356763) (lf 747682208323780634) (lf 7969822190145161576596)) (node (lf 59926403964965) (lf 17047683254) (lf 1071950177185071146) (lf 59926403964965)) (node (lf 11585104751533025091610) (lf 3359035) (lf 130849669234770) (lf 11585104751533025091610)) (node (lf 59928551710789) (lf 82468875280406) (lf 59928551710789) (lf 59928551710789))) (node (node (lf 8117414157133615939732) (lf 8523603999) (lf 1071941381495046170) (lf 8117414157133615939732)) (node (lf 12819226795) (lf 17114816703) (lf 4966629444) (lf 12819226795)) (node (lf 16980091067) (lf 3293515) (lf 16980091067) (lf 16980091067)) (node (lf 5436448841) (lf 7785300001) (lf 5436448841) (lf 5436448841)))) (node (node (node (lf 1425566) (lf 64327135043605) (lf 81368827084820) (lf 1425566)) (node (lf 1315079681447600132) (lf 136355549880520) (lf 1125990074983989284) (lf 1315079681447600132)) (node (lf 64325524299813) (lf 3178773) (lf 137447141703748) (lf 64325524299813)) (node (lf 1564849) (lf 3457393) (lf 1564849) (lf 1564849))) (node (node (lf 1252047979033116695) (lf 16711885015) (lf 82471157268502) (lf 1252047979033116695)) (node (lf 15637749925) (lf 111225898279995991730552880) (lf 91267250290726) (lf 15637749925)) (node (lf 3825639465) (lf 3326245) (lf 7785300042) (lf 3825639465)) (node (lf 44535120453701) (lf 109963645616186) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 1270064576834289691) (lf 137453853434010) (lf 84670180524058) (lf 1270064576834289691)) (node (lf 15906218155) (lf 1153058409375531192) (lf 93466273562666) (lf 15906218155)) (node (lf 138001394393243) (lf 3195205) (lf 1126030756914561134) (lf 138001394393243)) (node (lf 129757137731789) (lf 765702107411333156) (lf 129757137731789) (lf 129757137731789))) (node (node (lf 122606218076311) (lf 14966972575) (lf 747687702794911780) (lf 122606218076311)) (node (lf 8781505959783715651750) (lf 2105599) (lf 130849266253892) (lf 8781505959783715651750)) (node (lf 12684992669) (lf 3277139) (lf 12684992669) (lf 12684992669)) (node (lf 16174948559) (lf 6125057704176870785044) (lf 16174948559) (lf 16174948559))))) (node (node (node (node (lf 4630683653) (lf 6107619411) (lf 747678906567671828) (lf 4630683653)) (node (lf 270367) (lf 1827025) (lf 765702101304426532) (lf 270367)) (node (lf 7583703057) (lf 3219847) (lf 130849266286660) (lf 7583703057)) (node (lf 12819325087) (lf 3359067) (lf 12819325087) (lf 12819325087))) (node (node (lf 1225023082331373585) (lf 1761367) (lf 1125981278891311124) (lf 1225023082331373585)) (node (lf 161631833489447) (lf 138554573168812) (lf 1125990074984054820) (lf 161631833489447)) (node (lf 12148056213) (lf 3424537) (lf 127550328815686) (lf 12148056213)) (node (lf 46734412161093) (lf 3187075) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 117659959279767) (lf 67626341195851) (lf 82468875616278) (lf 117659959279767)) (node (lf 163831125229611) (lf 132507057856689) (lf 1044926379994988582) (lf 163831125229611)) (node (lf 12416622761) (lf 3326247) (lf 137447141703754) (lf 12416622761)) (node (lf 127557846040777) (lf 131956025983066) (lf 127557846040777) (lf 127557846040777))) (node (node (lf 119859250970779) (lf 14832804045) (lf 1044919782925287450) (lf 119859250970779)) (node (lf 15906349229) (lf 139654890217658) (lf 1071950177185185834) (lf 15906349229)) (node (lf 12550758555) (lf 3227975) (lf 12550758555) (lf 12550758555)) (node (lf 12322920488879407095882) (lf 93467146354730) (lf 12322920488879407095882) (lf 12322920488879407095882)))) (node (node (node (lf 1638568) (lf 64327135158341) (lf 765693308298412052) (lf 1638568)) (node (lf 1319071) (lf 1810593) (lf 90165456961572) (lf 1319071)) (node (lf 11879686313) (lf 3318163) (lf 130849266352196) (lf 11879686313)) (node (lf 17114325175) (lf 3440993) (lf 17114325175) (lf 17114325175))) (node (node (lf 99516339658901) (lf 122060287959190) (lf 747680009300525078) (lf 99516339658901)) (node (lf 12215238823) (lf 1648386740299874350) (lf 1071946879053185060) (lf 12215238823)) (node (lf 12416639127) (lf 3326235) (lf 137447141425222) (lf 12416639127)) (node (lf 1459212463857246212) (lf 13422362640) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 10268893333) (lf 67626072629275) (lf 738675006787321882) (lf 10268893333)) (node (lf 1417261) (lf 8121131061) (lf 1071947978161930278) (lf 1417261)) (node (lf 16711622825) (lf 3309867) (lf 1071986461069115474) (lf 16711622825)) (node (lf 1679437) (lf 81372518105108) (lf 1679437) (lf 1679437))) (node (node (lf 121506572230805) (lf 6376087639) (lf 1125984577425915930) (lf 121506572230805)) (node (lf 11879702699) (lf 1153060609606779068) (lf 1062942978333311018) (lf 11879702699)) (node (lf 12685107381) (lf 3195211) (lf 12685107381) (lf 12685107381)) (node (lf 1712209) (lf 127552006717508) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1671324) (lf 48933972254741) (lf 1044916484390289428) (lf 1671324)) (node (lf 1315079681447624741) (lf 9445732885817342951584) (lf 90167738679332) (lf 1315079681447624741)) (node (lf 1523892) (lf 3440913) (lf 1071986461069115460) (lf 1523892)) (node (lf 1056825) (lf 3211631) (lf 1056825) (lf 1056825))) (node (node (lf 1252030385236410391) (lf 5973385241) (lf 82468875567126) (lf 1252030385236410391)) (node (lf 128104984289445) (lf 139654017433774) (lf 8560054953404329705510) (lf 128104984289445)) (node (lf 12282290327) (lf 3227941) (lf 127550328815690) (lf 12282290327)) (node (lf 179226167279687) (lf 119856968712216) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 1269787) (lf 137453853442267) (lf 765696604551594010) (lf 1269787)) (node (lf 11068532865974057410602) (lf 16644751542) (lf 93466273546282) (lf 11068532865974057410602)) (node (lf 12685107371) (lf 3350935) (lf 1126030756914511954) (lf 12685107371)) (node (lf 12249124504285802504260) (lf 82472029798422) (lf 12249124504285802504260) (lf 12249124504285802504260))) (node (node (lf 1302559) (lf 14967070927) (lf 1125984577426194458) (lf 1302559)) (node (lf 131404458746027) (lf 140204578824383) (lf 5503500356) (lf 131404458746027)) (node (lf 12685058221) (lf 3342667) (lf 12685058221) (lf 12685058221)) (node (lf 7583965201) (lf 8657993810) (lf 7583965201) (lf 7583965201)))) (node (node (node (lf 1687710) (lf 102762974726248130400632852) (lf 81369363955732) (lf 1687710)) (node (lf 11544101029) (lf 131957033337000) (lf 1044925280483426340) (lf 11544101029)) (node (lf 12416622757) (lf 3277077) (lf 5503533126) (lf 12416622757)) (node (lf 1548473) (lf 3482023) (lf 1548473) (lf 1548473))) (node (node (lf 100615985504407) (lf 14564368585) (lf 82468338712598) (lf 100615985504407)) (node (lf 15637815465) (lf 132507192107241) (lf 91264431734822) (lf 15637815465)) (node (lf 8120639513) (lf 3162407) (lf 137447141425226) (lf 8120639513)) (node (lf 48933166964805) (lf 131954818023496) (lf 48933166964805) (lf 48933166964805))) (node (node (lf 102815008792731) (lf 6241820749) (lf 84667898839066) (lf 102815008792731)) (node (lf 11879686309) (lf 2056315) (lf 93463991894058) (lf 11879686309)) (node (lf 12819325099) (lf 3293509) (lf 12819325099) (lf 12819325099)) (node (lf 1695823) (lf 90170758610980) (lf 1695823) (lf 1695823))) (node (node (lf 12819095707) (lf 17114587295) (lf 747687703063347236) (lf 12819095707)) (node (lf 1450033) (lf 2105597) (lf 7785201732) (lf 1450033)) (node (lf 4228341807) (lf 3293523) (lf 4228341807) (lf 4228341807)) (node (lf 14027432137) (lf 738671707312914452) (lf 14027432137) (lf 14027432137))))) (node (node (node (node (lf 4630814725) (lf 1522266157846528083) (lf 765693305077186580) (lf 4630814725)) (node (lf 270365) (lf 2105567) (lf 765702102109732900) (lf 270365)) (node (lf 11879702701) (lf 3227907) (lf 7785234500) (lf 11879702701)) (node (lf 17114325179) (lf 3318163) (lf 17114325179) (lf 17114325179))) (node (node (lf 1225023082331373585) (lf 48934106587207) (lf 738672806824542230) (lf 1225023082331373585)) (node (lf 161631833538599) (lf 131957301805228) (lf 1044925281288912932) (lf 161631833538599)) (node (lf 103915996881045) (lf 3244315) (lf 129749620506694) (lf 103915996881045)) (node (lf 42336097181701) (lf 3219847) (lf 42336097181701) (lf 42336097181701))) (node (node (lf 1253401) (lf 67626072694859) (lf 1044917583901966358) (lf 1253401)) (node (lf 11678351531) (lf 1007733) (lf 91267250339878) (lf 11678351531)) (node (lf 12416622745) (lf 3162411) (lf 1071984262045827154) (lf 12416622745)) (node (lf 181424653697099) (lf 136354072559706) (lf 181424653697099) (lf 181424653697099))) (node (node (lf 1286173) (lf 14832803997) (lf 1062934181703204890) (lf 1286173)) (node (lf 8707709976289488486564) (lf 138555311210682) (lf 93466273660970) (lf 8707709976289488486564)) (node (lf 16845856939) (lf 3293511) (lf 16845856939) (lf 16845856939)) (node (lf 16040730831) (lf 10805100612) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 13423149208) (lf 46734814781461) (lf 81368558632980) (lf 13423149208)) (node (lf 1319069) (lf 1777873) (lf 90167738662948) (lf 1319069)) (node (lf 16174686377) (lf 3326211) (lf 7785300036) (lf 16174686377)) (node (lf 12819226783) (lf 3473761) (lf 12819226783) (lf 12819226783))) (node (node (lf 116560313385109) (lf 5973401685) (lf 765694404588814358) (lf 116560313385109)) (node (lf 1384489) (lf 139654084813006) (lf 1125990074984333348) (lf 1384489)) (node (lf 1515703) (lf 3473695) (lf 129750157590598) (lf 1515703)) (node (lf 47834058006599) (lf 14227767312) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 14563877013) (lf 104576584825608357357961242) (lf 738675009069023258) (lf 14563877013)) (node (lf 26941055131685) (lf 7852433461) (lf 93463991844906) (lf 26941055131685)) (node (lf 1531963) (lf 3326251) (lf 129750157590610) (lf 1531963)) (node (lf 44535388921925) (lf 81369363652628) (lf 44535388921925) (lf 44535388921925))) (node (node (lf 12684861595) (lf 6376087631) (lf 1044919783730774042) (lf 12684861595)) (node (lf 131403519221931) (lf 1153060608667254972) (lf 1071950177588068394) (lf 131403519221931)) (node (lf 12685107373) (lf 3244363) (lf 12685107373) (lf 12685107373)) (node (lf 5436465229) (lf 130850541649988) (lf 5436465229) (lf 5436465229)))) (node (node (node (lf 1671340) (lf 64327672045637) (lf 1071938082557165588) (lf 1671340)) (node (lf 1315075283132653572) (lf 1908841) (lf 90165457010724) (lf 1315075283132653572)) (node (lf 1523894) (lf 3457297) (lf 129750157590596) (lf 1523894)) (node (lf 96718788214909369626001440) (lf 3285391) (lf 96718788214909369626001440) (lf 96718788214909369626001440))) (node (node (lf 1252047977422454807) (lf 8120901657) (lf 1044917583901917206) (lf 1252047977422454807)) (node (lf 12416524453) (lf 1974385) (lf 91264431718438) (lf 12416524453)) (node (lf 1499303) (lf 3260709) (lf 129749620506698) (lf 1499303)) (node (lf 179226167328839) (lf 109961766567966) (lf 179226167328839) (lf 179226167328839))) (node (node (lf 1270064574955225115) (lf 122060556427418) (lf 765696606833295386) (lf 1270064574955225115)) (node (lf 11879686315) (lf 17047404726) (lf 93463454990378) (lf 11879686315)) (node (lf 12685107355) (lf 3375425) (lf 137447141703762) (lf 12685107355)) (node (lf 15906513101) (lf 84667898535962) (lf 15906513101) (lf 15906513101))) (node (node (lf 10551960982613844549658) (lf 14967038159) (lf 6272640672762163413028) (lf 10551960982613844549658)) (node (lf 16040452267) (lf 17114718399) (lf 127550328717380) (lf 16040452267)) (node (lf 12685058205) (lf 3457357) (lf 12685058205) (lf 12685058205)) (node (lf 14027448525) (lf 675621312529612820) (lf 14027448525) (lf 14027448525)))) (node (node (node (lf 1687726) (lf 102762974726248130400518164) (lf 1044916484390338580) (lf 1687726)) (node (lf 12080971941) (lf 1941613) (lf 1062939679261343780) (lf 12080971941)) (node (lf 12416622741) (lf 3211543) (lf 127550328750150) (lf 12416622741)) (node (lf 1548465) (lf 3506545) (lf 1548465) (lf 1548465))) (node (node (lf 100066162573463) (lf 16711885001) (lf 82468875583510) (lf 100066162573463)) (node (lf 15637881001) (lf 132507192107217) (lf 91264968605734) (lf 15637881001)) (node (lf 12416639157) (lf 3211559) (lf 127551134302282) (lf 12416639157)) (node (lf 57729259987013) (lf 139651399532616) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 102265185861787) (lf 14832853197) (lf 84670180540442) (lf 102265185861787)) (node (lf 15906250925) (lf 8523833435) (lf 93466273595434) (lf 15906250925)) (node (lf 12819325083) (lf 3342661) (lf 12819325083) (lf 12819325083)) (node (lf 44535523139655) (lf 93463991631905) (lf 44535523139655) (lf 44535523139655))) (node (node (lf 14966579355) (lf 106390194915959185433296928) (lf 747687703600218148) (lf 14966579355)) (node (lf 3288719401) (lf 2105593) (lf 5503533124) (lf 3288719401)) (node (lf 4228341791) (lf 3342675) (lf 4228341791) (lf 4228341791)) (node (lf 50033618231379) (lf 738671708252438548) (lf 50033618231379) (lf 50033618231379))))))
set_option maxRecDepth 524288 in
private def p11104 : Prog := (q (q (ReplayFast.packedGroup 6 0x32145c22906ad0a06140828b03d5184602980088c1f14b4163852a8c1b0b1c210460b858e154a0dbc229036d13f616484fc8613092418482068c1308a40da405380a60904006428985020a2411640738026005c135807283b3076414a460782aa05d4064408f811e004a302c06700b1180e09c837a8b87062414341ad85e2170a072c35f0359037e07280df0345180612481c88bff04dc08945d781d6175a2ddc1670b7517f60df81b48bf7059c08a45f98b1a02922c3c2490b0d088e0b281148443088c144822086b70d6c0d545f7816206fc2d245f3839a06e42bb43fd81ae03bc063425b820a096a0a5c14b00a50e060df85d8857305542f9425b83ea009418c82b884b3096c1408258864704e4089421f81c60272025c04b043e0e04191430f857a0ac215cc10505710236046801a85ff0bc4174422b85fe0c3c11542db85b61004107848e82f7098c0bd42db841a08441fe414982920b6a2fac0f701950d1e1a380c28be703cc07681a28be3045409f81168bdf058419bc133022d0c0618083368bdb0a4c14681db0bd7023c00a45e985e20aba19dc08d00390c56003833a8577051409f80aa8507044c0b68116846f042400f413d820a07d415d4049827a08dc024831500490386144828b0389037614282830389036606e80e1034502de06c80c9018e027405080b702da060c08481a2816f02dc04e45e7816e027a196c32d06e9179616982d704760b6a2f1c10d02de068a134c21b0355065e15282a702f209a40cb42d185e20b422f0c1d3038d177e00b801502f705ec03945dd857a0acc0c882ae85670af415945c7857a0a9a143c2870b8d056e143815a87230a1c1c84345850e0d1213ac28704e90d4e143835282e30a1c0b84295850e0a520d1c2870345169600385a50355176e06982f88bb3001c0d4432f841a06aa189c313065d175e05880a28b57001c2d545d58256046408943118622071a19dc33b0351174e05880a48b0316041a645d183c60c122e7c34b01890d8e1b181b28b9b06e414e45cb83c6071a2e4c12502290e5e06683968b8f05d408381a28b870ba417282610b851716090815886b300041ac856c870b0d24061424f870a093a1c6c005073a0e32188c31106e9170e0bc82ec8b330e740d64405800610122bbc39d035115d6037805e86ab05a41aa43a38aee071a188c311018106c60f181b086a30d4413f400f809a003a1cec35900010e5e057809c871f0134004416380f2006a0acc1590229056e0ad816303450e360e9820f0ae9025e057809685f30c1c000834b0662030c04d814f05f10e1e0268128870703a4060437983ba071a1bbc16902290d5e177856b03690d56034806285f3046408a410185f204020eac25d03a90d4e0a285988097022402540498112012215cc2f905710bf61aa82fc865b0d54196432b870e0caa190c38706410d461ce837886530e741bb431d873a0d42187c3a307050c0e1cb832886030e5c18e427f871e09fa17fc38d04fd0006180800085fb0c3c00042ef8606000203bc08500ed00960458024804f022c0134073811e01ca041c08d0105014e048805285db0bf417742db85fe0b6a0cbc2fd05d9054e0cb815306a60d5a2e0c079003916fe03c80648b7b059406545bb81b603222dcc57b039515a6058809485f7001c0d542918256044a143c2ff05f60a4414382d30ad20b422d6c0070b5916de00381ac86b7158c1ad45b584520e9e0db836380020d8c1d38302872b0e9c1ca45b38b16029a2d8c225036d16be0df81a88b27164c061439986e60e621cfc131022e061401f439183fa097c14a42bb85f20aea080c10105710d1611c827703f20a520eac1a503e60752192c345014904d609a811286330e7c1c88318804f0414013431782a2030a18ac32507460c52011c27f00460e3c189c313062d010e02680428b5b06b42d2c5a5013116ae0d485a5012d0e6e189839a8b5302ec04e436183560d641b0402783ea009a19dc35f0676026a2d3c34f0149169619c835d870e0d722d1c165022d0dee0b48116861300041bd8397061115be0b4805e868b0d142b781b48b4301a4094438b871609fa2cfc27f0716087a13ac08f04c609d20b8c08f02e206040d1427584ea0a522cec189022d126e07080a087530504089438b87160e061d48380863f0e9c18f43a1894a092424d432787420c9a2cdc121014116660ba810d0345165e164840c8aff071c2bf80c2860b06cc1b1830506da071a1d5c2f105ad0d4e1d583528b2b059c065438981c602821c2c27f070a0eac1c445938afe07221b3c38706cd16162c281ca8b230c340624307860e00021a7c33106790c46188834e861b0d34185c001061a0c2a2c7c1cb0afe03122c6c3110689162e1a281b70adf0c441b4436f87420dba19dc31106750d1e04d8331068d0e96000856f01350c6e1d2831a86fb0e1c1be458981d60302198c3a50661161e0e4858580020dbc1d083068b07001c04b458186e6072a2bbc577035115fe1a68373870e0dca19fc305067e15ce2b981168afb078c0e581b70af715ac1b64579839206b42bbc36b06b30e941ac4575800a06b22b9c12b014d15c604c80010adf0cc41d283008adb074c0d6456b874e0d8a1a5c3a1069515a609c822c8acf011c00545658692158e1d3833e8ac3078c0db455f81d603122aec0eb014d) (q (ReplayFast.packedGroup 6 0x63416281788137074c04d835d06e60f7c2ec85e10392084c10b81f104de093a155c395055507ce07581e303e60b8417182ad0732072a0f9c1e301d60f9c0f980c488eb0334231c5cd0c52171a230c11902b1116e0e9800705fa080a1a3c113022e04641a3445383721732221c46308c110ae0a7833e86b702f40044265814a06fc1ad414b8296002a09bc265022901fe03f801c826b162c05240ab826e02ac09a41938306064c0b544198c0a00c2101c37506be0724101856c881b172c2bd856088170b2416584f0880b0b2423a40f38832104a076c443041a10fa064c0ed01e60a1c1f580c8807b00f400d40d381a6025216fc0b105be174a19ac5cf06690246048809481cb074410b80e4837b084c0de81aa87e701d404243f1800e0f7600082ef0662158c1ee809887b7029c09583db022d0f762ea80a4879f0b2c2ac409182320242173c32302720b9a09ec18302790cb60a283ea8473051c143422d847208b2047c2b3011e171a195c19b0c3d0c460098015019a0c4218bc15d0c6a068a173c2f105a70eac0a4c14905a505e608b82e7022a05e409f81a2823f048c0d1811f025a044a144c2c9095909e6164845284ef153c1638550847f0b2425d423d8592141a11dc5d70aca15520c2c14f04860bfa0bec1850035054e164851282770b2428c411b8592135207fc10700e5028605081148187057c31640c183f20f3a056c23d0159026e00380d306720d342c1809b0186030409d80ff023605f40a9423585ae0b4c144823504f208ec14a41e784ee07aa0c3c01d03d2061a0c9c19f01f5061e0f3829480bf060c143401186a6061c0c9801100bd071611f81c4819717fc09b80aa811b04fc0888607011a032a0b3c16707ba17ea0b2c1650b7a0a6c064406b80d6055c02f40ef862e054407741d983b210aa194c61b080a11e216fc5d5067502a60848189015203ea142c069002507ce1a4839505be0ab20bfc1f304ba05fa0eac25d046209fc19481d484d311e424081bf08f50846108832b09cd08d6142828f045905ee0df8268824b04942e4415981620ac2091c12302b1049609280a18142044a05ac01502f6005a025c2350095021e0fc801c810b013401f4057810e021402b408982ee056201bc089010a08a4177831f006d02760d180d9016a027218cc3190a360b2c2874319858e0b2428843138592150a15dc2c908b5056e16484da80ef01e403b81a302b615d203bc0f100350096012831300ed02860c080a1013e05041c84269800a09a2158c5a701310a76058833a853704542f8828684470dec1ee82228107064c041427d85e20ac2132c181022506360b082e9031a045a0b9c32d00b104f60b981a2804f04f418c8026829b0a7414d8109029a068a0bfc231034a167a03bc17f00ed020e13e8082815b09940fe8294815702b405582bb022e0fae0b6818303450fa615e82ae87cf078c075858e87c708fc0fc829485b70b6c24684a304360ffa1efc0070ad9084620584cf0422101a195c40d09a903be1a6832b00b1010603c8040811b023407743dd811a170a0ebc08d03ad02de04680b681bf023406f42b9811a0ae206cc08d01b10e4604685e2850f0234143415b811a056a1bcc08d07210d16046834486a702341a94295811a0a520d1c08d03450cfe09c8116811f07341bc408d811a023a186c30d01d60bbc0a7833e87b7053c2c84347829e0d1a0b3c167022d0f4600282fc8677001c04c4311839a164a046c08d0bd50a4e2c080c081230e84061408d811a07341f48091001606e41f3830503ba0cea046c08d01c617b2146c20f0b31023604681cd07b9023619d81cd05260a340ed80e301b603340ee808d01d20c441ed80cd07a10f7606683dd07a302442d540ab815604240564149847605221e7c23903890f26084800880af092402b439b87360fac1e7821b07e50e6e1cd83c904220fc21cdc20d041e0f42059c0b301390c761ef810385920f8a080c007037e0d8a06ac103063a0e6c06a80eb0201170e09f86150b86165231ac12f023e044a2a2c113022a05040b843a1829e045207ac2c90a8903be07a80ee84970e84126824b092d18ce09781128c6304e416b462f82720112316c05f0316045a30fc01b0c3e007a205c20d08151876200861c81df03bc0d14629837218a2155c2ab056f15ac2b181b3056e028a304c28b034a161a275c2c909d50d860df83610c1100d60428089006916e612481e30b71183612481ca8b9b0af414e42b7815e1732155c2b70555182e0e682a689bf0b2426f455581d618b229ec2cb059210921cbc0eb01820e5c05144238c1a108a29dc60b0aa913a627482c709cd10b629e82c70a750c36186855e83b30b2421641d783ae0762316c0d3018118ae06686228817086c2054629839a1762238c2c908e1115e164845688330b2420c46278932125a30cc1d30c311896002821b0b3114fe164853e88c70b2423145b98b7206da311c1cd002d145e16485168c1306fc304438b803e03dc250421d843a0fd41f9838a8c430dd42e5461f84f6020a2d8c1dd0b611036107820d0819187620c8003091d186e003800507f510060038005080118660df80050aed185e16384228b57002c00481b9015e16aa24ac2c90929113e164844e89330b2424c461582ce032221dc2c90875184e164842889130b24244414b8296) (ReplayFast.packedGroup 6 0x110430f80b1021200341dc80e101ba095a079c635024617bc0d18139009a010c0058009018208da052c40907f2180c1fc8139011203341a3407780ae135c28f843d00ee02c409c80eb013101de21e82e70a41015e02b822300ae040c03b813100ad01de00180070826103c1bd807701e604ac1fb80af014a08a41a18325064206e42b3803882ff037c009415b844a04ac0ad417980d200520adc1e301d616ca0a6c00b001a011c057802b06020cea09dc3a50c561662098c37706aa01a416e825104a6030c0098015052a0d4c09d407786f60ddc09f8079026201dc07980a90035040e02b837b02560ddc08c810306aa01a416e82b104a2094c00a80af052a04ee0fe800c8207040c02b40f386f60ddc09f816901e5040e1bd812b06ee04fc08c8169056202bc079c00d0c22070c0e080790b7e170413a856e81470dec1bb813f026201da02bc1670146015c0018007082613fc26784f506b6048c31a85ef026e068c30f850d020e188c072c3d90b95028e0b380570146040c07284cf0616176c109850b030a1432072c0570146040c17e80e501e604ec17c80cd02b6022209dc35f09c60f7c0ad821081e70c2c07985db04261532079c4e309ca074c0bc40e586160d0c07980e505f2033400b8089039a048c1ad85ef0c6a15dc30f81a30372042c0a640e585fa0d7c1b482ef063a0f8427384e5037a078c0bc85610b0a039415581cf04da090c074822b031a00cc30f410389fe137418585db0686084c29b853901e70af405f8119022604ac0f880a6817f0bf41af83a5070615c2051c0a300ae13d2051c16701e6015c05140898026022403940a382060bf41af837509b2176c17c8527019a0af40478463054a03e407880bf0145040e185834309b20b7c29440f38a3a015e081805707ae03cc003800105fe0e5409d815b86b604de09186350bde187c07881a281e7000c00380f280af040c000815b026e069402b817f0492048c2c281dd0c6a17bc1d5417f8616176c1a182df0a29015e000810302b604dc0d281ff0002040c0ad8137034a0924014830b060e16142c38343064e0b7c02b839903c20d6c1f78439051608a4164817f061106960d781a502460af4279835b08660a2c2da81b903ba0acc2ee814c826f000409b815903de07fc2ed82c90a5d07fe124830b0b0a161c1a681dd039a082a0f7c001026e07bc0acc24902b107be185834305920b7c2984137826e0bf41f8830b0bb60d7c057821306260c3c183832708c6173406681b9074a0d5c0d58119074207fa09bc1370bb60c3a09bc123061a148415e82fd06be0cbc0dc85cd015e15c408c8137029a09f20adc0010206056c0f782030bb6145c2c381cd049216140ee830b069a0e5409d820b8566093c2e34203820607bc000815b0406176c27c42038492161410181dd057a17a2101c30b06860b7c27d41ef82b608f20d7c5db0a05069618582130a09056e081800103ca0694185821307e202bc0ad41a5812e106a0acc1af0b0e06940ac40b58bbe02d400a82670781079617c862b0b0d056e04b82fd06be0f341e5800d03720d8c1ab8577035609c40f781e5044e082c1a84097841e0f44185859906be0ce40e682fb012e005a081c10302ce0b4a08dc167080d040e000837f0236106401481670206056c1f9842f051608a42da82c9061207840ef83e50b0e08c41ed415b82ce09240ad81af05fa0fc41068375040602bc1ee843109de13b4229828a87e7059c0ad437f8002046c20c8249060e0c9c19f8139029e0fcc02d411b880a1064000837f02ce046a1bfc1670492083c0ad81af85fa16141bf835f040e06bc17d441982ce137a202c1670b2d0fa61118003000e0a1420341ad82d206b41bb43dd83c6183219ac0030575026608981170232053c19a809887570eac0d1439583c60e5410943db84ba167a1ecc37304250bfe003823c85db0bc417f826185ca098417643d7800e13f21d5c2c30bd10e661648530872b0dcc306429181620ce41a1829101310e0e05784748403080417d436d857613821adc04d073e0d6c08f432f865e148a187c2c90a810bae05883f0801f02f40074265816209942ea85f685c3084c24342df81d60f6a16ec1c3009e002a104c0070619025e0dc80cd012e00320ffc20903fe1062169c0070235084e1a6834301d6084c2af42cf8256118215dc0b107b90ade07b80c68523046414885d2840b078c1d382050b090ab60e6830484f30af4152420383a6080a137c1cd0b59093e06683828003032c00040a385d6068a000c0a3000209e2051c00108a1026e2b1856b05e20294051812b01d20eac2d882b48003026c000821785961012109c14f0ae5026e000809a82f30bf4310409b88da0b1c23540018136000415d415984020d5a000c1590136113c164800708de0bbc000856306620b7a0acc09b089e110c0ac845b08e105660b3844308ae0b2422f818502f211ca04dc44301361164226845d08ca071c23482f108ca11ac0ac812b05a6044a0acc0b1000e0994167815882930c8c09c81490c6107c6074827c838f078c080409b85ba110c22c844d07ae0f64235845d038e119c04d81f0838f071c0f8c16708a9071e0c2817908d1061617882bd07d20c3c0ee80e9056e0d241b680c5030a072a0bcc0eb03c60aac1a4836d018a16240e381cb029e03340e68243054e))) (q (ReplayFast.packedGroup 6 0x7cc2a985490c32153c053838881730c6410d8005017202ec10f82c706b2154205cc005058e14b42a5839d02f5027e08e80b9013d029e090811d014e02aa05fc0bf08420b2c21240bf8592185a05ac15f066d02ae0d180d90165029e09982f70bc90296093849a8137038c04d838881470544126859281370af40cb409985ea0984174409781f2020400d4095885a0b2c07a40478596011a049c40b09d102462a482c70a95022e16483ce811300141464087819611fa03cc007027501de00380be8047022c0114075859212a2035c1910bc901960e683a280b7003c2424047859214ca020c623039100fe24a849280570fec1078478801f003c0b38056801f01940078487091a125c065847f061a00141ff863503e6129401081230bde068c07281cd03a6127c06f82c5054d003e0078489005612640f180cb0c2608a416581b70b6a10342be8369000a16e40e682430b1a000401f837b06aa04ac2ae83fa807f05e4048402b884e08a424582cb0afa1584248824906d2112c2c6837b025615740658478801f003c243848d015611fc24b81e3042603941b381b3034e0c32007c4890c4e02ac007800107ba09241b58371064604e419f831b060604640a7839500b611e403a8085007e0fec1948047041e00aa007c627015601dc02681e300f20224043804100d602141b28225073e04b40d881a30372003c1344077815601dc30182cb0123100c00282048113013403c804102b60212043c34b06de072c12185bf029e05a406280eb08fe091c241407788f21234301833f0922053c12383e680db057c2ce40658512128202bc05705920b2c2574057894a0b1c251403180da00c2010c02100061272027c25f04c60052025c3ff000a1612024c343069a0e5a01dc155062d00e6084832a806f067c07f403582120cb2001c093000500ce2d18165031216f2010c003092612340df80210942078c0d983670ba2074c24f85bb05c100860018493091a008400283ff010e048c178813702d205e414282ed05460b92013c1a301e20b0413e40218006124c24681bf052e0bbc1b1857706ae026c0ee81d3044a02bc2f4849f05a20afc0e2800c800700d40138021006e001c001841300ae1424019837706f60a1408c812b019a15a41a785d2806700dc01080070006104c0918167099e13fc02b8509006604dc2f786350a1a187c0d1823b01ca042c083860b0a1500de02b8021006e0aec01c8033061a0be42a380cd050a04da01cc03705f20334009808900de0ddc0b485f1025100de0b3802100ae0db2013c02700420aec00384f4806b00d40108057006e1114224843507aa0f4c0244037806a008401b80390076012c15d8003010e104a025c03905d600ea024c00704ca06fc148836706ba17f40d98381045e07840ef81d1045500ee01080570a8e028c284800702ce13840438089019a0be201cc039007603ac2eb8341069610ac062403b8072071c0b38021099d00e6010805702ce13841048508806f008402b853505d613fa01ac035004210fc294802100ae00dc026839f0012047c078810f04f900de2928335083900d60138021006a03ac058843f09ea001c09c8098806b00840b384d8804f015c292802182ce009c01080b1006e0aec0038003009208a4027837706f605a408c812b0ba604d41928343067a07840ef832106e60df41988039007600d404a8075019a01941f4824301a60724103825d059207540ca804a809f009c01b80490452008415d8003000e00cc00082490afa013c16480b1006601dc09b851880ef022420b80cd01360ccc1a48090809f000c003811b026e134a024c02107ae0aea01bc02705fe0aec010c0570042001c0a9402180ee08a40278057006e00041bd812b06160bbc1d38343063e0774053803b01d201d401040378452012417e830905160e9c01b84d107da0dd40f081df0bb607543004077809e00cc02b809700ee00041bb81690be204642b883a5015e03341428610812f001c27b407783ca13aa027c0570a7d009e0b380268093001c0ac402780ee025c01382bb0092001c21d40498c06000403b8097004e03b402782bb000602c402b8049072a021c20b8089067e026c066814f0709021e026800b073e00240dc811f021a08dc00b81dd05590126001811b009a002c1cf800901ba038408f810f04ae03f411b83b507620f141f181f500920f1a027c00702b20292013c057009e001c00184d1086e105430180ed009a0004005839f00120e5406e80e1023e043c12b83b1004e0f12027c057010e10dc0ac800106ee0dec0b485f1023204ac15880af0c220034004817906aa03740278378810f015c04384d10c060794000408782b200041bb837b02d201e408c812b0b7e0ac412980af014600342e0808703d502960008377059e0dea04bc077012e02942198007037e0a441b3835d040206d2052c0b100ae0aec003800308220134005839f001206e408f823703ba03040d9804306d204ac2fc409780ae1404223800707e2025c057838f083d01de0b383d709fa01dc02b80a505d61102052c0a5041e00a430180ed0af2073405a40a5841e015c28f843d01620c8c08c80a50b4903b61218249000205a42df40a58372053203bc4fd00ee029402b80f306ee180c08c844101da05e4058826e81e718d409185ef0346015c000824901e6) (q (ReplayFast.packedGroup 6 0x644025800505ae02ec14083450019001e00380970013000406c859b0155001e00080050016006c00380810011002e002828103ba000405b8049019603a400c800b006206440c18045010a079c1a281ed03ee07ec00685df002e02ec02a85bf019a090c0078011002606fc25b82930961004e25e82930965004626282930969003e1de83ad077e0eec1db810504e60092005c001016e032c04d4005800202dc00f801d000a063c004c0a50155001e140801b04f607ac14781f703f2177c0b1814a800b032c00f801d031e03ec01b85c10081000e30f801b0062020c11a40018022000400280070016003c018861f0026009c02d80030062032c05480fb032600240cf8107005a0452009c0c905720452007c0070022045c1418113004600e40cd80090c3e08e4016400b802a18ca003c007025a00540894007867e00040028011000e002c243800302720c8c141816b03360082005c011000e0004002800b004e016a005c001000a00ea003c15d02aa068c06b8073018e01341e44001801e053c00880010196008c0cd80070056044400580090052041c00b8013039a019c02b824902e60722005c1a10336011c01c8109072208dc026801b002e09ec00580ad005d00ae0078023033e066c008811300560d4c0238039046e02f401680430182002a015c1a1033e066c004802d00be0e1c30f4007801e008c0d0819f0336004406584b90986021c00380330012003401581b90226046401680cd01be0c540e984ca805b004c01680728067032c26184b90342066c1c88237017a005c0ee805100c900ae06584c3097e12e40cd8009001a06e4014810701e2005c26681cd03c60e8a014c03d0c3d008e01081130046050c0a08008804706040b881a302de004a010c16d002a0fac0be81a2802b051c0a28008801f004408b8115027e003c0438031002a068c0ba8177002500560658117006212e408a813f067e187c01c82870045003e00a800f01960cfc0ec8011000200a408a8119047e001c3048078801f032c19f81d9002200040148115022e11ec0078229011a11dc01084830266029c194802b061100a60088115022e032c23e833f027e00a4018c1890316006a014c0cb096e001c08c861f050e00a42b84015819600fa008c0110066032c0b1801f0036077413d807d006a0684027814f00ba005400981cd03ee033408680df03d6003430881db037202b40188119004e014c2bf84b1062a0162029c47d062a12da027c0350342067c008801b00fa007c08a85a1009d014625c84bf037e1322027c1a100c60054009825f03ee037c0ed40358022006c03e8035022a17c40d1806f02ea004a01ac011003601f400f827b02c600cc0ab805d0346005400980e703ae0144005812f05b208b416a40118066032c0368053034206742f880fb02d201fc027806901ce00d400a806103ae0a8400c8051055e002400883a8806b01b40658033034203ec2f88071006901a603680cb0066068407d85f1002e004c135803580ba061c0288009006a1512029c06d00a6068c0ab806f0536004a029c109020e00240068017050a004c029824104d607f414a807b0b820d14317403f807e12fa02cc0cb08ed015e16484c6809706640c4806a808f067c0868072808306840848610807f0b24260403b8006102a013c005004e000c04940278092189c0138049000a00fc1fe82b701ee17d401d80db0b2a0b2c2488403071a12aa01fc0490911009e02480050c4e0124154848700660ff407b85f50716113401d8595091a0774125804a804309340a88040800b00140108003008e183a010c049007d00160028021004d00a60578022804f000c04a402181460014010800700ae00a4001802703ca085a014c057005218d4003800306160bf417c830d06720e4c1ba835f019a14ec02c809100ee023c13c811901e204f408a4059800e06fc05885af02020a7414c81ab039e07440f082cd0466087202bc007013e001c0504021814600840024023800e00342f980168043008400180bf053e001c00182fd05f20c341ba835f019a03440678017039a16dc3128089035216bc0e4839b042a08641fa85490aae154c0dd824505c609fc01182bd0b2203541d94021800e000c050808b071a14f2002c0490c4e028c0108004804f01a4061809c8043012400780570bde00840918635004d008602482db0442003c14f82a900420af41e1825b075d00860248057001e0bc416d802102920b24253861d06c210a2002c0a30092001403a849e800b0124313804900ae003c0e980050246026402480570246003c1788635034603c413e82b5058607740108305059206fc253400585b60d64002840105920ffa020c31100ce01640778303019a0dc402040a38166028a027c259009e01fc12a40b380060c62053c1230c6a068c078827d0c3e0b040d640a3809212341648049091d027e001809e8143000c2ed8276813f176c045409d8c6a01a40bf409b81b202cc07d407f83d201fa024c09b013e01242e285ef013902660b08098813702840248121023a02ac09982f30bc9012605b80930146025418c8049024a14f2024c00505920e34165830b0ab201241c4855b0136029a051c095024a028c21140b5823a179a051c0b90a1e14ac2ab80c5013e02ec2d4821f019a03642a781d3014602d423540c58aae) (ReplayFast.packedGroup 0 0x202d40048007000a006c03e8002800b0024018800101f2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11104 : (runProg 5 (evenMask 217) (s11104,get4 s11104 0) p11104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h68 h70 h71 h73 h89 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u4 := (R u68 Z141 68)
  have u69 := (R u71 (R u70 (R u65 Z221 65) 70) 71)
  have u6 := (R u70 Z247 70)
  have u7 := (R u71 Z300 71)
  have u72 := (R u71 (R u70 (R u68 Z380 68) 70) 71)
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
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have u114 := (R u113 (R u97 Z2509 97) 113)
  have u115 := (R u113 (R u97 Z2513 97) 113)
  have u117 := (R u113 (R u97 Z2516 97) 113)
  have good : Claims4 f s11104 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R u57 Z2086 57),(R Z7212 u122 122),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u71 Z767 71),(R u112 Z2472 112),Z7495,(R u71 Z767 71)⟩,⟨(R u32 Z1210 32),Z3317,(R (R Z7742 u98 98) u101 101),(R u32 Z1210 32)⟩,⟨(R u96 Z1599 96),Z3708,(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u72 72),(R (R (R Z2186 u98 98) u105 105) u122 122),(R (R Z7275 u105 105) u122 122),(R (R u71 (R Z350 u69 69) 71) u72 72)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z2776,(R Z7548 u105 105),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u89 Z1338 89),Z3428,(R (R Z7772 u99 99) u101 101),(R u89 Z1338 89)⟩,⟨(R u96 Z1652 96),Z3854,(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u112 Z2286 112),(R Z7364 u99 99),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z2870,(R (R Z7602 u99 99) u122 122),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1444 96),Z3501,(R (R Z7809 u101 101) u122 122),(R u96 Z1444 96)⟩,⟨(R u68 Z1863 68),(R u97 Z4656 97),(R u68 Z1863 68),(R u68 Z1863 68)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u112 Z2377 112),(R (R Z7461 u101 101) u105 105),(R (R Z666 u69 69) u73 73)⟩,⟨(R u70 Z1138 70),(R u57 Z3118 57),(R Z7667 u105 105),(R u70 Z1138 70)⟩,⟨(R u89 Z1505 89),Z3642,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z1988,(R Z6467 u105 105),Z1988,Z1988⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z2136,(R Z7229 u99 99),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2477 112),(R Z7509 u122 122),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1232 96),Z3323,(R (R Z7748 u98 98) u105 105),(R u96 Z1232 96)⟩,⟨(R u96 Z1603 96),Z3758,(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩,⟨⟨Z459,Z2204,(R Z7317 u122 122),Z459⟩,⟨Z967,Z2787,(R Z7558 u122 122),Z967⟩,⟨(R Z1359 u122 122),Z3446,(R (R Z7778 u99 99) u105 105),(R Z1359 u122 122)⟩,⟨(R (R Z1735 u33 33) u50 50),Z3875,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨(R Z590 u4 4),Z2313,(R Z7377 u105 105),(R Z590 u4 4)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u57 (R u49 Z2901 49) 57),(R Z7612 u105 105),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1452 96),Z3519,(R (R Z7820 u105 105) u122 122),(R u96 Z1452 96)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6193 u98 98),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R u70 Z702 70),(R u112 Z2388 112),(R Z7470 u105 105),(R u70 Z702 70)⟩,⟨Z1148,(R (R Z3157 u117 117) u121 121),(R Z7672 u105 105),Z1148⟩,⟨(R u89 Z1511 89),Z3651,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u71 Z2023 71),(R (R Z6538 u98 98) u101 101),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z2146,(R (R Z7249 u98 98) u101 101),(R u70 Z293 70)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2482 112),(R Z7530 u98 98),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u89 Z1281 89),Z3328,(R (R Z7753 u98 98) u105 105),(R u89 Z1281 89)⟩,⟨(R u96 Z1607 96),Z3763,(R u96 Z1607 96),(R u96 Z1607 96)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u48 Z2253 48),(R Z7340 u122 122),(R (R Z510 u66 66) u73 73)⟩,⟨Z993,(R (R Z2835 u115 115) u117 117),(R Z7568 u98 98),Z993⟩,⟨(R u89 Z1398 89),Z3488,(R (R Z7791 u99 99) u122 122),(R u89 Z1398 89)⟩,⟨(R (R Z1786 u33 33) u51 51),(R u97 (R Z4032 u72 72) 97),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩⟩,⟨⟨(R u68 Z611 68),Z2331,(R Z7416 u105 105),(R u68 Z611 68)⟩,⟨Z1100,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R Z7646 u98 98),Z1100⟩,⟨Z1486,Z3531,(R Z7826 u105 105),Z1486⟩,⟨Z1929,(R Z6221 u122 122),Z1929,Z1929⟩⟩,⟨⟨(R u70 Z706 70),(R u48 Z2406 48),(R Z7480 u122 122),(R u70 Z706 70)⟩,⟨(R u71 Z1184 71),(R u123 Z3248 123),(R Z7686 u122 122),(R u71 Z1184 71)⟩,⟨(R u96 Z1548 96),Z3666,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2035 48),(R (R Z6557 u98 98) u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩⟩⟩,⟨⟨⟨(R u71 Z346 71),Z2154,(R (R Z7254 u98 98) u122 122),(R u71 Z346 71)⟩,⟨(R (R Z907 u17 17) u50 50),(R (R Z2652 u50 50) u51 51),(R (R Z7543 u101 101) u122 122),(R (R Z907 u17 17) u50 50)⟩,⟨Z1307,Z3397,(R (R Z7763 u98 98) u122 122),Z1307⟩,⟨(R u96 Z1644 96),Z3824,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R u112 Z2273 112),(R Z7358 u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨Z1030,Z2864,(R (R Z7590 u98 98) u105 105),Z1030⟩,⟨(R u123 (R u89 Z1402 89) 123),Z3495,(R (R Z7799 u101 101) u105 105),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z1818,(R u97 Z4296 97),Z1818,Z1818⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z2346 u101 101) u105 105),(R (R Z7446 u98 98) u105 105),(R (R Z643 u5 5) u9 9)⟩,⟨(R u70 Z1127 70),(R u123 Z3088 123),(R (R Z7653 u99 99) u105 105),(R u70 Z1127 70)⟩,⟨(R u89 Z1499 89),Z3632,(R Z7847 u122 122),(R u89 Z1499 89)⟩,⟨(R u70 Z1970 70),(R Z6323 u105 105),(R u70 Z1970 70),(R u70 Z1970 70)⟩⟩,⟨⟨(R u71 Z761 71),(R u112 Z2434 112),(R Z7491 u98 98),(R u71 Z761 71)⟩,⟨(R u71 Z1194 71),(R u48 (R u32 Z3284 32) 48),(R (R Z7736 u98 98) u99 99),(R u71 Z1194 71)⟩,⟨(R u96 Z1558 96),Z3684,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2061 112),(R Z7179 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u57 Z2089 57),Z7214,(R u1 Z43 1)⟩,⟨Z773,(R u112 Z2473 112),Z7500,Z773⟩,⟨(R u32 Z1216 32),Z3319,(R (R Z7743 u98 98) u101 101),(R u32 Z1216 32)⟩,⟨(R u96 Z1600 96),Z3719,(R u96 Z1600 96),(R u96 Z1600 96)⟩⟩,⟨⟨(R (R Z377 u6 6) u7 7),(R (R (R Z2187 u98 98) u105 105) u122 122),(R Z7277 u105 105),(R (R Z377 u6 6) u7 7)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2780,(R (R Z7549 u105 105) u122 122),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u89 Z1339 89),Z3433,(R (R (R Z7773 u99 99) u101 101) u122 122),(R u89 Z1339 89)⟩,⟨(R u96 Z1658 96),Z3861,(R u96 Z1658 96),(R u96 Z1658 96)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z2295,(R (R Z7367 u99 99) u122 122),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z2873,(R (R Z7605 u101 101) u105 105),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1445 96),Z3505,(R (R Z7812 u101 101) u122 122),(R u96 Z1445 96)⟩,⟨(R u68 Z1864 68),(R u97 Z4660 97),(R u68 Z1864 68),(R u68 Z1864 68)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u112 Z2378 112),(R (R Z7465 u101 101) u122 122),(R (R Z669 u69 69) u73 73)⟩,⟨(R u70 Z1140 70),(R u57 Z3124 57),(R Z7668 u105 105),(R u70 Z1140 70)⟩,⟨Z1508,Z3644,Z1508,Z1508⟩,⟨Z1989,(R Z6481 u122 122),Z1989,Z1989⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z2141,(R Z7231 u105 105),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2478 112),(R (R Z7523 u98 98) u101 101),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1236 96),Z3325,(R (R Z7749 u98 98) u105 105),(R u96 Z1236 96)⟩,⟨(R u96 Z1604 96),Z3759,(R u96 Z1604 96),(R u96 Z1604 96)⟩⟩,⟨⟨(R Z483 u9 9),(R Z2212 u59 59),(R Z7325 u105 105),(R Z483 u9 9)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z2810 u51 51) u53 53),Z7560,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1360,Z3447,(R (R (R Z7779 u99 99) u105 105) u122 122),Z1360⟩,⟨(R (R Z1736 u33 33) u50 50),Z3881,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩⟩,⟨⟨(R Z591 u4 4),Z2314,(R Z7401 u98 98),(R Z591 u4 4)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u57 (R u49 Z2910 49) 57),(R Z7613 u105 105),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1456 96),Z3521,(R Z7822 u105 105),(R u96 Z1456 96)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6201 u101 101),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩⟩,⟨⟨Z703,(R u112 Z2389 112),(R (R Z7471 u105 105) u122 122),Z703⟩,⟨Z1161,Z3193,(R Z7675 u122 122),Z1161⟩,⟨Z1516,Z3661,Z1516,Z1516⟩,⟨(R (R Z2024 u99 99) u101 101),(R (R Z6541 u98 98) u105 105),(R (R Z2024 u99 99) u101 101),(R (R Z2024 u99 99) u101 101)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),Z2150,(R (R Z7250 u98 98) u105 105),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72)⟩,⟨Z883,(R u112 Z2485 112),(R (R Z7532 u99 99) u105 105),Z883⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z3335,(R (R Z7756 u98 98) u122 122),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u96 Z1608 96),Z3799,(R u96 Z1608 96),(R u96 Z1608 96)⟩⟩,⟨⟨Z512,(R u48 Z2254 48),(R (R Z7354 u98 98) u101 101),Z512⟩,⟨(R u68 Z1027 68),(R (R Z2836 u115 115) u117 117),(R Z7569 u99 99),(R u68 Z1027 68)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z3489,(R (R Z7795 u99 99) u122 122),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R u97 (R Z4036 u72 72) 97),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z614,Z2337,(R Z7420 u122 122),Z614⟩,⟨Z1102,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R Z7648 u98 98),Z1102⟩,⟨(R Z1489 u25 25),Z3589,(R (R Z7827 u105 105) u122 122),(R Z1489 u25 25)⟩,⟨Z1930,(R Z6265 u105 105),Z1930,Z1930⟩⟩,⟨⟨Z720,(R u48 Z2411 48),(R Z7483 u122 122),Z720⟩,⟨(R u71 Z1188 71),(R u123 Z3250 123),(R (R (R Z7733 u98 98) u99 99) u101 101),(R u71 Z1188 71)⟩,⟨(R u96 Z1549 96),Z3668,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2041 48),(R (R Z6641 u105 105) u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z347 u67 67) u69 69) 71) u72 72),Z2156,(R (R Z7257 u99 99) u101 101),(R (R u71 (R (R Z347 u67 67) u69 69) 71) u72 72)⟩,⟨(R (R Z908 u17 17) u50 50),(R (R Z2675 u114 114) u115 115),(R Z7545 u101 101),(R (R Z908 u17 17) u50 50)⟩,⟨Z1325,Z3412,(R (R Z7767 u98 98) u122 122),Z1325⟩,⟨(R u96 Z1645 96),Z3829,(R u96 Z1645 96),(R u96 Z1645 96)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R u112 Z2274 112),(R (R Z7359 u98 98) u122 122),(R (R Z538 u3 3) u9 9)⟩,⟨(R u68 Z1031 68),Z2865,(R (R Z7594 u98 98) u122 122),(R u68 Z1031 68)⟩,⟨(R u32 Z1424 32),Z3496,(R (R (R Z7800 u101 101) u105 105) u122 122),(R u32 Z1424 32)⟩,⟨Z1819,(R u97 Z4516 97),Z1819,Z1819⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z2347 u101 101) u105 105),(R (R Z7450 u98 98) u122 122),(R (R Z644 u5 5) u9 9)⟩,⟨(R u70 Z1131 70),(R Z3104 u122 122),(R (R Z7657 u99 99) u122 122),(R u70 Z1131 70)⟩,⟨Z1502,Z3633,(R Z7850 u122 122),Z1502⟩,⟨(R (R Z1971 u98 98) u101 101),Z6354,(R (R Z1971 u98 98) u101 101),(R (R Z1971 u98 98) u101 101)⟩⟩,⟨⟨Z763,(R u112 Z2436 112),(R Z7492 u99 99),Z763⟩,⟨Z1196,(R u112 (R u96 Z3300 96) 112),(R (R Z7737 u98 98) u99 99),Z1196⟩,⟨(R u96 Z1559 96),Z3703,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2064 112),Z7202,(R u112 Z2064 112),(R u112 Z2064 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u57 Z2095 57),(R Z7217 u98 98),(R u1 Z44 1)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2474 112),(R Z7503 u99 99),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1221 32),Z3320,(R (R Z7744 u98 98) u101 101),(R u32 Z1221 32)⟩,⟨(R u96 Z1601 96),Z3733,(R u96 Z1601 96),(R u96 Z1601 96)⟩⟩,⟨⟨(R (R Z378 u4 4) u7 7),Z2189,(R Z7291 u122 122),(R (R Z378 u4 4) u7 7)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z2782 u114 114) u117 117),(R Z7551 u105 105),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u89 Z1341 89),Z3434,(R (R Z7776 u99 99) u105 105),(R u89 Z1341 89)⟩,⟨Z1723,Z3866,Z1723,Z1723⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z2309,(R (R Z7370 u101 101) u105 105),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z2879,(R Z7606 u101 101),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1450 96),Z3506,(R (R Z7816 u101 101) u122 122),(R u96 Z1450 96)⟩,⟨(R (R Z1865 u98 98) u99 99),(R u97 Z4696 97),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u112 Z2385 112),(R Z7468 u105 105),(R (R Z670 u69 69) u73 73)⟩,⟨(R u70 Z1141 70),(R (R Z3153 u117 117) u121 121),(R Z7669 u105 105),(R u70 Z1141 70)⟩,⟨(R u89 Z1509 89),Z3645,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R Z2001 u7 7),(R Z6483 u122 122),(R Z2001 u7 7),(R Z2001 u7 7)⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),Z2144,(R Z7235 u122 122),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2480 112),(R (R Z7524 u98 98) u105 105),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1238 96),Z3326,(R (R Z7750 u98 98) u105 105),(R u96 Z1238 96)⟩,⟨(R u96 Z1605 96),Z3760,(R u96 Z1605 96),(R u96 Z1605 96)⟩⟩,⟨⟨Z497,(R (R Z2237 u99 99) u105 105),(R Z7329 u122 122),Z497⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z2813 u51 51) u53 53),(R Z7561 u122 122),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u89 Z1389 89),Z3449,(R (R Z7781 u99 99) u105 105),(R u89 Z1389 89)⟩,⟨(R (R Z1737 u33 33) u50 50),(R u97 (R Z4012 u72 72) 97),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩⟩,⟨⟨(R u68 Z593 68),Z2315,(R Z7404 u105 105),(R u68 Z593 68)⟩,⟨Z1095,(R u57 Z2950 57),(R Z7614 u105 105),Z1095⟩,⟨(R u96 Z1457 96),Z3524,(R Z7823 u105 105),(R u96 Z1457 96)⟩,⟨Z1924,(R Z6203 u101 101),Z1924,Z1924⟩⟩,⟨⟨Z704,(R u48 Z2402 48),(R Z7473 u105 105),Z704⟩,⟨(R u71 Z1177 71),(R Z3207 u122 122),(R Z7679 u122 122),(R u71 Z1177 71)⟩,⟨(R u96 Z1546 96),Z3663,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2030,(R Z6547 u98 98),Z2030,Z2030⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),Z2151,(R Z7251 u98 98),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72)⟩,⟨(R (R Z905 u17 17) u50 50),(R u112 Z2487 112),(R (R Z7536 u99 99) u122 122),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z3394,(R Z7759 u98 98),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u32 Z1638 32),Z3820,(R u32 Z1638 32),(R u32 Z1638 32)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R u48 Z2255 48),(R (R Z7355 u98 98) u105 105),(R (R Z533 u3 3) u9 9)⟩,⟨Z1028,(R (R Z2839 u115 115) u117 117),Z7572,Z1028⟩,⟨(R u89 Z1400 89),Z3491,(R (R Z7797 u101 101) u105 105),(R u89 Z1400 89)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R u97 Z4104 97),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z618,(R (R Z2342 u101 101) u105 105),(R Z7427 u105 105),Z618⟩,⟨(R Z1119 u6 6),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R (R Z7649 u98 98) u122 122),(R Z1119 u6 6)⟩,⟨(R u89 Z1497 89),Z3613,(R Z7829 u105 105),(R u89 Z1497 89)⟩,⟨(R Z1950 u6 6),(R Z6267 u105 105),(R Z1950 u6 6),(R Z1950 u6 6)⟩⟩,⟨⟨Z724,(R u112 Z2429 112),(R Z7487 u122 122),Z724⟩,⟨Z1189,Z3252,(R (R (R Z7734 u98 98) u99 99) u105 105),Z1189⟩,⟨(R u96 Z1556 96),Z3670,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2050 48),(R (R Z6643 u105 105) u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72),Z2159,(R (R Z7258 u99 99) u105 105),(R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z2677 u114 114) u115 115),(R Z7546 u105 105),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u89 Z1335 89),Z3417,(R (R (R Z7769 u99 99) u101 101) u105 105),(R u89 Z1335 89)⟩,⟨(R u96 Z1648 96),Z3830,(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨Z544,(R u112 Z2279 112),(R (R Z7362 u99 99) u101 101),Z544⟩,⟨(R u68 Z1034 68),Z2867,(R (R Z7597 u99 99) u101 101),(R u68 Z1034 68)⟩,⟨(R u32 Z1432 32),Z3498,(R (R Z7802 u101 101) u105 105),(R u32 Z1432 32)⟩,⟨Z1820,(R u97 Z4576 97),Z1820,Z1820⟩⟩,⟨⟨Z647,(R u48 Z2359 48),(R (R Z7454 u99 99) u105 105),Z647⟩,⟨(R u70 Z1133 70),Z3105,(R (R Z7660 u101 101) u105 105),(R u70 Z1133 70)⟩,⟨(R u89 Z1503 89),Z3639,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z1977,(R Z6370 u101 101),Z1977,Z1977⟩⟩,⟨⟨(R u71 Z764 71),(R u112 Z2437 112),(R Z7493 u101 101),(R u71 Z764 71)⟩,⟨Z1201,(R u112 (R u96 Z3306 96) 112),(R (R (R Z7738 u98 98) u99 99) u122 122),Z1201⟩,⟨(R u32 Z1574 32),Z3704,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2067 112),(R Z7205 u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z2105 u9 9) u33 33),(R Z7228 u98 98),(R u1 Z45 1)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2475 112),(R Z7505 u105 105),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1229 96),Z3321,(R (R (R Z7745 u98 98) u101 101) u122 122),(R u96 Z1229 96)⟩,⟨(R u96 Z1602 96),Z3756,(R u96 Z1602 96),(R u96 Z1602 96)⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z2191,(R Z7310 u98 98),(R (R Z379 u4 4) u6 6)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z2783 u114 114) u117 117),(R Z7554 u122 122),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1350,Z3445,(R (R Z7777 u99 99) u105 105),Z1350⟩,⟨Z1725,Z3868,Z1725,Z1725⟩⟩,⟨⟨Z565,Z2312,(R Z7371 u101 101),Z565⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u57 (R u49 Z2898 49) 57),(R (R Z7609 u101 101) u122 122),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1451 96),Z3517,(R Z7819 u105 105),(R u96 Z1451 96)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R u97 Z4700 97),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩⟩,⟨⟨Z671,(R u112 Z2387 112),(R Z7469 u105 105),Z671⟩,⟨Z1143,(R (R Z3156 u117 117) u121 121),(R (R Z7670 u105 105) u122 122),Z1143⟩,⟨(R u89 Z1510 89),Z3649,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u71 Z2013 71),(R (R Z6534 u98 98) u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z2145,(R (R Z7248 u98 98) u99 99),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2481 112),(R (R Z7528 u98 98) u122 122),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1245 96),Z3327,(R (R (R Z7751 u98 98) u105 105) u122 122),(R u96 Z1245 96)⟩,⟨(R u96 Z1606 96),Z3761,(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u48 Z2243 48),(R Z7333 u98 98),(R (R Z509 u66 66) u73 73)⟩,⟨Z989,(R (R Z2834 u115 115) u117 117),(R Z7565 u122 122),Z989⟩,⟨(R u123 (R u89 Z1390 89) 123),Z3464,(R (R Z7788 u99 99) u122 122),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z1770,(R u97 (R Z4024 u72 72) 97),Z1770,Z1770⟩⟩,⟨⟨(R u68 Z606 68),Z2318,(R Z7408 u122 122),(R u68 Z606 68)⟩,⟨Z1096,(R u57 Z2956 57),(R (R Z7645 u98 98) u105 105),Z1096⟩,⟨Z1466,Z3525,(R (R Z7824 u105 105) u122 122),Z1466⟩,⟨Z1925,(R Z6205 u105 105),Z1925,Z1925⟩⟩,⟨⟨(R u70 Z705 70),(R u48 Z2403 48),(R Z7476 u122 122),(R u70 Z705 70)⟩,⟨Z1178,(R Z3210 u122 122),(R Z7682 u122 122),Z1178⟩,⟨(R u96 Z1547 96),Z3665,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2032 48),(R Z6555 u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),Z2153,(R Z7253 u98 98),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72)⟩,⟨(R (R Z906 u17 17) u50 50),Z2628,(R (R Z7539 u101 101) u105 105),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z3395,(R (R Z7760 u98 98) u122 122),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u32 Z1642 32),Z3823,(R u32 Z1642 32),(R u32 Z1642 32)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R u48 Z2261 48),(R Z7356 u98 98),(R (R Z534 u3 3) u9 9)⟩,⟨(R u68 Z1029 68),Z2840,(R (R Z7589 u98 98) u101 101),(R u68 Z1029 68)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z3493,(R (R Z7798 u101 101) u105 105),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R u97 Z4216 97),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z2343 u101 101) u105 105),(R Z7431 u122 122),(R (R Z640 u5 5) u9 9)⟩,⟨(R u70 Z1124 70),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R (R Z7652 u99 99) u101 101),(R u70 Z1124 70)⟩,⟨(R u89 Z1498 89),Z3614,(R (R Z7831 u105 105) u122 122),(R u89 Z1498 89)⟩,⟨(R u70 Z1966 70),(R Z6321 u105 105),(R u70 Z1966 70),(R u70 Z1966 70)⟩⟩,⟨⟨(R Z748 u7 7),(R u112 Z2432 112),Z7489,(R Z748 u7 7)⟩,⟨(R u71 Z1190 71),(R u123 Z3255 123),(R (R Z7735 u98 98) u99 99),(R u71 Z1190 71)⟩,⟨(R u96 Z1557 96),Z3675,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2058 112),(R Z7178 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72),Z2162,(R Z7266 u101 101),(R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z2734,(R Z7547 u105 105),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u89 Z1336 89),Z3424,(R (R Z7770 u99 99) u101 101),(R u89 Z1336 89)⟩,⟨(R u96 Z1649 96),Z3831,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u112 Z2285 112),(R (R Z7363 u99 99) u105 105),(R (R Z559 u67 67) u73 73)⟩,⟨(R u68 Z1035 68),Z2869,(R (R Z7598 u99 99) u105 105),(R u68 Z1035 68)⟩,⟨(R u96 Z1440 96),Z3500,(R (R Z7805 u101 101) u122 122),(R u96 Z1440 96)⟩,⟨Z1821,(R u97 Z4588 97),Z1821,Z1821⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u112 Z2376 112),(R (R Z7458 u99 99) u122 122),(R (R Z665 u69 69) u73 73)⟩,⟨(R u70 Z1137 70),(R u57 Z3117 57),(R (R Z7664 u101 101) u122 122),(R u70 Z1137 70)⟩,⟨(R u89 Z1504 89),Z3641,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z1978,(R Z6465 u105 105),Z1978,Z1978⟩⟩,⟨⟨(R u71 Z765 71),(R u48 Z2471 48),(R Z7494 u105 105),(R u71 Z765 71)⟩,⟨(R u32 Z1206 32),(R u112 (R u96 Z3309 96) 112),(R (R (R Z7741 u98 98) u101 101) u105 105),(R u32 Z1206 32)⟩,⟨(R u32 Z1575 32),Z3706,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2084,(R Z7208 u105 105),Z2084,Z2084⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11104 ok11104)
