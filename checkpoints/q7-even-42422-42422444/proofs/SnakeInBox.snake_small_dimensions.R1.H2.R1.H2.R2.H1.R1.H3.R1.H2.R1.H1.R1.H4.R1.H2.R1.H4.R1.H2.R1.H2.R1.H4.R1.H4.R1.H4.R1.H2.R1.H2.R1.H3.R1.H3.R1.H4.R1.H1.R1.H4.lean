import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s16342 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 16778535034) (lf 22541666230281) (lf 22541666230281)) (lf 1564849) (lf 17114734799) (lf 8043537100045640073232)) (node (node (lf 119859250970779) (lf 137449289236494) (lf 119859250970779) (lf 119859250970779)) (lf 121509793849485) (lf 68727732002907) (lf 9298086840443081441308)) (node (node (lf 24741897609229) (lf 137449960325156) (lf 24741897609229) (lf 24741897609229)) (lf 8120901717) (lf 3457297) (lf 9298122879135705120814)) (node (node (lf 3825541145) (lf 135256305746036) (lf 3825541145) (lf 3825541145)) (lf 1826977) (lf 3473751) (lf 10804838408))) (node (node (node (lf 112160656195725) (lf 135247849177096) (lf 112160656195725) (lf 112160656195725)) (lf 178125984563269) (lf 8255365235) (lf 8855391997673941401616)) (node (node (lf 270361) (lf 15570108430) (lf 270361) (lf 270361)) (lf 5436465229) (lf 1135045111048782010) (lf 9150512888952648220702)) (node (node (lf 6936768500368374268044) (lf 1044928579017981990) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 138003542139083) (lf 3162407) (lf 9371900852629469298742)) (node (lf 105015911211163) (lf 16242229476) (lf 3211625) (lf 10805788686))) (node (node (node (lf 936845490254913676) (lf 1107993268392067080) (lf 936845490254913676) (lf 936845490254913676)) (lf 40136939708425) (lf 9298276040563618513108) (lf 7822347312344609701912)) (node (node (lf 30239724216359) (lf 1044925283839049764) (lf 30239724216359) (lf 30239724216359)) (lf 14027399313) (lf 17114783967) (lf 9297978760649094119464)) (node (node (lf 7583703081) (lf 111062083518506) (lf 7583703081) (lf 7583703081)) (lf 8389369885) (lf 3375425) (lf 9371909869724328706120)) (node (lf 12685107357) (lf 66528037642281) (lf 3449251) (lf 10805788742))) (node (node (node (lf 14429905049) (lf 1125976880844161036) (lf 14429905049) (lf 14429905049)) (lf 1486246157188956235) (lf 9372058511608756486326) (lf 7895963154052764991516)) (node (node (lf 127555698294953) (lf 16778477690) (lf 127555698294953) (lf 127555698294953)) (lf 16443449557) (lf 3449251) (lf 9371909852132142661672)) (node (node (lf 12416622757) (lf 127556503011396) (lf 12416622757) (lf 12416622757)) (lf 6375989279) (lf 3342663) (lf 9371927890719907987540)) (node (lf 12819325103) (lf 1630370142498668586) (lf 5756068777307456864272) (lf 107762944606246)))) (node (node (node (node (lf 1188989886728962057) (lf 1157552660737228868) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 1548465) (lf 139654084739278) (lf 7379481334988652527632)) (node (node (lf 14832345229) (lf 107756703236110) (lf 14832345229) (lf 14832345229)) (lf 13758931085) (lf 69827243630651) (lf 9298239962830412316700)) (node (node (lf 103915460059301) (lf 1098968476817080356) (lf 103915460059301) (lf 103915460059301)) (lf 14564384981) (lf 3522841) (lf 9371765743541136310324)) (node (node (lf 12416639145) (lf 1098989367538040902) (lf 12416639145) (lf 12416639145)) (lf 1810593) (lf 3440993) (lf 10805100552))) (node (node (node (lf 43432789811215) (lf 11006148616) (lf 43432789811215) (lf 43432789811215)) (lf 125358017413317) (lf 16846332147) (lf 9372062961325334003728)) (node (node (lf 1319065) (lf 1126007667169984526) (lf 1319065) (lf 1319065)) (lf 5436448841) (lf 14020102025498824769596) (lf 9298122870339612098590)) (node (node (lf 34637770743847) (lf 15570108454) (lf 34637770743847) (lf 34637770743847)) (lf 122610245001371) (lf 3162411) (lf 9372080996614564446262)) (node (lf 855787295844155546) (lf 15638241445) (lf 3285391) (lf 1318926))) (node (node (node (lf 14295474329) (lf 76970511679500) (lf 14295474329) (lf 14295474329)) (lf 128107668906181) (lf 9298262528114529304756) (lf 9298113859841822457880)) (node (node (lf 1384489) (lf 93468823470118) (lf 1384489) (lf 1384489)) (lf 745557) (lf 1056895) (lf 8855337967672552390696)) (node (node (lf 11879702673) (lf 137450362978346) (lf 11879702673) (lf 11879702673)) (lf 14832853149) (lf 3506497) (lf 9371900864724097204300)) (node (lf 16980091061) (lf 1621357445551554600) (lf 3391869) (lf 765702107411333156))) (node (node (node (lf 1261056277933719577) (lf 107761535320076) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 14631403723) (lf 66528305946681) (lf 7600842270470639566876)) (node (node (lf 1342104577880981547) (lf 137449289236550) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1761367) (lf 3383707) (lf 9372080988917983051816)) (node (node (lf 16443154597) (lf 13556596806) (lf 16443154597) (lf 16443154597)) (lf 17114587355) (lf 3293515) (lf 9372081013107238862932)) (node (lf 12819226783) (lf 16174915757) (lf 7895891089861657165840) (lf 11409825834)))) (node (node (node (node (lf 42334217805837) (lf 141303619682374) (lf 42334217805837) (lf 42334217805837)) (lf 1515681) (lf 139653413453998) (lf 7600959357463881646096)) (node (node (lf 10551960982613844549646) (lf 135247849373710) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 44535523139655) (lf 139105067229371) (lf 9297915704756752678942)) (node (node (lf 11611234445) (lf 9076707901557701165092) (lf 11611234445) (lf 11611234445)) (lf 16711885013) (lf 3490077) (lf 9371909858729212428340)) (node (node (lf 12416524441) (lf 1126034055449444422) (lf 12416524441) (lf 12416524441)) (lf 2105553) (lf 3539297) (lf 141303619682312))) (node (node (node (lf 1216014783430656015) (lf 11408850952) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 1468220762757857351) (lf 64329148440629) (lf 7600842268271616311320)) (node (node (lf 160532187643941) (lf 1044946171204288526) (lf 160532187643941) (lf 160532187643941)) (lf 7583965201) (lf 2089087) (lf 9372062969021915398174)) (node (node (lf 11879702699) (lf 1044942872669356070) (lf 11879702699) (lf 11879702699)) (lf 999920078253801626) (lf 3326251) (lf 9372080998813587701818)) (node (lf 8389107771) (lf 16443547845) (lf 3457393) (lf 111061479538702))) (node (node (node (lf 14228357272) (lf 765696608443908108) (lf 14228357272) (lf 14228357272)) (lf 127557845983428) (lf 69826975031351) (lf 9372026936926361485336)) (node (node (lf 57727112241161) (lf 11409768490) (lf 57727112241161) (lf 57727112241161)) (lf 942171) (lf 2105599) (lf 8855364989270316662824)) (node (node (lf 16174686381) (lf 909820588183830570) (lf 16174686381) (lf 16174686381)) (lf 16980353229) (lf 3227973) (lf 8855392031758801862734)) (node (lf 4228341815) (lf 9150666052579048063176) (lf 3506557) (lf 17248321572))) (node (node (node (lf 1777817) (lf 134149814779916) (lf 1777817) (lf 1777817)) (lf 42336231399437) (lf 136905775554777) (lf 9371765730346996776988)) (node (node (lf 102816082665643) (lf 765702101304426532) (lf 102816082665643) (lf 102816082665643)) (lf 16577667287) (lf 3326217) (lf 7822320302841473335342)) (node (node (lf 11437512784544570728486) (lf 16778215494) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 17114587295) (lf 3162451) (lf 9372081014206750490710)) (node (lf 516153) (lf 138554573095116) (lf 7600761199080276983824) (lf 1044928582843695146)))) (node (node (node (node (lf 112710479126669) (lf 1157560360539963508) (lf 112710479126669) (lf 112710479126669)) (lf 2105505) (lf 1974505) (lf 9371846788543219826704)) (node (node (lf 999903581619609754) (lf 93463186325518) (lf 999903581619609754) (lf 999903581619609754)) (lf 12322848423588720590862) (lf 138005018534075) (lf 7822320294045380313118)) (node (node (lf 103915460010125) (lf 9224480012531250675748) (lf 103915460010125) (lf 103915460010125)) (lf 16711884953) (lf 3178789) (lf 9371846809433940754486)) (node (lf 67624059232299) (lf 23757471850) (lf 3260771) (lf 9395511308))) (node (node (node (lf 82209907429036952849072140) (lf 15570108424) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1646665) (lf 68727329169461) (lf 7896107267041817853976)) (node (node (lf 125906229502117) (lf 1126035154961088526) (lf 125906229502117) (lf 125906229502117)) (lf 14027432137) (lf 140204578889951) (lf 9297942731852075089960)) (node (node (lf 7583703087) (lf 1126034055449444390) (lf 7583703087) (lf 7583703087)) (lf 6241869853) (lf 3359031) (lf 9298113886230101524552)) (node (lf 8389107757) (lf 16577798375) (lf 3252619) (lf 1319066))) (node (node (node (lf 1302681) (lf 765688905285812236) (lf 1302681) (lf 1302681)) (lf 58829174317131) (lf 9372063017957968363702) (lf 9371657643955939688476)) (node (node (lf 101166882300068) (lf 13557252170) (lf 101166882300068) (lf 101166882300068)) (lf 6241820741) (lf 3219847) (lf 9371900844932887904296)) (node (node (lf 1482805) (lf 9076843012845057409066) (lf 1482805) (lf 1482805)) (lf 6376087631) (lf 3211591) (lf 9372062995410194464846)) (node (lf 8523341879) (lf 9150666052578913616040) (lf 3408255) (lf 93469293232166))) (node (node (node (lf 102265185861787) (lf 8560199054298754662412) (lf 102265185861787) (lf 102265185861787)) (lf 114912724082829) (lf 9445854497302006923448) (lf 8855337961075482624028)) (node (node (lf 12483674283) (lf 111061680865316) (lf 12483674283) (lf 12483674283)) (lf 5973401685) (lf 3244303) (lf 9298086850338686091310)) (node (node (lf 3825655849) (lf 137452510462026) (lf 3825655849) (lf 3825655849)) (lf 106390194915959185433296928) (lf 3391829) (lf 9372081028500401651824)) (node (lf 1056817) (lf 138553767592108) (lf 6862945479326081286160) (lf 2105414))))) (node (node (node (node (node (lf 40134926016521) (lf 17249026170) (lf 40134926016521) (lf 40134926016521)) (lf 1564833) (lf 16174932143) (lf 9297915697060171284496)) (node (node (lf 1279072875734892573) (lf 11006148622) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 13758980237) (lf 68727732002875) (lf 8855392004271011168284)) (node (node (lf 11068316686594672508940) (lf 7453367401470543560740) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 5973385241) (lf 3408153) (lf 9371909855430677545006)) (node (node (lf 8120639529) (lf 137455329034356) (lf 8120639529) (lf 8120639529)) (lf 1810649) (lf 3318163) (lf 93469293232136))) (node (node (node (lf 112161729937549) (lf 1261576) (lf 112161729937549) (lf 112161729937549)) (lf 178126521434181) (lf 974963) (lf 9371900831738748370960)) (node (node (lf 270353) (lf 16375513102) (lf 270353) (lf 270353)) (lf 5436465225) (lf 1144052310303523002) (lf 9298086841542593069086)) (node (node (lf 1433647) (lf 13153894438) (lf 1433647) (lf 1433647)) (lf 121510733373595) (lf 3211559) (lf 9150666024534118629430)) (node (lf 138001528610987) (lf 1908965) (lf 3309929) (lf 90170758299662))) (node (node (node (lf 114361021759633) (lf 134148203790344) (lf 114361021759633) (lf 114361021759633)) (lf 57729259986953) (lf 9298276040563618513076) (lf 8855364980474223640600)) (node (node (lf 161631296618535) (lf 1098968479367594020) (lf 161631296618535) (lf 161631296618535)) (lf 16174948497) (lf 17114783935) (lf 9371765736944066543656)) (node (node (lf 7583703057) (lf 127554758180906) (lf 7583703057) (lf 7583703057)) (lf 14832853205) (lf 3408193) (lf 9298239987019668127816)) (node (lf 16980091067) (lf 62129453998121) (lf 3187075) (lf 111061480194122))) (node (node (node (lf 1761439) (lf 93467883945996) (lf 1761439) (lf 1761439)) (lf 1486246157188972619) (lf 2039929) (lf 9297915703657241051164)) (node (node (lf 1044936280432255140) (lf 1044942876025094212) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 14832804037) (lf 3482023) (lf 9298239969427482083368)) (node (node (lf 16443187381) (lf 134153572876356) (lf 16443187381) (lf 16443187381)) (lf 8523603999) (lf 3162443) (lf 9298239993616737894484)) (node (lf 12819325087) (lf 16175112397) (lf 6420151563962208682000) (lf 10805100582)))) (node (node (node (node (lf 1155085) (lf 1157559257807093828) (lf 1155085) (lf 1155085)) (lf 1548449) (lf 139654084739246) (lf 7527055287578597376016)) (node (node (lf 8117414157133615939724) (lf 4697931790) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 14832738445) (lf 67627146502203) (lf 9372062967922403770396)) (node (node (lf 95119232770189) (lf 1125990074983956516) (lf 95119232770189) (lf 95119232770189)) (lf 14564384969) (lf 3375389) (lf 9371846808334429126708)) (node (node (lf 12416622761) (lf 1126010965704917062) (lf 12416622761) (lf 12416622761)) (lf 1777873) (lf 3473761) (lf 17247551496))) (node (node (node (lf 43433863553039) (lf 909817289648668680) (lf 43433863553039) (lf 43433863553039)) (lf 125358554284229) (lf 16846348531) (lf 7822122132363240767512)) (node (node (lf 1319057) (lf 127550328717326) (lf 1319057) (lf 1319057)) (lf 7583965261) (lf 16980599029) (lf 9371909846634584522782)) (node (node (lf 25841409253391) (lf 16375513126) (lf 25841409253391) (lf 25841409253391)) (lf 138003676356763) (lf 3195179) (lf 9298140900131284402234)) (node (lf 1126004373065261226) (lf 2007269) (lf 3375473) (lf 1056782))) (node (node (node (lf 14295670937) (lf 909804095508955148) (lf 14295670937) (lf 14295670937)) (lf 1044953874766045380) (lf 9298276040562678857908) (lf 9371900836136794882072)) (node (node (lf 26940786663461) (lf 1261606) (lf 26940786663461) (lf 26940786663461)) (lf 942165) (lf 1056893) (lf 9298059825442386935848)) (node (node (lf 16174686383) (lf 882798990151155754) (lf 16174686383) (lf 16174686383)) (lf 14832804045) (lf 3522881) (lf 9372026965513663807564)) (node (lf 12684992669) (lf 1621361843598065704) (lf 3416479) (lf 11006148641))) (node (node (node (lf 10330573028833030774792) (lf 9395814412) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 14631420107) (lf 113643749955258445950943288) (lf 7822203199355556839452)) (node (node (lf 1342130966160048171) (lf 11006165028) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 5973401671) (lf 3178761) (lf 9372062976718496792620)) (node (node (lf 1098981675520925860) (lf 15570108486) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14967070879) (lf 3342667) (lf 9150666042126304673878)) (node (lf 17114325167) (lf 16980418733) (lf 9297843639466133225488) (lf 882798996258062378)))) (node (node (node (node (lf 1206988891270283277) (lf 1099005863232700520) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 2105529) (lf 1974385) (lf 7822320286348798918672)) (node (node (lf 10551960982613844549646) (lf 137447141064718) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 44535523106831) (lf 139105067032763) (lf 7379481342685233922078)) (node (node (lf 97318390243469) (lf 9076843009546522525732) (lf 97318390243469) (lf 97318390243469)) (lf 14564368537) (lf 3359007) (lf 9372062981116543303732)) (node (node (lf 16711622825) (lf 9076843030437243453514) (lf 16711622825) (lf 16711622825)) (lf 1712289) (lf 3162467) (lf 88520081391628))) (node (node (node (lf 1216014783430770703) (lf 13153894408) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 179225630408775) (lf 68727597867093) (lf 9371765728147973521432)) (node (node (lf 160532187676709) (lf 1108013059601661966) (lf 160532187676709) (lf 160532187676709)) (lf 14027448525) (lf 115457138711704186634616894) (lf 9372080983420424912926)) (node (node (lf 12819226795) (lf 1126007667169984550) (lf 12819226795) (lf 12819226795)) (lf 1126021967399051418) (lf 3391789) (lf 7822347338732888768584)) (node (lf 4094074925) (lf 16443547813) (lf 3482023) (lf 90170759266340))) (node (node (node (lf 116560313417880) (lf 10335911948) (lf 116560313417880) (lf 116560313417880)) (lf 127557846040777) (lf 13798732086666477846614) (lf 9372062965723380514840)) (node (node (lf 57727112224777) (lf 93468823699498) (lf 57727112224777) (lf 57727112224777)) (lf 1522279352254513236) (lf 2105597) (lf 9298086847040151207976)) (node (node (lf 11879653521) (lf 1044928579018211370) (lf 11879653521) (lf 11879653521)) (lf 14832738461) (lf 3293509) (lf 9298122896727891165262)) (node (lf 4228341791) (lf 9150666052579048063144) (lf 3539325) (lf 90170758578212))) (node (node (node (lf 102815008792731) (lf 137448349712396) (lf 102815008792731) (lf 102815008792731)) (lf 51132458688525) (lf 136905775456473) (lf 7600959364060951412764)) (node (node (lf 102266259734699) (lf 8560054952304818077732) (lf 102266259734699) (lf 102266259734699)) (lf 16577716439) (lf 3178765) (lf 8855337970971087274030)) (node (node (lf 16577454263) (lf 127556905664586) (lf 16577454263) (lf 16577454263)) (lf 778329) (lf 3195219) (lf 9372063002007264231514)) (node (lf 499769) (lf 138554573095084) (lf 7379409277394614468624) (lf 1107978977626996778)))) (node (node (node (node (lf 112711552868493) (lf 9395339272) (lf 112711552868493) (lf 112711552868493)) (lf 9445588753034933305504) (lf 16175145137) (lf 7600977371862391160848)) (node (node (lf 1318945) (lf 13153894414) (lf 1318945) (lf 1318945)) (lf 14027448523) (lf 1144052860663513306) (lf 8855337962174994251806)) (node (node (lf 12684992677) (lf 11408850982) (lf 12684992677) (lf 12684992677)) (lf 1794139) (lf 3195173) (lf 7822347328837284118582)) (node (lf 67624193450027) (lf 1892581) (lf 3309923) (lf 10805673996))) (node (node (node (lf 82209907429036952849072136) (lf 16375513096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 44535120453701) (lf 13724918087124272185396) (lf 8855337958876459368472)) (node (node (lf 125355869667493) (lf 11007115300) (lf 125355869667493) (lf 125355869667493)) (lf 16174948557) (lf 140204578889919) (lf 7379517376979811090472)) (node (node (lf 3288703017) (lf 1126035154961088550) (lf 3288703017) (lf 3288703017)) (lf 8389369941) (lf 3424567) (lf 9371900862525073948744)) (node (lf 8389107741) (lf 2023655) (lf 3342711) (lf 1261697))) (node (node (node (lf 14429708441) (lf 9395552268) (lf 14429708441) (lf 14429708441)) (lf 58829979623499) (lf 9372063017957968232630) (lf 7379454319987958022172)) (node (node (lf 1044936280432255140) (lf 15570518120) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 7852433477) (lf 3318163) (lf 8855401018067335692328)) (node (node (lf 64325255864357) (lf 9076897056040585953322) (lf 64325255864357) (lf 64325255864357)) (lf 6376087583) (lf 3227975) (lf 9372081009808703979598)) (node (lf 4228243487) (lf 8255266891) (lf 3441023) (lf 141298653020198))) (node (node (node (lf 119857371906203) (lf 1261582) (lf 119857371906203) (lf 119857371906203)) (lf 13758980293) (lf 9445854496202495295672) (lf 9298059818845317169180)) (node (node (lf 1417261) (lf 127554355527716) (lf 1417261) (lf 1417261)) (lf 5973401673) (lf 3293455) (lf 9371873826633658515502)) (node (node (lf 8120639543) (lf 134155988795496) (lf 8120639543) (lf 8120639543)) (lf 1827033) (lf 3424597) (lf 93469293944874)) (node (lf 96718788214909369626001440) (lf 17114734823) (lf 7379454313390888255504) (lf 13557309514))))) (node (node (node (node (node (lf 40134926082057) (lf 107762944622660) (lf 40134926082057) (lf 40134926082057)) (lf 2105535) (lf 17114652879) (lf 9371702673355143708688)) (node (node (lf 10478164998020239958028) (lf 93461307244558) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 14027432133) (lf 68727731871803) (lf 9371900838335818137628)) (node (node (lf 97318390292645) (lf 9224254832549881741348) (lf 97318390292645) (lf 97318390292645)) (lf 8120901705) (lf 3424537) (lf 9298239972726016966702)) (node (node (lf 8120639513) (lf 137455463252086) (lf 8120639513) (lf 8120639513)) (lf 1810641) (lf 3375457) (lf 1318920))) (node (node (node (lf 112161730035853) (lf 107762474844168) (lf 112161730035853) (lf 112161730035853)) (lf 178126521466949) (lf 1007731) (lf 9371909838938003128336)) (node (node (lf 1319071) (lf 16509747214) (lf 1319071) (lf 1319071)) (lf 7583965263) (lf 14020102025499227619420) (lf 9371873817837565493278)) (node (node (lf 26941189349415) (lf 573478) (lf 26941189349415) (lf 26941189349415)) (lf 138003542139035) (lf 3309863) (lf 9372026953419035902006)) (node (lf 138001528610971) (lf 16443580645) (lf 3342697) (lf 93469293232142))) (node (node (node (lf 936845490254913676) (lf 1108013059601661960) (lf 936845490254913676) (lf 936845490254913676)) (lf 57729259970569) (lf 9298276040563618382004) (lf 7896161310237346398232)) (node (node (lf 161631833489447) (lf 1107975678622351396) (lf 161631833489447) (lf 161631833489447)) (lf 6107619413) (lf 9445881521099733975230) (lf 7600959370658021179432)) (node (node (lf 11879702701) (lf 134151828045866) (lf 11879702701) (lf 11879702701)) (lf 14832853197) (lf 3440961) (lf 9372026963314640552008)) (node (lf 12685058221) (lf 66527500509225) (lf 3219847) (lf 141300801421386))) (node (node (node (lf 117659959279768) (lf 7231889365801174908940) (lf 117659959279768) (lf 117659959279768)) (lf 120410416455883) (lf 66528440393833) (lf 9371702679952213475356)) (node (node (lf 1400875) (lf 1107993270808395844) (lf 1400875) (lf 1400875)) (lf 16443416773) (lf 3514795) (lf 9372026945722454507560)) (node (node (lf 12685058213) (lf 135253084520516) (lf 12685058213) (lf 12685058213)) (lf 14967070935) (lf 3195211) (lf 9372026969911710318676)) (node (lf 17114325179) (lf 16980517069) (lf 7379382255796850196496) (lf 111061479538726)))) (node (node (node (node (lf 42333143965709) (lf 111061479538758) (lf 42333143965709) (lf 42333143965709)) (lf 2105533) (lf 131956832059566) (lf 7600842263873569800208)) (node (node (lf 1302559) (lf 111055640772622) (lf 1302559) (lf 1302559)) (lf 8117504253868195217548) (lf 140204713140467) (lf 9372080982320913285148)) (node (node (lf 11611234469) (lf 8560199067492894195748) (lf 11611234469) (lf 11611234469)) (lf 16711885015) (lf 3391773) (lf 9371864822732938641460)) (node (node (lf 12416622745) (lf 1099005860212703302) (lf 12416622745) (lf 12416622745)) (lf 2105561) (lf 3490145) (lf 111061479538696))) (node (node (node (lf 43433863667727) (lf 311304) (lf 43433863667727) (lf 43433863667727)) (lf 125358554316997) (lf 137455464251635) (lf 6420178589958019465240)) (node (node (lf 1351717) (lf 134148203790350) (lf 1351717) (lf 1351717)) (lf 7583965257) (lf 139105067245757) (lf 9298239963929923944478)) (node (node (lf 34637770743823) (lf 16509747238) (lf 34637770743823) (lf 34637770743823)) (lf 138003407790235) (lf 3244331) (lf 9371927876426256826426)) (node (lf 1126004373065261210) (lf 1876165) (lf 3408241) (lf 107762944606222))) (node (node (node (lf 14295670941) (lf 1107962482066046988) (lf 14295670941) (lf 14295670941)) (lf 118761216090308) (lf 2023543) (lf 8855401009271242670104)) (node (node (lf 22542605918217) (lf 127553684439078) (lf 22542605918217) (lf 22542605918217)) (lf 745559) (lf 1056889) (lf 9371846801737359360040)) (node (node (lf 11879686313) (lf 8560172049193664806954) (lf 11879686313) (lf 11879686313)) (lf 16980353237) (lf 3178821) (lf 9372062994310682837068)) (node (lf 16980091053) (lf 136905372803303) (lf 3441021) (lf 11007172644))) (node (node (node (lf 10330573028833030774792) (lf 111060070252556) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1679437) (lf 113643749955257345633878072) (lf 9297942725255005323292)) (node (node (lf 1342130966965354539) (lf 1125990074983694372) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 7986667591) (lf 3211529) (lf 7822239238048180518958)) (node (node (lf 1499191) (lf 16375513158) (lf 1499191) (lf 1499191)) (lf 17114587343) (lf 3375437) (lf 9298239994716249522262)) (node (lf 17114325151) (lf 15369609389) (lf 6198808649475800924176) (lf 93469293461546)))) (node (node (node (node (lf 1207006484530069517) (lf 1157559260223012968) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1450145) (lf 1657395039200477232) (lf 7896107262643771342864)) (node (node (lf 12819095707) (lf 11408850958) (lf 12819095707) (lf 12819095707)) (lf 52232104534087) (lf 140204578857147) (lf 7822239229252087496734)) (node (node (lf 11879686309) (lf 9076897052742051069988) (lf 11879686309) (lf 11879686309)) (lf 16711885001) (lf 3490079) (lf 8855337975369133785142)) (node (node (lf 16711622809) (lf 9076897073632771997770) (lf 16711622809) (lf 16711622809)) (lf 9445732885817342951584) (lf 3195235) (lf 88520081588236))) (node (node (node (lf 1187857) (lf 573448) (lf 1187857) (lf 1187857)) (lf 179226167279687) (lf 68727597867061) (lf 7600959361861928157208)) (node (node (lf 99517413531813) (lf 1126027458379579406) (lf 99517413531813) (lf 99517413531813)) (lf 14027448521) (lf 14093889002893308837950) (lf 7379472340983537303592)) (node (node (lf 104465417232554) (lf 137447141326886) (lf 104465417232554) (lf 104465417232554)) (lf 6241869901) (lf 3391797) (lf 8855365006862502707272)) (node (lf 4094074909) (lf 15369543845) (lf 3178869) (lf 10805788710))) (node (node (node (lf 14228553880) (lf 1125984578634203148) (lf 14228553880) (lf 14228553880)) (lf 1044953874766045380) (lf 135805995245751) (lf 7600770212876601507868)) (node (node (lf 128104984289445) (lf 13154598980) (lf 128104984289445) (lf 128104984289445)) (lf 1744981) (lf 2105593) (lf 9371873823335123632168)) (node (node (lf 16174686377) (lf 1098971775351963690) (lf 16174686377) (lf 16174686377)) (lf 1826911) (lf 3342661) (lf 9371909873022863589454)) (node (lf 4228309039) (lf 8855486620552901755048) (lf 3359103) (lf 909817295487451172))) (node (node (node (lf 120407194837147) (lf 1044912086343794700) (lf 120407194837147) (lf 120407194837147)) (lf 12249052440094493458500) (lf 136905641238713) (lf 7822320292945868685340)) (node (node (lf 11678351531) (lf 107763145932836) (lf 11678351531) (lf 11678351531)) (lf 135254830153943) (lf 3244301) (lf 7600977388355065577518)) (node (node (lf 135252682408119) (lf 134153975529546) (lf 135252682408119) (lf 135252682408119)) (lf 761945) (lf 3277139) (lf 9372081016405773746266)) (node (lf 466993) (lf 131956697825452) (lf 7526983229984559317008) (lf 13154656324)))) (node (node (node (node (lf 112711552966797) (lf 2550251528) (lf 112711552966797) (lf 112711552966797)) (lf 1613893) (lf 1990771) (lf 9150512881256066826256)) (node (node (lf 270367) (lf 573454) (lf 270367) (lf 270367)) (lf 14966972619) (lf 1144052860663513274) (lf 7600977379558972555294)) (node (node (lf 11611185293) (lf 882798990016725030) (lf 11611185293) (lf 11611185293)) (lf 8255168603) (lf 3309861) (lf 9298086854736732602422)) (node (lf 103916399583387) (lf 1990885) (lf 3342691) (lf 9396297740))) (node (node (node (lf 96767761850508) (lf 16509747208) (lf 96767761850508) (lf 96767761850508)) (lf 48933166964805) (lf 139104933028083) (lf 9298059816646293913624)) (node (node (lf 125356406538405) (lf 882795697253416996) (lf 125356406538405) (lf 125356406538405)) (lf 14027432081) (lf 17114816735) (lf 8855256902879259574312)) (node (node (lf 3288702993) (lf 107763548586026) (lf 3288702993) (lf 3288702993)) (lf 6241820701) (lf 3522871) (lf 8855401035659521736776)) (node (lf 12685107381) (lf 1908841) (lf 3408249) (lf 2105498))) (node (node (node (lf 1499289) (lf 882782497342275596) (lf 1499289) (lf 1499289)) (lf 1486237360290627659) (lf 9150697582724241866934) (lf 7600815248872875294748)) (node (node (lf 127555161366692) (lf 16375824500) (lf 127555161366692) (lf 127555161366692)) (lf 12544308438262711230532) (lf 3350935) (lf 9150548923247225389096)) (node (node (lf 64325524299813) (lf 13153910852) (lf 64325524299813) (lf 64325524299813)) (lf 6376054863) (lf 3260743) (lf 8855401042256591503444)) (node (lf 8523341871) (lf 8255266859) (lf 3506559) (lf 1318950))) (node (node (node (lf 981886983952629915) (lf 107762474844174) (lf 981886983952629915) (lf 981886983952629915)) (lf 112713566560397) (lf 2056315) (lf 9371846795140289593372)) (node (node (lf 26941055131685) (lf 134151425392676) (lf 26941055131685) (lf 26941055131685)) (lf 8120901719) (lf 3326223) (lf 9298113871936450363438)) (node (node (lf 3825639449) (lf 135255500439656) (lf 3825639449) (lf 3825639449)) (lf 1827025) (lf 3359063) (lf 141303619682337)) (node (lf 1564861) (lf 16175128783) (lf 7600815242275805528080) (lf 17248878696))))) (node (node (node (node (node (lf 1188989886728896521) (lf 141300398080068) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 1548473) (lf 17114456239) (lf 7379472327789397770256)) (node (node (lf 10537361549) (lf 311310) (lf 10537361549) (lf 10537361549)) (lf 14832738501) (lf 69827243630683) (lf 8855401011470265925660)) (node (node (lf 11879686315) (lf 909817289648947236) (lf 11879686315) (lf 11879686315)) (lf 8120901657) (lf 3473689) (lf 9372080992216517935150)) (node (node (lf 12416639157) (lf 9224480030123436720196) (lf 12416639157) (lf 12416639157)) (lf 2105565) (lf 3408225) (lf 141300398063624))) (node (node (node (lf 25840603766799) (lf 127553684439048) (lf 25840603766799) (lf 25840603766799)) (lf 117111747322053) (lf 16577896691) (lf 9298239956233342550032)) (node (node (lf 1319069) (lf 16778215438) (lf 1319069) (lf 1319069)) (lf 5436465169) (lf 14020102025499227422780) (lf 9371900839435329765406)) (node (node (lf 26941189316623) (lf 13556596774) (lf 26941189316623) (lf 26941189316623)) (lf 138003676356811) (lf 3326247) (lf 9372062982216054931510)) (node (lf 138001260044443) (lf 15638241477) (lf 3359083) (lf 270350))) (node (node (node (lf 12147990681) (lf 9395355660) (lf 12147990681) (lf 12147990681)) (lf 128107132035269) (lf 9150688575524852891828) (lf 8855392002071987912728)) (node (node (lf 161631833538599) (lf 1125990077131866148) (lf 161631833538599) (lf 161631833538599)) (lf 712789) (lf 2105473) (lf 7896107275837910876200)) (node (node (lf 11879702697) (lf 135251339690026) (lf 11879702697) (lf 11879702697)) (lf 16980353243) (lf 3473729) (lf 9372062992111659581512)) (node (lf 12685058205) (lf 1621361844068098120) (lf 3375485) (lf 90170758316068))) (node (node (node (lf 1253401) (lf 765688907164893196) (lf 1253401) (lf 1253401)) (lf 13826097355) (lf 66528440295481) (lf 7379472334386467536924)) (node (node (lf 58827026571307) (lf 1126007669317910596) (lf 58827026571307) (lf 58827026571307)) (lf 1098999269854716100) (lf 3547567) (lf 9372062974519473537064)) (node (node (lf 16443220149) (lf 137452107808836) (lf 16443220149) (lf 16443220149)) (lf 14967070927) (lf 3244363) (lf 9372062998708729348180)) (node (lf 12819292335) (lf 16980517037) (lf 7600743184681767469072) (lf 141303619682342)))) (node (node (node (node (lf 42334217707533) (lf 141302814277702) (lf 42334217707533) (lf 42334217707533)) (lf 1515697) (lf 139654084542638) (lf 9371765723749927010320)) (node (node (lf 1288081174635479071) (lf 127550328455182) (lf 1288081174635479071) (lf 1288081174635479071)) (lf 1695823) (lf 140204713140443) (lf 7822176178857304195102)) (node (node (lf 12684992683) (lf 9002920925262728740900) (lf 12684992683) (lf 12684992683)) (lf 14564368585) (lf 3473693) (lf 9371900851529957670964)) (node (node (lf 16711622837) (lf 1108019656671526982) (lf 16711622837) (lf 16711622837)) (lf 1777825) (lf 3514795) (lf 141302814277640))) (node (node (node (lf 1215997190170869775) (lf 137447141064712) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 47834058006599) (lf 2007157) (lf 7600770210677578252312)) (node (node (lf 160531650773029) (lf 137447141326862) (lf 160531650773029) (lf 160531650773029)) (lf 5436416017) (lf 9445872513900345000124) (lf 9372026940224896368670)) (node (node (lf 34637770711055) (lf 16778215462) (lf 34637770711055) (lf 34637770711055)) (lf 1126021967399051466) (lf 3309867) (lf 9372062984415078187066)) (node (lf 4094124061) (lf 1876133) (lf 3441009) (lf 17247551502))) (node (node (node (lf 12080873624) (lf 1125976880843964428) (lf 12080873624) (lf 12080873624)) (lf 127557309112516) (lf 66528440148023) (lf 9298239960631389061144)) (node (node (lf 57727112241189) (lf 137449289236518) (lf 57727112241189) (lf 57727112241189)) (lf 942167) (lf 1056881) (lf 7822347321140702724136)) (node (node (lf 11879686289) (lf 9076680883258471776298) (lf 11879686289) (lf 11879686289)) (lf 14832803997) (lf 3195205) (lf 9372081008709192351820)) (node (lf 1564735) (lf 136904835670185) (lf 3473789) (lf 11006910500))) (node (node (node (lf 1515673) (lf 127552744914956) (lf 1515673) (lf 1515673)) (lf 44535388921925) (lf 136905775554793) (lf 9297978754052024352796)) (node (node (lf 1342130966965370923) (lf 93469494558756) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 12618104422856315822150) (lf 3293449) (lf 7600959373956556062766)) (node (node (lf 1396180759832100919) (lf 16509747270) (lf 1396180759832100919) (lf 1396180759832100919)) (lf 14966972575) (lf 3457359) (lf 9372062999808240975958)) (node (lf 516157) (lf 16980222125) (lf 7379400270195359711248) (lf 909820594022334506)))) (node (node (node (node (lf 1207006484530167821) (lf 1157560359734657128) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 2105521) (lf 13577380161131920359472) (lf 8855337954478412857360)) (node (node (lf 14966579355) (lf 882798990016725006) (lf 14966579355) (lf 14966579355)) (lf 43435743043599) (lf 140204578660539) (lf 7600959365160463040542)) (node (node (lf 11879686285) (lf 9224471005331995918372) (lf 11879686285) (lf 11879686285)) (lf 14564270233) (lf 3522847) (lf 9150485880549023481910)) (node (node (lf 1531963) (lf 9224480049914646020200) (lf 1531963) (lf 1531963)) (lf 942187) (lf 3228003) (lf 765700456734605324))) (node (node (node (lf 9346855575561) (lf 13556596744) (lf 9346855575561) (lf 9346855575561)) (lf 179226167328839) (lf 66528305913909) (lf 7822320290746845429784)) (node (node (lf 125905692598437) (lf 1108019656671526926) (lf 125905692598437) (lf 125905692598437)) (lf 14027448465) (lf 17114816759) (lf 7822203205952626606120)) (node (node (lf 3288719405) (lf 1126027458379579430) (lf 3288719405) (lf 3288719405)) (lf 8389369947) (lf 3473717) (lf 8855392028460266979400)) (node (lf 8389107765) (lf 1908967) (lf 3211639) (lf 1261601))) (node (node (node (lf 14228553884) (lf 90169349013516) (lf 14228553884) (lf 14228553884)) (lf 1663051) (lf 9372063017957968363734) (lf 9297870667660967264284)) (node (node (lf 128105521160357) (lf 1261638) (lf 128105521160357) (lf 128105521160357)) (lf 5973385285) (lf 2105585) (lf 9298113868637915480104)) (node (node (lf 16174686353) (lf 1125993373518839850) (lf 16174686353) (lf 16174686353)) (lf 6376087639) (lf 3162439) (lf 9298239990318203011150)) (node (lf 4228309023) (lf 9150666052579047833768) (lf 3383707) (lf 1157559255659610148))) (node (node (node (lf 120409073885339) (lf 1098955282677547020) (lf 120409073885339) (lf 120409073885339)) (lf 14027432139) (lf 9445854497302812229816) (lf 7896107269240841109532)) (node (node (lf 12483657899) (lf 11006427172) (lf 12483657899) (lf 12483657899)) (lf 1777753) (lf 3293453) (lf 8855364992568851546158)) (node (node (lf 3825655861) (lf 135253487173706) (lf 3825655861) (lf 3825655861)) (lf 729169) (lf 3293523) (lf 9372063014101892137072)) (node (lf 1056825) (lf 138554572898476) (lf 7600770206279531741200) (lf 1318982)))) (node (node (node (node (lf 94568470151309) (lf 114696) (lf 94568470151309) (lf 94568470151309)) (lf 46734412161093) (lf 958579) (lf 9298086833846011674640)) (node (node (lf 270365) (lf 13556596750) (lf 270365) (lf 270365)) (lf 122059751022794) (lf 1144052860663316666) (lf 8855364983772758523934)) (node (node (lf 12684992653) (lf 93463186325542) (lf 12684992653) (lf 12684992653)) (lf 8255135819) (lf 3326245) (lf 9371873831031705026614)) (node (lf 138001394393243) (lf 1990887) (lf 3178857) (lf 88520081850380))) (node (node (node (lf 114359947894924) (lf 16778215432) (lf 114359947894924) (lf 114359947894924)) (lf 57729259987013) (lf 139104664330421) (lf 9371846792941266337816)) (node (node (lf 125356406571173) (lf 90170288816164) (lf 125356406571173) (lf 125356406571173)) (lf 16174948553) (lf 17114816703) (lf 9150404808059149271080)) (node (node (lf 7583703085) (lf 11409080362) (lf 7583703085) (lf 7583703085)) (lf 6241755165) (lf 3350935) (lf 9150548940839411433544)) (node (lf 12685107373) (lf 66528037642313) (lf 3424633) (lf 141300398768196))) (node (node (node (lf 1761433) (lf 76970511876108) (lf 1761433) (lf 1761433)) (lf 1486246156383649867) (lf 9372063017957162926262) (lf 7822176177757792567324)) (node (node (lf 127555698237604) (lf 16510042230) (lf 127555698237604) (lf 127555698237604)) (lf 14564368581) (lf 3416479) (lf 9298122875837170237480)) (node (node (lf 1387172460931514421) (lf 111063828348996) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 6376054815) (lf 3293511) (lf 9371909876321398472788)) (node (lf 12819325111) (lf 7181262891) (lf 3539327) (lf 2105382))) (node (node (node (lf 119859250954395) (lf 135250265948174) (lf 119859250954395) (lf 119859250954395)) (lf 14832738507) (lf 69827377979499) (lf 8855364982673246896156)) (node (node (lf 33538124898341) (lf 135250937036836) (lf 33538124898341) (lf 33538124898341)) (lf 5973385289) (lf 3440913) (lf 9371900848231422787630)) (node (node (lf 8120639541) (lf 137454523727976) (lf 8120639541) (lf 8120639541)) (lf 2105567) (lf 3424599) (lf 88520081375240)) (node (lf 1564857) (lf 16175128751) (lf 7895963147455695224848) (lf 17248993398))))))
set_option maxRecDepth 524288 in
private def p16342 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16142748513011d16f626884d509ae1ddc1c8837f054a15ee14f875884970b541d6822b043a0cec2638391071a10cc18082dd0af215ec26f84e10b7a173425481f308da0ef412940db85aa26742e88633017213441c8838d042e084c4fc83af0746092c3c584331016205410f83c101b61b323c5c391071a092c26a84d10f161d1c3c3c8071012090c3c345d18c6602e416a84d709aa13441c8838d0eee10cc4ce880b043e1d142e8824a933b0eb4116478b89aa13441c8838d043a087c12587468b6f17142db47498766110a225c44b048a1d223a7c38d0722093426b84d509a60e941eb83d10a6a0e7c4fd43c5878a1b92328c3b3017918fe1e086cc809313542698049008e111212ac391071a095426b84d509a21944329874b0c7d1d36001878e8e970efc22588090e93090440745cb89ae13541eb84d10eee19443728745078a00143c74535842e084c06c44e585ca13920dbc435036e057c23685350b9616f2394ca0b01611c9e000878e8a67269c1cc4487890e14ca38cc21704260382386c3b302d202fa307c399133a097a05cc4d709a6183c26984d109aa1d343a7838d070e02e4219874913f20eb417340b98e1a134c26b83f709a213543a6874b0e3202e41f8470d89a6135c26884d50e9a1d3c3a5870d0c6610d438c83af13f11c6626984d707ee03ec3eb89f907460eb440a880b077e0f04384c2210d87282c0574633875627e2307c3ab07e117461d189f887b3138c2d843d787b20e6c1eb444b8f161e1c11f878e888b112c1ce84448a23135c26a80b9016a0f62281c4d709aa134c1d28441073e0f42272c3b104590c1611a8227844602164d68556809b134426a872709a61ca4109820d0d8601341d783a30756281440a404d8d86134426a872709ae1c942698729098e0e341c383f307e201341ba837706020c1418387210e3218cc11382e7085e012433881bb0952172426f8a130b5a183c0a18416809b134c26884d50e4e1ca40428433086a1c84384804b009a18cc33880a1068206ec27284df0a1a020a272c4d109aa1c9c0c280a10a0601a2042c6c309a2135439384d70e4a134c39484c70722086410b8a190ce2027c1a081bb142e12a40fa85c90ba2137c27285ad0a22105c04282b1001601143074a1989ae134c1f883f30d86134426a87270e4a131c50c846d0b7e13842d78a130c1e050c1588416943706dc2544a19830a05fc31980470e11285e0dd834108da12a42de8a158b9617224d0c9a101d9284e1c88219042e006c0224a0f941e0892508c3b707a5283e2aa851f016528363b580c4941714742a9c5830aa51b0e26884d70e4a135439383bf0e320ef41c8838d0d860eb412a450989ce1422361ca0b09a2135c39284d50e4e0efc38c83c10d86134c39484c704260fcc1f889dd0e1210d40db8a0d043a089c3908301067612a42e684e10af60b72506c4d109aa1c9c26b8725077e1c641de8391071a0952505c4d109ae1c9426a8727077e1c641de8391071a092c26b84d307560fc41f984d10e4a135439383bf0e320f0436183bd042e084c113845f089528261cc854d140f170c2c94a05886a05ac3844a038106144427285d1095128061dd8408937309c44dc49ff848227f606189cf800e1484275c5c309d5149e29389cf046927ee0b4844293f3135c26983f093ef053405a80d8899b133417e835706f1267e15c899e93d327a404249f589a2102a432c865025621724f9c20506fe02624f8c3a7045927be1d480bc8c5b00ac014862c933f089c1264697856a0d9c4cf8697072a09944f6c30f045927ae113834b0519267e1a18345045918c6132829e8c5f18bc01386308a87150c0fd46ef8732267c0754697856a0a7a349c697005600a434946978d2e009c377445f816a038a22dc45b073e117a2c8c4e70b2127a61bc850d0b96161a1a9c0a706a60074045458d89ca16341bc49e786f60a7a2eac5d70ba927961d3822a93c70f3c23d49e1829a071405a812093bf10ac1d049dd816a07140b549db87460e823edc1c5029a086a3ecc7d90fb6086a4e0c25f136f26dc076477587322704061473180661cb627c855a8e570eec1d044f98b7213e22bec4b70776118225ac4c90969121e2e585ac8903175c2be447f89a6134423f84830912122c3ba447f89a6134423f872d09021cc223fc48708fe1caa4e5c9cb046527662c1855e81df04ac07749d7818602c43b5c9bd0a4114c626b84d50ed5137626e853093ab0f7c13189b701dd274e26e852693a3149c11b89cf89ba15824e6c4d709aa0f441e98239019208cc06189cb8abe160c29249c9876e0f42391c4d709aa0f0c1e287228ed70f0c1e2876a938f03c41f9425d84ba09b41f849bb93760e622b3c5b90acd147e26e851e90330ee440c82ed1021271616d82248b53135c26989c48aef160c2bb45758b5215d24e2c10d07e5270e1cc89c18a4617142ca49bf819e02c24dec5c30a3113ce2e184f289b7136c130499d933a159a4ddc59b0ad2098a4dcc261135f26bc11049b78a5e15a62c1856889b715a41cc84db0b3526d613189b3846e26942b249b184c208944d7c563135b170c2a649ab8192030a26cc52b09b2148c06149a9933603ba4d3c595134b17142ac49a38732267c077452d8b7214b22cbc597073126861cc899f8a5a26762dc8596933714ac4ccc5c50a45) (q (ReplayFast.packedGroup 6 0xd141ca41f3827210520f8c43f069a12ba0e9c1bb094d06de1d6822882ff0fbc4ce413f8a4e0312071c6c3044502e61d785a880d702840354083884e0e941dc83a080e70ec41d0406387560e82030c4e70a2d002e26884d709a6002c3bc405b8a9a0892026c09f0105012e2e08504809315140fd404789ae27d2022c5050b8213fa01cc4e70a7900662eb85388017135c26a8391071a0114126800b07462722005c38d0722011412680190016135c26a84d10432085c03187450e8e1cec0238815086a1c2c025825500921b3401c80430c3101260228063071a0e4412684d109aa1d1c00c8047102a10d438584d709a6085c10980e300920ebc1f94047808a0e342688391049a018c26a8747042e084c0db404589ae13542688391071a086410b8213075a011c12982290512011402687770e8e18a402d80e10dcd016e1e1874c809b0eb41c8838d008e094c114827b06fe0a7c1c8821704320eb41c6804704a608a4144804509ae13441bf821308120eec17a80e10372203c3c7881705da1d0431280030dc1011e1d684d709aa27241d6800b09aa13441c6804703e21d9a023c3bd0016135c26884c707220e3410c821700e604fc05c8289133e01143b2875f0c46028c1588143082e16b42d785b109be138427185c90a0a16fc2a3817f0e1e074c02d8047030a05ec32580610099011e26884c700d2011a02dc4d1098e0c1c23480478c96011c02d80610d0a1a9c02681bb03ae07ea0e9c4d1098e05fc387820d095207cc0dd846d0d0a0c1c0e9420d89a2131c1ba834108da1a140c281d3808e192a0bfc43502fe074c1ba846c827f0eb413689f880e7002c00c813f077a0eb41c6807303e3267c4fc407389ae134c26884c707220e1c1bf8219042e1d944ce827b0512011431180a30562050c20b85ad0b62137c271850d0b1601cc3b0832f0662127403b8685068206ec041413f877a0eb426b84d509a61344263838d073e0f4c1f883f3133e284c3b286230562050c20b85af09c216fc0f8813f0ebd07c626884c7071a0dfc10982f5089a11544ee804d0e1e05ec21a846a83a710d450d413f89a2131c10982fd13ba1c3c21a817f08d901ce19b84cc8033002c26b84d509a613442638391071a0e1c1bf8219042e18cc1d5801905ca09ec144822b0eca1d9c220804504a6109c2148623077a0bd419780a30562050c20b875f0ec216c419b84e30b16133200cc4d509a20e441c6824d0e9e018c00c874680c7112c3c340198e9e085c10980e1071a0e44126874f03721ff2005c00b086601cc1c8838d042e084c1268063003204fc40a81b781c206e209fc4d709a6036e1d583f280c70e4410b8219008601cc1c6824d00160c0421980db05aa1344263821307da018c02f805d009a05ec09f80e1036e011c0dc880f10121e3c50b82410cf906e626b84d103720efc1e241b989ae134431f8744836f084c10b80e1071a0e4412684d509a6134422280bd0f22205440588110fce1f5c066823f0d9904fe180843305aa135c26a84d1098e084c1de850307a20f5c40c89f7036e1c42031c38d0722093426b84d500aa018c1eb85110a69018e1c68391049a134412a80490b961d2c30c80390d99012610b821308bd00e61e087268033135c26982c4801701cc06d833b05aa135c26a84d10eee06e40248653060601440f8806300160a0c00e8019010e1bac314813f09aa1344263839106fe08644f9829f0d621d641b0802906f200e4125858a80c707c426a84d1098e0e441c38219042e0834146808b00c6010413587590c5201d403b86b10e5e0d8401481d301230de404881b10b09018e26884d509ae1ddc26382650ee60ab43148143082a16c4271858b06f20d5c1ad876f00c61ac2162c3a307e50ab61c88219042e01020f8c4d109aa135c3bb83910432085c15885bd0c520a0c02041ef85aa0142024c1b909aa134403980db0676012434581bb03e207ba125c4e30a0107c626a84d10d16135c3bb84c707220e3402c86b1049a1d1c02f82ff055a1dbc1af89e90016092c1c88387051a1354268808d03e201ec132875884970b6c3df41f189aa13441c8838d0432085c12680450e8e18a402f80290ede08bc3d741ef89aa134403980490d1606ec0dc833b098e280a024c4d509a201240238713087220444058391071a093426a84d10e8e09043c841b989aa134404f80a10d16194c02480470efa10e4389407381b6135426883910432085c144824b00e6028c022862880e7134412584d500e60be43b783030ca60ddc1b982d5075a08ac06d828909a2135426b8777098e0e441c68219042e018402d804504a601343588629077a075c0a18417011e16ac0d8c5d70a2501ce12580db04f6087419d84c7036201cc0dc85bd06f106e606d827b04960b541448387043208340f7808b037107be26a84d107220dfc0f7877303e21ac41b0857a83e301d402c805083df1354268839106fe0d642bd41b989aa13441c3837f03720cc43b941b985aa135426882c506b61dbc358805b00a101ce19d84d509a2131c1c3837f0b0a161c2c484e909be1384289850d0af2172428282dd094e10e423e8713065e1dcc242831f063a1cbc04187c50d1601cc02386b10ca6023c0f8806883631354268833b098e08340f781bb036206e4345872f0dd60d4c03b80730ee61ac41ad85bd06f2) (ReplayFast.packedGroup 6 0x142a0f2c1eb03ca03e2106c36504191a2e13882208ccf043431fc3af07f1142e085850b0c7e199c05f467d824603d2329c0f701ea02ec05f8653037a19f2333c1bd0ccd19f60f08667828e086a329c0bf031602ea325c245044118fe085850b031602fa319c037000d18c6268800688c325ac1208960861b1164230830d08a1134626885548c5f0904110430b8c320f2a106c30b041918b60d380808c5305340df821a8c4b09b411245418a821482274c0a5014e10943dc87e91002069c03c43e583920f940f884e88c470fcc1fa81c90c3b0d4421a461b847e0f24119861993b2168a307c3bb096e115a305c999134a08d422780c48c0f0c34225453d876e14f226ac19309a917d613d8266802317d400680110c0d17d6333800f0bdd175e215872a8ba30a2411445cd81ea078407b45cb88320edc2e481eb081117261db8419081917160128021029e010a2bcc41907e9002e005857889fb002c27e420d801608322e1c00b0d2d135e00584d6872b002c1ca421b8016086a2e0c10701e916fe136828f04cd16f639482228a1f069c07b424b8496143a2dcc31f09b516d606880c28b6709c430745b18aa6088a2d7c087004916ae1af851c8a17042c05d408f8a1606c4047447988f20c72115c2e5045516a607d85388b4f274c2d0c0cf0185167e088828c840b0f7c102459d819e02bc29dc76b0185085e0d38226840b14ec12f40b98b2e159c18f82628017002c05c8217040a04d22cdc26d0441166620f82db05a5165608880f48b270ebc1d04591942a11aa2c7ca090445162e0d380f88b1309941974535941a02ba236c26d0c1d0de6141826686ef04041bb41f58a6a030a023c23f008d06e60428232808f06e4119400b8016011a025c0a306f211b4125804b007607d403545878116071c02a458584720f522c1c2ed046d150e50a8542871b04ac1c64581879e111a2bfc3b7074115ee14782368af307140a2821a8adf11941e5456b935602ea1c6c38d017603ec37744e78b2e0e642b389d909cd157e20983c88ab30a5c12f454d85da08d22a5c18b01c115260b080bc8a7714ec2b544e7852e139c119454784da11522a2c193087d15064de85388a23165c1cc85670aa6144229fc9d9046914f621483a5074114ee26e80ea8a7303340574535933603aa298c12b018d149e29982348a47065c03c4519874e0e8228bc597025614b40754515819a1dd2289c23f0469144611282c904c1143609580ea8a0b090c11a4503852e26cc12f44fd833e13f2280c3b5017d13fe15e804289fb069410d416582ca02fa27dc037002913de0ac844689eb090411a44f181a602ba09cc0c9015d012609c804889df048c209840c89db26bc12f4073885201ca274c3b50459139e12f84b1847209b4114407f810e01fa229c4b108a5138e14b823689c3021c02b44df882a0f641bc43038c5a18ba036c30300d907ce26781f283a7132c0e944d783161f6a26ac4d513c512ce26484b280d3028403444a9899612a2252c4cb0949129e26584a6882b133c20a44d38b1e1452268c53f09e113362c184f6898f160c27744c58b8215fa257c5c10a750f862eb83e0890b16e427a447f8b8a168223dc5c509d911e62e185b488ef170c2cf43e18b4e0f821ccc59b07310de62c5837888db16241bc446b8b0e0de20fdc54903f5023e04e808e8077028c01d4093813a024a0f8c4d303e10106055804088d30ae44f5403f815600fa01ec0ab0079010e05580428117029c045445587be0982228c4d508f5112e26a8478887f135423b4099814a026221cc4d1098910d626984ae84a302ac128435383960d4a219c1fb06f216442a544178a8207ea1ebc423084a26121cec3db05da0c7c4da439184660dfe4d2851a86ef0ddc057431d8b260e62113c11101ed016e2ab85c300b5086611f8213844e08ca0dcc085044102e63ef87f90722134400584d708120dfc14f87bd0372200c268800b09ae1024147840b024602e410985c50b2a0c7420e839d07ae135c269837f07e20e6410c847e87af002c05c84d109ae1024147840b02460c741ce84d3138d0f1611f83c185b6088a109c4d509a2156429182370426031a05cc7df09a2002c26b84090816048c14780b90ff2002c1d189cc81731fe43ff82ed017106e626984d1034e06e424f431d80161354268845908ae05b4174831c8173002c26884d70816048c204828f046e1ff42af85830a4a030c06780b90fa10efe29f84fc86bf160c27d43598d42009c30e43078ade16cc2c0421385d205b422d41b9865a1ef2005c3bb076e0814109817503720c1c1ac871900160d7c22887fe871b03243ba41b9876e0d6438c81b8860f203c176881683730e341bf82f50ffa13541df84d5037214c418343bf83721cfc1e086c6870f02cc1bbc399140e14621bac9990a9d0cde50482248373135c0dc400b80161ff20dcc6db0a621cf2005c4d509a2002c0dc833707861d1a1b9c59907310d7e26b84d506be1c8c38a83c10e2d0d7e26b84d50d7a1afc1df86ba86b30e441c6825286af270c062433789aa13440dc86e6863b27440634307877e1b72180c59d07310bfe2ca839885bb14ac07542c587be2702161c23f04410ab6305861b005a17d212ac6930c2101b604f818100d901060a7804084a30b0c0ab8042849f093c1c5825084330acc318420d8572))) (q (q (ReplayFast.packedGroup 6 0x95424d86dc84ab029405387d30f461ecc120807901e209521f6c3ed0f01126e12087f687db03ec3f1862f0aaa147c3e380b302b21e3a0d6c6cd043a0e4c1c4859e80a71b3408683ed07de0294053807b00fa08741058203035a126c2148052893709ac1d084050935095605580a504a91b36218821d0416085429481208d7b04ac0614431823a10c2294c38f014e0e24054878f00a205a417342558d260954304802d0be5095605580a504a910c6218826d05061f5224cc381014a029c1c48331065e126403c443187120e4c10e8257051a0fa41f783ed0222047407d826d0702080c3a2829f071e08442e4840d073e0eec22587270d9a0f7c29480ed032e01f418d84551362136c2b182d5137a26b422080b3044210c435e88128a5314bc294852d0aa626f42cb8221044a02cc21886bd05aa056422388128e4f1f1c3e487a30e4e1f4a366c2110416085410187830fb21b3436e47d581f61e343ea87e50dba090440649fb80e20b8402849f985be0b8c1ca4629832605340704437875210da30dc23f060914de1898064886f27bc31480be816f02d405b8448853308bc14c42ab875e02ea0e5c1cb024107ce1da80ba82f7068407c415f819e08fc023861b0466084c15585570ac226f423b89d301620f2c06280c3036605ec21b815f0a6e0f640f941df830e077a1a1c4ab094212741b483430661275e26385530012088c03382d500a9022e0278055069e022a2efc0cd13ad04c60998130807300e42ef49f7885211242208315031e112a4fac021056e17124c5c3a3131527ce1d18419069b0fd41f881cd069a10d24f5c27104c127a60d581e300f5278e20c840882e705cc22c419d833a200a328c1690ca113fe04384fe827b133c09e49578756255a394c3a30e5127760438078831b06340b549cd865209aa098c131043527260df81a8938712ac24d49c1848a034c31949b7821a1c322b8c5730ae226944d682310b7f16fc11049b589560fe24c5c41907a1255e255811107f116164d289990466161406147ff847e1ff44ec85530ffd254e21e83f292a31d344a9472b884e1caa251c4a313160f7c4ab44a387ba0f6c4a8440793a6128a0cec4070b15043e08780f7833a03da0a9c15300850f5620c83d48b0b03242c249b388520e824d7c11105060fd24d5c4ab0891269e09185c8933f12441fc4053871e0e24173805290330d1c1f8481784e20404361474b81921d02285c2030712082c0d6874a89ef09fc191826885b303ec091859c85af0b6416b8432896b118c27b416582120592030c4b5012601842ef41f582d21c3405e80fb019207d222bc46f08ad042e285810b0501181e0c786068b3708e42cd481591be10844704811865a1cba407c12b0b4104e628f81388cfb0cb413444a3819e19f2029c0a90416029c108816b00a5101e203832d0945202e2128970900f0e8c4b941a3834603e22e9c8070639142628485d28e631cc4119480986d20cca403c9ad0585183e239860e90070cb413541b9848206e2400c23f0ac215543ffc2330b7e0b0a3fec0cf0a3a149433ec0af0cfa16823fcc41f12f5183e178860e837306e431747e791f6034447547df848208ca3edc2db01c51f5e20f88a28fa3090410947c584da0cda3dfc08700a11ef61c2834b0b891ebe135826706ca0d1419944ff803e13fc0124791831e1142140c0a70156007a0e3c1c7038a0a0410481c7038a010c00f428b84ce0d9c1994089851602240124281804a0af400f41df83be086a13cc2790501070e24981c308691e3e05480a7009d1e2e0a480428f13047c08b821a8f0f227c1ef88948eff0904111477d86860d2c1344777853609e41334773844602142a6476f819a14e4061867d81f619f23b5c4630c1d128e0d384a28ecf03ec2d74761858e088a3afc26d0b5d1d6611f858e8b7b090406685bc85030a041ca474b866601f226fc3df071904f605184de820704f40814729876e1d2a377c27b0ddd08ae1dc872881bf0ec411540dd81be083c06e4653821a194a2bec42b0af9183e215860e8e9f0f7c12f41d38682074a3a0c3af0e811aee1d786ba89ab0c5426a45d1875a1742305c60b07951d3612282228e9710641e94747868e10d23a2c14502691d0608e80ba83cf079c09a4103801e040a0a1c2b1028512a61a084a8893f101c24f473f87461064035873b091a0fc228cc3b70a311cf624685188e7710641db840a882b0eec388407d814a029c03e87b88287050c20a44df82860ac426f472f850609a2047c35b011d1ca61d2846f07a11c9e14b87238256081220bca15094d05be20b801902dd1c6608080ae8e2f08fc293471586260b9a389c27b04d11c4621380628e1f0734385c14502411c2613482b304d5128621484ab09410f9608e83af0d760a241fa83e507f1194e1d786528ddf17d41b382688dd702ac05380208dcf12dc500453b819a14ec29c46dd819a1c22366c7ed04821e0a361c45507be26da047c08f00991afe000877e8d7b091411f87888d63091423282230d620f2a35dc11d017d01ae1d1857e808b01ac022803a822b046c08a821a83e3044c08c821a839307240f846b18aa6168a353c63311291116255849c82ff05fc22246a189d6001a160c2c100850dc6141811d004502660f683710131142e085850a8d2f0ea42e6c3b913bd142e07a80f70b9a) (ReplayFast.packedGroup 6 0x12ac1fd83f28ae709ec1d689ed024d15c613d85f50dde08a61168229056a080a26cc12b09b214322a1c087003d036e25580da8a7f0dec1c18588832b0c640ca844a83bb0774030452f88520eac4d54529884a0c72291c4291385142e1db89e2888f05a438686510c52111a283c2db0609013e043804e88bb0e6c1cf844685e7109c237845d05e20bcc05540b987b602e2281c3db052e02e227ec6e70822052c0f344ed847e15321b8c3af050604741b8825107e913a606a80ba88db0a5c236822c89af0e2c4f341df837a077a26ac367056602aa254c315087d115e1dc8456894f07f4104813482e30eec0b8449f852e08ca24dc595135e100c1bc40d9828e03640ff813481c3051c09a81ff01c11266080807c89270644070439184860e4427842d98a1e0b642c5447984e213b212cc2590425119e104820f02d51186401867d051e09b4023443193b2154c2df823285fb11ec4d28243086208ca0c2c0d3048602c428d89a508f611fc11a8009000e0f241e582fd030a01a6034814307b2141a21dc479087511562c3805088a30e64121853e886f030c218c02b000d0d8e04389f486c3025c03d414982920b020b8c4b7081503060bc80c102e10a66151829880c30d8c016806083af075c1b08092882f07ac21c43ed87e21c3c1fa43d5884a23820fcc5770ad20b4c1cb826083ef107c41d404b809607dc0fc8044879f064c0204395837612a21c9c09f068216440e9438f84922792153c72b087100a604e82a700520e261b0809085330d7414c4049899e01221c0c3cf09aa112c21383ab08910d6622880dd01c205343864321837a07840204303884a16e205cc425017104b62fa83ad0e2604b409342f59006162c19681a7093d0b1615a8252855b108c299854c818f031c4cd807c85570edc1d183d485030c5415a80aa84f30f0c41c425b8fce0334069892884ab20cc11f88348437118410ac243048a25720fdc2db11b9060e0c181fa840f0acc12382288117081c0c5808a8423107c27185570aba26944d6857505fe089412d8598841b2744061420b8eee0c84055413181a21ac2006c00d0261080e00689f883bf00340ef41f1801a10da0f7c00d04f106be0068788835b00340f84115801a04520d4c00d0ca505d6006820c80170034005412f801a13f2096c00d0b85048600684d6815700341ca4041801a086a00dc01b008102a61768502814f03ec052c3ab1369026e20183f4811f04341554079819a02c2006c07906361fdc3c2808f014e02a43dc832d01360b1c3c7805102b207243ee800d0fea14a42de87cc801b023c05480a700a21e3c006821104160b940b5827b0ccd026e053800d011e039427487f70152026c3fa805105aa0b4c2b989a5046e0a3c2fa409b801a023c07284e90f0a1fdc05380a9048215c40f782d2811f00340d687b880f304b43dc40278d721b4c0168690801b009c3dc808f00f21fd40068211042a02941da80bb0242026c1dc80e0814b1ee404783ed00f21fd43fd800d0fd21f3410880ab014e082c00f879b0202029413683ad07f212ac12a40a5863611542b184f30f5213ec3c2408f865a023a03cc7b907120e4c097821d051a1fec006879b0fd20c6c05280a700f20fb40cb8493102e18fc3e6412f8156029c1408431004104b605280a700f5049e13d81b681d3030c01b89ce81370e3c1c08211014a080c05482f502ea0192047c08f014a029c1058203035601e2047c3810a1501f61ef80ea80a709b4361400d801a1f0c00687b101361f9409580fb014a029c029852301d1014e00687b101361f94095880d04061d1405580a5015214ac4d289990a62030c0b6878d00ca0ba411a80050006178a006c09b07020e4c14f82030e8a014c1c7800d00fa09b43758793075e172413883590f5901f602982030e8a0e041c9829f0136003407d802706361b0c0cb87a1014a029c03c4027814a029c03d807d0416080c0d4400d87be03ec00682970fc614342978569011e009c22a408f871e0e4c13686eb0f3e0ebc2e4827106b22012013c31b014a029c03d87c0801b0f7c07d80a5014e023c00682c5040a065c0958126801b009c05480a5060603ec13686eb001a1e54286812b0a56266424c4027814a029c33480270ca9023e1ef80fb01560294053860d0bee17c4095812d0fc604bc136833f0dd61e541d782710fc208a411c82330ab614b42b380ed04c606bc047412f814a029c1628197024f01e43da409b87020e4c14f82030e8a014c108820b042a1fbc3ec87ed0f4a126c20b811d0fda0a5c05580a5024e04bc1c783930f2e0ebc2e4809b055a09c43f5835984a608a204dc5c90fe2029c05585f10ef60e3c1c08211014a026c10183ef07d2187c207840d03760d041dd843908961fcc23e8359094e119c2a1441789360a5c1c080a5014e080c0138655023a1e5c006869d07de0fa4351840f081a105c34f449b852e0474055860d014e19a41c082030f2e003437a83ef07d21be4207840d0dee105e0dd83410776050c21c85ad08fa105a24cc6bf01850fb61c0820b0712080c0d5832f00f9048605280a700f612642c94053842a082c09080530dd50996095859c84ab05ac3c7405380a60854105812105121fd20d6c381014a029c1c4807b00f2069c1974053835a014c13286cd021a09b41f68785072608741c7824d01f6)) (q (ReplayFast.packedGroup 6 0xbb41828239014e08942a789a50b6e15ec18140a784da09c44ab8852813f10a404f819700020b5421188d911a20f7c19b89a104da029a1a0c26d06810d7620c83a3092a12444e3873a86b304444cf822686ab0ed408a86230a010d0e12182ac82ff05a438682e502fd0186030829e868303ec0dd433d85da13d219dc4c10e750c86190854c86630bb41218505064318642b7431985da078a187c2ed00510c3612081ea8613078c25a81f4860f1d341ba85b48607012c285846308a50bee11f8717060a141c1ed82d5118600044634293851e0a4a14cc2fb05310826100820903550bbe0de81aa85330d741178299060e0bba17cc243139616d217bc2db08750bce20183f683030a6c0c042bf857e049a0e6c3f507e207343a342bb857a1e2a153c1e5054d0ac607d84fa845309ec1d6822906f10abe11c85d0854b09b404942938b6a13bc149427784fe09dc05542a3927a226c0958922852703441e4428d861214da13cc429095a110a12ac14d079d085617684e284231df418780aa841710841ed8300840f033c095877483eb028c1bf850483d70b6c3b941e381a6090c185850483bb170402041db82be0e420ecc2970739075e196808083a709041e041cf8a3a14943b741c9850616ba0e2c18b0641070e1d5844907f20b5431241bb874615e20d8c2450c65014e00f802101f6014a0cac2e500a9063e384826904fe02aa0c0c29d0155051620f84251305050628f8406827b034412289d68243090c068847f0c15030620d8a108147034c05840a185b6084204fc343000102761dc82f28133064c1ac409387b60c0a048c21504a900b6016850080ef0c9c105406d83c20452024c53f0091018e213845680c30e9c103404b876e262a024c34509a901161a381c280730ecc0fa402d876a26740e483f8805712dc186402985b6186a013c2e10001007604b80aa803712ac221400586fe02ba000c4290756000400283fd07410016000852f00ee054421483ab095611040c781c50082006c0ef81e3085212ac2978077038a0eac220818f0002054402080190009006e255842903b100660f581e10939001603b8001075614bc0e28429095611040c781510082106425f8411077606543038064800310a4035800080070784005400189560eac1f8852f00ee10a4220818f085e11f400c844b032a181c4fb838b05ee009c15d8039003a0a0c401835300360004030812103ca2782000c3530002000c0508005005a00a4024804506ba0a8c18c802b0c4d011633f80450ead00ae050835d06321a24382833d0056012a024c6870eda0116036850903a500a631086830ec61d743a882af099600a2016c00504f1000e02482af000618ac32386490c8a1904267802986ba0e4a001c2af0146000c327864d00c6190a001c0030786209a000c3530002012431b863d0c7218ec31a80a3012500060508353013a026400087370c261ccc39c86f10d32133c1a0802880030cf400086170e861cd4379869b099600a60ed80288003133c00086090c2217cc15281db005a1854050835d012100060a0818100021a4c1588044813b17bc33c86730cee19ec33a80938562018e1ae83fa80c3024c03185fb0d961b1c36486c506820182031c09d00c60abc26583950726173c1ec81430db60d74368409d8bfe17f42c386028127197432d85ed0cbe1984331835d0546028c18c40638dae1b7c36986e3067a01861ae813c809317a42f085e70bca161c2f5401d80ee037c146801d00a100e60138429080a018a013c4290a5e0eac2558441031e01dc1f880190c0e112c24e89f7004e06540e283cd0b11009e29184ab085212742978077075611040c7832d025e037c08b828c803312ac1d583f10a5e01dc0e284290882063c2388455028a010425d849d0a4606941a283310a5e10a41d584ab0882063c03b83f108e2051422f81c5008212ec24e81a506a6148c1a284d503c60c840ef81cf089a10bc23e835506ca009c02481bb00320be4030809f067a00e404986b30e0e1de401684cf054a0e22049c4c90966176c2ee84c509a616341778293054a024c35640398e3a1d6c37c84b30072030200cc2f90676171c2ea81b10032120425981d703ba0274049831905de030414986fa83bb132c32c86af094a1a920ebc4cb0e3e19c42528724837707140c78041039e10bc0dd833b0b8e17540d884b30eaa1aac381802d012506ee38086a90ee207743a94049838a063c02081cf03ae05e423584b30d0a1bfc3b4876503760304257809f009111ae2ec85db142a12bc060866b03a61bf20ebc7210d2a1bb40ee871a804f11ac25c84b30bb2177450a84d306761b04348802703ae1b4a25cc6e10dd21b54372866505f2132c252c2a5072511ae36c868f0d6e0774367445584ee09fc05583270972148a0a2c077028a05c21fdc2f906310cee19d84a48633132c19d8318879b041c10089c8851b0e0c1c5828c863311ac50a84a4857707ac00541d9897e127203bc3ab09560fcc214844100ee0f344ed407780ee0eac2558429088214bc0c785d708950186340868d0cae19b433781d900c101de21483ab0956110405283fb0a4612741f982bb06320dec1a2807706620a0c22a4591875626ca1fdc3ab08520fec1d04077865601dc055831900a1162602081df03c601922c3c35d0546132c1c943fb8756) (ReplayFast.packedGroup 6 0x21ba060c0eb00b601dc00d80c102ee0b640ba417782560f7c13282070b4203ec1ec82cb059e0b4429280a504da07e20bac0770036016c07580c1019e251c0ba8945127e0cc44184175800224fc00282e5127903064be80c11286162c287812301f614ec41c40c1818225aa075c05b00ee006c44f897305b225cc067832712821494290826504b2154c4de80fb10da02c40ac85af09c209b414482d5044a257a060c3df07f5016e06080770036016c0ba4073852e10641db83a302560f7c2c2852b0aca03aa02dc2c308320e8c02d81a70b16143c10b810f024604cc07d822904720ffc15a850b00e614ec40f407388320e8c14b8731072a02342b280810636123c12e405b88320edc1d1805b114a09f43c38073055a0bfc11c8999071101ce00084ab00e60b541f887c51135016e20c83b707460a5c02d83950a5615940bb812b07be03ae07583410e9d05de14b894705da0ff441881230785016e14b8001095601cc06d82d507e203ec1368723128e24f402d821482eb22741d185d702ed018e1d184ab00c6148c115817507e105de03b801b04de0e8c20c82170b1604cc287810f04520ffc11c83b7056a142c25e896d0806257439e8249048e05dc1f8440381f61f6c066883487ff0004255846907e10ad615a829f06560dbc316426f818209bc49f812b07be145441a4019885212ac00c43fb842a108c29940c180ee227c1fd8077003603042c581330246143c08782c3045225dc11c854d0ac2274c06180cd106d03061de8807128204ac2eb853d12ee0bb41fe80c1026a172c14783c3106d03060a3820f018212a415543fd8e76172439f84bd05660a7a1fdc07712d10d66144859502220d641b283ff07e9078e23281e282bf26a42d04005819e0a5c11f815f000a127a1fbc3ad0bad068e00681a300810f66211841f13010f5620f896c879f065c4ea43898556012c0648193087e0e24061439587460a5c4d283950472127a1cac3b70556012c20c8193087e16141c4c4d7134d0c9e4b9880f12810be620f887084fb108c45242558472001a114c2ab04aa012a0f5c3df0202145a03bc389102222ec1c4807704fa09a4193822880ef0e2446b839500ee21f40958825019a1af429289d906f20a3c17c858311c60b0c472407791ae21ec095807711b6169c400407791ae208c29e8077048223740f588de872b235c1ca88d487130e241e683ce87130f3c33e826d10060a3c1ea838911ea06e441443d5871223da1e7c38911750e760668534872b0e74468438987120f341e74389872a0e241e788030cfa0a3c13688690372206a1e7c39510a50f3613d867c872b04b41ca43b1820203342a086bc872b0e241ca82f511aa0e7617d8822872b0e241ca839d100619f4147826d079a09641d88961037220e21e6c89b0372207a1d8c2c310060a3c09583b112ca20cc17683c3819a08321d8c803051e19f413681b9107a160c29e8557107626b44e2439d872a21ec46a825911b60e241d185cd11be01ac21488dd061a208a1cac38911a2200c33e828f04da24f40dc883087271a842ab43898712235c401828f106a227443580cd006e04ac38c85ab00610e2646b893f05eb19f428783ef05e90dfe06881b086eb090421840e981a203a21aec76b07950c6620f896280ef1cbc3078076860700dc121800685f7090421881ce85af03343ef8241086d0b0e21583b913b509be211896e84b3040413240a791b200a412c81d50036238446b80a707360f6c15684b1012507d617280008037232c13780291176235c06783bb11be208c176839f073607d418c833102b2118c00d88dc84df075446d4259877623120eac3b7005105de14380aa82b710641f94137851e08e418140f381920bea014c0291195028e1d8872a8053056c014844d11b205dc09b88bb04b2236c161831d137a0bfc4cc80cf018a030c0ea87bb0f6e237441180a301e613c212cc3db11c104de09b8259005105de0148177026d0966215836482b700a409b815b01062364470809304da07ee4f989f082ef109c1b2415b874e175a09bc8d502b60f540fd88d91176238446d83db0a5226f44df80cf015e06cc17f89990b420d5c04980b90f761edc46b81d5026e05dc137829505ae1d620fdc8d502b600a41ea825911c2236418f83db11ba07ec46b4259874a109c1d0422f863e07ea111c41f03f70e642a98577078226ec117859882b7056c46a415d8596088a0adc15d005222ec46c87110586236c06788d702b607ec11f82590eb2235a0aec15d00510b0e20f88dc82bb10ac4ed415b847e0b0c023854f051e11fc2af86e6805300a446540f382ba056c09b816e805303cc014835d085a0d921aec8d911c20ec417282a504590b7e4f2804b05560b7c2a242af80ce131c00440f391be00a445d80f300e6236c46e846511ae0c6441140f391be00a445d88d913b6208c06688d705da0abc468835d10f6085414b8557041a26f409180f30a710abe1ef8375055e0ab21bac42307be208c42980cd06ed0d961d683a08053235446f8029102a236447088d7043f0f6c1b98575063e0bb415682d3043e024a17dc2ab0b3606ea079c0fb01e5027e0ac89d68053237c04f88d511ae0bb42c888db00522372053c423117a230445f82ed05f5027e46a88d9013e235c17688dd014221ea04fc42311b2000416a809f11ae)))) (q (q (ReplayFast.packedGroup 6 0x5141da88a1045e1e9c3d588470b2e0c7c26d852d0ace26ec17f837304da0a8413982c9052a11fc2ba81b7133a00b4169823901f60d34175807d01da104c2c68129024a06641e38183079101b62518145076a0e3444e404982fe07e4102817f02ee045c14383b5076e01ac20c811b085a0d5413681fd0b96130c21a828f00921cec1f9812300da07a42c2856504be020446c4281850a091c0db4205927e05fc0fc811702fe08140bb8287076a0edc0358419085a0d540fe85cb098610d4147873b07e6048c07d858505b905fe0fd811785ca1c3406f865109ca05a40bf83ef022d08160bb8287076a01ac20c811b06aa10b413681fd0b96130c21a828f0e760fcc09180fb040a25a2117c38d114d064e4a38831128a023449f414d8e1a19440c9814d092508b6418893f04ca250a113c1050342010210cc3b50719083605d80d509fd069e09583b50072069a0f8c3b509bd069e0a284de833703ec06484d881a30f6c068419582ee07c20c9c169032905de06b820c822f0c540c9401b8036220a068c425045d006e00d88f6808b174414480870042045c2d7401b91d6011406883ff02ee006c47f816f07f5006e12b801b034e23fc21182ed042a157400084a10aea0b5418d82d282ef105402240d1827601140bb80d1033602141db83a5058a0e8448088ef11fe0f7420c813713a6137435e850d019203ec0e0c9530e51066e04288f9074a23d40e0819b10ad070647f8829048200dc19e855709d6001c064818f0805066e20c89ae81a303440224177825a23e2068c083010901164758045038205dc17680a111f901160688177008a066c47f41c181a223d20cdc2c3052e23f447a88fb05b608620bbc045027701dc47c40d191d60344022813b075a0d6209dc13b01a3011403b88f901a205dc1a0816f87be23ba09dc04500ee23e406888ff052e011403b82150ab613e400d858b10ae048c0188037105103461fb8044804b0eb41448227022208b401283f9069e070421a40458502113402280d111d61f3c3e5890111de04ac1ee83010eea268c28b89d30332066c09d853102f205ba022c4070836095c02280850746106447a88fd10ae0b6c45d810f09ee10d41f883f304da03ec1128551090a13ec414441b87fe23e220bc2971375101e1ff808503f623e21ffc50312010a061ff8257010a10b4035418f853a10641d1872905560c5414082771032063a202c7df006e0a4a201c26b04560da428543ff880a100c1ff840712060c34415440785da07640508904871f080c1c780aa880b2444281891887ff0ffc48744038806095c042842d0a31100e47c890103b223fa1ffc1d9122d07ee13d81fa83cb172439d829d03ca10e21fec2ad10fd04de2b085bb026d0fb62aa8561079f08fc3b0823487870a240fd43ab85b6251215ac2b506f10e5643983dd10c50e264bf83dd12850e06212897886cb10944b343638642251a1a0c29701d50c9e080886c80c7106403143139172020c45a413785da160c09b854c85ef0a3c285418d8f7e063427042e389360eac02242d985aa0b6c16c4287850e0b8c4ce42c985aa0b242a3822c85e71384189804e85bf108c20f898e82ef108c0bb42d9800225b2168c28909c907e60fc821f12810b36212894884bb0ebc08a83f48293090412e40238512174408885950292008a162c42508462462160c8030cfa0a3c13681b8856b0a0c1b142938e5a00c2068c41f084a245a042c8f7010a23e2046c0d106610216475808d00ee23ec48083dd11de04b447a808511fa10541d588ff093613b442b855709d6220c1bf8828810b08fc16d85070b620bb429285a311fe0eec414874d010a0992022c045044d077600681dc811b23dc47c88fb11d601dc48084250602274c1cc89d90a5211dc04688ff077620a4132c24304c9023647d88eb00ee2404212808d105101161bc82830b2a1cbc088804505e509be12180d1086e08ca132c293046509762188398828709dc13341218bea15cc1628126811b048417f402f811a00ba081c0d3048a13c432580070792040c243814284b309c4288424984e2024a115c5c9082e142a10fc3df07ba25e210bc3ed0c3a0fca106c16113dd045e08b82c083f30f7c1ed8948823710641d481bb07e2046c21a41eb8846087a0e2c4b703d5064620f82f6811706440454147828e0712002c0ad0009064e0c9838083d70eec27e41c38766111a0bbc41f122905762a7815d05fd05d6176894681830e5c060415f819e0dda097c28f041903ae17f89bb134a0b3411b40c18a220b2c16889b081632664052c9bd0edd025621189468113037c16f405b825e02544ee400580b601dc00d800511420b6445080cf112a1e1c044827d0fae0004051889d05aa226c167861a81130ddc1cc831d108e154c4de80b1015e056407d80a5011216bc270804f05121c52052c429095602940e18289113500160758077003603040ba82d908560eec25b836502be001409583df04ca096410385a101f6107c16582cf05a21494438875f03f1001621583bb06ca00120afc4ab093a065c002812b07be057a002c93d000a24fa0bac0c1085603ac02d8077003605d44a181a70a1e0eec25b849d07d6277a0bac42b02560eec25b836512c205dc3fc897b05b60f7c0ba833682ef12ac291896b093a0c6c14b83ce82eb07ac28b826d0ece) (q (ReplayFast.packedGroup 6 0x941ec831900c21fe411f82f90d16153c4d2899908fe0eec13281f680030064000802a8073046c44d402b8032000c20e802507b2036418c80610ff212dc06280c9017a02ec0b080fb005605b4063812302e20f9c0a881df093900660018039136e006201cc00302ee0e5c02380d5012a00e40918054808f000c00cc69707b1000e0d48003075e0064046893e80330ebc001811300320f7c26f8259008e0ebc0934047875e21ec423811d0419006600181130032250c035886304e2011c14b889480d708fc35d874102d203244a280c506c500660bb8257112a01540528019128a1a5c0ba80a08007044c001806b011203a416c889d12d604ac183883481d30ebc1b8800101d22284451823f0bae141c17688a481d304ac2eb812f047e04d443880e9107504d611f82db0a0e0c1c176883c825f25ec4be8129861a20e2093c2ff07320e344d28553079e2282044c113000601ac44f812b000225cc4ba82db060e20da035c941128624fc11f80010756084c147880311a1000e1d7811302ee049c1b88129083201ac044873b000602940f481d711ad04a61d78177083201ac044873b0a16048c00180a503d20a3c0eb88531046101443d4127822605dc4b48055014a00642e58975051e0b6c3e8883682270094089893d07be049644d83af0719044e089802512ca257c151889b06e2257443482ed106600dc46a8803051e0a4c11b411b817a066c05f4113875e175a075c93d071a226a062c42b018900ae215802a81330a341734001885219440b484ab00021d24170809880570eec01540c5847e0eec25b80c502da15f422c82e908c60c2c28940c5818a04fc29082e908ee0d7206ac65101aa05a4214817707520ee42378279096e05cc02040a5875204542748134811312fc246811507e5015620c873b014a172425f829f05660972001c177075207840ca8147000602ea012c025000a006c04480548127001409d40558126015401280df800a23da049c12d03520ed402a893f12d2023626f889c811300941da80df016d0156012800500360ed406f80b700a9018620f897480ab0154022806080b7044c02d81ac80c30094002801b0352018401280050036037c45183b50bae229404488a1011a207a044c025000a006c1da85d7114a0bb406f8177050e0a040448419071e12a450880a5097a0324091812f0a1501860968025000a006c06f80eb00c2046c0f880928237018401280050036037c075897312ee25d4046883680c30094002801b01d6046c14b81f110c620c44a38037042a156c27c803102461724052806082370094002801b02ee03ac06f883710da250401b812b050e0a041c7837b087e02243948239019227f206fc42901be0b940e140df876a0b9406f865102d2160205bc5d707b1020612180808127064c4a14055804a001400d80eb00aa10741ec82e50e1a194425580b680ab024c02a811b07be236208dc055004a001400d821910f5015602a88d081d70094002801b076a175a06cc41f1289024e0128005003601b61da857080ab0094002802d8352006a012c025035200b2024c10d0832188a012c12d004a00b403680df09ca0ae41728253062e27ec02a816302ce003407a80d906a5009600d8049005a024c4b480cf0ffa131c0128837113e0c0c436409380da25cc024c06d005a0124272826d0126037c27282b905ca094c18b88e101b3043c02a816303ba00340bd4049809201b4016801b028a03641ed80eb07b6050418040eb81d60a5c45040d992fe20fc12180d90ac2127c453404980921394136809312e101260a2801b005a20d44b883db0091036628f89d30edd01b6036801b01b20b9406f8239048e0a1c1c780a50246046c41b40d980da037c11c82e5005a1464041841d074e006c06c812507b611b41ed8049055a2082092c0df048e08e41de8287071e0294091883f019a030c29289d90a9a127c189411b819a177c06181590a4a0abc02a40d980da139413680d912e1045e037805481b30c7c1ed8519083a136a052c5c906da1cea040c0370726127a036c02d0a3210b41d38287050210641c784c10676142c0ea836706de043c0408435138d012618089d3014a0c72016c02d075a0364024827b0ae6049c4ce84e500d901260fc8117059a0eb4024893e822f0eb408b827b0ae6049c4ce84e5069a0afc129811704f613940fd411781b2006c08b82d1075a1cac1eb811b12f20f74092411b87be049208bc14501b2006c08d811712f20f744b9815f10d9045e0a283ad022e0f7c27388a102be211a08bc3df028a045c103896a8237036400d804511b2174411c8045028a0eb41ef812902360eec0144129808a235a06cc281050e0e3c1d6806b083204a4168817f06da1cec25380d90e5210f438583f282ff10642e585c90e8a03640e04129883201ac1d683c3085a0cec253870b042d049609282ff134a045c094826d036e08e42a6884d02be22ca094c12902be212c049884e825322c404988b4824b0eb41038517024a04042738878824b081c28b810110e9046e1fe82ad040e139c4c941179156057c4244049912a139c4a0402d8092046c0fc8049023600b408b8941076a24fc0a284e71129046e08b83b504f615cc076c127133a01b61a682bf04a500b610f8049022e01b408b8145076a00b403ec38d113d00b60d383e5022e) (ReplayFast.packedGroup 6 0x14052806907760edc03980a702820fb2053c9971326140c459407380f20014052806907760edc3ff8997084a01cc42240a580d20eec4b7406980f200040348095800a006a034c079000201a404a80a500360edc4b4896b12e2050410540a580f201a404a800100360edc4b580cf0ffa131c44e883503620b8c4354095927e02540028017013f0f744b84095800223c400b800107be0f744838077121501a603c806905da025411f84ed060a155c16a89bd08ee00d44df80cf02b20f2c231845c806b00d403c409580f200041db8095000a23ea04ac0790002006c1db8079012a027c05082fb107102864bf83db12e5027e1c48001000a01dc47983df121902561db82ed08460ab412087171071023e211892c80f301a41dd83b7073e0e6c4918925125224b411f82ed105a0c1416a83090386006a034c06900f2248c1dd83b7125624b4187892880f32494034c07912ba01e44b1807900d202161db896080d3000400d8079010a0eec0028987009a253c06788410486073c0a089d9098e169411a8009000e0f240c282eb02fa01a2042c0cf01220c8203cc079076e0004042898d07760b7c4848005132201344aa898f011e26241718877076e263400089091086073c45684c71381023e0008909000a26441ed820b0732147c4df8159027a210a042c00107760edc042801b000a260a042c97b00020e6c04781eb012a033c042409589da155c23b89ad137a08fc0008085015e08841e480fb04da104c1fa408f80022454026895b0ffe265428188b680f30eec03c841f05b600d4067808f047e1d641e2832101c6153c07d89990b42048c07380f5128d023e1dd896f05b604c441a4079876e25ac1db83bb00f221140008913000a265c0688993083e01ca03cc3b7025101ce002899706ea05240e783dd12b101361ee801680670a2c1344017809a01cc01983990aa6005c44e812b0a2e081c3ba80fb01e625aa026c017005e00ee002880a8067005c017c00111ed005e0398035009a0e6418e89bd002e0254047881f0a2e04040a4881a802f005c46c8079002f005c18e89bd073200bc01d881e802f005c28b8033064d005e44f8017108d023e17f89990732131c4ec80cd05ae0ddc423404d809a00d4002841507ad01360398035009a0e6418e89bd011e025601d881f005e208a047c31d137a0e642a9808f0202145c29c881e811f21c40e9881a80f30d0443d403385fe26642cb852d073215a41af89d90256145c14b8417093e156407785310d7a126407f80fd00660cd41ad823d047607440bc879d0f3210ca026c035000a051201ac001003500be04385970a5a0e641af812b0a2e03bc07d8197003e277401a802e80770334120809f00f1005e18e89bd073215a4266810106ee16cc1388015002e27ac29c80b301960a4401d8339036a092c02640738002006c012889b00e6235441983b1056a21a2039c0251136000400d800512ba257c1b2820700e62582046c001014d022e1d2857e8113000447a407d87b6229a035c27b0ae607ec076406184d60ca4115405590e60f6c436401987ba20fa001c019000501260b081168073058404580bc80030ebc0004019821203da001c00d01f2089c07a40018002000c08680be80030ebc0b4800300020064000800302d2012200cc10d011e188c0aa854a80070004001814507661cac1eb400b88320ea431180b500320452001c00b00aa000c0b483b3000200944b383dd0071000e02a800b000605a435d86510192000403083dd072a20fc4538037025627fc4b8406182d20ecc08d881f0292227202ac025127a002c32880c90e1a0ecc08e872b10c624fc4a38831067a09042ab84eb0d4d002e00080250016015403083dd12cd01860128055024a002a02ac00b0006000402a83dd130620fc1d7837105b625c41ca82410fa20f04147854f0aa2266424288a704ce04ac13682b10ad5015600583af0732154c1c6881f11460f04120889c8017000c012893d0756009449e894510620ebc1b8893f10c60c3412087d1128e0f0414788950776153c01b89a508f6266423f8007045a03240bb85cb0b9202f400580ba8033063c2e5400380061c3408e801900aa0f7c001865101921c3407d84d900c201ac124884680d7000c012870d01f6006402a865101920f7c26c889a80c3006402a83df00020094439825912cd015600180190e1a03ec0128055063e0f6c49e8863106209c44f5856309e613ec44a40199282000c32880c90e1a03ec03583dd09b2227a001c3af00060184044807d0032023408e88dd054a16ba046c6bb0e820564064831f07ba14a405c84df073206444d68577078216641ab844f053101f6030808907ba01f2044c06100d6000426f88a680d700044bc406180aa000c4a0831f07b62514111893e80ab00044a44047810e27a403f402b804a24f200cc3af0032000c4b4886b000207e412c4019800207e4001801912ea09644384019800207e400c838d03f2227c068825910e500664a480d11281000e000802503f203aa000c3af0006107400080190216059405b870d0ca204140ce808b034500660018397016e05a42eb8095023609f2000c019136e00640b4800100060e5c49f811b1139006600083d5000500060008019023a1c3200cc001000600941ec8319008e1fe43a580c4800300044db80190006))) (q (q (ReplayFast.packedGroup 6 0x1844b54013800e003c096895c800f006400680fb00620124057851d001e0dd400380230006146c4cc80c3024603e40d0847b134a0444087812d10d209bc01b806112c1001e007812d1135000e00680fb003200c402480af0a3a133428d847b00460444072800f04ae000c015886107c224d401b84fb002615b41ba800705520cfc13a4003801e003407d80190062008c0888049015e1474266892506ea000c136827b0096005442e40038032003407d8031009202bc28e800f0046146c4928375021e000c07c81a1134a099c1478391046608e411481211261000e007800d01f600c40118111009202bc28e8003025a012a001c02302660034078810f001e01cc07d801900620124057851b08f60444083803d0006015406e806184aa08a202ac5f90916120c24486010c0618141f582a70e8d012e00c804b06ea222c01b885e8097222401b885c80930064018800f01a603340648073009224a2011c031001e006403980230192034c066804912420f7449b4049874610641558a11031e0c540a14023801e0064018800d01f602bc28d851d1332008c1ee802b0d7a24d41ba812d126500ae00680fb003200c4057851d001e22bc1ba812d1151008e00680fb003200c4057851d001e008c44c8375025a225a011c00d01f6006401880af0a3a003c015891f06ea008a015c00f056a003c00680fb006204b400c80af0a362664061851d099a11ec4d2802b04da13ec43382d710c900ae007800d01f600c4015816d025a02bc28d89990186048c28e855300e6000c133826905360c8c01a8181009201c402881cb00ea08040a8806508160bc421c4049842200644cc80c308f6269416a83110096012416b8950809300644a682fd129500ae1ce8018801f000c007802b001a0444018800500aa00ac0188061004a0122030c005003200dc03e4049801a00640158031019a03ec29c851b1332030c09180f90342073c263810f000e08e4114821b003100c6001801a8057006400683970102249c04881110b16216c0918887006e249414b806b006224a41df82c3026e24b2011c12d12390036001802300360034026801900920334030802b00da0f7445386bd025a14941ba896680db018400c80cd112a251c036886306f20a0c096828f037624f40ed838880db018400c8037004a24f412083930a9900ae02680610092006400d80cd07761c440e4839500da225401b802b07560904318877e80db00641ee83b1114d018604f893e8093012448d404d803201dc1e680a680470034001800f83f2006c0028080801b000c00c810f0a1e0034107801b001e0e8c20c83b7009a056c0dd847507a60f441a8826d0192062411c82b9013a018404881cf098e154c0038221004501860dd826d003203d4091850f00c20a3c036809b004627f2036c019044206e42a981cf1249003e07a801b0246006406e825b00da087404980a105c6093c10d86b5001e073c443803710b5003e00c855306ea0884007886a8143039400c80910bbe073c06184c70aa614844de84770a7206cc08180a08127087400c80930122073c2638007048a0282049c01905c600f4127821b0bf501b600c80f50136073c4ec8093014a01b44ae40a5804a02ca011c019014a01f401b80b300460152059c96707b6257a049c0f50246006404989fd014a02cc01180b500fb01f444f40b5803200dc24f886c8167226c24f895e814b03d400c82e300da226c01b88688137024403689228127006410d8243014201b61d6827b013617d2006c0f5021e0032001c0010352246c001806d000201261ee892e8007012400180010103249c1ef891a8093000400c80a50192062c06b86bb009206a404980b307be21644908081123d02ce000892680930124036c06d00020064053c92305822492024c06d014a062c35d80d70192000402481a905aa029c48e83dd1265029e00c80b307ba218449b80a7112502ce42c8921110a029e0d884d10e9902961d78548812722141ef888c810b07142be406b80320a5c12180310e5a127a00cc019106e02141ed883e805300d40144019905a01ac41c88350002006c00c87ff012501ae0358093804a20ca035c835003202141cb809303ca048c41e81371046274c03540938002006c20c801907460214041883b05b6208c039810f09ee013421a80fb07e209b413b822508e6155409c872880d7030c0358060812324bc1ed892680ef000403b4085810a06a400c4085905a00144144019905a000400c800502de20b40008093003101ae064818e803300644184063896e018a026c15b0c3a06ea01ac035004a0134035801a80f304b4493406b924a01ac1db807905da24ac49481e3105901e61dd892c80d701ac0fa803480d7249401a807904f60e6c272806a80f3013401a83bb076e0e7c1cd89270122021417680a511da20bc0f18079127102961ed81d906862072048c93b0a062242042c93703b2223a03cc2e5061101ce14e89cc809b0134493812d0069013649283bb006a023c1db814d125224b4416892b05da0cc422880c907be07cc086891a806b01a403c804d010a00d2026c07900d201cc026893c80e701a41dd807312c90216002896680e701a403c80730002006c4ae81410ac202442a64073810a01a6034807900020eec47f806900f20eec0398947000a01344c2407380f2) (ReplayFast.packedGroup 6 0x20e40038005001620ec00b826d04d210641d181cc8017001c00980050116107400589d9074a020c411883d00e6160c15382f68033004c00380270a06207a006c0130482003401e800d04820b3c182400d85960904163800c801f006400788ee8033000448d400f802a00141668019004a003c49e894910c6092400e4019802a009400c893c801f003c46840199062013449f4015800e246c00c8013000e007c00a841f084a023c495892f010624a411f803f134a08d411982e9051e021200ac019003e004c00a8927009a20b200cc079002b008c009801500aa221a00ac015083e1094495892303ea24ba00ac2710182012a009c013000e0094010895d10d6001c00a80770052202c00c4029805e001a00ac007000223dc0038005005600542b38969005225c2015c03b000d00a618f8038804f00044148005107d008e01388ca8043003c46b401f8006248a009c013127d00660048834802300940034009800e00640588008800f249400f8927110e0a5c4658021105a001c176892d0146248c1208033004d001e492801f124e221c14b88cb0042001c497831f03b2004449685650146269449182410461008601680ad003e00a4003892b083e249400f8927125e0c7c02b8886803f007c46582f5105a24bc212804d1249007e0968922800f001c01083a3003e248c011867d0b9a09b4047805d0a7a24aa011c01f000e248c007885b124e09c40308007124e003c42d801f124609c4011802100c624b401b888680430084011c9250002037a010c007003e248c4948021124e008c013c00f10b5008e11f8271009200ac18d808f083e12dc291892a8043007c2308922803f00944928025003e07d4495401f875a0f34493841f00a2221a00ec0031281004e0018924801f01ac007854300d2004c00f801d13ba0824021401f803e004c00780690b5e150c0358021068a02ac1b589dd05de0804021401f801e007c17980230f7e0b8423384fe8047008c02c89dc8047004c00782f300d60bbc10084fe8043004c035807f037a011a009c00f00d216bc0108345065602ac009820300d9004e00785af04da007c010832d000e249c18d80130ac626b40348345065602ac013805f05aa08944914021810e01ec010801d801e01a42d784e105e60d2c00e402180fe06940cf800f0a86007c010804102d6055c06d4021801e083c27f400f80d600840fe800f00fe0694023400f856a007c03580fb063600d41b5832b13ba065c022826d0036008c0ac80310d860b340074031870200c2011c06b01f60ad418d803506d627740cb804504da0a2419584e105aa013c1c0802312bd013e36182cd004624f2022c03506fa011201ac035070a0d14022c0870b8900c60188940806b0ad401081fd00b606944ee81ed008a00d42148444806b07fc0fe801f02d6019a010c11f003e006c07d8087009e0564010806f02c61efc02282d50f7a0b9c1c585c504da283c18c800e8043007c027805300d61d14043816b008227ec0108151012e07bc032829f0069016e035805a809f014c04b806b0e8a021c270804f05e61ef403780ab008200840a88065856600d202dc32f008d014e0358745010e277403d8197037e06ac18d832d092e0c941958007124e016c17980ab00a6246a02dc08700f627740df806b03560c940d7806f030e058c3df8045013100d601a840c803f021c02d811d003d016e02d82bd00e1016e02d806b0b5e008408c804700860e141be8777065d016e032838b00ea016c2a1807182a61d02032c071010e01d402d85af00d202ac1a5834500ca1efa03ac06f02c2013a038c08706560d82036c0710f7d01ae08885430b5e0aec2ca40698a860af42d7405380a6094415b840e80cf138438a804e80cb016403d4021810e00840a785ae80c3005c495405f831a071c270405d85b6008a00bc2db083e008a001c003002d015e001841680ab000c1a040518006139a026c0030291012e00182588093000c4dc403f8006057201ec0030b1d00e600189ea806f000c0544033800611e2018c003134100ae00185d28047000c19b401980060c7200ac0030b2d004e00182608023000c131400f80060e1a006c0030a4d002e00183988013000c17f400780020252001c0090006001c0568028800f0024001808d000d00260068003001600cc3be899d001a000c0078009002224f2005c009001a000c13d800b00230f74473400b801e002413d893c80130034001800904ce09a414d803500660e0c3be834706921714008801b075e164c01c805707e201440b4800b0f22100402e805f08b610b2008c00900060064133829b04d2003401983490b8a00441ee88cf11020ec442a40118012099c14d8269001a000c01983490b8a00fc007821d0706093414788c90032234c4288375048206e428e85a900210026006800f04fe09b400180190012004c0dc828f04d620242854009843a01a4007800304fe09b400c800d002609040dc8221051e153c13587af08f60ccc1b4836b082210240a583e907c603840f380bb00ca006c0338009019a034c466401391a60f74474400f8026003c0034013825a000c46a400f803206a400d81cf00060dd446b400d80ee001e4658003801e013400680310046012400180070026006407d80af0a362664061812301f2068423d8111021e2274435837f006e)) (q (ReplayFast.packedGroup 1 0xc007800b0002001c006800506ca0024419400d801e001c0128001001e0224003400b8022003a000c00f001a001c000801b003220dc00380130ffe) (ReplayFast.packedGroup 0 0x2a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16342 : (runProg 6 (evenMask 217) (s16342,get4 s16342 0) p16342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h89 h105 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s16342 := ⟨⟨⟨⟨⟨⟨Z158,(R (R Z6530 u25 25) u89 89),Z158,Z158⟩,(R u96 Z1645 96),(R u119 Z2821 119),Z4794⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7081 u13 13) u71 71),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1959,Z3113,Z5170⟩,⟨⟨Z1101,(R (R Z7521 u25 25) u89 89),Z1101,Z1101⟩,(R u48 Z2254 48),Z3395,Z5575⟩,⟨⟨(R u32 Z1430 32),(R (R Z7730 u25 25) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2476 112),Z3721,(R (R Z5978 u68 68) u83 83)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z6746 u68 68) u71 71),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u49 Z2904 49),Z4885⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7122 u25 25) u71 71) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2032 48),(R Z3156 u117 117),Z5289⟩,⟨⟨Z1142,(R Z7572 u83 83),Z1142,Z1142⟩,Z2329,Z3498,Z5692⟩,⟨Z1506,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3794,(R (R Z6110 u13 13) u71 71)⟩⟩,⟨⟨⟨(R Z403 u71 71),(R Z6846 u68 68),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1822,Z2993,Z5029⟩,⟨⟨Z941,(R Z7405 u13 13),Z941,Z941⟩,(R u112 Z2074 112),(R u119 Z3254 119),Z5361⟩,⟨⟨(R u32 Z1219 32),(R (R Z7635 u25 25) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2364 48),Z3614,Z5778⟩,⟨(R u96 Z1548 96),Z2646,Z3861,(R (R Z6314 u13 13) u99 99)⟩⟩,⟨⟨⟨(R u75 Z548 75),(R Z6970 u83 83),(R u75 Z548 75),(R u75 Z548 75)⟩,(R (R Z1896 u5 5) u33 33),Z3051,Z5082⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R (R (R Z7443 u13 13) u25 25) u89 89),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,(R u74 Z2178 74),Z3333,Z5407⟩,⟨⟨(R u74 Z1347 74),(R (R Z7691 u25 25) u89 89),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2410 48),Z3651,Z5846⟩,⟨(R u96 Z1600 96),(R (R Z2705 u54 54) u55 55),Z4733,(R Z6410 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6548,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1649 96),(R u119 (R Z2834 u117 117) 119),Z4816⟩,⟨⟨(R u74 Z715 74),(R (R Z7097 u71 71) u83 83),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u118 Z1969 118),Z3120,Z5188⟩,⟨⟨Z1126,(R Z7536 u99 99),Z1126,Z1126⟩,(R u112 Z2269 112),Z3439,Z5597⟩,⟨⟨(R u96 Z1444 96),(R Z7773 u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2480 112),Z3760,(R (R Z5994 u68 68) u99 99)⟩⟩,⟨⟨⟨Z309,(R (R (R Z6795 u25 25) u68 68) u89 89),Z309,Z309⟩,(R (R Z1761 u66 66) u97 97),(R u113 Z2924 113),Z4902⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7136 u71 71),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2041 48),(R Z3184 u54 54),Z5301⟩,⟨⟨Z1159,(R (R (R Z7582 u25 25) u83 83) u89 89),Z1159,Z1159⟩,Z2336,Z3517,Z5707⟩,⟨(R Z1513 u89 89),(R u113 Z2552 113),Z3823,(R (R (R Z6126 u25 25) u71 71) u89 89)⟩⟩,⟨⟨⟨(R u74 Z498 74),(R (R Z6892 u71 71) u99 99),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1858,Z2997,Z5040⟩,⟨⟨Z989,(R (R Z7411 u13 13) u83 83),Z989,Z989⟩,(R u41 (R u9 Z2090 9) 41),(R u48 (R u32 Z3274 32) 48),Z5378⟩,⟨⟨(R u96 Z1235 96),(R (R Z7642 u25 25) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2378 112),Z3618,Z5801⟩,⟨(R u96 Z1558 96),(R (R Z2651 u50 50) u51 51),Z3874,Z6354⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),(R (R Z6982 u25 25) u89 89),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3068,Z5107⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z7460 u13 13) u99 99),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,Z2189,Z3341,Z5417⟩,⟨⟨(R u74 Z1353 74),(R (R (R Z7697 u25 25) u89 89) u99 99),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2430 112),Z3668,Z5852⟩,⟨(R u96 Z1606 96),(R u118 Z2776 118),Z4745,(R (R Z6450 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z267,(R Z6592 u99 99),Z267,Z267⟩,(R u96 Z1653 96),(R u119 (R Z2839 u117 117) 119),Z4860⟩,⟨⟨(R Z748 u13 13),(R (R Z7105 u71 71) u83 83),(R Z748 u13 13),(R Z748 u13 13)⟩,Z1978,Z3138,Z5206⟩,⟨⟨(R u118 Z1131 118),Z7544,(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u112 Z2280 112),Z3456,Z5642⟩,⟨⟨(R u96 Z1456 96),(R Z7795 u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2484 112),Z3764,(R Z6020 u68 68)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R (R Z6818 u25 25) u68 68) u89 89),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R (R Z1787 u3 3) u33 33),Z2956,Z4971⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7146 u71 71),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u48 Z2050 48),Z3211,Z5311⟩,⟨⟨(R u119 Z1178 119),(R Z7591 u83 83),(R u119 Z1178 119),(R u119 Z1178 119)⟩,(R Z2343 u105 105),Z3525,Z5752⟩,⟨(R u32 Z1523 32),(R u113 Z2556 113),Z3829,(R Z6138 u71 71)⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6934 u13 13),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R (R Z1868 u68 68) u99 99),Z3018,Z5053⟩,⟨⟨Z999,(R (R (R Z7423 u13 13) u25 25) u89 89),Z999,Z999⟩,(R u41 (R u9 Z2102 9) 41),(R u112 (R u96 Z3300 96) 112),Z5393⟩,⟨⟨(R u96 Z1242 96),(R Z7652 u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2388 112),Z3635,Z5819⟩,⟨(R u32 Z1573 32),Z2675,Z3878,(R (R Z6360 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u75 (R u74 Z595 74) 75),(R (R Z6989 u25 25) u89 89),(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,Z1931,Z3081,Z5137⟩,⟨⟨Z1070,(R Z7503 u99 99),Z1070,Z1070⟩,(R u75 Z2225 75),Z3359,Z5544⟩,⟨⟨(R Z1385 u11 11),(R (R (R Z7704 u25 25) u89 89) u99 99),(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u112 Z2437 112),Z3697,Z5862⟩,⟨(R u32 Z1628 32),(R u118 (R Z2781 u117 117) 118),Z4760,Z6470⟩⟩⟩,⟨⟨⟨⟨Z288,Z6704,Z288,Z288⟩,(R u96 Z1657 96),(R u119 (R u118 Z2867 118) 119),Z4867⟩,⟨⟨(R Z774 u71 71),(R (R Z7109 u71 71) u99 99),(R Z774 u71 71),(R Z774 u71 71)⟩,(R Z2002 u55 55),Z3150,Z5270⟩,⟨⟨Z1138,Z7566,Z1138,Z1138⟩,(R u112 Z2287 112),Z3488,Z5671⟩,⟨Z1475,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3771,(R (R Z6057 u25 25) u89 89)⟩⟩,⟨⟨⟨Z377,(R (R (R Z6833 u25 25) u68 68) u89 89),Z377,Z377⟩,Z1818,Z2965,Z5015⟩,⟨⟨Z927,(R Z7172 u71 71),Z927,Z927⟩,(R u112 Z2067 112),Z3249,Z5338⟩,⟨⟨(R u32 Z1210 32),(R Z7631 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2352 48),Z3572,Z5772⟩,⟨(R u32 Z1534 32),(R u113 Z2603 113),Z3854,(R (R (R Z6306 u13 13) u25 25) u89 89)⟩⟩,⟨⟨⟨(R u75 (R u67 Z543 67) 75),(R Z6959 u83 83),(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,Z1874,Z3047,Z5072⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R (R (R Z7436 u13 13) u25 25) u89 89),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,(R u41 Z2141 41),Z3320,Z5402⟩,⟨⟨Z1307,Z7676,Z1307,Z1307⟩,(R u48 Z2403 48),Z3644,Z5836⟩,⟨(R u32 Z1579 32),Z2680,Z3882,(R Z6402 u83 83)⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),Z7010,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1954,Z3103,Z5153⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R Z7514 u25 25) u89 89),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,(R u48 Z2243 48),Z3385,Z5564⟩,⟨⟨(R u32 Z1418 32),(R (R Z7711 u25 25) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2471 48),Z3708,Z5871⟩,⟨(R u32 Z1640 32),(R u118 (R Z2785 u117 117) 118),Z4788,(R (R (R Z6500 u25 25) u89 89) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,(R (R Z6532 u25 25) u89 89),Z160,Z160⟩,(R u96 Z1646 96),(R u119 Z2823 119),Z4797⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R (R (R Z7084 u25 25) u71 71) u89 89),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,(R u118 Z1960 118),Z3114,Z5174⟩,⟨⟨(R Z1119 u54 54),Z7523,(R Z1119 u54 54),(R Z1119 u54 54)⟩,(R u48 Z2255 48),Z3433,Z5576⟩,⟨⟨(R u32 Z1431 32),(R (R Z7731 u25 25) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2477 112),Z3756,(R Z5982 u68 68)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R (R Z6782 u13 13) u25 25) u68 68) u89 89),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u49 (R u41 Z2907 41) 49),Z4888⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7125 u25 25) u71 71) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2035 48),(R Z3157 u117 117),Z5290⟩,⟨⟨Z1148,(R (R (R Z7578 u25 25) u83 83) u89 89),Z1148,Z1148⟩,Z2330,Z3500,Z5702⟩,⟨Z1507,(R u118 (R u113 Z2549 113) 118),Z3799,(R Z6114 u71 71)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),(R (R Z6853 u68 68) u99 99),(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,Z1828,Z2994,Z5032⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7408 u13 13),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 Z2076 112),(R u119 Z3255 119),Z5362⟩,⟨⟨(R u32 Z1221 32),(R (R Z7637 u25 25) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2375 112),Z3615,Z5784⟩,⟨(R u96 Z1549 96),Z2647,Z3866,(R Z6318 u13 13)⟩⟩,⟨⟨⟨(R u75 (R u67 Z556 67) 75),(R (R Z6971 u25 25) u89 89),(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,(R (R Z1897 u5 5) u33 33),Z3052,Z5086⟩,⟨⟨(R Z1041 u68 68),(R Z7447 u13 13),(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R u74 Z2180 74),Z3335,Z5413⟩,⟨⟨(R u74 Z1349 74),(R (R Z7694 u25 25) u89 89),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u48 Z2411 48),Z3661,Z5848⟩,⟨(R u96 Z1601 96),(R u118 Z2772 118),Z4737,(R (R Z6414 u83 83) u99 99)⟩⟩⟩,⟨⟨⟨⟨Z247,Z6560,Z247,Z247⟩,(R u96 Z1650 96),(R u119 (R Z2835 u117 117) 119),Z4817⟩,⟨⟨Z721,(R (R (R Z7098 u71 71) u83 83) u99 99),Z721,Z721⟩,(R u118 Z1970 118),Z3125,Z5191⟩,⟨⟨Z1127,(R Z7538 u99 99),Z1127,Z1127⟩,(R u112 Z2273 112),Z3451,Z5616⟩,⟨⟨(R u96 Z1450 96),(R Z7775 u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2481 112),Z3761,(R (R Z5996 u68 68) u99 99)⟩⟩,⟨⟨⟨Z310,(R Z6798 u68 68),Z310,Z310⟩,(R (R Z1762 u66 66) u97 97),(R u113 Z2930 113),Z4914⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7139 u71 71) u99 99),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2044 48),(R u118 Z3189 118),Z5302⟩,⟨⟨Z1160,(R (R (R Z7585 u25 25) u83 83) u89 89),Z1160,Z1160⟩,Z2337,Z3519,Z5745⟩,⟨(R Z1514 u89 89),(R u118 (R u113 Z2553 113) 118),Z3826,(R (R (R Z6127 u25 25) u71 71) u89 89)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z6893 u71 71),(R u74 Z501 74),(R u74 Z501 74)⟩,(R Z1865 u99 99),Z2998,Z5041⟩,⟨⟨Z990,(R (R (R (R Z7412 u13 13) u25 25) u83 83) u89 89),Z990,Z990⟩,(R u41 (R u9 Z2093 9) 41),(R u48 (R u32 Z3280 32) 48),Z5380⟩,⟨⟨(R u96 Z1236 96),(R Z7643 u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2385 112),Z3619,Z5813⟩,⟨(R u96 Z1559 96),(R (R Z2652 u50 50) u51 51),Z3875,(R (R Z6357 u25 25) u89 89)⟩⟩,⟨⟨⟨(R Z590 u11 11),(R (R (R Z6983 u25 25) u89 89) u99 99),(R Z590 u11 11),(R Z590 u11 11)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3074,Z5108⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R (R Z7490 u25 25) u83 83) u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,(R u41 Z2191 41),Z3351,Z5507⟩,⟨⟨(R Z1355 u89 89),(R (R (R Z7699 u25 25) u89 89) u99 99),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2431 112),Z3670,Z5857⟩,⟨(R u96 Z1607 96),(R u118 Z2778 118),Z4749,Z6454⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z6662,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R u96 Z1654 96),Z2840,Z4861⟩,⟨⟨(R Z749 u11 11),(R (R Z7106 u71 71) u83 83),(R Z749 u11 11),(R Z749 u11 11)⟩,Z1984,Z3141,Z5225⟩,⟨⟨Z1133,Z7555,Z1133,Z1133⟩,(R u112 Z2281 112),Z3460,Z5651⟩,⟨⟨(R u96 Z1457 96),Z7806,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2485 112),Z3765,(R Z6030 u71 71)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R Z6829 u25 25) u68 68) u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2958,Z5001⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7161 u71 71),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u112 Z2058 112),Z3234,Z5312⟩,⟨⟨(R u119 Z1189 119),(R Z7596 u83 83),(R u119 Z1189 119),(R u119 Z1189 119)⟩,(R Z2344 u105 105),Z3528,Z5761⟩,⟨(R u32 Z1530 32),(R u113 Z2557 113),Z3830,(R Z6294 u13 13)⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R (R (R Z6935 u13 13) u25 25) u89 89),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R (R Z1869 u68 68) u99 99),(R Z3020 u51 51),Z5055⟩,⟨⟨Z1005,(R (R Z7425 u13 13) u99 99),Z1005,Z1005⟩,(R u41 (R Z2104 u33 33) 41),(R u112 (R u96 Z3306 96) 112),Z5395⟩,⟨⟨(R u96 Z1244 96),(R Z7654 u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2389 112),Z3639,Z5826⟩,⟨(R u32 Z1575 32),Z2676,Z3879,(R Z6366 u99 99)⟩⟩,⟨⟨⟨Z647,(R (R Z6991 u25 25) u89 89),Z647,Z647⟩,Z1933,Z3086,Z5149⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z7506,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,(R u75 Z2234 75),Z3372,Z5547⟩,⟨⟨(R u75 Z1405 75),(R (R Z7706 u25 25) u89 89),(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u48 Z2457 48),Z3699,Z5867⟩,⟨(R u32 Z1632 32),(R u118 (R Z2782 u117 117) 118),Z4774,Z6486⟩⟩⟩,⟨⟨⟨⟨Z289,(R (R (R Z6720 u25 25) u68 68) u89 89),Z289,Z289⟩,(R u96 Z1658 96),(R u119 Z2873 119),Z4868⟩,⟨⟨Z777,(R (R (R Z7118 u25 25) u71 71) u89 89),Z777,Z777⟩,(R u119 Z2006 119),(R Z3152 u117 117),Z5273⟩,⟨⟨(R u118 Z1139 118),(R (R (R Z7567 u25 25) u83 83) u89 89),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2295,Z3489,Z5680⟩,⟨Z1481,(R u113 Z2506 113),Z3773,(R (R Z6058 u25 25) u89 89)⟩⟩,⟨⟨⟨Z378,(R (R (R Z6836 u25 25) u68 68) u89 89),Z378,Z378⟩,Z1819,(R Z2970 u50 50),Z5017⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R (R Z7400 u13 13) u25 25) u89 89),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R u112 Z2070 112),Z3250,Z5353⟩,⟨⟨(R u32 Z1212 32),(R Z7632 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2360 48),Z3575,Z5773⟩,⟨(R u32 Z1535 32),(R u119 (R u113 Z2612 113) 119),Z3857,(R (R (R Z6307 u13 13) u25 25) u89 89)⟩⟩,⟨⟨⟨(R u75 Z545 75),(R (R (R Z6960 u25 25) u83 83) u89 89),(R u75 Z545 75),(R u75 Z545 75)⟩,Z1879,Z3048,Z5078⟩,⟨⟨(R Z1037 u83 83),(R (R (R Z7438 u13 13) u25 25) u89 89),(R Z1037 u83 83),(R Z1037 u83 83)⟩,(R u41 Z2144 41),Z3326,Z5404⟩,⟨⟨Z1322,Z7685,Z1322,Z1322⟩,(R u48 Z2405 48),Z3645,Z5837⟩,⟨(R u32 Z1580 32),(R u49 Z2698 49),Z3883,(R Z6404 u83 83)⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R (R Z7071 u13 13) u25 25) u71 71) u89 89),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u118 Z1956 118),Z3104,Z5155⟩,⟨⟨Z1095,(R (R Z7516 u25 25) u89 89),Z1095,Z1095⟩,(R u48 Z2247 48),Z3388,Z5565⟩,⟨⟨(R u32 Z1420 32),(R (R Z7720 u25 25) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2473 112),Z3710,Z5907⟩,⟨(R u32 Z1642 32),(R u119 Z2818 119),Z4789,(R (R Z6502 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,(R Z6534 u99 99),Z161,Z161⟩,(R u96 Z1647 96),(R u119 Z2830 119),Z4798⟩,⟨⟨(R Z697 u10 10),(R (R Z7095 u71 71) u83 83),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u118 Z1962 118),Z3115,Z5177⟩,⟨⟨Z1122,Z7530,Z1122,Z1122⟩,(R u48 Z2259 48),Z3434,Z5582⟩,⟨⟨(R u32 Z1432 32),(R (R Z7732 u25 25) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2478 112),Z3758,(R (R (R Z5986 u25 25) u68 68) u89 89)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6783 u13 13) u68 68),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u49 (R u41 Z2910 41) 49),Z4893⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z7126 u25 25) u71 71) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2038 48),(R Z3179 u54 54),Z5291⟩,⟨⟨Z1149,(R (R (R (R Z7579 u25 25) u83 83) u89 89) u99 99),Z1149,Z1149⟩,Z2331,Z3505,Z5704⟩,⟨Z1508,(R u113 Z2550 113),Z3800,(R Z6122 u71 71)⟩⟩,⟨⟨⟨(R Z405 u68 68),(R Z6872 u68 68),(R Z405 u68 68),(R Z405 u68 68)⟩,Z1834,Z2995,Z5036⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7409 u13 13),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u41 Z2084 41),Z3260,Z5374⟩,⟨⟨(R u96 Z1229 96),(R (R Z7640 u25 25) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2376 112),Z3616,Z5785⟩,⟨(R u96 Z1556 96),Z2648,Z3868,(R Z6320 u13 13)⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),Z6972,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,Z1899,Z3054,Z5087⟩,⟨⟨Z1042,(R Z7451 u13 13),Z1042,Z1042⟩,(R u74 Z2182 74),Z3337,Z5414⟩,⟨⟨(R u74 Z1350 74),(R (R Z7695 u25 25) u89 89),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2428 112),Z3663,Z5849⟩,⟨(R u96 Z1602 96),(R u118 Z2774 118),Z4741,(R Z6418 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z262,(R Z6570 u99 99),Z262,Z262⟩,(R u96 Z1651 96),(R u119 (R Z2836 u117 117) 119),Z4818⟩,⟨⟨Z724,(R (R Z7099 u71 71) u83 83),Z724,Z724⟩,Z1972,Z3132,Z5192⟩,⟨⟨(R u118 Z1128 118),Z7540,(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u112 Z2274 112),Z3452,Z5624⟩,⟨⟨(R u96 Z1451 96),(R Z7784 u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2482 112),Z3762,(R Z5998 u68 68)⟩⟩,⟨⟨⟨Z320,(R (R (R (R Z6807 u25 25) u68 68) u83 83) u89 89),Z320,Z320⟩,(R (R Z1763 u66 66) u97 97),(R (R Z2942 u89 89) u105 105),Z4923⟩,⟨⟨Z883,(R (R Z7142 u71 71) u99 99),Z883,Z883⟩,(R u48 Z2047 48),Z3191,Z5308⟩,⟨⟨Z1162,(R (R (R Z7586 u25 25) u83 83) u89 89),Z1162,Z1162⟩,Z2341,Z3521,Z5746⟩,⟨(R Z1515 u89 89),(R u118 (R u113 Z2554 113) 118),Z3827,(R Z6130 u71 71)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R Z6899 u71 71),(R u74 Z504 74),(R u74 Z504 74)⟩,(R (R Z1866 u68 68) u99 99),Z2999,Z5043⟩,⟨⟨Z992,(R (R Z7417 u13 13) u83 83),Z992,Z992⟩,(R u41 (R u9 Z2096 9) 41),(R u48 (R u32 Z3283 32) 48),Z5381⟩,⟨⟨(R u96 Z1238 96),Z7646,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2386 112),Z3632,Z5815⟩,⟨(R u96 Z1560 96),Z2659,Z3876,(R (R Z6358 u25 25) u89 89)⟩⟩,⟨⟨⟨(R Z591 u10 10),(R (R Z6984 u25 25) u89 89),(R Z591 u10 10),(R Z591 u10 10)⟩,Z1924,Z3078,Z5113⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7500 u83 83),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,(R u41 Z2203 41),Z3352,Z5525⟩,⟨⟨Z1360,(R (R (R Z7702 u25 25) u89 89) u99 99),Z1360,Z1360⟩,(R u112 Z2435 112),Z3671,Z5858⟩,⟨(R u96 Z1608 96),(R u118 Z2779 118),Z4752,(R Z6458 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6664,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u96 Z1655 96),(R (R Z2864 u54 54) u55 55),Z4862⟩,⟨⟨(R u75 Z762 75),(R (R (R Z7107 u25 25) u71 71) u89 89),(R u75 Z762 75),(R u75 Z762 75)⟩,Z1988,Z3144,Z5251⟩,⟨⟨(R u118 Z1134 118),Z7564,(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u112 Z2285 112),Z3465,Z5668⟩,⟨⟨(R u96 Z1458 96),Z7815,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2487 112),Z3767,(R Z6050 u83 83)⟩⟩,⟨⟨⟨Z353,(R (R (R (R Z6830 u25 25) u68 68) u89 89) u99 99),Z353,Z353⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2959,Z5013⟩,⟨⟨Z920,(R Z7162 u71 71),Z920,Z920⟩,(R u112 Z2061 112),(R Z3236 u55 55),Z5317⟩,⟨⟨(R (R Z1195 u71 71) u83 83),(R (R Z7604 u83 83) u99 99),(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,(R u48 Z2350 48),Z3564,Z5764⟩,⟨(R u32 Z1531 32),(R u113 Z2558 113),Z3842,(R (R Z6298 u13 13) u83 83)⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6945 u13 13),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R Z1870 u68 68),Z3041,Z5065⟩,⟨⟨Z1028,(R (R (R Z7434 u13 13) u25 25) u89 89),Z1028,Z1028⟩,Z2136,(R u112 (R u96 Z3309 96) 112),Z5396⟩,⟨⟨(R u96 Z1245 96),(R Z7657 u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2401,Z3641,Z5827⟩,⟨(R u32 Z1577 32),Z2677,Z3880,Z6370⟩⟩,⟨⟨⟨Z648,(R Z7003 u99 99),Z648,Z648⟩,(R Z1945 u54 54),Z3093,Z5150⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R Z7512 u25 25) u89 89),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,(R (R Z2236 u99 99) u105 105),Z3375,Z5551⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7709 u25 25) u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2461 48),Z3703,Z5868⟩,⟨(R u32 Z1636 32),(R u118 (R Z2783 u117 117) 118),Z4775,(R (R Z6494 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z293,(R (R (R Z6735 u68 68) u71 71) u83 83),Z293,Z293⟩,Z1712,Z2893,Z4880⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R (R Z7119 u25 25) u71 71) u89 89) u99 99),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u119 Z2017 119),(R Z3153 u117 117),Z5277⟩,⟨⟨(R u118 Z1140 118),(R Z7568 u83 83),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u41 Z2307 41),Z3495,Z5685⟩,⟨Z1500,(R u113 Z2508 113),Z3774,(R (R Z6059 u25 25) u89 89)⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),(R (R (R Z6837 u25 25) u68 68) u89 89),(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,Z1820,Z2973,Z5019⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z7401 u13 13),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R u112 Z2071 112),(R u119 Z3251 119),Z5359⟩,⟨⟨(R u32 Z1215 32),(R (R Z7633 u25 25) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2361 48),Z3579,Z5775⟩,⟨(R u96 Z1546 96),Z2628,Z3859,(R (R (R Z6308 u13 13) u25 25) u89 89)⟩⟩,⟨⟨⟨(R u75 (R u67 Z546 67) 75),(R Z6961 u83 83),(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,(R (R Z1893 u5 5) u33 33),Z3049,Z5080⟩,⟨⟨(R (R Z1038 u68 68) u83 83),(R (R (R Z7441 u13 13) u25 25) u89 89),(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,(R Z2162 u10 10),Z3328,Z5405⟩,⟨⟨Z1325,(R (R (R Z7688 u25 25) u89 89) u99 99),Z1325,Z1325⟩,(R u48 Z2406 48),Z3647,Z5839⟩,⟨(R u32 Z1581 32),(R u49 Z2699 49),Z3885,(R (R (R Z6406 u25 25) u83 83) u89 89)⟩⟩,⟨⟨⟨(R Z667 u73 73),(R (R Z7072 u13 13) u71 71),(R Z667 u73 73),(R Z667 u73 73)⟩,Z1957,Z3105,Z5156⟩,⟨⟨Z1096,(R (R Z7519 u25 25) u89 89),Z1096,Z1096⟩,(R u48 Z2248 48),Z3390,Z5570⟩,⟨⟨(R u32 Z1425 32),(R (R Z7721 u25 25) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2474 112),Z3716,Z5942⟩,⟨(R u96 Z1643 96),(R u119 Z2819 119),Z4791,(R (R Z6512 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6536 u99 99),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u96 Z1648 96),(R u119 Z2833 119),Z4803⟩,⟨⟨(R u74 Z702 74),(R (R (R (R Z7096 u25 25) u71 71) u83 83) u89 89),(R u74 Z702 74),(R u74 Z702 74)⟩,(R u118 Z1967 118),Z3119,Z5179⟩,⟨⟨(R u118 Z1125 118),(R Z7531 u99 99),(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R u48 Z2261 48),Z3436,Z5586⟩,⟨⟨(R u96 Z1440 96),Z7768,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2479 112),Z3759,(R Z5992 u68 68)⟩⟩,⟨⟨⟨Z308,(R (R Z6787 u13 13) u68 68),Z308,Z308⟩,Z1749,(R u113 Z2921 113),Z4899⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z7127 u25 25) u71 71) u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2039 48),(R Z3182 u54 54),Z5297⟩,⟨⟨Z1154,(R (R (R Z7580 u25 25) u83 83) u89 89),Z1154,Z1154⟩,Z2335,Z3506,Z5706⟩,⟨Z1512,(R u113 Z2551 113),Z3801,(R (R (R Z6125 u25 25) u71 71) u89 89)⟩⟩,⟨⟨⟨(R u74 Z497 74),(R (R (R Z6890 u25 25) u71 71) u89 89),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1856,Z2996,Z5038⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7410 u13 13),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u41 (R u9 Z2087 9) 41),Z3264,Z5376⟩,⟨⟨(R u96 Z1232 96),(R (R Z7641 u25 25) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2377 112),Z3617,Z5787⟩,⟨(R u96 Z1557 96),(R (R Z2649 u50 50) u51 51),Z3873,(R Z6350 u83 83)⟩⟩,⟨⟨⟨Z565,(R Z6973 u99 99),Z565,Z565⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3061,Z5092⟩,⟨⟨Z1046,(R Z7452 u13 13),Z1046,Z1046⟩,(R Z2183 u105 105),Z3339,Z5416⟩,⟨⟨(R u74 Z1352 74),(R (R Z7696 u25 25) u89 89),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 Z2429 112),Z3665,Z5851⟩,⟨(R u96 Z1603 96),(R u118 Z2775 118),Z4743,(R Z6440 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z263,(R Z6580 u99 99),Z263,Z263⟩,(R u96 Z1652 96),(R u119 (R Z2837 u117 117) 119),Z4848⟩,⟨⟨(R (R Z747 u11 11) u13 13),(R (R Z7101 u71 71) u83 83),(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,Z1977,Z3134,Z5201⟩,⟨⟨(R u118 Z1130 118),Z7543,(R u118 Z1130 118),(R u118 Z1130 118)⟩,(R u112 Z2279 112),Z3455,Z5637⟩,⟨⟨(R u96 Z1452 96),(R Z7794 u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2483 112),Z3763,(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z6817 u68 68) u83 83),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,Z1770,Z2946,Z4929⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7144 u71 71) u99 99),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u48 Z2048 48),Z3207,Z5309⟩,⟨⟨Z1165,(R (R (R Z7587 u25 25) u83 83) u89 89),Z1165,Z1165⟩,(R Z2342 u105 105),Z3524,Z5751⟩,⟨(R u32 Z1522 32),(R u118 (R u113 Z2555 113) 118),Z3828,(R (R Z6136 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z6900 u71 71),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R (R Z1867 u68 68) u99 99),Z3009,Z5052⟩,⟨⟨Z993,(R (R Z7422 u13 13) u83 83),Z993,Z993⟩,(R u41 (R u9 Z2099 9) 41),(R u48 (R u32 Z3284 32) 48),Z5390⟩,⟨⟨(R u96 Z1241 96),Z7650,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2387 112),Z3633,Z5816⟩,⟨Z1572,Z2674,Z3877,(R (R Z6359 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u75 (R u74 Z594 74) 75),(R (R Z6986 u25 25) u89 89),(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,Z1925,Z3080,Z5136⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z7501 u25 25) u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,(R Z2214 u11 11),Z3357,Z5543⟩,⟨⟨(R (R Z1383 u11 11) u25 25),(R (R (R Z7703 u25 25) u89 89) u99 99),(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,(R u112 Z2436 112),Z3684,Z5861⟩,⟨(R u32 Z1627 32),(R u118 Z2780 118),Z4758,Z6462⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6668,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1656 96),(R Z2866 u54 54),Z4864⟩,⟨⟨(R u75 Z763 75),(R Z7108 u71 71),(R u75 Z763 75),(R u75 Z763 75)⟩,Z1990,Z3147,Z5269⟩,⟨⟨(R u118 Z1137 118),Z7565,(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u112 Z2286 112),Z3467,Z5669⟩,⟨⟨Z1466,Z7842,Z1466,Z1466⟩,(R u49 Z2499 49),Z3769,Z6054⟩⟩,⟨⟨⟨Z354,(R (R (R Z6831 u25 25) u68 68) u89 89),Z354,Z354⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2962,Z5014⟩,⟨⟨Z922,(R Z7170 u71 71),Z922,Z922⟩,(R u112 Z2065 112),(R u119 Z3248 119),Z5333⟩,⟨⟨(R u32 Z1203 32),(R Z7622 u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2351 48),Z3568,Z5770⟩,⟨(R u32 Z1532 32),(R u119 (R u113 Z2602 113) 119),Z3852,(R (R (R Z6305 u13 13) u25 25) u89 89)⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z6948 u25 25) u89 89),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,Z1871,Z3046,Z5071⟩,⟨⟨Z1030,(R (R (R (R Z7435 u13 13) u25 25) u89 89) u99 99),Z1030,Z1030⟩,(R u41 Z2138 41),(R u112 (R u96 Z3310 96) 112),Z5401⟩,⟨⟨(R u96 Z1247 96),(R Z7659 u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2402 48),Z3642,Z5833⟩,⟨(R u32 Z1578 32),Z2679,Z3881,Z6392⟩⟩,⟨⟨⟨Z654,(R Z7006 u99 99),Z654,Z654⟩,(R u118 Z1953 118),Z3101,Z5151⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z7513 u25 25) u89 89) u99 99),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z2242,Z3378,Z5562⟩,⟨⟨(R u32 Z1414 32),(R (R Z7710 u25 25) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2465 48),Z3704,Z5870⟩,⟨(R u32 Z1638 32),(R u118 (R Z2784 u117 117) 118),Z4776,(R (R (R Z6498 u25 25) u89 89) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R (R Z6737 u25 25) u68 68) u71 71) u89 89),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1723,(R u49 (R u41 Z2901 41) 49),Z4881⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7120 u25 25) u71 71) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2025 u71 71) u99 99),(R Z3155 u117 117),Z5288⟩,⟨⟨(R u118 Z1141 118),(R (R Z7569 u83 83) u99 99),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u41 Z2312 41),Z3496,Z5686⟩,⟨Z1502,(R u113 Z2512 113),Z3793,(R Z6066 u99 99)⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),(R (R (R Z6838 u25 25) u68 68) u89 89),(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,Z1821,Z2991,Z5020⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R Z7402 u13 13) u99 99),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R u112 Z2073 112),(R u119 Z3252 119),Z5360⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z7634 u25 25) u89 89) u99 99),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2363 48),Z3613,Z5776⟩,⟨(R u96 Z1547 96),Z2645,Z3860,(R Z6312 u13 13)⟩⟩,⟨⟨⟨(R u75 (R u67 Z547 67) 75),(R (R Z6962 u83 83) u99 99),(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,(R (R Z1894 u5 5) u33 33),Z3050,Z5081⟩,⟨⟨(R (R Z1039 u68 68) u83 83),(R (R (R Z7442 u13 13) u25 25) u89 89),(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,(R u74 Z2177 74),Z3331,Z5406⟩,⟨⟨(R (R Z1330 u10 10) u25 25),(R (R Z7689 u25 25) u89 89),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R u48 Z2408 48),Z3649,Z5842⟩,⟨(R u96 Z1599 96),(R u49 Z2700 49),Z3886,(R (R (R Z6408 u25 25) u83 83) u89 89)⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7080 u13 13) u71 71),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u118 Z1958 118),Z3107,Z5168⟩,⟨⟨Z1100,(R (R Z7520 u25 25) u89 89),Z1100,Z1100⟩,(R u48 Z2253 48),Z3394,Z5571⟩,⟨⟨(R u32 Z1426 32),(R (R Z7722 u25 25) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2475 112),Z3719,(R Z5954 u68 68)⟩,⟨(R u96 Z1644 96),(R u119 Z2820 119),Z4793,(R (R Z6528 u25 25) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16342 ok16342)
