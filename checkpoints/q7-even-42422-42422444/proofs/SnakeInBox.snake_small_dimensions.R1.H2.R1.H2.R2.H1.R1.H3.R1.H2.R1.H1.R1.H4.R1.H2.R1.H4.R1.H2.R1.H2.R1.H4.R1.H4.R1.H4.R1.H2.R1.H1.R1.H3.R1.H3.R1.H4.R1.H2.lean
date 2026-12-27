import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s25041 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 6420169582758764707864) (lf 1155209) (lf 1155209)) (node (lf 102266259734699) (lf 1157518572118163468) (lf 102266259734699) (lf 102266259734699)) (node (lf 61028197523471) (lf 7748398197666958622728) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191877809) (lf 8560235114981610897478) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 43432789811215) (lf 7822320292945868685340) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550856885) (lf 909808493555621908) (lf 12550856885) (lf 12550856885)) (node (lf 65426781003847) (lf 9076743917160580661260) (lf 65426781003847) (lf 65426781003847)) (lf 3350935)) (node (node (lf 118209782161559) (lf 9298140892434703007788) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058205) (lf 1071946878649925665) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 9076563778673043652630) (lf 14832804045) (lf 14832804045)) (lf 3473723)) (node (node (lf 270365) (lf 9150666041026793046100) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 1044943976006484038) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 882795694703280164) (lf 66528037642281) (lf 66528037642281)) (lf 3383707))) (node (node (node (lf 1188989885655154697) (lf 7379409281792660979736) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 130303739125901) (lf 1071933684510367756) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092016033906830) (lf 7453124193896525578252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 9076843034835289964626) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9346855575561) (lf 7600959365160463040542) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307581975) (lf 765700457405693974) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 7453232281387094294542) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195157)) (node (node (lf 7969822190145161576584) (lf 1080959576537169966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516153) (lf 1157554857747251238) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 738675009069023258) (lf 14967038111) (lf 14967038111)) (lf 3408201)) (node (node (lf 125906229502117) (lf 88519813898248) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035269) (lf 1157560357721391178) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 8707628905994274553894) (lf 16040960235) (lf 16040960235)) (lf 9297843639466133225488))) (node (node (node (lf 352269) (lf 7379481339386699038744) (lf 352269) (lf 352269)) (node (lf 97318524510375) (lf 765700456868823054) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027399313) (lf 8781343810401557757964) (lf 14027399313) (lf 14027399313)) (lf 66528440393785)) (node (node (lf 7674638256168252850316) (lf 819747499614322728) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 765700457674129434) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 7453160227091591118868) (lf 14564368537) (lf 14564368537)) (lf 3440925)) (node (node (lf 119859250954395) (lf 1116992771602710582) (lf 119859250954395) (lf 119859250954395)) (node (lf 1515697) (lf 945849391041364010) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 7748515301152875118618) (lf 1810649) (lf 1810649)) (lf 3473761)) (node (node (lf 1384489) (lf 765686706262515720) (lf 1384489) (lf 1384489)) (node (lf 119860593524939) (lf 1157560360003092588) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104396091565) (lf 882798993238163498) (lf 139104396091565) (lf 139104396091565)) (lf 8855148803294062952464))) (node (node (node (lf 10537279629) (lf 8043744270026546003992) (lf 10537279629) (lf 10537279629)) (node (lf 3288702993) (lf 1107974028549603342) (lf 3288702993) (lf 3288702993)) (node (lf 64327672045589) (lf 8560054939110678544396) (lf 64327672045589) (lf 64327672045589)) (lf 14020102025498287898684)) (node (node (lf 117110136316053) (lf 7600842279266732589100) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325099) (lf 1157560354500165658) (lf 12819325099) (lf 12819325099)) (node (lf 14967070875) (lf 882786898610257940) (lf 14967070875) (lf 14967070875)) (lf 3408169)) (node (node (lf 8117414157133615890572) (lf 8043735291414593568844) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15369609413) (lf 1157540566109143108) (lf 15369609413) (lf 15369609413)) (node (lf 15638241445) (lf 9076743924857162055706) (lf 15638241445) (lf 15638241445)) (lf 3539313)) (node (node (lf 128104447402121) (lf 1107974028146950152) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 7748308125674411048968) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090799) (lf 9076743933653255077930) (lf 132507192090799) (lf 132507192090799)) (lf 7379535378184181071888)))) (node (node (node (node (lf 1220749) (lf 7526974227183351070744) (lf 1220749) (lf 1220749)) (node (lf 1417261) (lf 891789696731193356) (lf 1417261) (lf 1417261)) (node (lf 122609439695047) (lf 7453367386077380771848) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818464106941382832) (lf 9076743949046417866822) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5301985295) (lf 918820094346887196) (lf 5301985295) (lf 5301985295)) (node (lf 1482805) (lf 1157540562887917588) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 666610817961197582) (lf 65426780905495) (lf 65426780905495)) (lf 3514795)) (node (node (lf 117659959230615) (lf 1135001672554086444) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228341815) (lf 141298250973220) (lf 4228341815) (lf 4228341815)) (node (lf 16980353181) (lf 7748542320551616135190) (lf 16980353181) (lf 16980353181)) (lf 3473729)) (node (node (lf 1319069) (lf 1080981566769725526) (lf 1319069) (lf 1319069)) (node (lf 57729259970569) (lf 1157555959406379078) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551554600) (lf 909817292467552292) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 6198790635077291409424))) (node (node (node (lf 11342585993) (lf 7895918115857467949080) (lf 11342585993) (lf 11342585993)) (node (lf 6936768500368374268044) (lf 1107974028415385612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583965261) (lf 6272559594774731063308) (lf 7583965261) (lf 7583965261)) (lf 69827109511223)) (node (node (lf 44531361898505) (lf 1080950780444147742) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639143) (lf 891801246972297238) (lf 12416639143) (lf 12416639143)) (node (lf 8120901719) (lf 7748398200965493506062) (lf 8120901719) (lf 8120901719)) (lf 3162391)) (node (node (lf 32437673631771) (lf 7822320306140008218676) (lf 32437673631771) (lf 32437673631771)) (node (lf 466993) (lf 141298385190950) (lf 466993) (lf 466993)) (node (lf 761945) (lf 747682208323780634) (lf 761945) (lf 761945)) (lf 3539273)) (node (node (lf 1324087980348211239) (lf 725156514947497992) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7969930299079227113608) (lf 1157555960211685458) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1958123) (lf 9076680881059448520742) (lf 1958123) (lf 1958123)) (lf 7822122127965194256400))) (node (node (node (lf 614415) (lf 7379517368183718068248) (lf 614415) (lf 614415)) (node (lf 96218744414351) (lf 891801246435426318) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 7748371178268217606156) (lf 5839167571) (lf 5839167571)) (lf 136905775456473)) (node (node (lf 29139004497941) (lf 7822320299542938452008) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 891801247240732698) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 8707556838504631844884) (lf 1794139) (lf 1794139)) (lf 3408159)) (node (node (lf 85835946946058649289785356) (lf 8855355999663247949896) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105521) (lf 1157555957527330858) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 7748524308352129875994) (lf 1777873) (lf 1777873)) (lf 3211625)) (node (node (lf 31338833158153) (lf 891801246032773128) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 5682227753418909384712) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 8560181056392919564330) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 7527028265980833103888))) (node (node (node (lf 112710479126669) (lf 7379409283991684235292) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703057) (lf 725164212334313492) (lf 7583703057) (lf 7583703057)) (node (lf 119311307530437) (lf 7305793435686459179020) (lf 119311307530437) (lf 119311307530437)) (lf 1153060608667254972)) (node (node (lf 14295670933) (lf 819749698637578284) (lf 14295670933) (lf 14295670933)) (node (lf 1532059) (lf 882795697723179044) (lf 1532059) (lf 1532059)) (node (lf 14698504347) (lf 9076743921558627172372) (lf 14698504347) (lf 14698504347)) (lf 3522857)) (node (node (lf 52231030431767) (lf 954875279644983372) (lf 52231030431767) (lf 52231030431767)) (node (lf 1468220762757857351) (lf 1157554859760517188) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16040927463) (lf 8781713113267584204826) (lf 16040927463) (lf 16040927463)) (lf 3449251)) (node (node (lf 8560118009301034123428) (lf 1157503178955145228) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130305886822541) (lf 7453178234893030866952) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 1071950177588068394) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 7896107262643771342864)))) (node (node (node (node (lf 1613973) (lf 8855139800492854706200) (lf 1613973) (lf 1613973)) (node (lf 59926403915789) (lf 1157536164304470028) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717199) (lf 909801899304763400) (lf 131405532717199) (lf 131405532717199)) (node (lf 974931) (lf 945866980207509578) (lf 974931) (lf 974931))) (node (node (lf 113811198713999) (lf 7379454321087469649950) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025198314593222676) (lf 1157555956050935828) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976631495) (lf 6125012664882062114830) (lf 122609976631495) (lf 122609976631495)) (lf 3211529)) (node (node (lf 48929945346069) (lf 9150485876150976970798) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341855) (lf 882796797234806822) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 8560235088593331830806) (lf 6376054815) (lf 6376054815)) (lf 3195205)) (node (node (lf 29140078370853) (lf 9298239996915272777818) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 945866983227408458) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 9076743930354720194596) (lf 128108474212521) (lf 128108474212521)) (lf 6862873421732043227152))) (node (node (node (lf 13490266249) (lf 9297870665461944008728) (lf 13490266249) (lf 13490266249)) (node (lf 8707709974640019669132) (lf 725162012908371982) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448525) (lf 9076473701182937939980) (lf 14027448525) (lf 14027448525)) (lf 136905775308983)) (node (node (lf 82209907429036952849072136) (lf 7822194198753371848744) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12282290327) (lf 1157552657650221078) (lf 12282290327) (lf 12282290327)) (node (lf 8120901705) (lf 7748524301755060109326) (lf 8120901705) (lf 8120901705)) (lf 3408153)) (node (node (lf 10404369013426501156891) (lf 1135006070600597556) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564861) (lf 1157532867782803498) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 7748398207562563272730) (lf 729121) (lf 729121)) (lf 3195219)) (node (node (lf 100617059377319) (lf 725160912994074632) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443753096) (lf 1157554862176436328) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925291) (lf 945847188998209574) (lf 1925291) (lf 1925291)) (lf 6641539514444890226704))) (node (node (node (lf 1155085) (lf 7896107267041817853976) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 1157540562485264398) (lf 131403384938639) (lf 131403384938639)) (node (lf 14363033811) (lf 7453232280287582666764) (lf 14363033811) (lf 14363033811)) (lf 1153058409375531192)) (node (node (lf 1243022086335823893) (lf 918826691416653864) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16711622837) (lf 1157540563290570778) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439179) (lf 7231889370199221420052) (lf 121510733439179) (lf 121510733439179)) (lf 3227941)) (node (node (lf 85837127663781805736230924) (lf 8855365006862502707272) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734412161093) (lf 1107978977626996778) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 7748542322750639390746) (lf 1712289) (lf 1712289)) (lf 3211631)) (node (node (lf 89464347826477860678565896) (lf 945844441561317384) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551661581) (lf 9076428662987640897544) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 8560199070791429079082) (lf 1957999) (lf 1957999)) (lf 7527046280379342618640))) (node (node (node (lf 13758734477) (lf 7379472334386467536924) (lf 13758734477) (lf 13758734477)) (node (lf 16174686383) (lf 765693303332282388) (lf 16174686383) (lf 16174686383)) (node (lf 117112149942421) (lf 7748524300655548481548) (lf 117112149942421) (lf 117112149942421)) (lf 1056893)) (node (node (lf 47830836387863) (lf 8855355984270085161004) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 1157533966891794468) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 7453223278585886048278) (lf 8389369941) (lf 8389369941)) (lf 3457325)) (node (node (lf 86441664369572614550765582) (lf 1080976069211586636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179226167328839) (lf 107762944999492) (lf 179226167328839) (lf 179226167328839)) (node (lf 16577847527) (lf 7305676355290286866468) (lf 16577847527) (lf 16577847527)) (lf 3187075)) (node (node (lf 8560118009301034107016) (lf 1157507577001721868) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8707854109071898132620) (lf 693629117190586376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1076488969238724782) (lf 7748542345840383574084) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 900799098767605776)))) (node (node (node (node (lf 22541666230281) (lf 6346391613663047041048) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292645) (lf 1044923633632083980) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191291231262545068174) (lf 9076842994153359736840) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389566549) (lf 1071967769774112842) (lf 8389566549) (lf 8389566549))) (node (node (lf 113261375783055) (lf 7379508364282998194206) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685058197) (lf 725164212468531222) (lf 12685058197) (lf 12685058197)) (node (lf 135804116164759) (lf 7453223274187839537166) (lf 135804116164759) (lf 135804116164759)) (lf 3440913)) (node (node (lf 84122774184073) (lf 7822347324439237607470) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292335) (lf 909818394999078950) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 9076743922658138800150) (lf 14967070935) (lf 14967070935)) (lf 3211591)) (node (node (lf 99517413531813) (lf 1117024657439916144) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614601) (lf 1157554860163170378) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855486620552901755048) (lf 7305676356389798494246) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 7822104113566684741648))) (node (node (node (lf 110512261243017) (lf 7527028270378879615000) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049810471) (lf 738678859104550926) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432137) (lf 7305604284502109274124) (lf 14027432137) (lf 14027432137)) (lf 135805122822326)) (node (node (lf 97316511015049) (lf 8855220874082240544808) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655833) (lf 1157560354231730198) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 9076707889463073259534) (lf 16711885015) (lf 16711885015)) (lf 3522841)) (node (node (lf 120409073901723) (lf 954863185017077814) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548473) (lf 909820588183601185) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 765696606833295386) (lf 1827033) (lf 1827033)) (lf 3359067)) (node (node (lf 1035927981531660455) (lf 725164211529007112) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129206509478091) (lf 1071986461069115425) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930605) (lf 7453367404769078444074) (lf 68727060930605) (lf 68727060930605)) (lf 7600770206279531741200))) (node (node (node (lf 24740957921293) (lf 900803496814116888) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715651726) (lf 1157554856136638478) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135158341) (lf 7231889365801174908940) (lf 64327135158341) (lf 64327135158341)) (lf 16913219770)) (node (node (lf 99516339658901) (lf 9298239969427482083368) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107371) (lf 1071945232335880218) (lf 12685107371) (lf 12685107371)) (node (lf 14832853147) (lf 8781415872393642328084) (lf 14832853147) (lf 14832853147)) (lf 3162407)) (node (node (lf 6936696433977169445004) (lf 963880279876485192) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111747322053) (lf 909834887673495620) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 8560235090792355086362) (lf 1925351) (lf 1925351)) (lf 3441009)) (node (node (lf 128104447402149) (lf 1157554855733985288) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 666607519426314248) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438094895) (lf 8560235099588448108586) (lf 69826438094895) (lf 69826438094895)) (lf 7379508356586416799760))) (node (node (node (lf 2080514063) (lf 7896026204447548293148) (lf 2080514063) (lf 2080514063)) (node (lf 11879653521) (lf 882794047583322132) (lf 11879653521) (lf 11879653521)) (node (lf 972894631594852500) (lf 9076707888363561631756) (lf 972894631594852500) (lf 972894631594852500)) (lf 2105593)) (node (node (lf 1252047979033067543) (lf 8855364991469339918380) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107373) (lf 1044925284308811812) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 7453250300183650320406) (lf 14832853205) (lf 14832853205)) (lf 3359031)) (node (node (lf 8191210140627843104910) (lf 9150548944137946316878) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117661570236615) (lf 1157536168196784198) (lf 117661570236615) (lf 117661570236615)) (node (lf 16577781927) (lf 8781415881189735350308) (lf 16577781927) (lf 16577781927)) (lf 3416479)) (node (node (lf 1342104577880981547) (lf 1157515273583230988) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 61028197556295) (lf 8781397851398063046664) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991999184944) (lf 8781596042767016542276) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 1134986279391297552))))) (node (node (node (node (node (lf 1220745) (lf 6641530511643681980440) (lf 1220745) (lf 1220745)) (node (lf 128654538801323) (lf 882782497342234636) (lf 128654538801323) (lf 128654538801323)) (node (lf 114912858300615) (lf 8560054936911655288840) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057660081) (lf 8707809067571555745862) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 43433863553039) (lf 7896107269240841109532) (lf 43433863553039) (lf 43433863553039)) (node (lf 1491124) (lf 909815645347594260) (lf 1491124) (lf 1491124)) (node (lf 47834326425623) (lf 1044912087149379596) (lf 47834326425623) (lf 47834326425623)) (lf 3416479)) (node (node (lf 118209782210711) (lf 9150666019036560490540) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091061) (lf 1071946882073083940) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 7453367393773962166294) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 270361) (lf 1080980467258097748) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 1157552660871446598) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 9076680879959936892964) (lf 62129453998121) (lf 62129453998121)) (lf 3441023))) (node (node (node (lf 1188989886728896521) (lf 7526983234382605828120) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 130304007577765) (lf 1157555955514064908) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465225) (lf 7748272099076415275020) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 8781713144053909782610) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175854093) (lf 7896107270340352737310) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633159703) (lf 1157518572789252118) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 747675611254013966) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227925)) (node (node (lf 7969822190145161560200) (lf 1135002772065714222) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 516145) (lf 1157555957258895398) (lf 516145) (lf 516145)) (node (lf 14966972575) (lf 6272640667264605274138) (lf 14966972575) (lf 14966972575)) (lf 3424585)) (node (node (lf 1026919682631073957) (lf 88520082333708) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128106595131529) (lf 1157552661676752978) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941739) (lf 8781415882289246978086) (lf 1941739) (lf 1941739)) (lf 5829873768000938803216))) (node (node (node (lf 614413) (lf 7600842268271616311320) (lf 614413) (lf 614413)) (node (lf 97318524510351) (lf 1157518572252381198) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948497) (lf 693631316213841932) (lf 16174948497) (lf 16174948497)) (lf 113643749955258445950812216)) (node (node (lf 7674638256168252850312) (lf 7379535391378320605224) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 1157518573057687578) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 6272586620770541846548) (lf 16711885001) (lf 16711885001)) (lf 3473693)) (node (node (lf 119859250970779) (lf 1135007170112225334) (lf 119859250970779) (lf 119859250970779)) (node (lf 1515681) (lf 1157540564364312618) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 882790197145141274) (lf 1810641) (lf 1810641)) (lf 3514795)) (node (node (lf 22542605918217) (lf 765700456466169864) (lf 22542605918217) (lf 22542605918217)) (node (lf 128656686547147) (lf 141303217029230) (lf 128656686547147) (lf 128656686547147)) (node (lf 139104127590605) (lf 9076680883258471776298) (lf 139104127590605) (lf 139104127590605)) (lf 9297870661063897497616))) (node (node (node (lf 11611021453) (lf 1080947481909264408) (lf 11611021453) (lf 11611021453)) (node (lf 7583703085) (lf 1157560353694859278) (lf 7583703085) (lf 7583703085)) (node (lf 64327135043605) (lf 8781415867995595816972) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792886373586534460)) (node (node (lf 12147990677) (lf 8855220876281263800364) (lf 12147990677) (lf 12147990677)) (node (lf 1564859) (lf 1157516374705487908) (lf 1564859) (lf 1564859)) (node (lf 14698569931) (lf 7453376399873705295892) (lf 14698569931) (lf 14698569931)) (lf 3424553)) (node (node (lf 1302559) (lf 8855392030659290234956) (lf 1302559) (lf 1302559)) (node (lf 1026937276964864197) (lf 1044942876494856260) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676933) (lf 8707908122574102265882) (lf 15906676933) (lf 15906676933)) (lf 3252619)) (node (node (lf 128104984289445) (lf 1157560353292206088) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713566560397) (lf 6272586614173472079880) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191861423) (lf 1044928579823796266) (lf 132507191861423) (lf 132507191861423)) (lf 7527172381168909221904)))) (node (node (node (node (lf 1351821) (lf 7600761203478323494936) (lf 1351821) (lf 1351821)) (node (lf 24741897609229) (lf 891801246301208588) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717255) (lf 7748524298456525225992) (lf 131405532717255) (lf 131405532717255)) (node (lf 9445818463007429755056) (lf 8560235117180634153034) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 43433863667727) (lf 1080949680932519964) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 1157552657516003348) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 5682272792713718054926) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3547567)) (node (node (lf 117659959279767) (lf 7379508373079091216430) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228341791) (lf 1157560355171254308) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 8560199059796312801302) (lf 6376087639) (lf 6376087639)) (lf 3506497)) (node (node (lf 1319065) (lf 1117010363788755030) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485877828) (lf 108862456627270) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621361843598065704) (lf 9076707901557701165092) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 6346364587667236257808))) (node (node (node (lf 13490069641) (lf 8043492068447412797464) (lf 13490069641) (lf 13490069641)) (node (lf 8707709976289488486564) (lf 1157560353560641548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448785) (lf 9076464693983683182604) (lf 5436448785) (lf 5436448785)) (lf 66528440148023)) (node (node (lf 44531361882121) (lf 1134993975972691998) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639127) (lf 909815645481811990) (lf 12416639127) (lf 12416639127)) (node (lf 5973385289) (lf 765690009763528718) (lf 5973385289) (lf 5973385289)) (lf 3211543)) (node (node (lf 50029859676187) (lf 7822338320538517733428) (lf 50029859676187) (lf 50029859676187)) (node (lf 466977) (lf 1107976778603741222) (lf 466977) (lf 466977)) (node (lf 761937) (lf 7231889373497756303386) (lf 761937) (lf 761937)) (lf 3391821)) (node (node (lf 161631296618535) (lf 1157502079175065608) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560226109437932765320) (lf 115456506216481) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 7748542329347709157414) (lf 16040943819) (lf 16040943819)) (lf 6198817656675055681552))) (node (node (node (lf 352283) (lf 819738703521300504) (lf 352283) (lf 352283)) (node (lf 131403384971431) (lf 909815644944941070) (lf 131403384971431) (lf 131403384971431)) (node (lf 1522266157846528083) (lf 738667312487628812) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 136905775456441)) (node (node (lf 46731190542357) (lf 8855337967672552390696) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 909815645750247450) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 8781343814799604269076) (lf 50033349713947) (lf 50033349713947)) (lf 3490079)) (node (node (lf 85837127537679366701088780) (lf 9150503904843137646664) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2105505) (lf 93466273333281) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 8560181047596826542106) (lf 2105561) (lf 2105561)) (lf 3309929)) (node (node (lf 57727112224777) (lf 1157533965012746248) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 6272523563778688778248) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368015970476) (lf 891806192492920874) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 7822176171160722800656))) (node (node (node (lf 112711552868493) (lf 7895918118056491204636) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 738671705165406228) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 7453367388276404027404) (lf 119311307530389) (lf 119311307530389)) (lf 14093889002892771967038)) (node (node (lf 954862087519273109) (lf 7527172396562072010796) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12550758555) (lf 1157532867380150308) (lf 12550758555) (lf 12550758555)) (node (lf 8191345281055680184474) (lf 6272586621870053474326) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3244331)) (node (node (lf 86440483642843358226989070) (lf 8855419052257054507084) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1468220762757857351) (lf 1071964474259128388) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16577798375) (lf 1071941381495046170) (lf 16577798375) (lf 16577798375)) (lf 3473785)) (node (node (lf 8560081976655523119240) (lf 725160913262510092) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898132676) (lf 7748326140072920563720) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855513644349823500462) (lf 1107978974741299242) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 8043681215233716191248)))) (node (node (node (node (lf 1613989) (lf 9150287705672744402968) (lf 1613989) (lf 1613989)) (node (lf 90673421238059478307651620) (lf 945844441829752844) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439662223) (lf 9076707886164538376200) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389599349) (lf 9076743951245441122378) (lf 8389599349) (lf 8389599349))) (node (node (lf 113811198828687) (lf 7822176178857304195102) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622757) (lf 81371645354004) (lf 12416622757) (lf 12416622757)) (node (lf 122609976631447) (lf 6272586617472006963214) (lf 122609976631447) (lf 122609976631447)) (lf 3293449)) (node (node (lf 84628054252200188107210772) (lf 900815591442022446) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 1157532867514368038) (lf 12819325111) (lf 12819325111)) (node (lf 8523604047) (lf 8707809041183276679190) (lf 8523604047) (lf 8523604047)) (lf 3293509)) (node (node (lf 160531650773029) (lf 1080983765792981082) (lf 160531650773029) (lf 160531650773029)) (node (lf 128106595147973) (lf 1157540566511796298) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 9076843009546522525732) (lf 132506789159081) (lf 132506789159081)) (lf 7379382255796850196496))) (node (node (node (lf 92919001391241) (lf 711652312464211992) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709976289488437388) (lf 1157507577135939598) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448521) (lf 6125012663782550487052) (lf 14027448521) (lf 14027448521)) (lf 136356019618006)) (node (node (lf 82209907429036952849055752) (lf 7379481348182792060968) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577388711) (lf 1157554856673509398) (lf 16577388711) (lf 16577388711)) (node (lf 8120901657) (lf 891790799330131982) (lf 8120901657) (lf 8120901657)) (lf 3424537)) (node (node (lf 102815008792731) (lf 900819989488533558) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564849) (lf 891806189405683745) (lf 1564849) (lf 1564849)) (node (lf 663585) (lf 8560054946807259938842) (lf 663585) (lf 663585)) (lf 3391829)) (node (node (lf 127005875314855) (lf 1157506477221642248) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 1157555961688080488) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 9076743931454231822374) (lf 15772246187) (lf 15772246187)) (lf 6862900443329807499280))) (node (node (node (lf 1946296333) (lf 8043681219631762702360) (lf 1946296333) (lf 1946296333)) (node (lf 7010555477762724118670) (lf 1044923633766301710) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14631469267) (lf 7748380185467472363532) (lf 14631469267) (lf 14631469267)) (lf 16980336827)) (node (node (lf 1243039678521868309) (lf 8855364989270316662824) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622825) (lf 1044923634571608090) (lf 16711622825) (lf 16711622825)) (node (lf 14832853203) (lf 7453250299084138692628) (lf 14832853203) (lf 14832853203)) (lf 3260709)) (node (node (lf 121506572230797) (lf 9150512912042392404040) (lf 121506572230797) (lf 121506572230797)) (node (lf 178125984563269) (lf 1157560355573907498) (lf 178125984563269) (lf 178125984563269)) (node (lf 9445732885817342951584) (lf 8560199061995336056858) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3244399)) (node (node (lf 97318121824421) (lf 1157540562082611208) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939109294114947140) (lf 639585921662042120) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574799) (lf 8707773023381373927466) (lf 69826572574799) (lf 69826572574799)) (lf 7379481334988652527632))) (node (node (node (lf 112711552966797) (lf 7379481341585722294300) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686313) (lf 765700457271476244) (lf 11879686313) (lf 11879686313)) (node (lf 990910679573217476) (lf 8560181039900245147660) (lf 990910679573217476) (lf 990910679573217476)) (lf 1056889)) (node (node (lf 47832447000599) (lf 9150503889449974857772) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107757) (lf 909817295487451172) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 9076536757075279380502) (lf 6241820701) (lf 6241820701)) (lf 3506477)) (node (node (lf 87421577519247) (lf 9298276018015710412876) (lf 87421577519247) (lf 87421577519247)) (node (lf 118211393167559) (lf 141300398456900) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911047) (lf 7453250307880231714852) (lf 16040911047) (lf 16040911047)) (lf 3219847)) (node (node (lf 1400875) (lf 725164211797442572) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 6272631650169745866760) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 909834884653596740) (lf 1974385) (lf 1974385)) (lf 918813497277120528)))) (node (node (node (node (lf 40133852274697) (lf 6420178589958019465240) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577771) (lf 1157552656979132428) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781587041621250719886) (lf 9076870015751124008968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852433461) (lf 9076870052035007725642) (lf 7852433461) (lf 7852433461))) (node (node (lf 927837191354318991) (lf 7822230222052832739358) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12148056213) (lf 738678859641421846) (lf 12148056213) (lf 12148056213)) (node (lf 135804116066455) (lf 7748371179367729233934) (lf 135804116066455) (lf 135804116066455)) (lf 3457297)) (node (node (lf 6789122479188201341064) (lf 8855392014166615818286) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819292319) (lf 1157536166049300518) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 6272631660065350516762) (lf 14967070927) (lf 14967070927)) (lf 3227975)) (node (node (lf 11611218085) (lf 1135039055949430896) (lf 11611218085) (lf 11611218085)) (node (lf 128107668906183) (lf 1157555959674814538) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150634525732254580904) (lf 7453250308979743342630) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 7895891089861657165840))) (node (node (node (lf 900812294652559497) (lf 7822176175558769311768) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 61026049810447) (lf 1157515273717448718) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948557) (lf 7453178237092054122508) (lf 16174948557) (lf 16174948557)) (lf 2039929)) (node (node (lf 114910844559503) (lf 9150368779262130241576) (lf 114910844559503) (lf 114910844559503)) (node (lf 8120639543) (lf 738678859909857306) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 945833994858676238) (lf 14564384921) (lf 14564384921)) (lf 3244315)) (node (node (lf 102265185861787) (lf 963870384271835190) (lf 102265185861787) (lf 102265185861787)) (node (lf 1548465) (lf 909820594022334506) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 9076563780872066908186) (lf 1827025) (lf 1827025)) (lf 3318163)) (node (node (lf 126455515512999) (lf 738678858701897736) (lf 126455515512999) (lf 126455515512999)) (node (lf 129207314784459) (lf 1157555961956515948) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722466349) (lf 7748515309948968140842) (lf 62129722466349) (lf 62129722466349)) (lf 7822131135164449013776))) (node (node (node (lf 42333143965709) (lf 7822338305145354944536) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 1157555955648282638) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 7305676342096147333132) (lf 46734814781461) (lf 46734814781461)) (lf 138554170359994)) (node (node (lf 117108525703317) (lf 1080956278002286632) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107355) (lf 88521021751322) (lf 12685107355) (lf 12685107355)) (node (lf 122610245066955) (lf 765693308298412052) (lf 122610245066955) (lf 122610245066955)) (lf 3211559)) (node (node (lf 8117288054694580748428) (lf 1080973870188331080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13758963909) (lf 1157536168062566468) (lf 13758963909) (lf 13758963909)) (node (lf 15705358564) (lf 8707809043382299934746) (lf 15705358564) (lf 15705358564)) (lf 3457393)) (node (node (lf 97318121824393) (lf 1071945231127920648) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323595) (lf 9076464691784659927048) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648386740367253582) (lf 8707809052178392956970) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 7822230214356251344912))) (node (node (node (lf 3154255887) (lf 819740902544556060) (lf 3154255887) (lf 3154255887)) (node (lf 16174686377) (lf 1157532866306408468) (lf 16174686377) (lf 16174686377)) (node (lf 990909030104334484) (lf 8560235083095773691916) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105585)) (node (node (lf 1252047979033116695) (lf 927836089694666796) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107357) (lf 1157552658589745188) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 7748398205363540017174) (lf 14832853197) (lf 14832853197)) (lf 3506487)) (node (node (lf 8191210140627843072142) (lf 9150666037728258162766) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 126457663258823) (lf 945864784204152902) (lf 126457663258823) (lf 126457663258823)) (node (lf 15503777959) (lf 765702104391434276) (lf 15503777959) (lf 15503777959)) (lf 3441021)) (node (node (lf 102816082665643) (lf 747686058225090572) (lf 102816082665643) (lf 102816082665643)) (node (lf 43435743043599) (lf 7231889363602151653384) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991730552880) (lf 945863681672626244) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 5829873772398985314328))))) (node (node (node (node (node (lf 1351817) (lf 6715317487938654404632) (lf 1351817) (lf 1351817)) (node (lf 128655344107691) (lf 882794047046451212) (lf 128655344107691) (lf 128655344107691)) (node (lf 114912858300559) (lf 765686711228645384) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789224625) (lf 8781596043866528170054) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3154370575) (lf 9150485866255372320796) (lf 3154370575) (lf 3154370575)) (node (lf 1523892) (lf 945837291111456788) (lf 1523892) (lf 1523892)) (node (lf 65426781003799) (lf 9076842996352382992396) (lf 65426781003799) (lf 65426781003799)) (lf 3449251)) (node (node (lf 100066162573463) (lf 1080958477025542188) (lf 100066162573463) (lf 100066162573463)) (node (lf 12684992669) (lf 1157555957124677668) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 882787998121885718) (lf 14832803997) (lf 14832803997)) (lf 3408193)) (node (node (lf 270353) (lf 1135023662786642004) (lf 270353) (lf 270353)) (node (lf 40136939708425) (lf 1062958370958917665) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 7748524313849688014884) (lf 66527500509225) (lf 66527500509225)) (lf 5756068777307456864272))) (node (node (node (lf 1188989886728962057) (lf 7600770210677578252312) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 130304812884133) (lf 88520082227212) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965263) (lf 639588120685297676) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 1062964968565866578) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 8043681222930297585694) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437260579666835849238) (lf 882794047717539862) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 9076798002144061472918) (lf 7231889366900686536718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277077)) (node (node (lf 1269787) (lf 819754096684089396) (lf 1269787) (lf 1269787)) (node (lf 516129) (lf 91267250044961) (lf 516129) (lf 516129)) (node (lf 778329) (lf 7453232287984164061210) (lf 778329) (lf 778329)) (lf 3457353)) (node (node (lf 1368103) (lf 141302814277665) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 1062964968028782625) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 765703203903062054) (lf 15906726091) (lf 15906726091)) (lf 6198808649475800924176))) (node (node (node (lf 221199) (lf 7822203197156533583896) (lf 221199) (lf 221199)) (node (lf 97318524477583) (lf 882794047180668942) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 9076491715581447454732) (lf 1728595) (lf 1728595)) (lf 113643749955258445145505848)) (node (node (lf 7674638256168252833928) (lf 7527172394363048755240) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639157) (lf 882794047985975322) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 7453178241490100633620) (lf 14564270233) (lf 14564270233)) (lf 3490077)) (node (node (lf 1286173) (lf 1080966173606936634) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 1157552658992398378) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 9076680874462378754074) (lf 2105565) (lf 2105565)) (lf 3539297)) (node (node (lf 57727112241189) (lf 882794046778015752) (lf 57727112241189) (lf 57727112241189)) (node (lf 128657491853515) (lf 1157560360137310318) (lf 128657491853515) (lf 128657491853515)) (node (lf 9298240007368016167116) (lf 7453376411968333201450) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 6420223621556246741008))) (node (node (node (lf 13758505101) (lf 1134990677437808664) (lf 13758505101) (lf 13758505101)) (node (lf 3288670225) (lf 725162013311025172) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400632852) (lf 765688910251900940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980484317)) (node (node (lf 14295474325) (lf 783720901618548780) (lf 14295474325) (lf 14295474325)) (node (lf 12550758555) (lf 1157518573728776228) (lf 12550758555) (lf 12550758555)) (node (lf 120410684874907) (lf 909808496374530068) (lf 120410684874907) (lf 120410684874907)) (lf 3457321)) (node (node (lf 52228882915343) (lf 9150539935839179931724) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 1157552660737228868) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 8781695098869074690074) (lf 15906676901) (lf 15906676901)) (lf 3408249)) (node (node (lf 128104447385737) (lf 639588115115261964) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793849485) (lf 7231817306008113594376) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407143362735) (lf 9076843012845057409066) (lf 131407143362735) (lf 131407143362735)) (lf 7600959357463881646096)))) (node (node (node (node (lf 1613965) (lf 7895909108658213191704) (lf 1613965) (lf 1613965)) (node (lf 59926403964965) (lf 1157533965281181708) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813078204559) (lf 7748542312855034740744) (lf 113813078204559) (lf 113813078204559)) (node (lf 974965) (lf 8707809069770579001418) (lf 974965) (lf 974965))) (node (node (lf 96217938927759) (lf 1134992876461064220) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716799950966136868) (lf 1157554856539291668) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119311441748167) (lf 6272568603073497448462) (lf 119311441748167) (lf 119311441748167)) (lf 3383707)) (node (node (lf 1253401) (lf 7600959373956556062766) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 765703206922960934) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 909809595886157846) (lf 6376087631) (lf 6376087631)) (lf 3547567)) (node (node (lf 1319057) (lf 1135024762298269782) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485877768) (lf 141300532674630) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388489) (lf 8707809048879858073636) (lf 132506789388489) (lf 132506789388489)) (lf 6420151563962208682000))) (node (node (node (lf 11342651529) (lf 8855148807692109463576) (lf 11342651529) (lf 11342651529)) (node (lf 8707655931444491223180) (lf 725160913396727822) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7583965257) (lf 6272568601973985820684) (lf 7583965257) (lf 7583965257)) (lf 8523800663)) (node (node (lf 82208726765350394861289480) (lf 7379472340983537303592) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12819292327) (lf 1157536164975558678) (lf 12819292327) (lf 12819292327)) (node (lf 8120901717) (lf 9076563774274997141518) (lf 8120901717) (lf 8120901717)) (lf 3293463)) (node (node (lf 6107144219) (lf 918833288486420532) (lf 6107144219) (lf 6107144219)) (node (lf 401441) (lf 882798990016725025) (lf 401441) (lf 401441)) (node (lf 761889) (lf 7305676349792728727578) (lf 761889) (lf 761889)) (lf 3457357)) (node (node (lf 161631833489447) (lf 725157614459142152) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560262138234951729288) (lf 141301337981010) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 909818391979180070) (lf 16040943787) (lf 16040943787)) (lf 6346391609265000529936))) (node (node (node (lf 614427) (lf 7379535382582227583000) (lf 614427) (lf 614427)) (node (lf 131403384971407) (lf 1157536164438687758) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953392339) (lf 9076536751577721241612) (lf 120410953392339) (lf 120410953392339)) (lf 1153058410315186360)) (node (node (lf 46732801155093) (lf 9298059825442386935848) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 1157536165243994138) (lf 12416622761) (lf 12416622761)) (node (lf 12765570287955625001034) (lf 6272631656766815633428) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178789)) (node (node (lf 85837127663781805736280084) (lf 9298077857433082495048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9445588753034933305504) (lf 93469293838378) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 8707755000186771390490) (lf 1777825) (lf 1777825)) (lf 3342697)) (node (node (lf 89462576903014139050622984) (lf 909815644542287880) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 42336231399437) (lf 7453115184498247565320) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298226494919463764140) (lf 9076689890457726533674) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 8043537100045640073232))) (node (node (node (lf 11611119757) (lf 7379454319987958022172) (lf 11611119757) (lf 11611119757)) (node (lf 11879702697) (lf 738678859507204116) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785989) (lf 7748515293456293724172) (lf 121510330785989) (lf 121510330785989)) (lf 2105473)) (node (node (lf 1237015) (lf 7822338316140471222316) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 891802890870751265) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 7453178242589612261398) (lf 6241869853) (lf 6241869853)) (lf 3391789)) (node (node (lf 86441664234464075638292494) (lf 9298140910026889052236) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 179225630408775) (lf 1157555959272161348) (lf 179225630408775) (lf 179225630408775)) (node (lf 15638257863) (lf 1107970178648277018) (lf 15638257863) (lf 15638257863)) (lf 3506553)) (node (node (lf 8560118005452542083208) (lf 1157506477490077708) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8117504253868195217548) (lf 8559982879317617229832) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080995317913600174) (lf 7748524331441874059332) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 9150485859658302554128)))) (node (node (node (node (lf 882795696851353736) (lf 702645113209454616) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 90673421238059478307651596) (lf 1157540562351046668) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405532684431) (lf 8781596009781667708936) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131093) (lf 1044946172009840714) (lf 8121131093) (lf 8121131093))) (node (node (lf 95668115996815) (lf 7379481342685233922078) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416622741) (lf 141297177231380) (lf 12416622741) (lf 12416622741)) (node (lf 135804116164807) (lf 7748326143371455447054) (lf 135804116164807) (lf 135804116164807)) (lf 3326217)) (node (node (lf 84628054252200188107210760) (lf 9150503890549486485550) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 891803996489564198) (lf 12819325103) (lf 12819325103)) (node (lf 6375989279) (lf 8781596017478249103382) (lf 6375989279) (lf 6375989279)) (lf 3342661)) (node (node (lf 160532187643941) (lf 1135026961321525338) (lf 160532187643941) (lf 160532187643941)) (node (lf 110514274869385) (lf 1157552661139882058) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063176) (lf 1107975676206415908) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 7526956208386795044880))) (node (node (node (lf 110511187435657) (lf 6862945483724127797272) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 725164211931660302) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 6272586616372495335436) (lf 16174948559) (lf 16174948559)) (lf 136356019617974)) (node (node (lf 79724190736521) (lf 7527055300772736909352) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577388695) (lf 88520753315862) (lf 16577388695) (lf 16577388695)) (node (lf 14564384981) (lf 7748542316153569624078) (lf 14564384981) (lf 14564384981)) (lf 3473689)) (node (node (lf 120407194837147) (lf 918834387998048310) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564833) (lf 891806195512819754) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 8707628899397204787226) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424597)) (node (node (lf 127005875364007) (lf 725162012505718792) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 141302814376040) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 1107976775718043686) (lf 1941613) (lf 1941613)) (lf 7379409277394614468624))) (node (node (node (lf 5167521805) (lf 9150485864056349065240) (lf 5167521805) (lf 5167521805)) (node (lf 8781505959783715651750) (lf 1157552657113350158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14631485651) (lf 8560036924712169029644) (lf 14631485651) (lf 14631485651)) (lf 16913350874)) (node (node (lf 1243039680132481045) (lf 9150512894450206359592) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1531963) (lf 1157552657918656538) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 7748398204264028389396) (lf 121510733439131) (lf 121510733439131)) (lf 3309861)) (node (node (lf 121508719730843) (lf 927851482857455688) (lf 121508719730843) (lf 121508719730843)) (node (lf 178126521434181) (lf 891820489163980868) (lf 178126521434181) (lf 178126521434181)) (node (lf 1892581) (lf 909811794909413402) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 101716168335525) (lf 1044923633363648520) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947084) (lf 6272559592575707807752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574767) (lf 909820591002435626) (lf 69826572574767) (lf 69826572574767)) (lf 7600842263873569800208))) (node (node (node (lf 918828892453732493) (lf 7379508363183486566428) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686289) (lf 1157518572655034388) (lf 11879686289) (lf 11879686289)) (node (lf 8117540287063797563540) (lf 7748542315054057996300) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1056881)) (node (node (lf 47832447049751) (lf 9298077842039919706156) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 1157536165915082788) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 7231889371298733047830) (lf 8389369933) (lf 8389369933)) (lf 3391797)) (node (node (lf 122606218043535) (lf 1117004866230616140) (lf 122606218043535) (lf 122606218043535)) (node (lf 127008023109831) (lf 1157560357318737988) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 7748398213060121411620) (lf 16040911015) (lf 16040911015)) (lf 3375485)) (node (node (lf 32438747504683) (lf 738667307118895116) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898083468) (lf 9076536749378697986056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946281) (lf 9076707919149887209540) (lf 62129856946281) (lf 62129856946281)) (lf 8043744265628499492880)))) (node (node (node (node (lf 40134926016521) (lf 6641539518842936737816) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125925) (lf 1062926485121409036) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297806) (lf 5682236762817187397644) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867093) (lf 1107996566927343690) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113261375897743) (lf 7379517371482252951582) (lf 113261375897743) (lf 113261375897743)) (node (lf 846777897163456660) (lf 1157515274254319638) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9076798002144061571270) (lf 738668411999256590) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3490065)) (node (node (lf 7969714099905612644488) (lf 954858786970566702) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819226783) (lf 1157540564095877158) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 7453223280784909303834) (lf 14967070879) (lf 14967070879)) (lf 3293511)) (node (node (lf 12148088997) (lf 1135043453995942008) (lf 12148088997) (lf 12148088997)) (node (lf 119310502125705) (lf 111058459639841) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052579047833768) (lf 7748398214159633039398) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 8043465042451602014224))) (node (node (node (lf 122893) (lf 7895963151853741735960) (lf 122893) (lf 122893)) (node (lf 61026049777679) (lf 747686058359308302) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432081) (lf 7748326142271943819276) (lf 14027432081) (lf 14027432081)) (lf 66528440393833)) (node (node (lf 97316510998665) (lf 7379508369780556333096) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639541) (lf 747686059164614682) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 9076743918260092289038) (lf 14564368585) (lf 14564368585)) (lf 3375389)) (node (node (lf 119857371906203) (lf 9150666024534118629430) (lf 119857371906203) (lf 119857371906203)) (node (lf 1548449) (lf 1157536166317735978) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 7305793443383040573466) (lf 2105567) (lf 2105567)) (lf 3408225)) (node (node (lf 126456052383911) (lf 747686057956655112) (lf 126456052383911) (lf 126456052383911)) (node (lf 129207314800843) (lf 129750157590561) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792233005) (lf 8560172049193664806954) (lf 68726792233005) (lf 68726792233005)) (lf 7895918111459421437968))) (node (node (node (lf 42334217707533) (lf 918817895323631640) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 88520216444942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 7453250294686092181516) (lf 64327135158293) (lf 64327135158293)) (lf 15705260218)) (node (node (lf 12147957909) (lf 1116985075021316136) (lf 12147957909) (lf 12147957909)) (node (lf 1548475) (lf 141297579884570) (lf 1548475) (lf 1548475)) (node (lf 14967070931) (lf 9076563777573532024852) (lf 14967070931) (lf 14967070931)) (lf 3309863)) (node (node (lf 8117414157133615939732) (lf 1117002667207360584) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14295834821) (lf 945863679390810145) (lf 14295834821) (lf 14295834821)) (node (lf 15906709733) (lf 8781596019677272358938) (lf 15906709733) (lf 15906709733)) (lf 3482023)) (node (node (lf 128104984289447) (lf 88519813791752) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724082829) (lf 6272568599774962565128) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740367253550) (lf 8781596028473365381162) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 7379517363785671557136))) (node (node (node (lf 5301739535) (lf 7379535384781250838556) (lf 5301739535) (lf 5301739535)) (node (lf 16174686353) (lf 891794094777704468) (lf 16174686353) (lf 16174686353)) (node (lf 990910679573102740) (lf 8707809035685718540300) (lf 990910679573102740) (lf 990910679573102740)) (lf 3219847)) (node (node (lf 100615985504407) (lf 9150548925446248644652) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091067) (lf 1062939679260966945) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 8560054944608236683286) (lf 16980353243) (lf 16980353243)) (lf 3522871)) (node (node (lf 1318945) (lf 1080977168723214414) (lf 1318945) (lf 1318945)) (node (lf 126458200129735) (lf 1157540566243360838) (lf 126458200129735) (lf 126458200129735)) (node (lf 1908841) (lf 9076563786369625047076) (lf 1908841) (lf 1908841)) (lf 3473789)) (node (node (lf 129205167038635) (lf 765688905285771276) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197556239) (lf 7305676339897124077576) (lf 61028197556239) (lf 61028197556239)) (node (lf 111225898279994892218925104) (lf 1107993268392460356) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6198808653873847435288))))) (node (node (node (node (node (lf 1613961) (lf 7379400274593406222360) (lf 1613961) (lf 1613961)) (node (lf 128655344124075) (lf 1157532865769537548) (lf 128655344124075) (lf 128655344124075)) (node (lf 114912858267791) (lf 9076563770976462258184) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464107209818288) (lf 945864781184254022) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5301854223) (lf 7822338307344378200092) (lf 5301854223) (lf 5301854223)) (node (lf 1523894) (lf 945844442366623764) (lf 1523894) (lf 1523894)) (node (lf 65427317907527) (lf 1107962482066882572) (lf 65427317907527) (lf 65427317907527)) (lf 3482023)) (node (node (lf 117658348617879) (lf 9298276000423524368428) (lf 117658348617879) (lf 117658348617879)) (node (lf 16980091037) (lf 90167738400801) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 7453376400973216923670) (lf 14832738461) (lf 14832738461)) (lf 3440961)) (node (node (lf 1319071) (lf 9150666042126304673878) (lf 1319071) (lf 1319071)) (node (lf 57729259986953) (lf 1157554859894734918) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361844068098088) (lf 7748542328248197529636) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 5829855753602429288464))) (node (node (node (lf 10268844169) (lf 7822131139562495524888) (lf 10268844169) (lf 10268844169)) (node (lf 130303739076749) (lf 141296640360460) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 5682263784414951669772) (lf 5436448841) (lf 5436448841)) (node (lf 8523817079) (lf 1071972167820623954) (lf 8523817079) (lf 8523817079))) (node (node (lf 26939175854089) (lf 9150485867354883948574) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 1157532866440626198) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 7453250295785603809294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326229)) (node (node (lf 2080612379) (lf 7527172400960118521908) (lf 2080612379) (lf 2080612379)) (node (lf 499745) (lf 91270270582822) (lf 499745) (lf 499745)) (node (lf 778273) (lf 7748380193164053757978) (lf 778273) (lf 778273)) (lf 3490121)) (node (node (lf 1324087980348211239) (lf 141303082745889) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8560262142083443769540) (lf 1157554860700041298) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 9076563787469136674854) (lf 15906726059) (lf 15906726059)) (lf 7379400270195359711248))) (node (node (node (lf 352271) (lf 7379508360984463310872) (lf 352271) (lf 352271)) (node (lf 131403519221927) (lf 1157532865903755278) (lf 131403519221927) (lf 131403519221927)) (node (lf 50033618231379) (lf 6272631652368769122316) (lf 50033618231379) (lf 50033618231379)) (lf 113643749955257345633878072)) (node (node (lf 1220629) (lf 7600959370658021179432) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 1157532866709061658) (lf 12416639145) (lf 12416639145)) (node (lf 9150562459341049888920) (lf 8559982885914686996500) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3359007)) (node (node (lf 15944730714125) (lf 1135009369135480890) (lf 15944730714125) (lf 15944730714125)) (node (lf 1450145) (lf 1157554858015686698) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 7453376403172240179226) (lf 1810593) (lf 1810593)) (lf 3178857)) (node (node (lf 57727112241161) (lf 1157532865501102088) (lf 57727112241161) (lf 57727112241161)) (node (lf 128657491869899) (lf 141303753916532) (lf 128657491869899) (lf 128657491869899)) (node (lf 9298240007368016167084) (lf 7748524317148222898218) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 7379454313390888255504))) (node (node (node (lf 95118293082253) (lf 6715326497336932417564) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703081) (lf 1157507577538592788) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400518164) (lf 9076563773175485513740) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16980484285)) (node (node (lf 117110136348821) (lf 7379508371979579588652) (lf 117110136348821) (lf 117110136348821)) (node (lf 1532075) (lf 882795691481792545) (lf 1532075) (lf 1532075)) (node (lf 14698569883) (lf 9076707892761608142868) (lf 14698569883) (lf 14698569883)) (lf 3506473)) (node (node (lf 52228882882575) (lf 9298113888429124780108) (lf 52228882882575) (lf 52228882882575)) (node (lf 47834058006599) (lf 1062957271447273505) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 1044919783730774042) (lf 15369543845) (lf 15369543845)) (lf 3424633)) (node (node (lf 6789194545579406164104) (lf 725157614727577612) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871693) (lf 7305604282303086018568) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317913796814) (lf 9076861027243566923818) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 7822320286348798918672)))) (node (node (node (node (lf 1351829) (lf 8043483061248158040088) (lf 1351829) (lf 1351829)) (node (lf 59926403964941) (lf 909815644810723340) (lf 59926403964941) (lf 59926403964941)) (node (lf 122609439694991) (lf 8560199052099731406856) (lf 122609439694991) (lf 122609439694991)) (node (lf 958547) (lf 8781596046065551425610) (lf 958547) (lf 958547))) (node (node (lf 113810124972175) (lf 6420223629252828135454) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950966136852) (lf 1071945231933227028) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311441649815) (lf 675618017215954958) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 13745439023113) (lf 8855337970971087274030) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341879) (lf 1157518573862993958) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 9076707893861119770646) (lf 6376087583) (lf 6376087583)) (lf 3178821)) (node (node (lf 1351717) (lf 9150666044325327929434) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 1157560357452955718) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899561) (lf 945846089486581796) (lf 136904835899561) (lf 136904835899561)) (lf 6641512492847125954576))) (node (node (node (lf 13490135177) (lf 9150296712871999160344) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486540) (lf 1157506477624295438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7583965201) (lf 7453160222693544607756) (lf 7583965201) (lf 7583965201)) (lf 8523800631)) (node (node (lf 82209907429036952849072140) (lf 7527046293573482151976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292311) (lf 945844442500841494) (lf 12819292311) (lf 12819292311)) (node (lf 5973385241) (lf 882783600075374606) (lf 5973385241) (lf 5973385241)) (lf 3375385)) (node (node (lf 3959676955) (lf 1080962875072053300) (lf 3959676955) (lf 3959676955)) (node (lf 96718788214909369626001440) (lf 882798996258062378) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729169) (lf 7453250302382673575962) (lf 729169) (lf 729169)) (lf 3490125)) (node (node (lf 161631833538599) (lf 1157503178686709768) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262142083443769480) (lf 1157560358258262098) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925323) (lf 9076707902657212792870) (lf 1925323) (lf 1925323)) (lf 6420178585559972954128))) (node (node (node (lf 614443) (lf 7822320290746845429784) (lf 614443) (lf 614443)) (node (lf 105015105872015) (lf 945844441963970574) (lf 105015105872015) (lf 105015105872015)) (node (lf 119861130461395) (lf 6272640659568023879692) (lf 119861130461395) (lf 119861130461395)) (lf 1153058410315055288)) (node (node (lf 46732801187861) (lf 900812292907139112) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 945844442769276954) (lf 12416622745) (lf 12416622745)) (node (lf 104575551798932480008470554) (lf 9076536755975767752724) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3195173)) (node (node (lf 85837127663781805736280076) (lf 918844283602698312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 141298653626410) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 891797396399898650) (lf 2105553) (lf 2105553)) (lf 3244397)) (node (node (lf 89464347826477860678582280) (lf 1157536164036034568) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710733) (lf 7748263089678137262088) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007367613317292) (lf 7748542331546732412970) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 7379472327789397770256))) (node (node (node (lf 13758603405) (lf 7822176177757792567324) (lf 13758603405) (lf 13758603405)) (node (lf 11879702673) (lf 1157515274120101908) (lf 11879702673) (lf 11879702673)) (node (lf 121510330785941) (lf 9076680866765797359628) (lf 121510330785941) (lf 121510330785941)) (lf 1056895)) (node (node (lf 30238650343447) (lf 8043699245025388494892) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107765) (lf 891802896977936420) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 6272631657866327261206) (lf 6241820749) (lf 6241820749)) (lf 3440941)) (node (node (lf 86441664369572614550798350) (lf 9150666036628746534988) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179226167279687) (lf 107759924707361) (lf 179226167279687) (lf 179226167279687)) (node (lf 15638257831) (lf 7453232293481722200100) (lf 15638257831) (lf 15638257831)) (lf 3539321)) (node (node (lf 8560118009301034123400) (lf 725162012774154252) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8707800064226900869260) (lf 8707556831907562078216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317645164718) (lf 891820486144081988) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 9298059812248247402512)))) (node (node (node (node (lf 1122313) (lf 6198817661073102192664) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 1044912086343491596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297862) (lf 945830696323792904) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131061) (lf 9076843030437243453514) (lf 8121131061) (lf 8121131061))) (node (node (lf 113260302041231) (lf 7822203200455068467230) (lf 113260302041231) (lf 113260302041231)) (node (lf 12685058213) (lf 1157560354097512468) (lf 12685058213) (lf 12685058213)) (node (lf 118211661586583) (lf 693632415725469710) (lf 118211661586583) (lf 118211661586583)) (lf 3408145)) (node (node (lf 84628054252200188107194376) (lf 918829989951537198) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 1157533967026012198) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 945838392905187350) (lf 8523603999) (lf 8523603999)) (lf 3162439)) (node (node (lf 160532187676709) (lf 9298276037806919712880) (lf 160532187676709) (lf 160532187676709)) (node (lf 128107132035271) (lf 1062960569982205985) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063144) (lf 7231889380094826070054) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 7600743184681767469072))) (node (node (node (lf 110512261177481) (lf 7379454317788934766616) (lf 110512261177481) (lf 110512261177481)) (node (lf 25841409253391) (lf 738668406630522894) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448465) (lf 7231817308207136849932) (lf 14027448465) (lf 14027448465)) (lf 136356019486902)) (node (node (lf 97316511015053) (lf 7822203205952626606120) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653869361651826838) (lf 141297311449110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 909805197839646734) (lf 14564384969) (lf 14564384969)) (lf 3490073)) (node (node (lf 120409073885339) (lf 927841587252805686) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105535) (lf 1157533967294447658) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 8781415875692177211418) (lf 1827037) (lf 1827037)) (lf 3359063)) (node (node (lf 100067236446375) (lf 1157507576733286408) (lf 100067236446375) (lf 100067236446375)) (node (lf 120410416455883) (lf 1157560359734657128) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 7305793452179133595690) (lf 68727060930637) (lf 68727060930637)) (lf 7526983229984559317008))) (node (node (node (lf 5167620109) (lf 9298059816646293913624) (lf 5167620109) (lf 5167620109)) (node (lf 8781442908838841073806) (lf 1062927584633036814) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 9076545758776975998988) (lf 1744981) (lf 1744981)) (lf 16913350842)) (node (node (lf 10537345173) (lf 9150666016837537234984) (lf 10537345173) (lf 10537345173)) (node (lf 11584834534455803985946) (lf 1062938033081122842) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832853195) (lf 8560054943508725055508) (lf 14832853195) (lf 14832853195)) (lf 3326245)) (node (node (lf 121508719730837) (lf 8043744296414825070664) (lf 121508719730837) (lf 121508719730837)) (node (lf 178126521466949) (lf 1157533969039278148) (lf 178126521466949) (lf 178126521466949)) (node (lf 1925349) (lf 9076707896060143026202) (lf 1925349) (lf 1925349)) (lf 3408241)) (node (node (lf 92919941079177) (lf 1157552656710696968) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 7453151213295266594824) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856700463) (lf 9076707904856236048426) (lf 62129856700463) (lf 62129856700463)) (lf 7822203192758487072784))) (node (node (node (lf 1171471) (lf 7379517370382741323804) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 882786895388745748) (lf 16174686381) (lf 16174686381)) (node (lf 990910679573217428) (lf 909804098328018956) (lf 990910679573217428) (lf 990910679573217428)) (lf 2105597)) (node (node (lf 10256777044239291973655) (lf 918828890439909420) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12685107381) (lf 945846087204503585) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 7305676347593705472022) (lf 8389369885) (lf 8389369885)) (lf 3424565)) (node (node (lf 8191210140627843104918) (lf 1135019264740130892) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035945575865450695) (lf 909835981346619425) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16577781959) (lf 8560054952304818077732) (lf 16577781959) (lf 16577781959)) (lf 3391869)) (node (node (lf 3154485291) (lf 738678858970333196) (lf 3154485291) (lf 3154485291)) (node (lf 1695823) (lf 6272640657369000624136) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991999184976) (lf 8707809066472044118084) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 1080943083862753296)))) (node (node (node (node (lf 40134926082057) (lf 6862900447727854010392) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884139) (lf 1157554856002420748) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125265038) (lf 6272532573176966791180) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867061) (lf 1044950570056351826) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 819742002056183838) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 765694402843910166) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 6272640660667535507470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3522833)) (node (node (lf 7969822190145161576596) (lf 9150666020136072118318) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516157) (lf 1157552658723962918) (lf 516157) (lf 516157)) (node (lf 14967038159) (lf 7748371185964799000602) (lf 14967038159) (lf 14967038159)) (lf 3342663)) (node (node (lf 12148121765) (lf 141296371245064) (lf 12148121765) (lf 12148121765)) (node (lf 128106595147913) (lf 141300801110090) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 8560054953404329705510) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 9150269686876188377104))) (node (node (node (lf 221197) (lf 7527046284777389129752) (lf 221197) (lf 221197)) (node (lf 61027123585039) (lf 1157516373229092878) (lf 61027123585039) (lf 61027123585039)) (node (lf 16174948553) (lf 8559982881516640485388) (lf 16174948553) (lf 16174948553)) (lf 66528440393817)) (node (node (lf 7674566190327676371080) (lf 7379517376979811090472) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825541145) (lf 765696601867165722) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 1107963581578510350) (lf 16711885013) (lf 16711885013)) (lf 3391773)) (node (node (lf 981886983952629915) (lf 1080963974583681078) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 945849385739436065) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 7453367395972985421850) (lf 1826977) (lf 1826977)) (lf 3440993)) (node (node (lf 126456052433063) (lf 1157516372826439688) (lf 126456052433063) (lf 126456052433063)) (node (lf 1053962173398221003) (lf 141303082811500) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1639371844329504812) (lf 8781532978078582079530) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 8043492064049366286352))) (node (node (node (lf 42334217805837) (lf 7896161310237346398232) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 141296774578190) (lf 7583703087) (lf 7583703087)) (node (lf 64327672045637) (lf 7748398199865981878284) (lf 64327672045637) (lf 64327672045637)) (lf 14020102025498824769596)) (node (node (lf 14295441557) (lf 1134999473530830888) (lf 14295441557) (lf 14295441557)) (node (lf 103916399583387) (lf 1107974029354909722) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070923) (lf 7748515297854340235284) (lf 14967070923) (lf 14967070923)) (lf 3326247)) (node (node (lf 8117414157133615939724) (lf 1135017065716875336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295867589) (lf 945863684692525124) (lf 14295867589) (lf 14295867589)) (node (lf 15638241477) (lf 945840591928442906) (lf 15638241477) (lf 15638241477)) (lf 3506545)) (node (node (lf 101716168335497) (lf 141296371925000) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793849541) (lf 7453160220494521352200) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648379043718479918) (lf 945849388021465130) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 819734305474789392))) (node (node (node (lf 25840603766799) (lf 7527172387765978988572) (lf 25840603766799) (lf 25840603766799)) (node (lf 8855234388183685070992) (lf 891801246838079508) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761367) (lf 945832895347048460) (lf 1761367) (lf 1761367)) (lf 3318163)) (node (node (lf 118208171548823) (lf 8855419034664868462636) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058221) (lf 1157554857613033508) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 765694407810039830) (lf 14832853149) (lf 14832853149)) (lf 3359035)) (node (node (lf 270367) (lf 1135020364251758670) (lf 270367) (lf 270367)) (node (lf 126458200178887) (lf 1044943972181000225) (lf 126458200178887) (lf 126458200178887)) (node (lf 66528037642313) (lf 7748515306650433257508) (lf 66528037642313) (lf 66528037642313)) (lf 3506557)) (node (node (lf 129205167055019) (lf 765700456734605324) (lf 129205167055019) (lf 129205167055019)) (node (lf 52232104501263) (lf 7453250292487068925960) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507192107241) (lf 9076707920249398837318) (lf 132507192107241) (lf 132507192107241)) (lf 6346382606463792283672))))))
set_option maxRecDepth 524288 in
private def p25041 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27645d8839f07463b8c21287590d0a1d9c49b85f91272187425686468bf319e44a0838b13b224dc5d8839f07462da45c3838108ae17e42548ef986de269e1aa893b8e1e1c5a49bc2c10586230401c884a8bf30e2c4ec8bb1073e0e8c33d893f1dc610943ac86850ece1acc4d38679128219dc4a1866d0a96151432386450c3e24ec23e8925022a03844254425871619ec49f866d0a9e151429e85fd0bf210a4212842f0ba224d449b87df07ea02d420f4ee384ce09a446080370fbd24ee07686250716152c29e8bb1073e2e1c252848912753b7e1c5867b127e19dc4a18359126a16dc4ec83a317613a262a585450e43031c23e4477885e02ca1c5c677128616d41c585630a96151433c89410aba3b8c5da861d127211f430f892501ce21ec27b82f50cda155431a8bb70c7e19044d280c701c2212c23b81170e421ac223bc677128619e44a0838b0aba3b8c5da861d1272187c49285630a96151423e80e1109615942a78349068a005c76f438b8b4619e44a0867b0cee152c2a285c51dce0e2c25684b112723a24499438b9dce19ec33b85a30b8a3b8c2da86791282250c336854b0a8a11dc0638ef90c3a187c49c892508e60384073834f06b2212c43d893309ee0bd41c587218d061ddc330438b8cf624fc216867912820b0c0c1866d0a9614f435887210eca044c1c5864501da122431284a112753be623b80c71dc616d433c89410cf624fc33b89430cda153c1a583491df221ec0c084f705ea3bdc331832905820b0c3bb877f1182212c34186890eae1b142fe8151085a10bc02889330fbe00e40624ef988ee031c33d86770b4617142e38ee30b6a19e44a0893f0cda3be432387650ece1db434186850d121ddc3ac86b71dfa212c0c18117002e3bc43ef8eff84d210bc2fe4efd8cee250c33680db01b224e449284f11df70bbc3314ef985860af442580d9124911de773867b0cee168c2e285c70a8a0d2c19f84771df221ec03981609df33b8c2da8679128219ec49f8677128619b42a5834b068a13dc17a86631dee1ddc19482c105861a0c460884b0eae048c2fe8039085a24ca23bc679128219dc4a1854b0a8a187423b89389def0bd427b86470cc63bd63b28ef38ef21dda778c54f06960d2403580c49ddf0d5c38a86d7032d3bb672d81ac9dd71b54774c73b0e253b9e2d18ec69dc719ec49f8679128215fc4998581118215f42d1854f0a960a0c77185631dcb00c41d84ee38cf619dc1a483450b8e0664770c03103e12a5e54b863d15153b7e1d881f11266007c4604edd853a0a0a2f7cb47143e082c57f45ed8bde15642f64edb9db6289c0208b4e9db70cfc2a2834b02c221ec5138a95028e2b7476cc2e5050d3b5e17482869dab2d1c5dd823916413b4e33d86770b421712768c5710bcd3b3e174813a9d9b15cc1bf4ecb8a9e152c006800107613b2636c868f8ee21a3a763c6770caa39162738ac28dbf1b7c722836e9c8339045e04ec5892e0dfa761c67b0cee169c2e24eb588723ad2760c3370a7a05e275fc2cf05053af617d82849d771bd41484eb983120bec189834c9d6f020c040881a9d6b0d641d4460b8cf610fc3054eb3940a281c1a64eb18cf6182a537ca6f14da0d32757c82500fe210a756c5f50bbd3aae755808301022252755c8a100fe2432754c19903e13a9e34287669cf339e40a44ea5859a0b1c1414ea38b56156a750c4f50b7a085c1eb86f30e5f1d0c39746ab8ee61aaa74fc7790de91aee3b186ba9d3b2bac574834c9d3715041d84e998af6156a74bc2e3055a0a1a74ac8310c3e20ba749c5a30b913a4613982ff033227de4fc89f706993a3e13982ff033208a2746c2f905093a2e0c58e730a960d32744c35908e53a1e3b486f69d0b16c42ad4e838ade156a740c55d0ab539fe17f82730699046e0c5811a9cfb0d641d84e7b8b46156a73cc6c5065e1a243854b0d961a2c3c1a64e6f8b5239ba73bc60f19b539d66c5860d1b1129d65398a75069939ce0c581209ce316a47364e6f8ae6156a736c5710ab539ae2d983c69cd315c431c4e658b623992733c49508a91bfe3c086fe9ccb0b9c1034e638b52156a730c7790ead248611c823d1485245e33d8677124624842db89169cbf153c2a2800700020fd272ec349067e004c00682328e631cc41b6471d8e761c7272dc6cd0db11a0634086de9caf1b7c1b88e458d021c7a71dc67b0cf216542cb838103820db40d587318e3a1cec36e47198e321dcc3984ac38cee391456186549753395c5d446d78d021b5a568c60f169d2b0e5618e450cee195c1738e3b15a2012c5a14e518cf619dc7284e3b9c8a19dc32b82e71c7539663088b529caf183c5e14e3b8c1e38ea72ac05d143d394e1c985949ca30f842e24ac39c8a19dc271865705ce2b0a727c0cd152939362a58545001e004c23e46cd8ee21b3236dc0b5013119f633e86db0351235e33d867911ba235c2ea88ba9c972d24724c04f17351c3e3b8870e9c8f19e424a86329c8b16c42d78ac29c872e843068b9e9c8318345df4e3f9c7e2d3a561ce41159a013c5614e418096013459e4e3f8c1a2d4a71ec7730e311bae3b186ea9c772b740258b4e9c730ad424f4e37892e115271ace35172526462dd85bd132138d63078b9e9c671dcc36d4e318cf6092c2f44e2f968a08e45d94e2d856638ae2bc86349c5310b413385830bf5) (q (ReplayFast.packedGroup 6 0x16b471847078dca19ec4b884250cee25dc47b85b9177d1b9633c89750cf625c411f858111a219dc4bb861f10950a362a7834b069200dc062423f90f619e44ba867712ee184c3ef867b0ac219e42cb856912ea2344160859d0a520a34496818f053619dc4bb833f0a8a0d2c0b0888905ea13dc0c0854b068a1b943f9823f002e0064091885c847f19ec4b8842f04ce19dc4bb866d06920cdc0e886e10dc61a0c34287770d321c1c3ac866301620cbc2fd8077047e096c48b46e58cf625c4133867912ea19b42a7834b0692031400b803503a2217437284b30d0e227e3b5864690f70a34425c19d125914a62b0867b0cf215bc0ec8596851b19dc4bb867912ea0af4177861f031e19b414686f50dee1a0c34287650ef6191c294865e8fbf19dc4bb867912ea184c5da475786a61c8e77581928e4319e44ba867712ee0d1419f861f0c3a24b44b4829d018e039c070888910ba060427b82f502a212cc16181170e131afc3bc86b08b9f1a1c3ad44258cee19ec2e58345067e109400485cf00021c24496800b0539173e33c89750cf625c42be857f1d96253a2e5c5cf0aae172a384c67912ea0af433b89770c3e16d4336854b06960d14212806d001222240918ef709662172212c5b50cf225d433b89770cf625c4336854b0a8a0d2c1a2833f084a00140cf819b001e24b4468812302c2187c15e858110ba22242598ef6884b16d433c89750cee25dc33d89710a9e152c1a4833f04523b0c2ae8563084a24b430f8bb50afe16044a78ee511a1109633c89750cee25dc33d89710cda153c2a58345067e0a7406e80e90006038c42e89690762222425982c30c3a10944a7459f8cf619e45da8b0903ca16762cf85550b3917e64e589c70706275a23bc647071e1dac3ae8724884b15fc77b438b8026001c0f841a186920d140f4800503dd05a633d86790cee19b42a58545128624fc4a08425126610b4258857f113e17e442581830586068447482630b7217f43ac86850d661c8c0b481170e420e3a0b4c16900a217e442584251266153c1a58349002e006c06287de82d319ec49f8425126610b433c89410afe19dc4a181a111d216e433682630bfa1d6c34387410e121d6434286b30eae1a0c37686bf07162efc30f892505e617e442582c30306227c2588345067e085c0c7829d018e039c089816910f5068644f867b127e19e44a08425126615fc1c5867712860d1419f89370c3e249423b89350b6e2ec40d080e90539068633d8679034206642cf4721869e1c8223bc679128217e442582c30306109449984b10cf624fc216893911820144039806b10f61f7c13484770d2e1a6434d86830d0a1a1c35f86b30e121d040b48114918324e433c89410cee250c49b861f124a17e442582c30cf624fc21289330afe12c4216838b0a9e15141a4833f07ea08cc1a7818f03320e3c460872904ce0744559c68b0dd124de33c89410bf2212c161867b127e1094499857f096210b41c58677128619b42a78545177e191c2db876b126a1a1c3928939071e24dc1a783f4927317e442584251266005c00d8ef10fbd17e644f867b127e19e44a08425126615fc258838b0cee250c3368349067e24e47608ab3018e038406d892510f60bbc15e86470bf21d941198683031e3aea559c38b1272227c2a5854515653b0649c889f071619e44a086771286152c2a2861f124a0384559ce5d08f924e644f867b127e19e44a0838b0cee250c2a5854506960d1447485b9177e187c49280e108fa001c091493780a219ec49f867912821094499857f096210b433682c30c8e1d9c34285f903061a6443d80670fbe09a405945f980a219ec49f867912821094499857f096219dc4a1866d1dee17e42db87df00d624d244fc679128219dc4a189390c3a227c00680111db5227e33b89430cf2250449c861d0cf624fc21289330716153c2a2889f126a0fd45df85b900e223a244fc5b706a22da2212c38b0cf2250433d893f0cee250c44f89350b6e109449c861d177d10961ae867b127e19dc4a1889f126a16dc21280170716153c1a58349126e2acc0628a1f0fbe016c072887a9567002449bc425002e152c2a783a90cf624fc33b8943113e24d42db838b0a8a0d2c1a28a8d024611d4425810f1566125c084489f8716227c5df838b0cf2250433b89430a9e152c2a2861d12720d6423e800907e9227e1c5867b127e19dc4a1854f0a8a16e4474835b00e20fd22fcc67712860bd427b867b127e10bc13481850cf22504336834b0c8e1d943b386830d0a1afc34c873f029e02bc29a812502ca01dc760889e884b0e2c33c89410cf624fc33b894306920d14212857d0b0223042fc89d903e216e44748199124a187c4ef45f98cf624fc33c8941084a160401888c082d303b433b89430cda14f41a5833709ee0bd429a814f065e05a40928177113d10961c5867b127e19dc4a1854f0a8a10942dc85b711d224d449b85f91dbe0fd4028806b00e61f7c43d818504d213dc17a84770d2e1a0c35f8e899d12054249bc6791282152c1a5834505860af449b884b124a037409145f98cf2250449c8677128618744ef8679128224e425686771286187433686470ece1a1434c867b127e10942db89350b7223a41c5854f0a8a3b8c23b83f507462ed223bc05100d61f7c0c28476884b0e2c33c89410cf624fc33b89430cda) (ReplayFast.packedGroup 6 0x19e44cc80a7131212a419187050cee266c17a81810cda0cbc4cf868b0c8618ac0b480fd11520c2c1408944933f152c1a58345067e048c499c00505390ca61a583450a9624ca191c67b0a960d2c1a2832904ca098446d8905064624ce0168122864719e433d89990cda1a2c08c83230c8d029e33d80a3125e1d94382867713360bd40c0828d0cf22664336854f06960d2407f8101115205a415d830d065e029c345811901c203144c187f7095a0994130864711b62414191c57d0d35029e33d86c903020a3433c89990a9e152c1a58349068a048c05383230fee00cc06089cb0b3a01dc5458a1b028e05aa191c67b04ca00b446d40a78cf600d401c87f704ca236a051c7050d921ac433b867b13360bd40c0828d0cf22664336854f06960d2430f82bd133e218c4998525095212c44c4895b156e03fc08088a902d20c34197817100ee03043fb80a70cf6152c1a2832304ca028c46d8171007222a407f8e72814f19ec33c8999126612c44ad84a913121494358899f10c60af438286c90cee266c17a8181051a19b44f880ff020222a40b4830d065e05c413280a711b600e44d549338cf619e44cc86771336187c1468933144d272e019803510b924ce1a583450cf619e44cc86b1133e218c2a58933018e047c15e86771336187c33687650c861c1436482f503020a342a78349028e05b44c480ff020222a40b4830d02d60cbc03b80a3139505b639e86c90cee19ec4cd84f703020a3433c89990cda153c1a583490c5605a407e88a90a2214d40b68077014a272e06087f6926719e433d8999057a19dc4cd861f0cda1d9432386b1133e218c54a86770cf6266c33c89990c3e2adc2be86790cf626641a48345023224cc2a7854b00220ec24cfc2bd030212cc064811292eb2a5c54a49418cf238b248bc183122d24d649a8b8c851b19ec4a088630cee266c33c89990a9615141a2833f00160024006847d053a260c146892e92e3157c2ca4969850224ba3b7c98301ce24ba37ec54f0a960d241a281ef075e1bb2345c6770cf6266c33c89990c3a187c4c180e1125d0a9e3b782a70d161bf24a7c23b164525062a5834b068a0024000812284bf097c2fe493f926e24e41c18e2f163d24e658b8b3704722e2249bcb3116da08e4589493593be0e145b9493390ba003c0f8484b8b06212a496c2f502a1222630f8efa8e0f0af432345f98e0e17e45ab838716c9217633d885d0afe222242ec67b10ba256a34dc349068a3aa2179c58105e51a1e343869a8d8f1e04363492580020ea248bc1170e12054247bc679093618ca474c11902111c1e2fc83890e0d1c865c38ba709022f0233fc67b0cee19fc390899a91a30d2419f82330cfe1c4a460c0c50fed22262c288da90f72dd41e58ba090bb1604467484b803a275a3f9c6770cf2267433d899b0a9e152c1d8895f0afe006c4eb47df8cf219dc4ce862b13191c862dd89088e2719dc33d899b0a9e0d2c1a4833f018a08cc3fc890900ba16ec50f467f8cf619fa383c38517051bb633d86790b3a266443188db12b6161400f89d68cff16dc2de8904884b19ec33c854f0a960d241a281e7075215bc2ca428d8c3e393a131ceeb032908fe33d86790ade07842cb421784c608fc212867712ee19ec4b886790a8a0d2c1a4833f042e0a3411988f70b72287c4ec800302c2222402c87f3005200ac2ce428d842e098c2be823f084a19e44ba867712ee19ec4b8866d0a960d2c1a280510002002439089d9133e048c2dc885d11ee12cc16180630c8e1fcc3b78269085e02cc345869e842f08fc212867712ee19ec4b8854b06960d1419f80170dda0024091885d042e1fcc031806111ee22242dc8a8d01920a7449642178cf225d41a58345002e152c37680090246217416184b3001a0144131828d0afa109433b89770cf625c4134842f0036085c47b806d111219fc496861f01922a5233fc33f047e0d1414e42178cda16e410b85fd16d21d641a986850e261d9c33f86470daa187c0ca46ed802e0d141a4823f051a23440f384250cee25dc33d89710a9e15141a5833f0466031447b87f30b7217bc50f80590142222452c815f049208040998094851b005c11f84250cee25dc33d89710a9e152c1a58349068a0cfc1468233018a23dc3f985b900322bfc50f885d03220164091892d01c62222146c67912ea0b0400b82630afa08fc33b89770cf625c4336854b06960d1419f80090246217425980190fe60a740318061125a23dc444861f0b723bda131c23f084a19e44ba867b12e20d2419f826304660a3446885811d960004031894f13ae00743f946e583862c7a179c01913ad0a3611f834904c60d140f88425067e0d2411f80010465098e11f84250cf225d433b89770cf625c41a4834511ee16e45d8857f0b02253c77088d0847f002c11f421784c616e417982170bfa3984376423f831e109433c89750cee25dc33d89710a9e152c2a2834b06920d1419f823f0afa15fc2c0894f11a20a343f986e5030a1c1c1178199125a0bbc4258161111221ec1d781ef024615ec42e87df01922a442fa8a8c90f70af400b803910ba12cc064811705223a7c358484b8cf225d415e867712ee0bbc33d89710b0223442bf894f084a031c14886f50d061ac44258017007221742598116909715f42a7854b06920d141d781ef0af62efc2fa8bc30fbf))) (q (ReplayFast.packedGroup 6 0x2ac0628e8b0fee218c052821700b626ac00d801912b6236c513861f125e05140a6c5cb0cfe287a0a2c349067e1a6c0cc8e8f0b22029e7618232814b153c14680a50a8a029c1f640ab8cee19ec4cd84f705ea005c0a2898302d205344318679133212cc16180ab018e152c2a2814e81570604055414d82d2029405180ed0cee19ec4cd82f509ee06041468679133219b42a7854b0a8a0d2c1a48345067e047c34580e1018e24bc0a686c10d8a1a1434486f70efe05b4331818f0b6a08cc0b84169814a028c076828d0cf6153c2a585450a7a0d2c1a28337024a05dc4548129025625144c984eb0616218c08f868b08e2289c5b98b9f07da0f3410b4145814a028c07686770cf6266c17a84f70cf22664336854b0a8a14f41a58345066e18742568145024a05dc454812b132613ac222865f0ef61a1439a8465018e032c19041458cf219ec4cc84ad0cee266c30e80a5014603b417a84f703020a34336854f0a9615141a58345028a218c08f80c7029a1b0436286850d121cd43bf84670cc60d3c1f6821707a2289a0a2c4ad03020b0c06580ab822e1c240a640a58cf6029405584e9132502ae05280a301da19dc33d899b05ea051433c89990cda152c29e834b06920d1419f8337099202ac292850d0a1e142c4be88a9131205ec206849f094a18940a08453128205a474588630dfa0b0c2be856b0c8a18d43b282810d0624bc37a861f01920a3a0b4c54b0a8a000c0a7c00708f902ae26480a5028a050426480a5024a028c0768145051a19ec2a585450a7a0d2c1a28337027a05ec0a7811f0156218c06480cb125e260c140816901e6262419183c506520f8423e435b8452171a191c6790a9e152c2a2853d0ab2169431a84a5081a0f041bd835d07e9053e26480a505ca04941d986770cf6266c17a84f703020a342a7854506920cfc063814d0d7a1b1434686890e721dfc2678445064608bc482800f00220fd40a74329851a153c2a283c5014e0fd2191c6770cf6266c17a84f70cf22664336854b0a8a16d42d28663078a18741f08473130502ae05180ed051a19ec2a5834b068a047c4f680ab10c50c8608f8862814b19dc05285af0ca902ae33c867b13320b0c259867713360bd427b8181051a19b42a7834b0692053435f86830d621cf408b8535002e02ac46040a5814603b433d854b06960d14052832110c6047c3458adc864319dc19085af0cad0c8633d86791332029433b899b0616260c30e8adc861719ec19b853d014603b41a58177115219dc4cd8679133219b42a584b3058603c4077898902d2113425086250616187c4b4430b85ea13dc32f8ef50c8505462268474814f19ec008800706b60d7c4ad8983014e05420a7c33f069208a433d8677042e172c33f85ee81d31584054c56b0ab5029633d83370a7a028c076834b02ee049c45440a38cee19ec4cd82f509ee19b405186830eee02942da8660814b03a405186830d7e0a3433d854f0a8a0fd40528e5f029e02a44c1835912b5029633d828d067e0d240528233120a153c074834b00b21fdc72f80c481d30294146867b06920cfc10b80e90466241433f805f143d03a605280a30d061ddc33b867b13360bd427b8679133219b41a2833f0b6a2224331892f0c3a0a740748982814b0014052417187e219fc10b416d8c3e0af414840a581461a0c35f86770cf6266c27b8181051a19e44cc854f06960d2406287f7029e260c185861f125e05b44968059120a0664052895b0dda03840a840a5851a19ec2a78349069603143fb8677133613dc0c080a30d061afc18586791332187c497816d125a016c10b814f1306152c0528e7c82db19ec0a789830a9e0d241a5828d018a1fdc39586bf0cee266c27b854b0a8a0d14063816d024611f4431834f06b2085c02d842b02e20f5a185c67b01461a0c3bb867713360bd427b866d0cbd05c633f89ab0332006446d416d8cf60d2c1a2854b018e048c43180c9125e153c1a4828d018a1fdc4ad86ed0152066402c890482a319ec2a7834906960a3406287f70a960d1409189b30036218a0a7c67b0a9e0d241a5828d018a1fdc3bb87330d7e19dc4cd82f509ee060433c89990cda151430e84ad0cc616d4053892d08ce016c1a783f5042d029e33d854b06960d1406380cb014d02a633d854f06920d2c14680c50fee19dc4cd82f509ee06042a5834502a226ac063801b014f048c43140a58cf6153c1a4834b051a03143fb80a30d061afc33b899b05ea13dc0c080a506b2085c02d814f024a2b0a052c5610cf6153c1a4834b051a03143fb80a30d061ddc35f867713360bd427b8679133219b42a58545075215b42cb80a500b2016c482821703320fd449785b5111102960c08e88814719dc33d899b05ea060414686791332153c2a5854506960d2435880a3125e029443184b3058604540898017018e032c06289830fee006400d88db12b6029c0c78199120a016423e8261069e0d6410b842b1d41029e1a2833f053902962a5834b068a029408f868b156d02963b2828d0cf219ec4cc866d0a9e0d2c1a480a7131212a405287f7018a272c08c8033006a236c2ce82c114362a2c322814702d9029633c867b1332029c4c484a90e7a1b2433b899b09ee0604146866d06160c8416082bb11b605a419480fd023222a4288853502e202a405289aa86171d9433d80a3125e) (q (ReplayFast.packedGroup 6 0x2ce33b895f006600c433c867b0696153c2a5854506920d1400b80c30ff2028400d801d0166219446f812103e215b41be8595092e157c23989850012281c513845914290c8652f8a550c7a298a160c9c713be19dc2a5854513a605c62398459130900ce00786770696153c1a480330ff200140614033800a00ca08cc5771c8d00ce0058032816719dc1a583450a96048c4328679133a028c00d80b313be121c4d940338cee0d2c1a2854b024621940c780310146151419f81610582223406580c9130a24c423e85670066016402d890912ee06641ac88df028a05c2019c34f0cee19e44ce80a3068a0cdc4d580b30032257c46f83591d220532018c0330cee153c1a4834b0062030c3fc81190022003c146c54b0a9e0ea433d86790cee1514146859d084a15741fa871312ed046601986770a9e0d241a5803101861fe42a58545068a0cfc091816110ca223408c8013006a0b064f689b3014228ba019c031001200ca059c4b3085e09a40c2857f003602cc1c7869f0e1a1ca208cc67706960d142a5812310ca153c2a283a908fa257c4c2801b019626ca019c6770a9e152c006800b07520ffc49a895e8063028c33b8679133a00cc2bf895f0b0200c446f406b8cee19e44ce894112e900d633b834b0a8a0d1419f80c702c20a7444680c9126100ce33b8679133a00cc1908033023211841d180350cee01ac3fc8185002e0b043a1869d016202cc19187610e1a1ba43ad875d0ed61adc33c899d0cda117c46f803903ca219425981170c8e031c1ff432380a2028c33b866d0a9e15142fd85fd099e16d41918b5688bf0704028867b0cf219dc2a7854506920cfc0e781d1034a063c22f85690b2e15741fa823312ee017448442c18cee01ac3fc803308c20e8c01a8119002e19e44ce80a30cda1b9c3af85fb0ba2117c0d281e111be0b040e7406b805600ca01ac0170cee19e44ce80a30696153c2a58545069214bc295842f08521fe44bb80c1006e00d4035806900a2237c4328909111a0b04178891701961432230c54f0a9600cc0b3c007074d0596545829d051624c208cc0a30cee099c13488df006e1fe2019c0170cee19e44ce80a30cda257c21684b102ce0594432811908c22ed452a8b831516121c1c787270e861d7c26785fb1c5209a446f80330ff1133e33b854f0a7a1744200841f12fd121e33b854b0a8a0d3c23184f688c3059c33b816510ca046433c899d12be12c4051842d0cf619b41a2833f0b3a07840f28033053a1fe44988269057a117c2e885690bf616543ad855f0eba0ffc44f445f8a9e14f41a48337099d05960b380ed0cee19e44ce895f0962028c21680170cf619b40c182c3022a1adc35c87430e1a1db43948647071e0d3c0b2859d03ca000c1ffc6770cf226742a58545068a0cfc14e847d051f24c4310898482cb19dc33c899d0cda0b0c4af84b1002e059c0768183022a1adc3a1876d0c8a1894051842d0d721c34394838d0e8a1d7c1a5854f0a9614f419b8a55051e14d40b283ff090e22ac4bf898d02f2106420f849d09ca17442d583c50bee16d472f416594aa19dc2a7854b0a7a1454288850f02ca25fc4c6899515aa1064272849c851f028c33b895f085a005c33c899d096203b40c182c3022a1ae43868729071e0d3c33686b70e861db4323854b0a8a117c4c2800308f9059e33b895f002e0d2c29e833702f622ac3158865051e2ed452a816715610a3e33b862b10ca257c00b867b0cf216740f2859f000619dc33c899d0586028c336854b0a8a0d1419f829d126211841478a95069e033427b459f8cee18ac432853d066e0d2c0bd88ab12be005c2cf8a9d02ce28ea230c6770a7a0cdc1a5817b11560a2c5338a2f02cf059c230462b8696152c1a28003023d14962da8efe88c305fc33b8679133a12c4051857f085a19b42a585450a7a0b0c078898d094a189432287670ed61db43b4875d0e861cfc39286b70a6a0e3c08b8461069e143606384f788fa2612267c41f04b6020e33b897f0146248c2eb867712fe19ec49185ed0106296a254c7430d3911de134842f015d119633c856b0c650ca63fc82f311bd0c8e1e883f512ed0c8616082c311be0c2e01c8864851f10b42bf84b108ed0a3605186770a9e152c1a4834503e20ebc46f81719096257a0b6c497020d053633d8677029a085a055c6770fbe02ac4c641698e861b120a7c56d0761051633d86790ada165a055c0f31571029633d85730bcd028e19f828d0a8a0d2c33d80a311160584001814f051a289c052867b0a9e0d241a5828d018a1fdc0a78545067e028c445815f02c2152c4ef80a114be02ac431801b12b600441f683f50752169420683c7026a025a055c28d0cf6028c445833f0a8a0d2c06b8160814b19ec2a7834906960a3406287f7029e151419f80a3111605844ef80a511b6006405540a58cf6053c052814512b5053e19f828d0a8a0d2c33d80a31116058433b899b0cf2266430e861f0edd051633d854f06920d2c14680c50fee151419f80a3111605844ef801b0157035c43140a58cf6153c1a4834b051a03143fb80a5067e1514051888b02c2152c0558011001e0ec411485911d8502ae2a2828d067e0d2c33d80a3111605841a4800f0465029610b828d0cf619dc48285cb0cfe3952051c28d0cee19ec4cd86791332153c1a58349068a0cfc19b80a301da) (ReplayFast.packedGroup 6 0x16c3b389770ed20fd43ac8524806300c401a86770a9e0d241a58165018a1fe405281710cf22674051867b0a960d144af857f014e219409180dd1262003c06f828d130a18845da859d03ce15b4124837d01fe0252053c6770cf22674258803501da153c1a4834b02ca03143fc8185058602c400d87690d66045201ac6770a9e0d241a58165018a1fe40c281710cf22674336854b068a048443282c309661fcc2be80b10ed21d9c3598647006a257c00d89c7022e031c24340358cee0d2c1a2854b0242219405887690d66153c1a48165018a1fe40b887f30cf2267425982c3030a19ec1d4856d014e237c2cb80190ac200d408b40a78cee153c1a4834b02ca03143fc8171068a152c09088650fe60ea40188679133a19b425982c30afa02c43b487670c8e02942c8814d0a9e0d241a580c50a8a14f41a2833f066e079c1248095013205dc20682e507da029c100414d8cee19e44ce819d1c9a0a3a058c6770a9e0d241a58165018a1fe40b887f30afa028c2178269030a00c403b866d0a8a1a643ac80b11dfe00642da88df07ea25dc0a6819b11a10296052816582e20004005800902c902960b8867706920cfc0528005000608a41ff89091612289c1058b4e83d32ecc11c8b1e814b05c433b8679133a028c33d834b0a9e152c1a4833f018a1fe40528977029a08bc11481e90aca0ec42e2895f0b4a15fc5ca8b65079a286a0a6c67712ee242402e814c83d315f433b80a512ee153c1a4834b018a1fe40c28171006201dc051867b0cda0cfc19b85b50b96157477f82290b8a3b4c3af85290b4a1d0c12a869d124611dc49b83cd167a2c6c11c8b9a814b153c1a4834b018a05c401886770cf6152c2a2833f066e0fb41fa85a503d2103404c80a504aa15ec1bd83b10aba14a41ad41e98b6a028c33b854f06920d2c06287f9085e09a40c28171006201dc33c899d0cf619b42a5833707520a344af85650afe17e42ca8eff0a5215a43af82550e86248c34e893712720e1405841718cee19e44ce834b0a9e152c2a28349068a0cfc003800d002600440b080c5053a048c44687f9126221940648a951366188400d898506ba257a059c6df0359020e124820680d72614065888c80670ac414140318cee19e44ce80a306920d14018803300d6020c0508a550afe16044af88df072a07c2050c67b0cf215b41c98970810701ac01886770cf226741a5854f0692028408c832101061fe40618017073e0c8a041c08308ae00cc0358a3b148e297c1ff86770006002406f80e5135e27a4432888d0036006402c80ab8e460d52041c06b14be00cc1ff80a1006219dc33c899d069614f41a48345066e2614310893108a2125c0bd8a331156000c06e89af10ca006c00c80ef12be237c4a1837303ce06c404140a180d6291c52f86770a9615140b88a50810308a41f685ca80d700cc01886770cf20d2c2a7854b06920d14059806b073e0e4c06187f902ca02ac090808101fe03f44a186370fbe278c0508009145502060198031016601ac1cf839302ca0d2c1a286770a9e0d2406187f90a8a0cdc455807f0102248c4bf81e903ce096c0a2840b0aba0fac4bb80090e2507a633b88ab016600c42a78349069601ac1cf80c30ff202044bf8373068a152c05581210562042a055c6770a9e0d241a58031016601ac1cf80c30ff20e4c019854b0a7a0d1419b886503d20b0400c88df03ce2504184817b094222ac055807f128606c4491430980660d141a48031016601ac1cf867710ca153c1a580c30ff20e4c0f482c10032237c0f381a5014219e44ce84b30586059406381850a7a0cdc07682b10226250c08286af0d6605e43c08769024a1be436082a5063e0c240a48947026622320f4c6770cf2267443284b3058600cc01880b300d60e7c1c98165018e028c2a783490696030c3fc842f04d206142b6857d06ca19b429e8337088a07a407684971d8a044c4c681070d5e1adc0bc87810e861cdc3af848b0bf6142c2e8899509ca10720f4c6770a9e0d241a58031016601ac1cf80c30ff214f41a2833702f622ac03f8081124625fc1b9898d08ca03c405589b71286006415b81b111bd059633b834b0a9615141a2833f053a048c1ff847d126221941948a9480d702cc01980310cee19e44ce80a30a9615141a48345067e0c2c14e81651262160446f81f103d20e5401c806b08fa2194194c0cd13090c2e05986770cf22674051830b0b02237c0198349068a3b82185c0c7016600cc33b834b0a960d241a28afb0652219400189d7024207c418586e511bd0ca633b8679133a12cc194430b80662ed401886770cf226741a483450af625041588bb7037a18fc0f8830b06530ca400b8358865300cc33b8679133a028c1a5854f06920d1406181f106510d6633b8679133a0b0c5da89a50cda045c35b87430eda183432240b38166028c33b8679133a257c2bf832313ae00cc0018165976a2bec33b8345067e0592191c0a30cee257c2168679133a12c401883650afe0e3439387430eda00cc33d866d068a0cfc2b685950abe0c8c14e83ff0e0e24c2191c6790cf600c42b685950abe19dc1be80a312be10b44ce84b106ca15fc1c687250eba1ad41a5854b0a7a0d1419b80c706b205ec455817f0646125400189df0242278c4328641022d0d6633c867b006215b42ca855f06fa125c191c0030581)))) (q (q (ReplayFast.packedGroup 6 0x165c1d483e703ca08a20f4c2c10b4a0fec33d867706920cfc0f484290aca13d411485cb076e1952214c5a509650b062b1863e83d310a433083f707f60d2c0dd86750ea60b045a281e90ea222d2160c54b0a9e0e9c33d830b05821a6c2ea88ca8ea72db45c48bb309e30e0c278469792760db233ac3fb0b4a153c2a583a70d2e10a41a581bb07ee19d43a846978cc219ec33b8349067e172c2e285650d2e08a23a8cb4507ce010450d46758a96153c1d383fb0cc20c2c34d89370cea13c6278836c8e9f15942ad44298a7a153c330841f0b4a0fec33d86770a960d2419f83c90b9617142b2856304520e9c21484f50d2f0d2c0dd874f00021a5a3a7cae315f62c14572823906151a5e34b89d7038a26fa34bc1c303962c7a330c34b0cf616842f4442987f619ec33b83c90b9616d41a4833f076616942e28565045213d403180510a96153c1d38077085200042fc44f586920d1423bc00103e110a633d8677119623343e3842909ea11dc1ea86610d2d1d2614e8284828b15740a24377897a12d41bb4747948a291c2a9474589ce114a3a1c26f01891d0614d82848e7f115c228473d8ad2156a39dc38518e51ce627384548e6f05dc04e473585fe09ac1a647338ae60dea382c65d0cae13f4382472d942a284c1a6472b88763ac2394c2970d7d1c4e2b787128e4f0e145f6472589020dba391c43506f51c4e0ec81ba8e1b11fc1be4709892e3b141be84330e111c2e00080c08e130df422a839b0df91c1e2298451091a1bf217ec65d0caa0bf43154705860618aa381c2cb0bed11be23784528dfb134c26e85528df310d430346f78bea162237ac1dd0375054e09e818902a6154a378c2a3035d1bb61c8837a8dd315b41c9837a8dcf070c0c946e58ada0e4c1be46e38b32165436fc2d30d9712e42fb46c98abe156a362c38706dd1b061c48be68d7f0b7414246b98aea091c35bc1d303751ad618d817a8d67083435746b1870a0dba357c1cb03251ab612881ba8d4f0ac414346a585623b5a34fc2e90509029e17f80a68d3b060473c469b87f624fa338c6711ded14462e885108d2b3adc7574693869638ea258c3fb0961029627780a48ce719cc444467587f624e212fc67504bd1a461668e7e8c8f19cc32346458ce619120a4c1810291052e0c0814a8cd719bc33540ad830a02b2057c185015d17f633a85fc8cbf19c432f468d8e861c9a345c7430d951a2638186a68d0b1c0c34a46838e761ab233fc73b0d2519b63ae872c8cd31d7437846638ed21cd2330c7790e5519463c087388c9f1d54352464d8ec61d3a29ac7730e9110b63b9869087fb1dc43a3432f8e8214d2177c70b065d05be0bf816e82d705fc0b541178b5e0ff207fc42d022d03960c480fe80db01b40724115831a045206ec18d01b901ae177806a88ef061423b4643869623da320c4bd1d6903160c680c4817f063405f40c3831a030a0aec18902b903060c680c082b706240ad4159831205620afc18902bd05ee0c3817a82ef061c0bb46098cf61822303c67b0c0d048e0c58122823b062c08e411f8316047a31fc5a51ca118ae33b86688bf719e432845f78cf2193a2ecc6790c9905e60c38178806b062c01a45d787f62cda212c7690dc510862b9841506fd106e0b9814284bb108429d841a84af095c199825c847f14a41a5867b0cf2165c11f84248b3f38f43674591974212045c9452f85ca081a292c3a7000e0eba1fdc5b107f514562d38221040914461d583f91499143e49d836e8a1b09240df450b8cf20d2c31986350a9614f471c44f7934e0db2278c93b06a5133e0d6829f050512ce1a5855a87fb19dc1fe44b1966e2d141c18b3086b30d645a2448b9742121e0278b52861319ec18484870b0a16044a844878cf619e44bd858312a511860e381ac88bf13941e3442f838e02ca213c4e915850c2e33c830a861319ec33c830887fb13a432a43ab87fa0eac5c4430b86160c7c45d857f11650ffe1ff8237047a2d221ffc94f161d0ff61fe840116f10fee33b816087af0b9c10243ad914e244403f87ec87570fec5cd43a380c608ca090c67b02410e563b18752871f38cc388430b8cf619e4185435b8cf2028c4c5857f12b10d660278b9486971564194c6770cae0c8e1748ac2858319e4051885d0582160c4ae432180060a7218fc5810b062442185c91f11721614487430991a623542bf88c6858319e442e88dc857b05cc04e428f8ee61d42146ce57035d09a61e58ac684cf238c2e988e083370e0c1a941718bea0fe44bd41658bb2175c051416185ce195a0a6c96d12d616e44774121921a25542ea895081cb039418280d6822f19d413385830bf9045613a80c082270eac2a483ac81ff0004001815a81bf10e427d855281bb110406040d783120582058c275045d029e1a68293045100d608082c9006902961a8842707ad01ae33884f10c46198a01ac4bb023d00c619f83450a8a152c1a5867702e200c4035847d02ca00d44c28161111a033c499893080d7000c0184035806205c454a800507fd00c60b886770cf226741a5854f0a9615141a4833f02ca03143fc8185006a03b40188865058612cc05887690d66044c063847d02c201aa018c54f0a9605c401883b10afa19dc1a4834b02ca03143fc8679133a028c3368545068a048c06e8931057a035c06f888d130a12b43108a270c8e) (q (ReplayFast.packedGroup 6 0x13c5a7435b82e202045df835b07f602045c3834b0cf218345e08635053e0dbc38f86811282156c59085a91daa06ba1adc081177e0d2c33c847f0c6618345e0432387960b0633d8677129216e44a64199833223120f4ce4303d20fdc5bc817105820d2c33c863308fe0dba160c3fb167a0d2c33d86790e3e1a0431a829f12822c6c0d78235047217b45cd41e987f62cf45bc8081173205c41a5867b0cf2153c29e81a1082e2e6c2fa80a312f6189c5d0863308fe0da438b871b07fa0e5437b8ead038208d411c81bb163506862d48ec7064505c633b863f0342122c1c0867b0cf2153c2a5853d0a16127419185a9082e05c44c3835b12f2174c1608b9a82e3153c29e841702e207a2191c6770a8a14f41f442c18a7a06842a5850b093a122c1c0834b0cf619e42a7855b0b52105c0b8835b12f2261c2e98ba882e30204390817116fa18445c741718cf619e40b88ba883430c7c1608ba903420b042458381069619ec33c854b0a7a17d4051837d0cc21494191894109422ebc158862f12790c8e1c0848b03420b0419186610a4a0d2c1be85f50c2219ec33c854b0a8a14f44a084a10d4a13ac30c8ae08db7250428845258bea19ec33c8349066e095448f86db0472149236dcb1d0c1e2ca230cc4cb131d0c8e1608e34863f0d2c73142c186963a1408c8e3f023206842458381069619ec33c867705820c7c2ad85a9178a17d44cb861913020df42268322863f04645e342c18c1a0b020d0c08103420c7c08c8e40863f02045d389410c222f020d0c48b07020d2c74280810afa19e41a483370bde09545dd8ed50db60c7c0d088d68bdf0d2c33d85a90bde179a36dc0810cf619e41a4833704aa3b5448f466186963a122f7c34b0cf60d2419b84150b52094c2f445918bde1644572820f13f116461068211140115fe1fd80811732013c5a3448b8afe028c31383fb0916164433b850b0c7f3914191c3230cb116462bf80a30c4e16445d081191c6916462bf80a30c4e0d2c027851102323a14292cad1168514461a58e8516a509a61348acc83330664115438b86920d141c544f5838a06aa259c2b1020912c61458194875718fc5ca42c1809e2e7a040c3fb010108ee1608b73044f08ec5b0845d14f5020604083ab1d8e089a243c3f7051902061d5808106920cdc2d0894104a911de2a7854b0a49089e4a082270a1510a6340874c875710a41d583fb090d0eae33b85a30caa195c08b85450a7a0eac30686770b461954273804d15b910a608b8e42884f0a7c144828287d3195c32a83ab85d213aa184c5a10ab5089e040834b0cf60d2419b825504a6168420a85e683d316445bc4117822e2b0a040c0810b4a19dc2138654828b07140d6409f847a06aa040ce65013e19842a7854b0a8a14f41a4834509ea12cc21484771dce02040f38145076211cc1f4841d03d20c2411383ab16c90fa627a86770b46195c32a85450a7a3b9c275813907d20252040c4f50852000404044778b4613d4214808106960d241a281bb0ab6157423b442986960ffe2b28e7a87d3153c1a483e90102001406243e98cf619dc03180650b950eae5d1845917690b0611d8bad08b62a5211dc45908c62a22113c67b123a246c2e9891883d30d241a2833f066e24840f48b0c82cb0fec1d58226813f198416084290aba19ec1fd867706920cfc0b2809f0a5208a42d185c6813f059404f83fb04760fa411c82678086280211dc3ff0852157404f823b07f60d241a2833f066e1a4c13343ff8962027a11dc3f90961089e1ff869283d308ec11c8a3e82cb027c33c867b069610a42ae85970b2a07a42a786610a7a105c1fd8165044e079436d875312421444258475382ca027c3a8c3fb07d30d241a2833f066e099e0278b0c844f19ec33b854f0a960d241a283a903ce0fa411385ca82cb10a42ae8752813f19e433d834b085215742cb81c10b2a0e042a786610a7a07a420b83fb06920cfc5bc8b3d0ea2099c114875502ca08ec52686db0132273c04f80230ebb0db43adc6850e3d1d5619f83fb03d210a43a8834904ce08a45bc855d0a9e198429e84170a222c6c3a9c00d047d144633c867b0696165c1a48345034a1a4c0f386db0a21099e0f484290ea22bd41fd8b3d0cf219ec1a5855d0b2a153c330853d082e19dc2a585cb04ce082c50883e91249099e33d82668ea30fec59e86790cf60d2c2ae85970b2a19dc2a7854b03ca0ea43a885cb07d21a6a3a8c2270d37010450846758ac639ea31fc3fb009e2d12214c42909eb158c1a58e7a8963013c2eb44298a9e198429e81e9082e152c1d38429024212c45ca8b7907062d6a258c54b0a9e0e9c330853d03d2105c2148121009e12c2259c6611c9510a633082c187f62d240f48e48810319ec33b854f0a8a0d2419f808083d30fec330834b0cf619dc1a4833f058212cc0f484290aca0c2c11485cb079218fc5d98b0509ea07140e081bb164518fe19f83fb069208a42a5854f074e19ec09084b10cea1a6c10582678c7e099c472469b86920d1419f833715f63a741c18af08ceb0d241a2833f066e286c50683831d6518fe0b2867b11f2175447d44f587f62d245b68b8917662c14511820b07061d5a185c5a507ce0f0a184c30b02ca0c22090c67b0242059448785d3122512ce16085a507f60d2c33d86790cee153c2a58349067e15742ca85c70b8a) (ReplayFast.packedGroup 6 0x15642aa85cd0b8e10ec304434d896a0d2e28f8120869315c4319410d9c7a10b4719836f004a06b423f810d053e04221a2c4e307890cfe13a83a2866f09bc10143298c621c0a18fc4b5089a1282160c2ff1d19017e07e811e80bb16cc103820305f209d4119405b80ba016c02f87ce80bb21c402e87a6857b09f40624269838e162c21481ac84c712dc2628108847f000c11dc00101ad08be2718452844f13ec2808452842f168c740403180621cd20f4c0310e11054e0188152834300c4383419980621bf206fc03101bd029e01880a682cb00c4348414d80623ae2090c0310aa5045e1a68031822e00c208cc3c907ee0f0a051c26306a902860eb81bc810310341e34031833208fc2bf8121010219e41a4833f029a00c4050811907f605940d0800b0456028c1e5887b0c3e2a9c5758b31092e083431688fc814715fc0a6812101420fec19f834901020684005822b01450686090814d01420fec1a4833f010208bc11f81650a4a15fc051c31f0232028c01841658242053405083fb033208fc00885f9092e085a0a6c0810a9e15140f440a1847e151429e80a1001a002400581a109d605340b2854b0a8a11d411d8bad15ba132c4b041658a96151423a86790cee0d1419f8227053a259c1ac8964829b151429e81a109d60284005800d0afe08fc194808106960d2419f826902ca132c0a68e8504550686050800900160eba050c32901020d2c1a4833f01423a1411740a1814215fc194834b03420af41078e8505810c7e33d86790c5d0b0604085910026003c30c42bd8afe00c433c88f3057a0fec1608418857b0ca41a58e8505820af472c42c18332048411f8643042f013c55141a1842e08fa0b8c5b912cd02862bf8121047e0ca4040867b0cee0d241a2833f066e0f3c292872d0142001c72e80130716068450d848b02e20b042de85bb11b10b06456835d116106662bf80810cf619e433b8349067e06641608369132e0fec2dd831f120d0da633c81990cf60b042bf85b707f60d2419f80810b7a240c18fc22f05e7002c11542c18a9e151404081e9047e15fc0cc82c107f60ca418f804f0cf619e44b7803106920cdc5a485f50baa2d1448a852904a90b062a7854501020bcc1f58199001a0b02179c1990afe020433d867906920cfc4b7850b07f608aa160c57f010219ec33c854f0a8a0d2419f83f1046618ba0ccc0ed024202042a7854b0a8a0d241a281990142004472e800d000e004c1c5811f07e2031416082f307f61642179c67b107e1f4447882f3115d0b060cc800d047e15fc1e7821787f60b020ccc23f068a0cfc0cc85251586002400583aa83330664090811907f615142a584730a9e02041f5823f0cee0da4309861512cd066610b83fb0c3e153c2a2808107d6028e313832901020d2419f8511178e028c005822f072a0662051c08106920cfc11580a30331187e2bf862710f50e2e050838a8bf304841a5854b0a8a0df4228835d08f917be43580ef1019175e43380f1100911de273813c8833189c5d743e98b620bac10243af868a0cfc1d5c29d0d3d0d6630f892a86471a1c36142178a9e1514040857f006207a61f5800d07e100c60188216829b19ec33b814d11de24042db88fe829b082433d8677132205320d0c011144e11744f6416581022e9c1e58b60824306840b283230bde0694194812107f6153c29e8349066e105c12a809906b20ca41a5867b0cf20d241a285970b2a00dc0f341658bde06941fd823f0652153c29e841903d20eac02785d702ca290a191c3e9065204841d783fb0102153c2a28349067e11dc005800500260fc411785f9064623aa1f4c329069619ec33c854f0a96165c2ca81e500260ea21d7c081176208fc1e583cf07d22d921d5c32902420eaa191c54f0a960ebc040832902422ec411f854507d62d942fc83228bdf17bc3a8823e8bdf08fc02783fb06522d3c30686da81470204051439581022f041078a2a857b013c11fc329072a04845ca82bd07f62cf411f800d0d3517a67748354857b0af41a483370bd20fec12a45e98bd2198415e824d0bdd17a615e823516360ca41a4833707f62de40908255172a1a4c1fb81e8857b2c6c1a5867b057a0fec59e8239173616a42f444658b6214ba15ec2bd07f62cf215ecb1b0cc20ca41a5867b0cf21c6c1ca8b7902422e542cb859503820e040d586dd0e3a0dbc2328aad057a012c566446588fe12242328ba08e371c6c2a7853d072a105a38dc66116360ca433d85ed082a0fdc5bc81210d262e52330ca4d07f6011c59e463f856e3b72317c50b12dd18665988345067e0d2419b8a7501022d1c33d86770a9615145a1847508b623b44b385b912c5053633d8677029914961a48345067e0cdc29283cf1d660f2c292c08116d20f3450f41998cf219dc0cc88f48a1719e433b89730b7223ca194c5570651122e4fc81cb13550fa60068a1a872b2e7c307860d172604645d040a3978208345854031814616dc018435b838602ca133c00b00120a720f4c34b0cf616a42f34121824207a41fd804f04cd0b060278a008333184c4794121801a05c41ad854f0a8a02041f5854b0afa0e9c0f483fb072a06641e583fb0696153c29e8349066e18342ad887b0b52250420b825502422db20ccc0810cf619e433b8349067e25244a6894b0582187c2c088eb0332249a1cac3fb06d3))) (q (q (ReplayFast.packedGroup 6 0x1c3c34e81c10c5a00ec3d389a908e6075c18f81a50f361f843b589eb06aa115c14080ea8d3b38f438b81c900ae28141a1833d068e0cd434e89eb0e4227dc00289a90bd2043c4f783fb08e51c8638786cd06aa03340ca469d86860cf41a38335001e1e044fb462d831a062c0e08019007626a20e4c18b03120724403431f830e062416a8129027627ca0e4c47303ae062c424818d0f26061c4108779108206d43ef81a50a7e0fec20c82b3145218b418f81c906222162316c18b10a20df42448a0a8393062c02b8a05109e1fcc0c6818b0f2611cc0eb8849030e20843bc8841036220dc132803b13520d0c0c4833d068e0cd44f5800f01d627dc14081c9109a04a44f5800f1346061c0c4833d068e27cc34e813b05ca0bb417882810452239a0ebc4730a9a14fc0c6818703160a7c08289ef03ae070401d81bd135215e42bd8a29094a282c2448721003221420ebc18b030e0a7c08289ef0eee11cc02b8a050ff2075c007819d135227ac0878025108e10b4067862c8ff3062c0c3829f020a27bc2398057140a0d0c0c6833d068e0cd44fb87f91352000c4f588050f2620843ef80f510a2054442780cf032a1b3c71e87f780f21fdc4f348058196032405147f980ae281419a834706860cf44fb818b030e0a7c08289ef08e6062400b80150f0238f4216802501e61fdc4f38047008a27fc1d589f28fef06340c38097072a0fdc4ff836b009e282c2068a0e8f0306240c586cf0e221e023bbc18703162244077883688e7015c5028343031a061c19e8347066a062c4fd8473007626a43bb89eb001e27dc0e187c7112220dc3bc87f7034e0a7c077810513dd1fde0c4818b0dba1b6477486cd0f030d540ca8457051203aa3bcc18d030e1de23bbc18b00ae28142a68547018e1e043bb47f388c628920a8c54d0a8e05423efc18b030e20840c4813d10a604ac4f9478188e606340c5803b135227ec02b80c70f0215340c385470196043c4f7810708fe1f7c00c88c9016611d424b8a0a8fbf15340c685470fa311f43f3479b831a062c45f884900321f723c0c0c700ae28142a681870a8e062c14f810513de043c3bbc47d144a118c427447393f60d0c19e877313d611cc14f8283033a0a72239c1c1031a061c0c584730f2620843bb8779846a01fc04a89e68eef015c5028343067a0d1c19a8777135200144fb81a90dba1b6477486cd06aa033c0ca4777804a3b240d344738382015c502854d0686061c19e8547068e0cd40c580cb0192028c4fb8005033a26a4494810f08e627bc083847f092e02cc505477386860d1c007800303cd17a600b8057140a0d0c0c68189068e062c3d38807003221b42f082350ee20a7c0d881e713f6003c0ce81a713d621d436e80cd0bd11dc60c58189100e061c434810510ee03bc4f745e18312061c434818d0bc21e9a02bc343031a061c0c483470316004c003800d002227ac4d480570f4e21a4403810f003227bc436810503ce06c42f0c0950ee621ca02bc007001a26a419a834706860cf400989f700ae07040e185e113f5015e003800d135200444f58771021e015a3b9c07f13cd015e00689ef000e0d3c1fd80568ee3001c00680130a9a14fc1a1818d030e06241a3818b0f2620dc41081e707f627bc03c812713ce27cc04b8095072a04f40d889ff1092013c07a8a0f10a21dbe1de84e5076e1c1c24f45e1801a0cd41a38343067a004c4fb8011034a15443b781cb143215bc2af85990376156c2f085a30c0d1dbe4f5818b106e1dae087841880af0d0c0c38189067a0d1c19a818b00ae004c006801113ee079c4f589a913f6070c4368891106e049c08780c913e627bc45e813b0502041202bc54d0686061c0c4833d0a8e0d1c19a818b1d662c444e2800b00122ba40f38a79038621b44488837024e043c0658ac5154a232409e8151020d01560c6818900aa015c3d3476987120e0c4e44091886e02423b3c2cd058a06f23b2c4630ec70e2431e83550e12162a3aac17308361d4e09d875189fe035a39ac39f06f51c863de80ef0f3508c614182f7050d08b6116833b0461129e2ae873c8947129c29c84a28e3712dc24e4225897a12d41be4223844a088c08b47099dd21d2a383c40d07851bf62d485ea8db7186439186088d5b182c3918eb0876315ec1ae837f096e0ec21c5c271071618641ae469b8aea1ab2349c5790ab51a462d5841107851a1e34487148d0b18ac27e865c8cf706740dd467988723a6c1fa409184de024406046778b660c6418982068bcf179c2f8c5f104e23ac206fc51901bd198611a82028c8715cc2f5462f8a0e035a316c71106a9187e28280d68c3310fc30446138aea09440df40238bf2008a1f9c1d90ade06f21f7c3f30a860fba2fcc6850e2916e61c283528b23077c0db457f8af606fa2a9c10f0049153e1c183548a97138c22a42f9840e0be4101454583c206ea06fc4b701bd14f616585fa8a5316b420e44fb89f60fb2292c2210a2a01d417d813700120572262c57b040e06ec1018313058e1312288c207098a080a285c31b020614840bd44cb8b660812262c27305f2045a259c46306a9122e0ec856f0b3510664fd89ef07f7061c0c584b2875f061c0c483ab85ca04ea1d1c18d030e0e56124809484bb0e2c21a8609082e097413e852301290e2e21a85e304e218221b4c71d0e950d762bd837a86b3) (ReplayFast.packedGroup 6 0x25a056c0ad019e04bc0278049148104be59d80471495033e05680cf1496011409740cf809a01241d78a34815b052c067818d030e02541d180ad008601340a48343031a061c0c48547068e062c00580750a4a08240fd8001001a04ec4dc81e7158a2af455d8ad703860f2c3e4883900361d5a0a5c14b019d03be1c28022819f061c0788189019e061c0c4804f01dd052e0c68187012a0e8c056814b0aa2151c00683eb05ce14520a5c04d008605261d789f2815b02b4507803f025f0ebc56540ad800202b2095c187031605b2056c00b15e616c458c8235139a070c0d586d90d9a0b9c0058205041202b2078c0f11676012c56540f1809a013c56040ef88ee2d02067c477172102be59a8385138502b658c89cd0dce2bca02bc54d0a7e15442a3874708b6293a011c54d031a06242a3818b00ae008c00480ad0f4e1e4c05780cb0fa102be0568023001202bc0c681870f6a06243d3813d0fd604ac53440af8312063405687a700ae008c00480af02a21f9c27981870f6a049c0a586bd0d8e033c3f88517062205ba067c189030e008c004818d015a1ed43d3812714d204ec02382eb14e502be0c681870f6a062c3c981070fd203c453240ad80460004004800b00ae0d0c19e8347066a02b44d88a7914de033c00c80ef02d214ac27684f3014602ac1768261025e01e409380af06460522097c9b100320d0c1a38187112204bc45241698046002c0048001015a033c0778187031205a40b5813d114a04b453441698046002c0048001015a033c0778187031205ac09e812714d103be4d880190686061c0c48347031621a443681e702d206c4082887701de29920b4c189030e21a40c6809502d221ca0b5c0230012000405689b1019e00641a1800b068e015c0c3816b112204be0f3854d0a7e0d0c0c68187067a0d1c19a818b034e06c4082889d14ca03cc451812f145a025c1ca8a750096013c534876f150504be0c6818703120114023804900fa29a45398a83114204bc09d41a7831a061c04a889500f628b20b5ca79067a0d0c1a3833514de06340c381890aa2151c03c8127145a29a40a58097012a04ec36186690cda05ac3ab820905e2098403a83b707d62a0c2da804f042905ae1a1818d03120cf41a38335079210ac03a81fb14ea08ac02785b507a9033e0c381890316201c4108127019d05a603f8a2c819f061c0c48023001202b4534813d09ce06240c38023001202b4534813b027a062c403805714f215342a38a8708ea213c2798459029605a43bf80ce825f07ec1db8074819f194c42b82f50cbd02b605680570046002c004818b0312201c2a68547025e033c23e884e825f0d0c19e818b053a211a066c54d0a7e06340c385510a8e08d403f80cc815b008c00080090016015c0c3818b015a27140878019154a041c082829f07f611fc4e2810f154a15341a181890a8e0d1c58881e7016621b45aa80cb092e11d446440cd812a1d1a056c023001600040d3818d030e06240c5816b0032033406580c906aa1c4438a8e330dae065c1048075015a26d4082829f022204bc0d789bc815b008c0c68189001600040d380cd0192032c1aa87150dae065c104807502d6006405689bd025f06340c38189025e26b404b83951386012c02789b9139a0edc09e412f830e062409740ad819a008c0058001034e032406583550e2a1b5c0cb82f10e2238cc0b5826500320afc0c38189022202b4097c045008e26e41d589c2815b26840be80ad09520bbc15081ae822306340c3823500f602544d640cd8046002c004800102d6099400c82bf034e015c1a1818703120cd443481c9019a26d40eb80f1022226f415b8883038a18943188079110a02b43228ea70d3103360e4854d030e06242a3818b020e11fc097828110ea0334440835508ea1c4424b8e3d06de2722097c187031221a409d887d025e26e20ebc189030e21a42a6853f031a26d4078888300f226b404b83951386012c02789b9139a1dbc09e41c98312061c434818b020a21dc07789b482d7069c1a1818703120d1c0c5880510d221b40f381f1034a15bc0e481b1020a21dc07782b9061a0a9437d868b00f228c42868aa1009605aa0e4c189030e21a40c6809510e601fc4d6810f07f628c20d3c343031a061c0c48347031626ec0878019153604140d3886910da079c0d88095039221ca0d3c18b030e26ec0878a9b020a00641a1818d068e03240d388bd1132079c0d880951216072603f8a38834f062c0c38105068606241a383fb0502079c09d88c3112204a455d4023831a061c01187b5031221a423981d7113a072431688910362225404a807b13cd008e0c3818900460b5409d812f13e5008e01181c9031a06240d387a70fc2075c06487770fb9069e01181c900ae28141a1833d068e0cd43bc862d063e27ec23987710bd20a7c4d481a7000a1b6439089f6863f0724316802300ae28141a1818d067a0d1c19a818b063e26a4002803b13ee20142f081b10ee10c7e0d280230ed60722011c69d039227ac00189a90bd211cc18f81a50046106407887f6804727ac00189a90bd2075c0c687dd0fc2008c3bbc2810fb1008e00189a90bd211cc02b8a05001e06240c5828901d6115c3bb802306a91dde19a834706860cf44fb818d0382072c50c856f037606443e781fb04511a760e48057140a06340c4818b0e2e)) (q (ReplayFast.packedGroup 6 0x13142bf41af8b4a06ba0f5c1ed068207aa239c5a91da1017e164805e868b16bc1a2444b8ac2122a215c5b30789092e18d824a80e70c140394419897e07221f5c57b06fd0ef62b68734865312e419442bd88860af21ddc5b3040d01b6282806c876f0e241aa43ab886e03021d3c76705050a36200823d05190e56244836e86d70ad4141434d84da0c640d882528647168473642f58ad21b220b5c16b05e90c7e2d084a686230ea4011430d8c222b7a17ac33d0a8e18ac32c42f38eda191a178c5af0ab50bbe1598283056615d431a82d105de15d40de42ef8aea0acc31a8e69097217ec2d4858f0ab50bb616282b685b716c4271865c857f09ac11942b989fe0572091c2db0509038616780e10982048a152c24903750a86281830701b6035a132c13504c313fc0af424b820614840bb40c381820004061422b8b660f0a039c0730c5d072616885fa835f0f841e241a79d9a037c399416f86fa10cc1bf416b8b4619720a7c9a706d504461e28431078d033614b8284815f14d4367409f850a0b1414340898a7214ec1bf814f06f102162d782fc80f710c41138455069a114a02ac64f0da5014e2a38189030e14fc02a844500a601d676784ea80af15b41c9855f0b31014e02a8053001a092c0298013001a015c02a803f00820044003808500ea069c2a6844506ca14fc24f8343031a061c1a3818b072a079c1d78abb157a29a44dc8a990386120c087883c80eb0d94222854d0a7e061c0c58107020a0ad424e405380a6132402a807b076e015c03a809f008200fc0c68187012a08d40d3818d030e0e541d78abb157a0b9c2658285050e0824144829f00fb065c72d81ae80a7015c1b2807b076e153429f85510a8e021400083a900a601f40448747008a02ba03ec365070a26b4022804700f9027e1fb809f08fe120c1b2854d030e15440c5810713de2a9400083a9136a0e14029409f813e183c5b8409f86ca15342a8824b001200041d48053070a26c422d83710e32112a03ac05700f60edc00583650a9a154400283a900a601d401f8041013e2cbc057c3af1589027e1b2807d82920ebc0574075940a0e144d44057813e015c042818d030e052c1ca807c80af027c03d83b7077a06340c4833d068e014403a800b00ae052c1d1816b04562e042ae8e8280af003402a84450a9a151c03d800908ea000404f853f031604445248a2d00ae26b420580cd07f615fc51882b3021e2984250848510bd044603d809f008a011c088840b15920ebc59a4111808e011403d83b703120634000800b00ea0ef429f8343067a15441a3841f0af603340dd81f102de0ebc740822a819b01ec1db8189031a0024005807506860cf41a3833504b207ec3a4409f80f60edc1de8343067a0d1c19a81c90e0e027c51e8045008e2af41d78b0c813f01ec1db83bd0e0e102c02a809f010b021c1d78084813f0d1c19a825b088a15341a1818d0312151c00680750412002c004800103ce11d413080cd145a29b44d881c30dce396c04f40cd831a062c0668a3915d226ec11e845b116e211400c87d6819b063406681110f961f5c0e1823d13590446222818d00ae116c11e89c503861f12066c445030e033402b845b047a01e44e281c3111d03360c38189031604440e1886f1076224c45b8265100a0332088c187135a044403c889684cb062c41d88b700360442130c4450a9a151c23a818d03162dac5818a8f13b6070c22d87cb1076006c05541c980aa072458a84450a9a0d0c0c685510a8e0d1c0c58051001a2d5400580090002079c5778a7f08ea27241d481c308b6008c0ebc7cb003620ea0e4ca0b007e13a4564416b8afa15342a88a0b001a0e9c5aa80010ed2008a043c087019f00f402289f2810f279c01f8a3480f702b403d407d966a0104505407b82d6033c03d8a53008a13a4569407b80f6003403e89e7007e075a03ec07b001a021a03dc1c900aa01f401e805500f6092e3078a2480f70c2c005807a80fb183c52e407b808a01ec2748ac480f705ac1e185470aa20fd41e4805500f60d4c1ab838908b6000400489b080f701ec022816b019e15441a38eb10e2238cc14783af15762b5c27a807d157a092c56c4087807a011427489f280fb06340c385f51d5a021c03e87c0849715d412585ea83930724520804b03af13a451a41c9808a011c0d3c4e9158105ae0c68189067a0d1c2d285b3077602b404282f300e9021604289ff008e279a029c0530045033e02a80cf0c2205aa0b7ce65158105ae0568a61008a011c56f83af16a105a623f8106825f184453040cf878615ac2ad812f0ac21574067816900aa183c52e83af008a2b6a067c055067a0d1c11580cf0c1e2d340238a5c8113153429f85510a8e1d1c0238b2e810b010401e8a4080f706340c38085011201ec3dc4151870207042cd412f8aa2151c364855b0aba0fd2056c18d030e025a02ac12f015a0d0c19e8347066a015401f84e30e5901560a880ac80a706340c480550fc6014c43f41678a9a06342a8818b02ce00ea0a5c18d030e103404b412f82d602b40978a4f008a052a0b5c4e3015904be056812f09c605aa0b6ce5b032505ae00680510b6615342a88b5f02d21c1c00083a916f603bc4e8416980e2033a097c0ad025e012c0a8c4e3029713a4567414995920e144dc412f815a138c5a040cf831a061c0c48075076e) (ReplayFast.packedGroup 6 0x1dd409286fe85af060c0c0817f0ff60c142da8533065a0c9c19285090b82057c41681250b0217f42e782d6914f060c0bf802d01ee06043fd85b1040a0c1432b88a58a1218aa42ec2070402169c1828233800a08ca189c3190626217219bc275066d03f6103820504de0c1408b402d81ee000c164817d005a0c6c02f80fd0a7205dc2d882e50a5e0a140188204805b00b4452488b8886222a150c36716fd00b60c2817f000e0014000802d004e1e8c3d5806d054214143d687c3047e039409f82fb10e21ec426583ef03221edc2de8afc914b00d40c2817f000e009c45087ba914706140bf850709fe1edc3df8351088e2d72450c45108b1227e01a815b09fe113a22cc45916ba2a142318baa88b3116453b845d16dd116622c845b152503de07b889d967e1f5e3078b4a81ef227407b869e8477060c0bf8e95103903de07b84e701cf0a0422980e7028104fe18080d681ef227c1448a71030606040bf829f0fae1a84355889d027e1144229847f006a135407b823b153e040c3fd413f913a00044fe813f09ca010c59c423b860208ea09fc89d14e2227c14487d70d421aac140818302fe0a7c22a847f01ee2a7c0008103027e187e180861e913f1a7c44ecabf113700fc44cc00113f91e8e0c18181030a05fc3fd80270f450f9616283e4912f08e40d546b7848a1ada316c2c507ae18b473247f788c2071c76487f6912b118c2fc4765838e1d92449c2ad056205da292c5790af6128a088c5250221090615488930505086612082188e030acc2bc863885db0a1c17682848b9f173c380489385560b3c082423384ea019c119421983a6086227ac09509ea0262444c4430c110576282815c8a3f141c0af4219843222242ac85570a3d223e15881b6911b0b94100488b84fa0302444c2190482080a138c31904e2045a06ac10f01a901ee2ac807a822312d4088488589f212d428c81208e470e5c39185948ff311643fc46bd8c22319a262c1c30dce13140d540e38ac2378a037c06f01c618ba1adc38506b500de2b980368b1f15ec2c740a18af202821a2c5af06891ab602486bc87af16c41eb44a98ada12a21d1c27b0d5907b61d181ec91070e3c1db467b873e166a28fc67b034512862b7858f0aba15bc1de84a9073e078428f859b09721282440c56f03c206f206fc40d01bd21f6206837e90f7183c67f47e98b5e1fa2330c2890cc121de3078de28dff1bfc16b48758706071405940d38302060c06948738b3609ec30348718b4e087c16f8204806f00dc2ff8474873b0e741bc486f821e03e2435c041184121a677681928b7f16fc0c9416d87ae3994104823502d9219e3078dd481bf0dec06f837e90cb16bc1e34863809e012464f40df8296103406f870690bf183c61245f98712071c1db85f90aa521762d8820690af0e5c3034475882a094423a41ed849207b234cc5af0d31069e2d581a690a716c46cd48519b6618346d8484d9a32212e3068d16908f37843068dde908b357c3068d609083384c41fc60d1c211c2638486f6907b0bec0ac483b8c1a32f203cc079113520163068e088ff3118c66a47f78712154a3f9c04d009637523f8c0af0ded104e209840702411fae026804f1a691fa627483c48eaf183c6a7469d8c1e34e234cc69909be135c34e458f8b1e12a201bc41504a21a6c01b8757013100de20a82510d36026401b837a8d330f1c34c83c48fc30e1c08781c700491f7e0e381aa8fbb183c67047798ef2361a3ecc60f1c29182e3078d548a7b18e429e86328be311cc2f886010c151f5e0c0818301a113d6291817682db07140b684f48fa3056417d830504091f1622d87c48f9f2acc3b047cb87a2066a2a7c4590a9d1f1622c8cda8b730e142dc47b987061c7c38a836d0232066a3abc27903e1028615980a08d2f0a240ca45b98d2e16e20f8c1bb037e0b1c0f8436986da0da437b464d8712072c3ab45bf8c9a16fa02ac05509611e6e1c284b28f030e1422d86d28eff183c69047798c1e36223aec38506d91cd61c3875d0e691dde3078bd88ee3183c682476f8c1e2fc23b6c60f18211dae3078d7a8d0f0a2c23180d50d0e0d5a27bc38509ed1d2622d81cb021e0e241db85f9004917c62ab85550be211ca3a3cbe500962fea39ac3870396154a396cccb00963362390ccc70096335a38cc60f1bdd1bf66b3804b1bc50c7618e81768d0b1a1432b46fb88b60e0c369c35512761b4a2ddc3830d9a1c3c1fe8193033616ec2c446d389060dba363c2a9037d1b0e64e860f19351af6027804d1925163e1de81e1037606f4194858e8d3b0f74090840307851a6620483dc8373091c0dc468b896a11f2330c1c10329193632686d08cbf155431a464f856a3b5a316c319006104de09b834a87cb0c4c08b43dd87ba0f92312c409092202222bfc313062a15fa1a5c2fb02b904461e38111069517ae29b853908f917a62a1854908f9178e164811e8bc311442f084548b1f0dcc2c783730b3a10d42f186068bc313e423e458f84e216720d3c40b078e069c1e1452b85660a0a292c4f90a020f1228bc38306dd13ce38b836e89db0b9c14244c5841219821a2c4e300f70d1403d83c689530e7c1be447b85ca0a1223cc47b0a8211e2253c38f06a9122e0e28383014512161c281c301450f961f2812081bf037c1e344778096325a0f4c56d03d111d62b986fc83db))))) (q (q (q (ReplayFast.packedGroup 6 0xe4030802d03e6060c0c2817f0f0e206403380b9060a05640078228807301840c1818502fe00e4180805d0f0e02d4034405d86020364000815880730004072805d00d6055c013803880d7141402e818502fe00d444f80270f761ef4003802f11461ed202ec061005a060c0c2817f0f0e207405c80c3103e07d440d83190122017407285050a0e209c411817f03060c1c41885bd00d61dd43be86510cda03941e4817f03062094299852d0a4e055c27f83c110560ed454084cd08b60f4a02ec17f030620940c2878702fa0174130815f022e208c1e0882b0a120b2c1da823b1739030e17d80688183280c1058ae6817b083410789f4811f0bec04740398a6214b41958327030a05fc0ac815f018e036406d85070a121ec43dd87b70f8616f4311806b0ef63a1c331829108ce06441a887ab00721ed2047c30105090186030802700c206140bf8001000600d40ac815b0f7a0c1c180850509fe1f0c3d887bb113e1efc3118447175501ce2e58447174901860c1818502fe1e1c030830500ce01cc2a1815e80c306140bf81830f0e00b40f9832d06560c94293817d002e2064030881f03ea206c1a6831904de096412988170ba206941548117060220740c881cd084a1e0c335883280c305fc0c181850f0e0bec030806880e7019c08a40698006056202ec0690a3d00b601680f7030606040c280fd01861e14047805d011a119202ec08f0302060c0c2802d01861e1403980fd01ee142c40680c10002001c002802b100e017405e843d086e2024115880b06f2037202ec181030606143c2813905be0cfc0818437012201742948202820706040c18807101a202c735837906ce0fbc5048b8516ee0f3c40440c18a3a0bac0a040bd818204541378200811f06040c18185005a030c3c280fd017a03f412581810306061401680c30f0a01cc18d80f7011e05e44458215102a148c408827504de202c2e987ff0bda00145dc8a2104222c02047c181030620340c28785011a023c002805d1016001c01583ef100e0de440480dd86ce28245c283cf16ed030e07e831b01ee030c0818135000603740ac808d05f6217209ac0fd0206030c05ec0b5017a0852081c0fd018603dc099885d011a09bc00180010182150c09f8284818703dc06183e901fa00b40c181850206092c003800301ca14140fe4103826a13fc07240dd82f214dc07240c3800201cc07b8305000a000c15f846502b101ce07e831b005a03dc0be85a701861454103820504d6087c08b82cb058a0b1c06e814d0206000c1328183030a1e743cf878f00e6035c3ca842b0a6e14140bd8799012618843cb83b51739040e0168183030a03f418d80f7018614542d38207040a087c135817d022e0b1c16580dd029a09940818003000e01b40fec44f08b21e620a6c08d022a150c00180d681bb09ac0c18181030a1e1404680dd0299030e07b85a701fa00b40c18181030a030c110821303fa1e12109c13300061f420fec0fd063603dc061821b02fa087c08b82c705960f9410e802d0306060440188130ffa07f41258215011e06040c1880b101a14cc298832b002e000c015880706f216141b38a7d071a2bb4145868d05e507f617280f6829b06040c188130ffa201c2c2850b11160eac406859d10160de415040c381ee169c2da80fd063600b4196832b064e060c0c0817d002e080c0fe814d011a030c3ff821510e20f9408b880305960b1c40987fd0322084c377842503a216140158806842b0c6c0bc853b0e15030e046831b026605e429d80c2829b16d4016852d065a0c9c0c1818102fa06143c2878b05f605341f282cb058e1e3c3cf87890322084c334877d0ce61e84284823e83fb060c0c0818504de090c3c2813302f2000c29b834a81fb00b407b8183030a05fc3c380fd03fa169c19b82150b6a060c016818102fe1fec17d81850f0e03dc0be814d07ca0b2c163881d105e205c119881903f6087440d825f05ae15f42c28581038a208441680dd0c32170434d823b16490b5e0c1817f105e20742da85310a5a0cac16b8831047619cc77a864685af060c0c0817f0ff61424232815e84bf060c0bf882f103a16d4299852d065a0cac00b82d703a21b842128ef30eb219cc12f88310b8220b216bc18302fe20bc2c0882d0b8208ec5834233830605fc0c28787065a0cac19380170322084c377842503a216140158820842b16d40c1802d030205fc3fd82fb030a1e1c299852d065a0c9c0be8051016a02f40348067029a0f944118819058e20740058215102e1bcc0c8872f146e01241ea41fd830600b40c0817f0ff603f417d88a5030600b40c0817f0ff603f417d80f705ae07f4411850705ca057a0fec02d01fa05fc0c181810ff60bec0c2878703fa08cc40c41fd805a03f40bf8183106207f40c087fb05f606143c380f702fa08242de820304de05341f282cb04762ef216bc183030205fc3fd818500c21e1a0fec02d02fe060c41881810ff60bec0c2878701ee05f42ac85b30b5a07f40ff881910360b5c41185bd172e2ee418980b5017a295c0a683e5047a0b2c163823b03762c92189ca1d079a001c5b342d7887a01a428383f081fb0614016817f03061e1c0be80f703021fec18988a70b4e145410280fd05960b14163882f103a205c0c1818102fe1fec18285b5103e14b4193832505ae20c432c867304c2) (q (ReplayFast.packedGroup 6 0xfc4fd405980b2033c00b802307f601fc1d7853f031a15441a38335031604ac5648149070e01dc5628ad3146a059c56c841f04b6100411e884300361f52067c059030e062c082807f075e2b3c15a830c80b3005c01181870316016404380ff022a041c00d80ce822b06340c4818b0f4a006c3fe40ff87f601fc1a1834701fd041e02c8087030e005c1fd807f068606341a381270f5603fe0f381ef0ada15847424087804601fc0c681870312062c0434059804601fc0c681870312062c02c8087803a007c3c2878702520b9c3c84059868e0fec1a1801701fe079c00580590686005c1fd834701fe079c03f800b075e01dc04340ff815a008c0c381890316006c3fe80cf824e205a056c053031a06243d2812d0f9901de0c3818b02d5016601f8a0a804701dc0958159015a03fc03b802300b102b6011807f075e033a03bc14d004701dc00b802300a215342a8800d0621008e03f8051075e061c0c58159020e008c1b980ad022a2b7c0228a60822b01fc09583af022a184456741158316061c083805100460dcc056812b022904be0228a44822b184408a407780ee04bc000815902662722097c12f029b01dc505807f075e00fc564412f80fe0ebc0438059830e062c083812b00fe06342a88547015a02541b983750046052c09781fb03fe01642ad836107d904ce095815480ef061c0c5817900ee03de1fd8159026501de0c3818b02d203dc05981c3029a01fc1d7807702be28e20b3c5ad05e903de03b836502b2059c1fd8187031603dc4d689bd02d705a40a640f786ca0fec03f81870316041c23f800102d628f407b82e705b505ae03f83af029a021a0b3c54d0a7e061c0c5816a80ef01141fd836500fe0ebc0c3818b157a01dc4dc8105020e0a7c23f800701660dbc0a68ac503821c5c51a800102ce1c3c14689f306a62b641e8831f15ad01de0c3818b02d201dc1b7414d830e062c0a6407787f601fc1d78abd030e062c03b8a35029b05340bcc29f020901de38f86810e2e1b341fd807f075e2af403b8049010e2b2c00585b3098a2aea0b5c49d020d057e0058086829f0b9c14340f780fe14fc0c681870aa202b404a824d082d03962b48e6280ff04fc02981870316041414f810708fe05641a3833502be0fec129854d0a7e15442a385af078a0f1c1fb816b08161274229845706be05e4007800900061dcc1fa8641063e039407b807f162a053c588407f831a061c0be80b30f8e22cc448807f149105f60e181c715f105e61af854d0a8e11f20b5c053030e16bc1e283c70316041c0af853f0aa2151c20f83750caa156c2e1808482bf06340c38347066a025404b841107f609520a6c18d030e02540a6809681df158c2e6405b8a9a15441b283a901dd01660c6818900b621fc3f1805911d5056e0c38189027904be29f81870312151c097816a82b3061c0c5815882ab278430889d081cb05540728b54826b15d409a4159856a04120abc7a7100e0064436415581ca2d8c1c389c4829b08d4243413f830e0624029813d01e104d62d0874e82672cac3068b26825f04ec275410380a6040a08fc01910b104560228a4e82070b9c0b540ff825e293a07ec01f0f3103de2a683430bf606340c389ad13aa27844ee863d075903963b489d5070a2e0206ec7d301161ed206dc2a70c8903660f2859a81af0a4c14140c383660a0a060c05f023d0246048803a817b18ac269850308a502d625285e0811f12fc2284073837a09b40df40678b46195a030c1db048a06ea02fc4bb0982114201cce2b0e0200d625c81c8805f09e4062402d896a140c090402b8b4616a437c4027805e00ac0168027030206140038003006a017c26088a10f5100b601787a2805700b401780670302060c0bf87fb0a1620340c08183030a1e140f985330a620cb41958017000a0004014802b11161ff440388110b0601cc3ff80bd0072018407f820b0ec2279450b8ab30aba073c2cc81a5046e15a412b880080e7222c408858304ea08b41d585b5101603fc1b3875f0d1a0e32033c181030600bc03387ff030a1e140bf87fb011a20040fb802c80cf06040c18185005e1e1405a802d03e601cc19c806680e700bc0c0818302fe1fec0c2878501720c6c0be82c1022d00be0178301058a01a60028320805f00040178ebd050a04cc034406b8aaa15642e24067868200141144039817a2bf41058a1c805f0004002802d007200bc0bf818303e601ac0398067103101ce182822880cf05fc0c181850f0e00a440b802b1042000c003817d002e02f4060806702aa0bec180881f028620740fa8191103629ac0308091105a20942218073104e2214414837906ce2bb2039c18502fe060c3c3835108b6208c57b84e500b9019e0c1817f030a1e1c0158821000608fc317806680d706140bf8183005e1e1c016833b04ea20640038003005608fc060862f1042019e282882306a2209a017c02f01b21a7c01c4061865a0cac2c180ff0f9e074202ec43d07d900be0138001006a0b240c2817f005e1ebc047831902fe06143de817d01ae18bc3a88271022e141428487b70f7e1f0413587bb089e1f0c2db8072805f000401a802d030a05fc030805d005e1ed202ec00700b9018618282fb0f5a07d43d9405d82fe06143de80d70ea214143dd844f114500e6000803900ba000c0c2817f02b20c1401387ac80bb) (ReplayFast.packedGroup 6 0x9ec2cd4181892211b4078417f85663b5a09cc4330882025a09bcc010263183c6024039856600e2085cc070c1a3012069c38301a3077c28b4027880a0f0a010c257165a009c4e0802108fe0962010c183004e27040c28257165a0e14010842d0e220742013c02707ee095c59687d7167e226c55f810b01a22ce41e083c908a6115c1ab871500061a240698a7082171f5c59f84e5167203460218898804f000c01387d7167e060c0c0817f14e20a0c143828905aa034435086a31c7a1aec1b8847f08a2115426484f9026e04c455f8139021603043fd41d18fae074459f425f83be0dba12cc38504b1096e25b845084af1f5c59f8257024e2ce212cc183030a0dbc3ad802084af010c00689fc84ab1a3c35442538af20ffa126c29b0a55092e1c18724848710f42e4423d996e183c65a423b8c1e350a119c60f1b95035e15480d6845b15dc115c49504471154228837f02de146c27c822501e108862bb8638843f12542f0421b97c634b41c38d32842b130c2fb42138ada166c42b8596840f0e4c2b6849506f907fe2b08e8283fb18446f341fb848a06da060c0c10982178c75f403185ce0a1414382c50776132c33b803083eb0a0432b41ef8b5211cc2f386010e5500963ad802483d307a41c1872683d31b046a541e59dda06520bdcd410ace347a09ec13d02f60502057c38903960654057858a83bf11fc0e8c73f06a901b63a284e707d20bac0368140839f07140ca41198e3a3ba41b6811906a507361c1838918150446272811108a9072626a846e8223155c2728110837b0e0c28787ca83670e240e585bb09e504460888452813f0a1404f8030834f3b5c096847a82cf16bc0b341a18a36107202bc55f1ca6015c16986cb0dc905ee18b817a833f140421c80f0833306fc0398767050e064617b831501d5063610883cf0bea16fa0c5c5750d8d062623480f0830f155c2ac86e282fb1b7c2cc417983961fc4359416b886e00ba0b4c60f1ae9059e26b83c482cb1fe46dd845d19a1057e3e28dc082b712bc161861d0ce10566167811a82ab139c76b80e70d3d022628d808882a715ec1f5816f0a3603c20a6c04f008231420a5c51d0a4211520a4c1db03be03aa09fc611195904ce2d780de825f0a1c141857f05ee03aa016c1c70ec5008e011802c8223008c088407b804601ea096c0230c5904ae01184128253008c34c412780460d12090c02307b9045e01181a6822b008c111410780461442018c0230061041601181e88207008c0d040ff80460662053c023014d03de011816481e3008c09040eb8046045a067c7050509031e1ec83c280f30ad4143402380f2008a043c5770c6501de2b1830880b317bc43c40238046003403b805880fb15b410b40758ada1b22034c5711d45016e1f085a50b89008e03c802280a715742d280a88047014c011805993e601040818ac08047014c0438023079201a40048001001629a44dc8abb021e1a1c56d405380b2021c01183c900d200fc022807500ee0004005807d00a626b4087868714b9014e011803f008a016403b8001001601f403a814b018e014c2a6854708fa114c02d89dd0c1e274202dc023010e0f24034810f00b61a1c5c54077809600fc03b4075808a012c01f8075001201de08189fe80eb016401189eb145a00040a589b100b629fa02cc05900a601da02cc10301e1008e01184c9030e062402c807480ef021c2a6853f030e15442a3815307d901d609e8ac48047014c0348023140a00044e2800914f2043c2a6853f030e06242a8818b02a620ac407812715890166081804b165d008e0118b5f0a8e1544043805107da01dc02c40238a8e1544043802300a20fb40c3818900ea13a409e40758046016601f8ac48047153429f81870aa2281402c802302a62b12011c023019d01662a38023088a14fc0c3818900e9008e502802300a6153429f81870aa2054c02c402380a6111403480230a9a14fc0c685510316052c5aa849f09061fd44308001138a0ea400d8956819f01345ac4087810e16bc02983c4819315bc10b40ad8aee0ffa03fc6d70d2d01f651c89bb0296016c577406980462ad4011806900fa27bc1a1833d04cd01e6029815a80d3008c03480c913dd01a603f8023015a28c4067854d030e151c0048a6508fa002c0348a9b051601e2064c0ad007a28c2056c0cf004601fc2a685510a8e02b402880eb14ca11f407b80c907da03fc03b8104819306240c5892b110e032442d41058046183c55740ff804602b401f8a9881ef008c03f8aa5019e02b4075854d0a8e11f41e68aab0c1e08bc55740eb80462a940c681870006025c4da83f701d60f34555814b09ee2aa2075c02306ae1c4471e875d1552052c0218aaa819f008c03f8aa50312062c22b846301d62992056c02300fe021c0a58aa9004627bc552800100b626d2043c103027d01fe011807d001a27ba03ec0230c1e2abc021803f15562a6403bc4e502b501a60c6818903161f6c3d480c90f3101660978ac4803f1f2400f8794804703dc011805900fe0b9c143829f050a0a241eb8e650412067c11a807d1375016603f82e7050a0d0c19e806880470fec03f83af00b22af40438023068e0fec1a1801700ee079c03f83af00b22af4067801b0159033e011811507f601fc1d78abd030e062c40b812905ce20d203bc3fb00fe0ebc02c8abd0016))) (q (ReplayFast.packedGroup 6 0x114422a832f1a4a13e41a780e1198a03042f585e10bd20a2c1df83a503ca085c1a481c10b3a09f401d40e1800603566a883fb01b2114422a832f1a3a2fa40708ced1aa2036422884570802351c69281c31aaa073c69f8471198a0a2c02ac05501a9073e0e181bf090a1c441448e33099d0386228836b056a03820dfc38506a90386070810881b303646aa82c107e106b62b781be82a3115c77c40d982a203646a984011a8e349423f81ad039e34720d6c47f1a4a03646a981510802351c0e28875016634fc1c381ac839f00140098be91a7e0e24217415181b2354c2008d471a4a11fc14f828302a234fc00981ce804b043c01241cf8802351c23f8d2501b2354c14f828302a234fc68e81c51aaa004466284b10d9e38f436281ac82a30a2428b87170d9a1c3c0e78d1d0536355412b8cc481b3349406c8d3f02a20c840098d1c864300446628d55051608940d6c00717d1054614f8011050608c41fd856b0c6a192c009829c81b334941908d5506b6102c2b08d5508fe10046a383ed0652003c66281510e221e6c2598be9070203620a8ce3d1c660dbc0a881ac88170a7c1f6cd5505060a6c66284630802351c23f8ef9070a00145f443219aaa0c841adc56b07e10c861f68d5708fe349468e83210802351c1ad8be9000230ec02082a71a5d0c8614f84011a8e349468e82830512102c5f482310c6a192c190440b8d62167c1ab44058e5203aa200cd5108021014111440991061182200c4011aa110162bb83fa871f0edc1c787de880310046aa437b87aa0dea200c49507e10fee1f68d5687e318346ab43ed8c1a35521d5c38907550fae2ed86270b0d0fa668e83e5809e0a9c68d43df8ae20d2425f853c87330fe411c839881f306b436e867f0d0603e21eec1ad0706129a0eec0eb03ba0ada1ebc387071231a20b4c1691af50f56246812a8783375c11c8e1a87330e1c39887de86570b4c6e84199856615e40cc8032843b0cac2ad4205843a081208ec39901e1017e02f811c81df169407743918722100c1e04325880a0c921e0c3c30ab20dea09ec4e5078238dc09e42738e0e103412c85591d8a0b2212dc4bd04b506060c0827284b3096438343cf8c1a32da1dfc0f10972023a13cc279087a019401480c4875717d41e742598ab221f2063c0c7091a100c0c082fb08a5031e248848d04b2031c2ac86ed0922123412c82fb0781031e06382fb077d083e1078c7d04163632107c20f0756312209ec40d02790b2604b82c906f50f4e6868c11021e33921e8c28b03c9095643782550aa50f3e3ef842906bd0d8e1c8836308621bb21e2c56d0726157c1824333812e03143a183330e6d09661ef8258877703c407f849308a9075618181f482a715ec228815308a905be2b6816f03aa0df21dac4e500f50ebe0228d308747164c1d143ad8c1a37821d5c211041a317a17dc4db05f50e9e15187f687371f7466f438d8c2230aa1c5c03f1a610dfe3068cba86e7183c3088dea86e3183c65543678c1e325a1b0c047009632521afc1c70b110d5e0e1819483ab0e6c07841d383a6075407540f98aa6043c1c0870d01f10b2e19482cb042a0df21a6c5570e090d2e30686111bf50d1e026804918390d163088c788687319c3068c64867f1834625433d808a307a138c271028909a63088c8680ff09a42c5829f0e9a01fc14143318c1a31da176c285050e0bb416283310539062626d84d10312114219cc2eb066f167c362425f8e3a3ba412f43358c2e162a197c44d0e010aee146871e85230714146829101a71c7c06941fb85ba19620a0c0bd06061afa037c2e90d3e1fa4274806f0281076e0ed81fa820f041c170808285330a6409140e788a60a1c142814101ce187a06dc2bb01b50a3634086d705190cb621381ac806b15541b582b500690cae2aa81d083cf0b1c0f3431d86660c72179c149037503d607a8282825f1554179407380e60e9c09740359cd200d431a43278d7e0a0c15480ea864b103c078431f8096010461c431d84f213d218bcc91009a328218ac6111b850c4e2ae858e862318446a2430d85be10542f843098c1e18446fe43078c1e3702182c8730b290bee26880f085ef15dc179c52b05660662112c1c303c9079e13681b103cd054e27c822502a50bae0e5819483df15c40f742e581c635ea07ac2cd01e9016e2b1805a819b0b6406642df882a1cca0cfc4bd033d0b6e2b785448043008459942d78716099a012c387038e009436242d38096013c6a9427d84fa181a121c44304850b2625b844101e109de13e888884e703fc22a40f584e63aa2079c2770c11022e34a87970f0e022c3c6405980b2175c07a80f30ff50b0e15a8499057d0b0629582b30af2066215fc28308a218dc31c856b08310a9e0a7812d825a13b204fc2e50a5e027c1024221856a0882150c5af09c60efa148c7150dae1c44719828d835a09c6213819484df0e0c37b426b8f363bac25842678af606ea09ec4e507821024201845308aa04f425a850501e1025e04b831d01310296211866f0a2613bc255832f0cda029207ec26701fa1f9a133c01d0032213a0b2c1c3038a300a0afc16502be377a037c30100dd099615881d084c3101c1c8837884b30f640784257870612ca0efc1c503c907460cc8282818f100c06341bf80e606fc3b38190830b0a6435f418386821b2c2ac8557030e) (q (ReplayFast.packedGroup 6 0x35e420885ec85370e0c2ea88ce824300c4012804b024102a60188025009615f405440b382ce00940598d850b5e037c2bb82639b2218346c740b3804a012c01885af1ae202cc06f41a98ada037a054c5af0c2235f4054860f05c9059e01280450d8504fe018804b1ae90496018876a806b00d47384121807e311a059c577015f18446be4025824e00c41318025015e048400680b2824306a4000813e821b16bc08683c3078e137c090410d881e0c9409081668167012c6dd40258062098c004802480f30114652402584c6003413180af00f20a6c19680b30096120c6de802500022fea059c263015e012c0928cf51b7a00040e2874701660e1c240810d1b861b3c34b836a865b116c308800100960cb43c086fb18050cb600083530352300c1968bdc85370d5c131832f015d01e613180af00f20d8c14d87810002012c0984363865e0d5e0258cd0865f0004025832e80f30d5c308804b1b8633d42b5807886af098c05786110002012c1a9856b035201e45ee43538352301a197c1a917a90cb61b1848a8537012c183407986d601e415a82dd053a0b4431a42638062098a0f7c691082207ba131c03f0536049c0258c5e839f0e1437381190da906a62d781c3070a046436a86dd065a0d5a0b2c29f039d04fe0258c00825318445ed406581be15b403240af8062012c057406581be15dc000840d0e0e01940e281c306d102be05781a9025204cc022837082530cbc0d48129015e16bc09285770ada003409f8707081a00040b2831500cb0f2429c80650132025c11a848f06f20e041318353053e19f4388413f8aee011409f43698c22306219ec611180d0cbe057829b807e012c11bc60f18c9073601f804b067900ee38d803a835302bc018804b046502be14d8127015e0da401881cd001a04a42b981a90b5e1c1c19741a987920f9c0d48ddd1bf2388c10680010c9a30520d4c3e70792071429c8125046e10340328099012e08d424783790702098c14f81a90dba1b6477483fd06a61bdc6fb4237808a012c65441cd8ada15dc710816d8c1a387a057c127015e00fc63840af824e0a6c0d285af1c0e0dec700836f078600040f5816d1b8e02bc0068dec815f302c70081c5069e073408980af1c0a10442f28cb1046e22ca057c239015d0dbe1e483e707c6380c1b78dec86f7381c2b5880486df00c46e3820d0c9a000460543698096049401883498716317a17ec22f09c616bc17e429b824e0d24025829a869304cc197c04b008a00c4654432985e2152c24884e3045e16bc32a81410046170c20182a085fb0bf42818654853700c46e3427d8c1a381a12fc60d1b9502ce0e283870672109c0594257818205141a4827c84430da45f5418386060a720a2c2a704ae051403f80c1065e060c2b882c304be0a6c0278d2b1a6e33ac00883f919861cd4110425f818201fc0c185710af20cbc1b2825706de097c1948d2286df03040a2829a865f01fc06081830aee0cba057c38f0c2a186c057425784ae03020a2c2a702890da60008c3c86b7010c0278c34828b030403f856b02890cde2fb870305a20a0a19ac3370d5d060e0608145809e051469d402b830600aa190c2450de904be16f847507461a6a096c12f1d3101fe09682c100fd053e159814e861b072c36a874b066a0baa112c4d308dd086e1c1839483cb078433d41bf81e20e5c10b407f80fe0304027818d854e348a03fc35b00fd05863078c4280ff03041f4818d04fa06fc003807e81ab0f7c228407f837e04b433a80d503ca0a9c0608161061a39c403f804f17c501fe02781c51a72086c03f863b0c2e197c14f8224861b013c69b41619aca16a40b0829a83cb03042e881e5061a071402782a71a5a086c115430d97da0c840a784ed01c30a7c07041e5854e0792115c3f906d1063609681bf01aa0fa4060822b0cea06346ae85a9061a32540238d3105ce033a0c6c6751ab635640e2818d06db003461e40d5825a06fc2af80c11d0a0db400880c106de035414f804f1a720dec1e840d580220a0c11880d486f7070c0038be286df013c661436d8abe3a1412b42bb838a0aea186c30d1cdd0d8e144836a837f0d6c0df4349854e0d221adc2a701820d26027869c865f013c6964329838a34b469b82bb87060fe415d836c86430a6c06042bf87f213c214dc04f1a650a3611c838e837f03040df827d809e0a9c69841bf81820f9413e82a7018206fc695825f809e03020dfc04f1a5a34e411081c3070a0a3412f87150daa06fc30d819484fb08ac09641618282058212bc04f1a3507966b18d691a6a2fbc1cc8d4c83bf0d8c08141cf8512077a096c1cf01820794027812d1a75079606081cf025a0792110cbe30086000461a421786f60df20f2c04f0289073e06081cf029e013c69d41cf8182013c0a781458c1a34e2070c2890449030630580c081ab15ac06a863481b3126c11040d58c960a72060c0c1000a354406c845108ae11542008d4717d20fec16182bf065e33b414f8d2501aa354c20484611a7e1b74238867f0fc2331206ac3fb1aa20364060845108aa13e42b5800f01aa17ac2f483bf0c65035600980c187f6347406c84011a8e3544228845508ae0cbc6928d55057e0a7c0608d53038a051436c86cd0962331423883dd1a7d030606a80c1000e34fa060c3fb0ad6354406c82bf053e34746aa82c301aa) (ReplayFast.packedGroup 6 0x7de05581f701560a9c67d80d9108d07de1538dc683570c4464240e1815600940d58257040e038402082a71b9d0386055802501c2081c63a8001181906ae15381ab0096373c6eb82c319f106ae02582f481570a9c05580f9004a06ac094804f03ed04a6012804b025107de195800701c2303a0d5c0f9004a06ac0b9804318c200041348c02835702ac012800717fe03841a78256815706ac0b980ab03560094094804b007e36e462e800900020cc43a48bfe835706ac07c804f10ed06ae07c80250fb102ae15380ab035605cc07c804f001a0d5a0d5c0ab004a06ac020804b04ae038400383748357059c0128cf906c600fc12b816580220dba055c0ab02ca05ce012804d0251059607c8165009e33f20b2c02502ce03e4026825701c205940278c0282cb1a7c174817308363b3c26c8301047d04a612b869f02ca3b5a055c0ab004a04a40fb824b0356340a125c025049606ac6dc8c0901c20da20d5c1ab0e3a145c22482e484970094125800118d5092e0d58ee90e3a009428b82e50496153c23f845b067a193c15a825711d2012c198433d804a38720fbc0f9004a342c3088e170c9e0caa094c025025201046dc8cf9004a07dc327831f807e095a0fbc1ab1dd21c74125854f1c3904a607c802500823742055c2a7015604a419e8025009e0c7c06c800d03ed0c7e683800d0c9e0c7a19ec35f025304a4197c04f06e50c463068c82844318346f14129815604a418841f7808230ba094c041004a18441b640ab8156088418480ab825207dc197804f08b603e4012833d01b2342c0e28041185e00040558bde867b0094683864f06d10cbe012833d00860d1406c832f06cd0d160218c5b065e00045fe433d99f203646e241f782520cf4027833d008207dc000834483ef116c1bd81c506ee02ae1c4838f03ee02aa1bbc02506ed0dee07c8025181e03841954345804a0d1219ec31100860cbc35e800106790c46012831084431c6406c8770825304a4110804f06bf08cc06c887a82530884197812886af010c630432f804a09a607083528253088409480430c1e002413441298442010c1c68001025108861108017065e00940708257009600fc1af432f804a0cc41ab836884430094110837b06fa095c025832e86fb193c0018bde86f7338c06c8cc086ef184408bcc13000231e207cc0f9034e03e41038116837f15b424881be80570ef41cf802a86eb00345e6436f801a0dd208bc11701f200941be837b06ee0dba1bec0e11802013c606437b81c203e21bbc04f02610dbe012876c86af03845eb4117822e010c1ab804f0002317a1abc1170086013c0008236822f00941ab8117000231d208bc001022d0d5e012836f00820d5a1bac2e90d3e05cc3aa83011d9d0dbe0208dce81f30a9c012825701f20134025834f869e0d3601f83648547010463a40f9854e03e4012821184ae0094026804b1b7103e6153802504ae013407c418780960dba07cc0f9004a095c025803f18ba00045ff81c30fe609ac0048cd28057101c2b68217092a040c26985030caa00ac0c340f9804a095c02682a706ea0d34012825700962ffc6e78dc500fa070c082856d1ba633e411184951bae0a8c43480f904220d7c1984375854e009412b804b00020dbe01f8c5c86db003463c43698096095a1a6c02504ae012c1a6436797ba000461643659b720d8e0068c5c86bf002462e4357804a219a1a6c34d004a0d4e0268256869b0094153886686630a9c669432f80062ffa0a1c753028509f642f8c2283bf013c6ec416783be0124012816704ae081c0d3827d0653013c654427d804a059c12b81a70092013c1b8423d84fa38220efc02502ce095c0ef820789ce1a7c76b82e902aa1964162829d0cce05020efc025047a00940b38257034e00f40238c5d000203845ff4181879e32e206ac469077501d624a80d480af15b403e80750abe081c2d481df08d2015c0c086050df21ba20d0c4951cce087c228854903420dda188c2f51bad0bf61a6828485eb18346ea42a19bea18346f94271866231e2110c025039f18443078e1c8357071436a86dd04e106a62d482f482cf0114012804d054e05860258ca6824b18443078cbe823318346e141178c1e31da054c4e308aa124422985af065219541ba802305420f6c17e4025824e0092032c07d05f900960128065015201bc68f402580de049c0128065022e35040188d3100820db208bc02500ca04942d780311a62010461e81171a9208842d78118822f045c0d4840d000235746ac830b17d608e41d58d5a824b049c0128065024a01bc64a4125808e01bc092413f808230f2092c0311a61019603781250efe0584006812502c2019411d80010b5e04fc3b78119870a0462032c167024a16bc0328d3d01be0c42032c16102ce043409285af00ca1d5a0b3c12502cd046608c81c3039e1b740fb81aa82cf04fc023836682c301bc0b040e18d3e038476b4161824a05840208166865b1b5c3dc42e5838a0f74213848a85370ba432e41eb9dae0ba435a814282cf049409fc60f006234e206fc57701bd04862bb82f08153009405481251afe00340128121024b0094025812481530094054813e824300fc62440b3870a0462054c0b302ce0094054812100960d941a78001022606940f580310b5e35dc5f98383038e046436e874b0fbe0d7c11a85f30536)))) (q (q (ReplayFast.packedGroup 6 0xd602b8017092e08b408280a902a6114422b80d500560a846ea8dd11b36375c016826917fe00146b9402b802e125c39c8139002e125c39c80a90205005e11682a7002e004c103802b002e00340638187028900ae1038017001a0b0a00bc2a7002e0194044802b001600d402ac13d1bad00d601580890016021a015c02b006a005c032808901fe01fc6fa8c131b16343c67381c31c3a0a2c231805480ff01fc00b402b80ae005c2b6802b044500d600b80570ada088c11281be802f0a9c0448017001600d400780810222049c08b8c131c2e343c70e889519cd045e08b80431861045e0218c8517a230ac44a8c868223370c0208c6e8103005c02b800b011202a40958220806b001400bc089006a005c07f808104d2364c6798ccf17ea22546ca4081802e015c0048111081a020431281c9041e0fd421e8679042d04460048089022203fe093808901fe084200bc1270112005c08e8dd70082045a08ec0890002021a088c26902cd00d60448d8304d2022401a8dc31b52044412540358112360c08e80351b51092e0278df4844336bc0218c568423369c0278dae810f013c04341679b16010c6264089854e0624044800b0152059c0c380c083f731440208d9a82e717a4229416f809e010c62c4167811204e600582c282571ca406b8e9701d615ec35b4089854e0222081c04d028902260958057011215b411181bf0a860984032816f0272069403e8269044a134c08182ed066e07ec22b82e30c7e0d04752825f082a0b7c07285a9070216343218355046a1c4471986f119de013c678412b82e604e2044c167011204e40548269040e08440f28ccd17e635dc1d38cee811308940b38057001204e4125845508a20224235812b01e20de421c82590441092e02b848d09220f54078824b041e10e421e8217842e0ed404b424b801204e4110c269044107262a180570012072419941398272015c2b68223037e150c1308065040e0514269865903f60b8c12581e504a9097e32a8557042509560268d9a849715b40e882a903ba03ac122826681ff081c07f42218c1a36240218c4a8273049c10c822081ff015c2bd81d10552054c2488e9702ee123412582d301d60a04181865909a603fc09c8216849709141368266844308843068d7a8443049c110411180ae1894206857b02a604441d885430591088612f824b02ce081c0a2860d044237540218c64844300240268d9b1ba22ffc669857b02a607441c481cb053e11fc12a42198096081c0a2416782ce02a4110417384d205ca0b3c167000209a419f40818b4a02020b3c219023a049c0b342198002047410ac0430429047602b857b02a60744030811d05520ab42a1826101d6134c0fd4215809e313a040c057081a117c040416b82d602520f2c04f00960302040c3c301020c2c1ed84db05f60ccc246839c833f0c4c0f2413d809e010463c411d844612442468057023a085a043c04318cd015e054805680eb00f40238c3480af01d409e808700ae060209ec2a7033e021c03a80570279067e15380750c1a011c6ea4189858e156414d40c7856a031c0c48454810f02a4043413d808e375a043c207028a01d409e8273010d04f603a82c1027a011465c413d80ea01141e74111822204f427281531d32114c24883b9033e0d720fbc2150b2d07ae6d781678c1a36b2043cca102ce326203ac04900ea013c1538c8d03ee125c39c800b057501d602480ed009a013c1538c9309ce1ce424881ea80af12542bb845100ea015c234853c80eb021c03a41f7876607da0b7c5410a7212340b741d585520ab416981d501d5033610c80cd01d5091e0218049009e307a0d0c0eb048e0bca03ac075092a11442bb81a108d614f214dc4e705350b1e10383ff0281087e1d982c68283139c17481410cb1021e24a800f043e192404342c780920c5a03fc56d07660134103807e84e701140a241dd858e0772107c13d04e507ce0f9820e84db09b418e42618a6e0982172c56d0e4501ce2bd807285a73a5c19340898a320222097c57b025d0b0e026835a81df0f8407742bb80860d1a15ac3d9072109a60c78034837f12340df41e58ada079204fced9013e0c64297426189fa008c22941738c1a3602094c04504ad03e620386ec81c3225c21486f6815700245e74035804a02ac1038257054e00d4070812902e60d3201ac025006a02ac103825701f20a4416982a702c900d60708129006a0094055820704ae0a9c0708173007e371462e8009000200341988bff045a36e41d38dd68157038409480ab01c1077e0218c5e8157009415380ab02e6373a070c0e1040e009412b804b004a081c12b82a701f205960268dd081c30a9c05580f9004a077c7054035806a0094103825701c2012c0b240d19dd203420b2c2a7009a33e2070c025006a081c12b804b01c200d40b28291004a081c12b82a704c201341b24261804a0886103831e82cb081c012825700960b0c15380f91bca0a9c11040358156009415380351a12013c67d403581c209840278165054e02ac6ee80f9006a0a9c055884682cb013c13482bb02ce0a9c05580251b7605941a94269815603e415381de84c302ac07c80251c160a9c0948dce84bf183467f41f7840e0d4a070c02504be095c10380e1009e07da12fc04d01c1035671b84d3092e098406a424b8c1a370211fc25f1b99) (q (ReplayFast.packedGroup 6 0xde0bf8128806b1c540694033808e01246e7402b808e0eba014c03d18b9009e5f583851a810056027886a8023049c12b4003800615ec09980570022168c00a812d1082009c02783ac804f000c2bd813300ae004400a85a3025a21040278dde802b00442d1800300ae04b419780030022168c2bd812d0065004616080030af604cc02b80270022058c6ed4011804e004405480030af604cc02b80151b9e36ec13283cb19f600a400080091802335408786871bbd00a602b857b0266077c6e74015804e000c2bd81330029009e013800300ae00ec0fe40278052000c00880370af604cc01a805700763a5c0e882a9004e00ac030800102060b4c07583ef05120614181847902be0c541e5896302e23bba013c0030af6015c008802900760994013800900aa0c5430880651bca301c3a48d0080ab000c2bd81d10052004401a805702a605a4169855705120b2c0af82e504260c140e0838101460c1a01dc04f006f000c2bd80338266073a014c00300ae02bc001857b02660412008c00305ee00a40018057108e013c0198029000600d417b857b0266383470780571b9e001c7098c0d0022382c2fa817903961acc1c086cf06ba14d414783f707d500ce0148073000500a600182f7001a009e30880030af604cc02b80870c220152008c57b01f2054c1c986e50dd20f142af86f902f9000e04181bf00060bbc4238003006e0bbc0df823d05de04bc0b380b90aea01dc17786130d3604bc156825104c609940c581c1109600440d086bf051204ec0ca4011817215d4132812f10961224177801104c5000e0df81b30582000c0df80158292059a008c16d0c1a305c7088339009a0a2434f8256800706fc077803700de06fc05482c1002a002400180111ac200fc64040118b460044064860d01e5005601b85a301ee0b0401380ed09463a5c00880c900de06fc23c8029048a06d4169828704620a7416782d1002a000441e80a706b2194c432809302ba01643068d6119d2051c640401582260054263810c8053168c07b85551d2e032403784f504ee00a400a83e700c61722014c06f1d2e13d4014808c804f0b040df884d006e3a5c0df80c9015200442d186a70066064416e86d5007601040138009015602cc63640278d4e0b740198015053a045c18582410126223a008c0c90b460f8400881af004e016c3338653050e0a14154829c806f06fc01b82ef108e00dc0df8175025e15d413281bd021204f407d8163809e383207dc69b025e070407d820d05de064c09dc6cf1c7a013c7098e0b043637c207dc20d025e1a6c30982ad053e15d413282ef02a6077416982dd06020a240cb81e50d9e04ec3558163009e03ec2448e12821304bc2ba8251031606a408481e4837b0bbc1314037837e00dc0d9c2c1108d00de16081bf006e08f20bac1bf01df0b0411e4037858206fc01b80ef02cf013c70940ef858201bc0258d60806f06fc05480ef091205d401b860d02ce00041a58e2518fe06f470f41678c1a0d2c7128c170366387a01bc48902ea001c01b860d182e0cd470f413d809e3422077c1bf015205d4077884b1d2e1a9c01982dd007618341a58e271c4a305c0b38e1e81df05d40068007006e004409e86a700660b5416e8289053a03bc16686d1111e1bac11a81f8827b04f468a417582d216bc0a4c04f107d044602782a282131a7c0038011022207c207bc1d101ee075205cc57504ca16a434d861305823a5c0a985ff0aba0774169866705fe171a046ce97036e13d405c81d480770ac416081db029203ac0db82cf048204240ba808d00750646019828904ca1a9c0e18197048a0644104824106b2024c3298864837f0b040df8372838700cc330888e837f06fc30882c10c1e013c70e41bf8582067e03781878c22183c0258d6c82d315bc0a981d503a1041e1e582be81ef01bc122826504da06ea03fc07f19a503ce70f8dfb18fe305c10580f68123137c04840ef832e082c63d82eb179d016e07780f300b503de19686ae81eb01340c34083849203dc08381690ab215bc041820305f20b8427a827501d60aa42c880f5036d05a608380f70492143415286c7055a09b407582d9050a0bfc100410784920ac4447850d01861564166810682cf0e0c0bc413d9a26344467d813d17c105766ef804118fd054e2b7832082a307dc2cc412f8aea1044128812f0d2104f61c3817882730e0c1c28c0e825f026413c81ba8257159408a85c8823b05742294117859a0a72088c33b053901ce03982b304c50416308804f1b15040e2bd82d704f61b6a07bc249013e3b6423d888d0ab20ab407b82a481530a9c040c0810152081c68d8127020301346b940ff8ade099206ac5a308aa114c32a85030d15031e22a80c708a502a605482190101031e23f81508153049c040c169009e02a4040804b0efd02a6037877881230c9443240898ad60bc2040c04b1a3d01fe021804f185101960048cdc80af16c40f64037801a07ca01ac037025d00ae01584a9110218c40cf402b802e12a41cf83bd094222040f082db020200040484017854e015c00b849708a2035422b80a9020a08b4210802b054201941348e75000a00d470b8c1307820e3a01ac057002e125c21081050152114422b802b045a0354150803500ca09a473a80050c1a385470c828d1821019600b8497015200ac116815303d5) (ReplayFast.packedGroup 6 0x30cc020818c805b00fc02582a7189d008e011809f0312004c0014023804e008c0aa82e90e82000c00481a700de015a011c5a3005a159401181a700de0194001807480cf17342e3843b09f500b676b85a305d21a7c162802d0306195a016c00b002a069c037802d02fe015a016c5a3004611e4394869f1dae0b14174802d014e07fc74b81d51d32019c2ec8005022a074c251866502b2044c32e84c70ab6138407881b50c06090c13f40a7802a168c011806f00f200c4307804318a500b62d18023002a1a9401640a18226131a011c2e909ce008c32d409f8312009c0d3806f00eb01e402a8074810f005402a4085824e01e2041cd9d00ab183c018c0311b4a012c0188da500aa01fe0278078806300c40d38d28806300c403ec04d00f301e46d6860f1b560a9c03e8d9a80f335bc005807880fb063c10c407998a200fc060814d00ae214c04f4075809e367201cc02b00ea00e441d860f00eb01d403c8043184901e6005802b00f101d665b8075009232ea03ac075004e16bc651802b0ace1a4c092407580ea01e60138ca280eb01d465980171976049403a82f7196501d66578049197601d40138ca300560664050824d191e2f4c3c08c8880eb01240928cba80db0b8c16e81d28093049c036802b007201240c04039856614ac1f98038809301b40158e9700920624356406d804e049c650821f00da218a039c12f0055014e0298d9880d303f40eb88c880b7063c0938002804705cc22984550bd6008a02ac06f1a51014e00a82691ae100b6428860f005900ee271801708aa08bc25a84a50a6e0212016c6111b6900a600a876a804f09a40548015804e168c00a82e7040900560058005002a01bc014803b00520054016806f004e014c0c3402d80520154016801500de003c077804b0082116c6208c3f051a2f22014c01500de02e4014834880ab004c02a830700260054037808c80ab005403780130172016c6dd402d800a004c0078015004e15940598069017200b400a80270aca01a4059801300de003c02a8309009601040698c4280ab0054014c0b901690056002800b0052004c01380b900aa01f4039801506e6373c6ee8dbb18be30046e383cd07f216e200ac02700aa01cc0728187004e0154039801480b702e402d40738b4603a202ac04500e6038c1b9807301c6004c00780b902be009c056864f010e020c03f80f700ee1b4a014c00b008a009c02a8015801e0694014801480ab1594191402985d21ca43aa80f2804f00a4018805500ea009c1b94075804e03d402ac02701f603e4013c005004d00ee30780cd1a71009e01485af01d200ec01380b9001e004c0af80a71cee003c014806f004e02e42d7801302be039c09080d901be01e402a81370bf201d2073c02900de16bc01d80e9004e004c00780b902be029c23c811301ce0dac005819d046604c418380770d3a232401f81c718c103de5fe8dc91b6e17e467b40e78262183c6f18dc10bf233fa053cdd91bb630046dd8ddd038e0e2438483b6804f001401485af01d200ec03780b9001e004c01380a70e5a1ddc1cd823900961c841d58cc8814f03dc11c80290b5e03a4009803b004e01bc07380a681ef00a4009803b004e01bc307804b1ad5039e025823b08b60e3c30786fc814f012c3b74027805216bc0748027017200a4037818f014e08e4025817b1ab2356c1d58bea804f02e401485af01d201bc0908027014f012c6ae4027809635646ad8beb1a92009c05340b580de039a01dc00f01ee02e405a801300760014016c15f06e600b207bc03b005201bc05c80f701f7067c014402d9bc237646ef8c01005a36ea07cc02900de02e407bc04b108900ee05a802900de07bc005803b001602e4020804704f900a6153802881eb02e442340f38e523b5c34f82e902860a4c18d82b68053002c07980f510ce00a407940f581e6013c021823681e7002c039c0b900e604446e740ef8096010461340e7809604fa072c0b90221038e05c81110053183c01440b9801602e417484e701cd023e19b86cb011d038614b812281730a9c05c40d39792309c61f87651889033e3068dfe819b00fc63240b98016049c02240b58ac20392059c5ab0e7901e603c8d2a815f049c055c18903c9029e0e380e081470ae408e4093802e02d2048cc59007e34aa046c04b008230da043c16f1b7101de1c18076810730b40218cf88053013c0144077870a300a03ac5611bb2183c0714073809e077a02dc04b1a81015602a804700b5015602a8c8c80cb09a4054405980b20fa2030c5370a720242014c04118ed005600a802880b30794080404581ea0b0c0604029848e00a4653403b808a00ea02bc21503f5012606b80cc804b00940a24015808e0052022c04500e9000e001802a806f3b5c1a9403385d2033a015c02b040e00dc0f2803700660a9c3568ca6807707346494037824e00aa019c02b040e049c094402b806e00ac0198cb5054e0ca2019c03700560a9c01940378092013c308803700560a9c01d8cac809300dc0158611197205fc0a7816104ad00de0248047005600dc308802b054e375a015c02b00ae016465e8031195205fc1b0405980ae0dfc015c05700de00c4015405780de015c023805880b7012c64540598c1e11da02bc03106e200c403780450d3901560228cea807b0e1c0e5822a8077329c026817f04ad))) (q (q (ReplayFast.packedGroup 5 0x64153800900020b0400d811900120064153800100360b04006860d18ce049c0218dd680370a9c6e0800d00363192000c2a7000209a46d14001854e000400f82690086021200fc269189d0006000826900220a9c6d08bf7007a021200cc2a71bc6006405482a70c1a379413482c11b3d00661538de3002a367c30682c11bc9002600482a7003e0064005800100ee031c27184e702ca095a00fc009024e013c00882a702820caa00cc009003a06ac00e8009004e0b0462a4009803a007c0048019024e013c013814d058209c200cc2a718c6006462782c10685006600a80910151002600f8009001602a40008023054e016c00c8dd5020e37a200cc20d009e00646084023852200c2004c01f001602a4011800905220212004c2a705820024000860d004a072c00c826b041a3372012c05b1825008e1c183cb03360afc3068ee9061a0a440008bf90582306a010c2a7010a0624093804f00fa348a00fc12700220a9c0558dd303121faa00ec041003a00fc15381890c1a34ec16080251a45007615380410037010c0938dd480331abc36b8034802300440938023054e003402240118b46008c00b80110e9e0064007801f005a094c09a81ff01ae3a5c00580d50226045427184dd0042194c353828700be023404981b5082e0ccc01c80bf0116019400d8139019e0f4a00dc01703d2010c00b801b003900b600880150046002c01640218aca002c033401f800a004200cc01100460a9c00580488023008c1538011024e0162008c0230022049c134807d058200ac09380c900460a9c05385550aea006419d8021003e030c08b800900890086093827704ea02dc749822700b9007e0118e9700560064122888f09e90076153804b1795006e1eb873a8033029c2ba8e970056049c06481a50b46008c2da82a7002e0b4c0ea828904620a1c07582d51d4a0a5416782d1036e02a406a80a3046a13743298359041208a4028800100e2044c035819700c617cc12e86090d9e1b4404b85e90a6a0a3c37580ed03f2042c03480190042007c00e801b107100660ab80a5015a006441b88551092072c31484ad061e036a00cc0190196162466b40ad823e233a010c351004217746df40a58f8e1fbc3c987ed0396056a010c02106a202942ef8dbe814f00ac2d1821d014e09140ea40a78b4608741328023005606ec13681d48093004c024409d82d6027204fc245049e03aa04dc09b0127052c0bb4091838a0e0c2dd826f0e2e03443a5408d8a7615240494075887e181a019c023006501260468090804b00540124039809200e2010c021002e2272026c1e51bae013469d40659d5603743f2402d805a) (ReplayFast.packedGroup 4 0x12c0378d26800b00040028002800f17640504001804e00840c48001000e01cc12b82c1054e1fcc306804c800f001c16986b90001001e0008007052e004405e82810b52195a003c0010c260a0c118802b05263a5c309802b0aea074c0dc80ea800300040038287050606b4093802700f20024005800c8013049c0138079006e001e00480a904d200240038127031201f412b40098026002c0038009002a0a9c02b400d809e0a9c00e8c4e8013138c00c800d002e0aac047807b0011006600081e31d4a003400b82af0809005e008803a801b00042b08088801300042b080170b36165c12d843f000a0ea2003c0010582001c15480090056054c169400780220a0400c82c10552023c00080090056054c15680ff0ade00442af80070019006617e82c10552023c00080090056054c15680ff0ade004400c81e100350036006801903ce007c062818909e9007e000855f00220e842ca86f90886026200dc08f01d60004008801903ce006c1828595011a10d422182990135006e00b825b075210cc22080988033054403a859a801300042b780170ac200140ec8151011e112c009843f04b60ea2000c0af0002005c1538053054e005c00082c1047d000605782a70002020400982a70002020400482a71b820a9c00a8d97054e18341608dc28003)) (q (ReplayFast.packedGroup 3 0x160008017002a002c06b800f000a11e416082ad05020ac414b811b013e074c07581bb04ce156429280070d0a00cc0fa866509ea0af405d812b01e2018402e4017802a035c3898297013d005615880150016001400b831b0032068c0d881d301c205dc27a853b005d005e00a800b000a005c00cc5550d6e0b4a00bc1a30362027200ac0d7002a0ab408a40159d1a1a7c15380d7013e002c05880950132148c44940118152021c006801500fe000400a806f1a4e012c006c2a700220034014801705820dcc008401780aa0046000800d1aea00540d98d9c801b00040c7800304d2002600082a701060154000804f00f2) (ReplayFast.packedGroup 1 0x27001200140008002800b063c0028013015100160028011001a011c01c40058152004406b800504620a1c04f806d036d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25041 : (runProg 6 (evenMask 217) (s25041,get4 s25041 0) p25041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h66 h73 h89 h122 h125 h127
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s25041 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4907,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R (R Z1089 u69 69) u81 81),Z6056,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1996,Z6822,Z1996,Z1996⟩,⟨Z2876,Z7776,Z2876,Z2876⟩⟩,⟨⟨Z309,Z5150,Z309,Z309⟩,⟨(R u89 Z1281 89),Z6201,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2203,Z7020,Z2203,Z2203⟩,Z3328⟩,⟨⟨Z548,Z5501,Z548,Z548⟩,⟨(R u96 Z1557 96),Z6385,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),Z7341,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3594⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5847,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z6578,Z1818,Z1818⟩,⟨Z2646,(R Z7528 u122 122),Z2646,Z2646⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4927,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1131,Z6085,Z1131,Z1131⟩,⟨Z2029,Z6893,Z2029,Z2029⟩,⟨Z2962,Z7821,Z2962,Z2962⟩⟩,⟨⟨Z354,Z5269,Z354,Z354⟩,⟨Z1377,Z6246,Z1377,Z1377⟩,⟨Z2238,Z7099,Z2238,Z2238⟩,Z3413⟩,⟨⟨Z616,(R Z5583 u127 127),Z616,Z616⟩,⟨(R u32 Z1628 32),Z6432,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),(R Z7408 u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3653⟩,⟨⟨Z927,Z5875,Z927,Z927⟩,⟨Z1856,Z6624,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z7573,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4749⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4969,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1175,Z6122,Z1175,Z1175⟩,⟨(R u112 Z2074 112),Z6942,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3056⟩,⟨⟨Z403,(R Z5362 u127 127),Z403,Z403⟩,⟨(R u32 Z1431 32),Z6302,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2281 112),Z7180,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3454⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z5706 u127 127),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1652 96),Z6466,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),Z7446,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3761⟩,⟨⟨Z989,Z5981,Z989,Z989⟩,⟨(R (R Z1919 u69 69) u97 97),Z6684,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2775,(R Z7649 u122 122),Z2775,Z2775⟩,Z4780⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5042,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R u32 Z1215 32),Z6162,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2155,Z6976,Z2155,Z2155⟩,(R Z3182 u61 61)⟩,⟨⟨Z501,Z5423,Z501,Z501⟩,⟨(R u89 Z1503 89),Z6344,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u125 Z2337 125),(R Z7254 u122 122),(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3509⟩,⟨⟨Z723,Z5797,Z723,Z723⟩,⟨(R u66 Z1757 66),Z6544,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R u113 Z2552 113),Z7472,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3832⟩,⟨⟨Z1025,Z6022,Z1025,Z1025⟩,⟨Z1956,Z6772,Z1956,Z1956⟩,⟨Z2817,Z7671,Z2817,Z2817⟩,Z4849⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4912,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1095,Z6065,Z1095,Z1095⟩,⟨Z2014,Z6840,Z2014,Z2014⟩,⟨Z2891,Z7780,Z2891,Z2891⟩⟩,⟨⟨(R u5 Z316 5),(R Z5164 u127 127),(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1307,Z6208,Z1307,Z1307⟩,⟨Z2209,(R Z7050 u122 122),Z2209,Z2209⟩,Z3337⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z5508 u127 127),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),(R Z6392 u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2390 112),Z7370,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5859 u127 127),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1834,Z6588,Z1834,Z1834⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7543 u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z4735⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4931,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1142,Z6094,Z1142,Z1142⟩,⟨(R u48 Z2044 48),Z6905,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3006⟩,⟨⟨Z360,(R Z5309 u127 127),Z360,Z360⟩,⟨(R u89 Z1388 89),Z6258,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2248 48),Z7111,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3422⟩,⟨⟨Z621,Z5610,Z621,Z621⟩,⟨(R u32 Z1636 32),(R Z6440 u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2461 48),(R Z7420 u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3660⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5954,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1866,Z6640,Z1866,Z1866⟩,⟨(R u125 (R u113 Z2718 113) 125),Z7595,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,Z4761⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4992,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1186,Z6134,Z1186,Z1186⟩,⟨(R u57 Z2086 57),Z6952,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3086⟩,⟨⟨Z471,Z5375,Z471,Z471⟩,⟨(R u96 Z1445 96),Z6314,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2295,Z7197,Z2295,Z2295⟩,Z3462⟩,⟨⟨Z692,Z5757,Z692,Z692⟩,⟨(R u96 Z1656 96),Z6480,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),Z7454,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3794⟩,⟨⟨Z1003,Z5994,Z1003,Z1003⟩,⟨Z1924,Z6716,Z1924,Z1924⟩,⟨Z2783,Z7654,Z2783,Z2783⟩,Z4790⟩⟩,⟨⟨⟨Z288,Z5063,Z288,Z288⟩,⟨(R u32 Z1221 32),Z6174,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2164,Z6992,Z2164,Z2164⟩,(R Z3210 u122 122)⟩,⟨⟨(R u66 Z505 66),(R Z5453 u127 127),(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u125 (R u89 Z1511 89) 125),Z6362,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u125 Z2341 125),Z7276,(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3515⟩,⟨⟨Z743,(R Z5801 u127 127),Z743,Z743⟩,⟨(R (R Z1786 u33 33) u51 51),Z6552,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2602 113),Z7479,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3861⟩,⟨⟨Z1037,Z6032,Z1037,Z1037⟩,⟨Z1969,Z6785,Z1969,Z1969⟩,⟨(R Z2835 u127 127),(R Z7682 u122 122),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4917,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1114,Z6072,Z1114,Z1114⟩,⟨Z2019,(R Z6860 u122 122),Z2019,Z2019⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7800 u122 122),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z336,Z5198,Z336,Z336⟩,⟨Z1333,Z6220,Z1333,Z1333⟩,⟨Z2226,Z7069,Z2226,Z2226⟩,Z3352⟩,⟨⟨Z569,Z5548,Z569,Z569⟩,⟨(R u32 Z1582 32),Z6410,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2408 48),Z7377,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3633⟩,⟨⟨Z894,Z5864,Z894,Z894⟩,⟨Z1845,Z6602,Z1845,Z1845⟩,⟨Z2670,Z7550,Z2670,Z2670⟩,Z4740⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4935,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1146,Z6106,Z1146,Z1146⟩,⟨(R u112 Z2058 112),Z6930,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3035⟩,⟨⟨Z378,Z5320,Z378,Z378⟩,⟨(R u89 Z1400 89),Z6272,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2259 48),Z7138,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3433⟩,⟨⟨(R Z641 u9 9),(R Z5652 u127 127),(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1643 96),Z6456,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),Z7427,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3699⟩,⟨⟨Z967,Z5962,Z967,Z967⟩,⟨Z1870,Z6656,Z1870,Z1870⟩,⟨(R u125 (R u113 Z2725 113) 125),(R Z7615 u122 122),(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩,Z4771⟩⟩,⟨⟨⟨Z247,Z5015,Z247,Z247⟩,⟨Z1193,Z6144,Z1193,Z1193⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6963,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R Z3104 u122 122)⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z5389 u127 127),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z6324,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2326,Z7228,Z2326,Z2326⟩,Z3491⟩,⟨⟨Z697,Z5764,Z697,Z697⟩,⟨Z1723,Z6486,Z1723,Z1723⟩,⟨(R u112 Z2485 112),Z7461,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3820⟩,⟨⟨Z1015,Z6002,Z1015,Z1015⟩,⟨Z1943,Z6729,Z1943,Z1943⟩,⟨Z2787,Z7661,Z2787,Z2787⟩,Z4804⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5092,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u96 Z1236 96),Z6185,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2171,Z7002,Z2171,Z2171⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z519,Z5477,Z519,Z519⟩,⟨(R u32 Z1533 32),Z6368,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),Z7312,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3531⟩,⟨⟨Z749,(R Z5813 u127 127),Z749,Z749⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6558 u122 122),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2612 113),Z7503,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3866⟩,⟨⟨Z1041,Z6040,Z1041,Z1041⟩,⟨Z1974,(R Z6790 u122 122),Z1974,Z1974⟩,⟨(R Z2839 u127 127),Z7741,(R Z2839 u127 127),(R Z2839 u127 127)⟩,(R Z4867 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4922,Z158,Z158⟩,⟨Z1122,Z6078,Z1122,Z1122⟩,⟨Z2025,Z6872,Z2025,Z2025⟩,⟨(R u57 Z2952 57),(R Z7812 u122 122),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5237,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u89 Z1339 89),Z6234,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2231,Z7087,Z2231,Z2231⟩,Z3394⟩,⟨⟨Z593,Z5559,Z593,Z593⟩,⟨(R u96 Z1603 96),Z6418,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),Z7381,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3644⟩,⟨⟨Z920,(R Z5870 u127 127),Z920,Z920⟩,⟨Z1851,Z6612,Z1851,Z1851⟩,⟨Z2677,Z7569,Z2677,Z2677⟩,Z4744⟩⟩,⟨⟨⟨Z187,Z4943,Z187,Z187⟩,⟨Z1161,Z6114,Z1161,Z1161⟩,⟨(R u112 Z2067 112),Z6937,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3051 u121 121) u127 127)⟩,⟨⟨Z385,Z5336,Z385,Z385⟩,⟨(R u32 Z1419 32),Z6288,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),Z7150,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3439⟩,⟨⟨Z660,(R Z5692 u127 127),Z660,Z660⟩,⟨(R u96 Z1648 96),Z6461,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R Z7431 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3733⟩,⟨⟨(R Z984 u81 81),Z5970,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1900,Z6673,Z1900,Z1900⟩,⟨Z2749,Z7644,Z2749,Z2749⟩,Z4776⟩⟩,⟨⟨⟨Z261,(R Z5020 u127 127),Z261,Z261⟩,⟨Z1198,Z6152,Z1198,Z1198⟩,⟨Z2144,Z6972,Z2144,Z2144⟩,(R (R u125 (R Z3154 u121 121) 125) u127 127)⟩,⟨⟨Z497,Z5413,Z497,Z497⟩,⟨(R u89 Z1497 89),Z6334,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u125 Z2331 125),Z7234,(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3498⟩,⟨⟨Z718,(R Z5778 u127 127),Z718,Z718⟩,⟨Z1749,Z6538,Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z7468,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3828⟩,⟨⟨Z1019,Z6012,Z1019,Z1019⟩,⟨Z1951,(R Z6761 u122 122),Z1951,Z1951⟩,⟨Z2807,Z7667,Z2807,Z2807⟩,Z4828⟩⟩,⟨⟨⟨(R u5 Z302 5),Z5132,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u96 Z1244 96),Z6194,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2186 u122 122),Z7014,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5484,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z6378,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),Z7335,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3572⟩,⟨⟨Z774,Z5825,Z774,Z774⟩,⟨(R (R Z1813 u67 67) u97 97),Z6572,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2616 113),Z7508,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3875⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6048,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1989,Z6814,Z1989,Z1989⟩,⟨Z2862,Z7750,Z2862,Z2862⟩,(R Z4903 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4908,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R (R Z1091 u69 69) u81 81),Z6061,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z2004,Z6823,Z2004,Z2004⟩,⟨Z2882,Z7777,Z2882,Z2882⟩⟩,⟨⟨Z310,Z5151,Z310,Z310⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6202,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2204,(R Z7024 u122 122),Z2204,Z2204⟩,Z3331⟩,⟨⟨Z557,Z5503,Z557,Z557⟩,⟨(R u96 Z1558 96),Z6386,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),Z7354,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5849 u127 127),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1821,Z6580,Z1821,Z1821⟩,⟨Z2647,Z7529,Z2647,Z2647⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4928,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1134,Z6088,Z1134,Z1134⟩,⟨(R u48 Z2035 48),Z6894,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2965,Z7823,Z2965,Z2965⟩⟩,⟨⟨Z356,Z5271,Z356,Z356⟩,⟨Z1380,Z6248,Z1380,Z1380⟩,⟨Z2239,(R Z7104 u122 122),Z2239,Z2239⟩,Z3415⟩,⟨⟨Z617,(R Z5586 u127 127),Z617,Z617⟩,⟨(R u32 Z1629 32),Z6436,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2436 112),Z7411,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3654⟩,⟨⟨(R Z931 u81 81),Z5879,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1860,Z6632,Z1860,Z1860⟩,⟨(R u125 (R u113 Z2712 113) 125),Z7574,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩,Z4751⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4971,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1177,Z6124,Z1177,Z1177⟩,⟨(R u112 Z2076 112),(R Z6943 u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3075⟩,⟨⟨Z404,Z5363,Z404,Z404⟩,⟨(R u32 Z1432 32),Z6304,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),Z7190,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3455⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z5707 u127 127),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1653 96),Z6468,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),(R Z7450 u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3763⟩,⟨⟨Z992,Z5982,Z992,Z992⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6692 u122 122),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2777,Z7650,Z2777,Z2777⟩,Z4782⟩⟩,⟨⟨⟨(R u66 Z285 66),(R Z5053 u127 127),(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u32 Z1216 32),Z6164,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2156,Z6978,Z2156,Z2156⟩,Z3184⟩,⟨⟨(R u66 Z502 66),Z5427,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u125 (R u89 Z1505 89) 125),Z6352,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u125 Z2338 125),Z7257,(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3510⟩,⟨⟨Z724,Z5798,Z724,Z724⟩,⟨(R Z1759 u97 97),Z6546,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2554 113),Z7474,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3854⟩,⟨⟨Z1028,Z6024,Z1028,Z1028⟩,⟨Z1957,Z6781,Z1957,Z1957⟩,⟨Z2823,(R Z7675 u122 122),Z2823,Z2823⟩,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4913,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1101,Z6066,Z1101,Z1101⟩,⟨Z2015,Z6849,Z2015,Z2015⟩,⟨Z2892,Z7797,Z2892,Z2892⟩⟩,⟨⟨Z320,(R Z5189 u127 127),Z320,Z320⟩,⟨Z1327,Z6212,Z1327,Z1327⟩,⟨Z2211,Z7053,Z2211,Z2211⟩,Z3339⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5511,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),Z6396,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),Z7371,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5861 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1839,(R Z6590 u122 122),Z1839,Z1839⟩,⟨(R (R Z2652 u50 50) u51 51),Z7544,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z4736⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4932,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1143,Z6096,Z1143,Z1143⟩,⟨(R u48 Z2045 48),Z6915,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3009⟩,⟨⟨Z366,(R Z5312 u127 127),Z366,Z366⟩,⟨(R u89 Z1389 89),Z6262,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2253 48),(R Z7115 u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3424⟩,⟨⟨Z622,Z5618,Z622,Z622⟩,⟨(R u32 Z1637 32),Z6442,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2462 48),Z7424,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3672⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5956,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1867,(R Z6641 u122 122),Z1867,Z1867⟩,⟨(R u113 Z2719 113),Z7605,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4768⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),(R Z5001 u127 127),(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1187,Z6138,Z1187,Z1187⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6956 u122 122),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3087⟩,⟨⟨Z472,Z5378,Z472,Z472⟩,⟨(R u96 Z1446 96),Z6318,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2313,Z7198,Z2313,Z2313⟩,Z3465⟩,⟨⟨Z693,Z5758,Z693,Z693⟩,⟨(R u96 Z1657 96),(R Z6481 u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),Z7455,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3799⟩,⟨⟨Z1005,Z5996,Z1005,Z1005⟩,⟨Z1930,Z6719,Z1930,Z1930⟩,⟨Z2784,(R Z7657 u122 122),Z2784,Z2784⟩,Z4792⟩⟩,⟨⟨⟨Z289,Z5067,Z289,Z289⟩,⟨(R u96 Z1229 96),Z6177,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2166,Z6993,Z2166,Z2166⟩,(R Z3235 u61 61)⟩,⟨⟨(R Z508 u73 73),Z5464,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u125 Z1512 125),Z6364,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨Z2343,Z7295,Z2343,Z2343⟩,Z3521⟩,⟨⟨Z745,Z5807,Z745,Z745⟩,⟨(R (R Z1787 u3 3) u33 33),Z6554,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2603 113),(R Z7483 u122 122),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3862⟩,⟨⟨Z1038,Z6034,Z1038,Z1038⟩,⟨Z1971,Z6786,Z1971,Z1971⟩,⟨Z2836,(R Z7685 u122 122),Z2836,Z2836⟩,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4918,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1117,Z6074,Z1117,Z1117⟩,⟨Z2021,Z6861,Z2021,Z2021⟩,⟨(R u57 Z2947 57),Z7801,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z346,Z5201,Z346,Z346⟩,⟨(R u89 Z1335 89),(R Z6221 u122 122),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2228,Z7070,Z2228,Z2228⟩,Z3357⟩,⟨⟨Z588,(R Z5550 u127 127),Z588,Z588⟩,⟨(R u96 Z1599 96),Z6412,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2409 48),Z7378,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3639⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z5865 u127 127),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1847,Z6604,Z1847,Z1847⟩,⟨Z2673,Z7555,Z2673,Z2673⟩,Z4741⟩⟩,⟨⟨⟨Z184,(R Z4936 u127 127),Z184,Z184⟩,⟨Z1147,Z6108,Z1147,Z1147⟩,⟨(R u112 Z2061 112),Z6933,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3046 u121 121) u127 127)⟩,⟨⟨Z379,Z5330,Z379,Z379⟩,⟨(R u89 Z1401 89),Z6276,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2261 48),(R Z7142 u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3434⟩,⟨⟨Z647,(R Z5671 u127 127),Z647,Z647⟩,⟨(R u96 Z1645 96),Z6457,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2469 48),Z7428,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3708⟩,⟨⟨Z971,Z5964,Z971,Z971⟩,⟨Z1871,Z6660,Z1871,Z1871⟩,⟨(R u113 Z2726 113),Z7616,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4773⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5016,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1195,Z6146,Z1195,Z1195⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6964,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,(R u125 Z3141 125)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5393,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),Z6326,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u125 Z2327 125),Z7230,(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3493⟩,⟨⟨Z706,Z5765,Z706,Z706⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6488,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z7462,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3821⟩,⟨⟨Z1016,Z6004,Z1016,Z1016⟩,⟨Z1945,(R Z6745 u122 122),Z1945,Z1945⟩,⟨Z2795,Z7662,Z2795,Z2795⟩,Z4816⟩⟩,⟨⟨⟨Z293,Z5105,Z293,Z293⟩,⟨(R u96 Z1238 96),Z6186,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2183 u122 122),Z7003,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z522,Z5478,Z522,Z522⟩,⟨(R u32 Z1534 32),Z6370,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),Z7318,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3533⟩,⟨⟨Z761,Z5814,Z761,Z761⟩,⟨Z1796,(R Z6560 u122 122),Z1796,Z1796⟩,⟨(R u113 Z2613 113),Z7504,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3868⟩,⟨⟨Z1042,Z6042,Z1042,Z1042⟩,⟨Z1975,Z6794,Z1975,Z1975⟩,⟨Z2840,(R Z7745 u122 122),Z2840,Z2840⟩,(R Z4875 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4923,Z159,Z159⟩,⟨Z1125,Z6080,Z1125,Z1125⟩,⟨Z2026,Z6879,Z2026,Z2026⟩,⟨(R u57 Z2956 57),Z7813,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z350 u69 69),Z5240,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1341 89),Z6238,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2235,Z7088,Z2235,Z2235⟩,Z3395⟩,⟨⟨Z612,Z5568,Z612,Z612⟩,⟨(R u96 Z1604 96),Z6420,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),Z7399,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3645⟩,⟨⟨(R u66 Z921 66),(R Z5871 u127 127),(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1852,Z6616,Z1852,Z1852⟩,⟨Z2678,Z7570,Z2678,Z2678⟩,Z4745⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4945,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1164,Z6116,Z1164,Z1164⟩,⟨(R u112 Z2070 112),Z6938,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3052⟩,⟨⟨Z389,Z5337,Z389,Z389⟩,⟨(R u32 Z1420 32),Z6294,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),(R Z7155 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3445⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z5697 u127 127),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),Z6462,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),Z7432,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3756⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5974,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1905,Z6676,Z1905,Z1905⟩,⟨Z2750,Z7645,Z2750,Z2750⟩,Z4777⟩⟩,⟨⟨⟨Z262,Z5022,Z262,Z262⟩,⟨Z1199,Z6156,Z1199,Z1199⟩,⟨Z2145,Z6973,Z2145,Z2145⟩,(R u125 (R Z3156 u121 121) 125)⟩,⟨⟨Z498,(R Z5414 u127 127),Z498,Z498⟩,⟨(R u89 Z1498 89),(R Z6338 u122 122),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2332,(R Z7235 u122 122),Z2332,Z2332⟩,Z3500⟩,⟨⟨Z719,(R Z5785 u127 127),Z719,Z719⟩,⟨(R u66 Z1751 66),Z6540,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z7469,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3829⟩,⟨⟨Z1021,Z6014,Z1021,Z1021⟩,⟨Z1953,Z6762,Z1953,Z1953⟩,⟨(R (R Z2808 u51 51) u53 53),Z7668,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z4831⟩⟩,⟨⟨⟨(R u5 Z303 5),(R Z5137 u127 127),(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R u96 Z1245 96),Z6196,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2187 u122 122),Z7016,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z5487 u127 127),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z6380,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),Z7336,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3578⟩,⟨⟨Z775,Z5832,Z775,Z775⟩,⟨(R (R Z1814 u67 67) u97 97),Z6574,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2617 113),(R Z7509 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3876⟩,⟨⟨Z1070,Z6050,Z1070,Z1070⟩,⟨Z1990,Z6819,Z1990,Z1990⟩,⟨Z2865,(R Z7751 u122 122),Z2865,Z2865⟩,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4909,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R Z1093 u69 69) u81 81),Z6062,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z2007,(R Z6826 u122 122),Z2007,Z2007⟩,⟨Z2885,Z7778,Z2885,Z2885⟩⟩,⟨⟨(R u5 Z314 5),Z5154,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6205,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2205,Z7025,Z2205,Z2205⟩,Z3333⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z5505 u127 127),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1559 96),Z6388,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),(R Z7359 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5852 u127 127),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1822,Z6581,Z1822,Z1822⟩,⟨Z2648,Z7532,Z2648,Z2648⟩,Z4733⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4929,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1139,(R Z6090 u122 122),Z1139,Z1139⟩,⟨(R u48 Z2038 48),(R Z6898 u122 122),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,(R Z7824 u122 122),Z2999,Z2999⟩⟩,⟨⟨Z357,Z5272,Z357,Z357⟩,⟨(R Z1381 u25 25),Z6254,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2240,Z7108,Z2240,Z2240⟩,Z3417⟩,⟨⟨Z618,(R Z5597 u127 127),Z618,Z618⟩,⟨(R u32 Z1630 32),(R Z6437 u122 122),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2457 48),Z7415,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3656⟩,⟨⟨Z936,Z5930,Z936,Z936⟩,⟨Z1864,Z6633,Z1864,Z1864⟩,⟨(R u113 Z2713 113),(R Z7575 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4752⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4972,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1180,Z6130,Z1180,Z1180⟩,⟨Z2083,Z6944,Z2083,Z2083⟩,Z3077⟩,⟨⟨Z405,Z5373,Z405,Z405⟩,⟨(R u96 Z1440 96),Z6310,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2286 112),Z7194,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3456⟩,⟨⟨Z671,(R Z5749 u127 127),Z671,Z671⟩,⟨(R u96 Z1654 96),Z6472,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),Z7451,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3764⟩,⟨⟨Z993,Z5990,Z993,Z993⟩,⟨(R (R Z1922 u69 69) u97 97),Z6696,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2781,Z7652,Z2781,Z2781⟩,Z4785⟩⟩,⟨⟨⟨(R u66 Z286 66),(R Z5056 u127 127),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u32 Z1218 32),Z6170,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2159,(R Z6979 u122 122),Z2159,Z2159⟩,(R u125 Z3192 125)⟩,⟨⟨(R u66 Z503 66),(R Z5430 u127 127),(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u89 Z1509 89),Z6356,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2339,(R Z7269 u122 122),Z2339,Z2339⟩,Z3512⟩,⟨⟨Z739,Z5799,Z739,Z739⟩,⟨Z1765,Z6548,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z7475,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3859⟩,⟨⟨Z1031,Z6029,Z1031,Z1031⟩,⟨Z1959,Z6783,Z1959,Z1959⟩,⟨Z2832,Z7676,Z2832,Z2832⟩,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4915,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1102,Z6068,Z1102,Z1102⟩,⟨Z2016,Z6856,Z2016,Z2016⟩,⟨(R u57 (R u49 Z2895 49) 57),Z7798,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z334,(R Z5192 u127 127),Z334,Z334⟩,⟨(R Z1329 u25 25),Z6216,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2217,Z7056,Z2217,Z2217⟩,Z3341⟩,⟨⟨Z565,Z5543,Z565,Z565⟩,⟨(R u32 Z1578 32),Z6402,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),(R Z7374 u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5862 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1843,(R Z6592 u122 122),Z1843,Z1843⟩,⟨Z2666,Z7547,Z2666,Z2666⟩,Z4737⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4933,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1144,Z6102,Z1144,Z1144⟩,⟨(R u48 Z2047 48),Z6920,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u57 Z3011 57)⟩,⟨⟨Z374,Z5317,Z374,Z374⟩,⟨(R u89 Z1397 89),Z6264,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2254 48),Z7116,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3428⟩,⟨⟨(R u5 Z627 5),(R Z5624 u127 127),(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1639 32),Z6453,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2464 48),Z7425,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3675⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5958,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1868,(R Z6644 u122 122),Z1868,Z1868⟩,⟨(R u113 Z2720 113),(R Z7609 u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4769⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5002,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1190,Z6140,Z1190,Z1190⟩,⟨Z2110,Z6957,Z2110,Z2110⟩,(R Z3100 u122 122)⟩,⟨⟨Z475,Z5380,Z475,Z475⟩,⟨(R u96 Z1450 96),Z6320,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2316 u61 61),Z7203,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3488⟩,⟨⟨Z694,Z5759,Z694,Z694⟩,⟨(R u96 Z1658 96),(R Z6482 u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),Z7456,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3800⟩,⟨⟨Z1010,Z5998,Z1010,Z1010⟩,⟨Z1931,Z6723,Z1931,Z1931⟩,⟨Z2785,Z7658,Z2785,Z2785⟩,Z4794⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5078,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u96 Z1232 96),Z6178,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2167,Z6994,Z2167,Z2167⟩,Z3264⟩,⟨⟨Z512,Z5474,Z512,Z512⟩,⟨(R u32 Z1531 32),Z6365,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),Z7299,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3528⟩,⟨⟨Z746,Z5809,Z746,Z746⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6556,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2604 113),(R Z7486 u122 122),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3863⟩,⟨⟨Z1039,Z6036,Z1039,Z1039⟩,⟨Z1972,Z6787,Z1972,Z1972⟩,⟨(R Z2837 u127 127),Z7734,(R Z2837 u127 127),(R Z2837 u127 127)⟩,Z4865⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z4920 u127 127),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1119,Z6076,Z1119,Z1119⟩,⟨Z2022,Z6865,Z2022,Z2022⟩,⟨(R u57 Z2949 57),(R Z7805 u122 122),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5225,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u89 Z1336 89),(R Z6224 u122 122),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2229,Z7075,Z2229,Z2229⟩,Z3359⟩,⟨⟨Z590,Z5556,Z590,Z590⟩,⟨(R u96 Z1600 96),Z6414,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2410 48),Z7379,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3641⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z5868 u127 127),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1848,Z6608,Z1848,Z1848⟩,⟨Z2675,(R Z7564 u122 122),Z2675,Z2675⟩,Z4742⟩⟩,⟨⟨⟨Z185,Z4941,Z185,Z185⟩,⟨Z1148,Z6110,Z1148,Z1148⟩,⟨(R u112 Z2064 112),Z6934,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3047 u121 121) u127 127)⟩,⟨⟨Z380,Z5331,Z380,Z380⟩,⟨(R u89 Z1402 89),(R Z6282 u122 122),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2269 112),Z7145,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3436⟩,⟨⟨Z648,(R Z5679 u127 127),Z648,Z648⟩,⟨(R u96 Z1646 96),Z6458,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),Z7429,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3710⟩,⟨⟨Z980,Z5966,Z980,Z980⟩,⟨Z1873,(R Z6664 u122 122),Z1873,Z1873⟩,⟨Z2734,(R Z7630 u122 122),Z2734,Z2734⟩,Z4774⟩⟩,⟨⟨⟨(R u5 Z251 5),Z5018,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨Z1196,Z6148,Z1196,Z1196⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6965,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R (R u125 (R Z3152 u121 121) 125) u127 127)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5394,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1466,Z6328,Z1466,Z1466⟩,⟨Z2328,Z7231,Z2328,Z2328⟩,Z3495⟩,⟨⟨Z707,(R Z5767 u127 127),Z707,Z707⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6534,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2506 113),(R Z7465 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3823⟩,⟨⟨Z1017,Z6006,Z1017,Z1017⟩,⟨Z1948,Z6752,Z1948,Z1948⟩,⟨Z2796,(R Z7664 u122 122),Z2796,Z2796⟩,Z4818⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5117,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1241 96),Z6188,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2184,Z7009,Z2184,Z2184⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z531,Z5479,Z531,Z531⟩,⟨(R u32 Z1535 32),Z6372,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),Z7333,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3564⟩,⟨⟨Z768,(R Z5815 u127 127),Z768,Z768⟩,⟨Z1808,Z6564,Z1808,Z1808⟩,⟨(R u113 Z2614 113),Z7505,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3873⟩,⟨⟨Z1044,Z6045,Z1044,Z1044⟩,⟨Z1976,Z6804,Z1976,Z1976⟩,⟨Z2841,Z7746,Z2841,Z2841⟩,Z4889⟩⟩⟩,⟨⟨⟨⟨Z160,Z4924,Z160,Z160⟩,⟨Z1128,Z6081,Z1128,Z1128⟩,⟨Z2027,Z6886,Z2027,Z2027⟩,⟨Z2958,(R Z7815 u122 122),Z2958,Z2958⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5248,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1359 u122 122),Z6240,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2236,(R Z7092 u122 122),Z2236,Z2236⟩,Z3397⟩,⟨⟨Z613,(R Z5571 u127 127),Z613,Z613⟩,⟨(R u96 Z1606 96),Z6424,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),Z7403,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3649⟩,⟨⟨(R u66 Z923 66),(R Z5872 u127 127),(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1853,(R Z6617 u122 122),Z1853,Z1853⟩,⟨Z2679,Z7571,Z2679,Z2679⟩,Z4746⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4946,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1167,Z6118,Z1167,Z1167⟩,⟨(R u112 Z2071 112),Z6939,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3054⟩,⟨⟨Z391,Z5342,Z391,Z391⟩,⟨(R u32 Z1426 32),Z6298,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),Z7156,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3451⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5702,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1650 96),Z6464,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),Z7444,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3759⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5978,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1911,(R Z6677 u122 122),Z1911,Z1911⟩,⟨Z2754,Z7646,Z2754,Z2754⟩,Z4778⟩⟩,⟨⟨⟨Z263,(R Z5028 u127 127),Z263,Z263⟩,⟨Z1200,(R Z6158 u122 122),Z1200,Z1200⟩,⟨Z2146,Z6974,Z2146,Z2146⟩,(R (R u125 (R Z3157 u121 121) 125) u127 127)⟩,⟨⟨(R u66 Z499 66),(R Z5416 u127 127),(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R u125 (R u89 Z1499 89) 125),(R Z6340 u122 122),(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u125 Z2333 125),Z7236,(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3505⟩,⟨⟨Z720,(R Z5787 u127 127),Z720,Z720⟩,⟨(R u66 Z1753 66),Z6541,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u113 Z2549 113),Z7470,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3830⟩,⟨⟨Z1022,(R Z6018 u122 122),Z1022,Z1022⟩,⟨Z1954,Z6767,Z1954,Z1954⟩,⟨(R (R Z2809 u51 51) u53 53),Z7669,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z4839⟩⟩,⟨⟨⟨(R u5 Z304 5),Z5138,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R u96 Z1247 96),Z6197,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2188 u122 122),Z7017,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3320⟩,⟨⟨Z544,Z5496,Z544,Z544⟩,⟨(R u96 Z1549 96),Z6381,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2377 112),Z7337,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3579⟩,⟨⟨Z777,(R Z5834 u127 127),Z777,Z777⟩,⟨(R (R Z1815 u67 67) u97 97),Z6576,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2628,Z7510,Z2628,Z2628⟩,Z3877⟩,⟨⟨Z1077,Z6053,Z1077,Z1077⟩,⟨Z1993,Z6820,Z1993,Z1993⟩,⟨Z2866,(R Z7766 u122 122),Z2866,Z2866⟩,Z4905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4911,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R (R Z1094 u69 69) u81 81),Z6064,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2010,Z6827,Z2010,Z2010⟩,⟨Z2890,(R Z7779 u122 122),Z2890,Z2890⟩⟩,⟨⟨(R u5 Z315 5),Z5158,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6206,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2206,(R Z7034 u122 122),Z2206,Z2206⟩,Z3335⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5506,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1561 96),(R Z6389 u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2389 112),Z7362,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5857,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1828,Z6584,Z1828,Z1828⟩,⟨(R (R Z2650 u50 50) u51 51),Z7539,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z4734⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4930,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1140,(R Z6092 u122 122),Z1140,Z1140⟩,⟨(R u48 Z2041 48),Z6902,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z3000 57),(R Z7827 u122 122),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z359,Z5274,Z359,Z359⟩,⟨Z1385,Z6256,Z1385,Z1385⟩,⟨Z2241,Z7110,Z2241,Z2241⟩,Z3420⟩,⟨⟨(R u5 Z620 5),Z5608,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1634 32),(R Z6438 u122 122),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2460 48),Z7416,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3658⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5934,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1865,Z6636,Z1865,Z1865⟩,⟨(R u113 Z2714 113),Z7576,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4758⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4981,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1181,Z6132,Z1181,Z1181⟩,⟨Z2084,Z6947,Z2084,Z2084⟩,Z3078⟩,⟨⟨Z459,Z5374,Z459,Z459⟩,⟨(R u96 Z1444 96),Z6312,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2292,Z7196,Z2292,Z2292⟩,Z3460⟩,⟨⟨Z676,(R Z5752 u127 127),Z676,Z676⟩,⟨(R u96 Z1655 96),Z6476,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),Z7453,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3793⟩,⟨⟨Z999,Z5992,Z999,Z999⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6704 u122 122),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2782,Z7653,Z2782,Z2782⟩,Z4789⟩⟩,⟨⟨⟨Z287,Z5061,Z287,Z287⟩,⟨(R u32 Z1219 32),Z6172,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2162,Z6980,Z2162,Z2162⟩,(R u125 Z3193 125)⟩,⟨⟨Z504,Z5433,Z504,Z504⟩,⟨(R u125 (R u89 Z1510 89) 125),Z6361,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R u125 Z2340 125),Z7270,(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3514⟩,⟨⟨Z742,Z5800,Z742,Z742⟩,⟨Z1770,Z6549,Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R Z7476 u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3860⟩,⟨⟨Z1036,Z6030,Z1036,Z1036⟩,⟨Z1960,Z6784,Z1960,Z1960⟩,⟨(R Z2834 u127 127),Z7680,(R Z2834 u127 127),(R Z2834 u127 127)⟩,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4916,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1105,Z6070,Z1105,Z1105⟩,⟨Z2018,Z6857,Z2018,Z2018⟩,⟨(R u57 (R u49 Z2901 49) 57),Z7799,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z335,Z5194,Z335,Z335⟩,⟨(R Z1330 u25 25),Z6218,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2224,(R Z7065 u122 122),Z2224,Z2224⟩,Z3351⟩,⟨⟨Z567,Z5547,Z567,Z567⟩,⟨(R u32 Z1579 32),Z6404,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),Z7375,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3632⟩,⟨⟨Z883,Z5863,Z883,Z883⟩,⟨Z1844,Z6596,Z1844,Z1844⟩,⟨Z2669,(R Z7549 u122 122),Z2669,Z2669⟩,Z4738⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4934,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1145,Z6104,Z1145,Z1145⟩,⟨(R u48 Z2050 48),Z6924,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u57 Z3012 57)⟩,⟨⟨Z377,Z5318,Z377,Z377⟩,⟨(R u89 Z1398 89),Z6266,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2255 48),(R Z7134 u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3432⟩,⟨⟨(R u5 Z632 5),(R Z5649 u127 127),(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1642 32),Z6454,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2465 48),Z7426,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3677⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5960,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1869,Z6648,Z1869,Z1869⟩,⟨(R u125 (R u113 Z2724 113) 125),Z7610,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,Z4770⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z5014,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1191,Z6142,Z1191,Z1191⟩,⟨(R (R Z2130 u97 97) u121 121),Z6959,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R Z3101 u122 122)⟩,⟨⟨Z478,(R Z5381 u127 127),Z478,Z478⟩,⟨(R u96 Z1451 96),Z6322,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2317,Z7213,Z2317,Z2317⟩,Z3489⟩,⟨⟨Z695,(R Z5760 u127 127),Z695,Z695⟩,⟨Z1712,(R Z6484 u122 122),Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R Z7458 u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3813⟩,⟨⟨Z1014,Z6000,Z1014,Z1014⟩,⟨Z1934,Z6724,Z1934,Z1934⟩,⟨Z2786,Z7660,Z2786,Z2786⟩,Z4803⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5081,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u96 Z1235 96),Z6180,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2169,Z6999,Z2169,Z2169⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z518,Z5476,Z518,Z518⟩,⟨(R u32 Z1532 32),Z6366,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2359 48),Z7308,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3530⟩,⟨⟨Z748,Z5811,Z748,Z748⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6557 u122 122),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2605 113),Z7493,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3864⟩,⟨⟨Z1040,Z6038,Z1040,Z1040⟩,⟨Z1973,Z6788,Z1973,Z1973⟩,⟨(R Z2838 u127 127),(R Z7738 u122 122),(R Z2838 u127 127),(R Z2838 u127 127)⟩,Z4866⟩⟩⟩,⟨⟨⟨⟨Z141,Z4921,Z141,Z141⟩,⟨Z1121,Z6077,Z1121,Z1121⟩,⟨Z2024,(R Z6866 u122 122),Z2024,Z2024⟩,⟨(R u57 Z2950 57),Z7806,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5228,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u89 Z1338 89),Z6228,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2230,(R Z7079 u122 122),Z2230,Z2230⟩,Z3393⟩,⟨⟨Z591,(R Z5558 u127 127),Z591,Z591⟩,⟨(R u96 Z1601 96),Z6416,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),(R Z7380 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3642⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5869,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1850,Z6609,Z1850,Z1850⟩,⟨Z2676,Z7568,Z2676,Z2676⟩,Z4743⟩⟩,⟨⟨⟨Z186,Z4942,Z186,Z186⟩,⟨Z1160,Z6113,Z1160,Z1160⟩,⟨(R u112 Z2065 112),Z6936,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3048 u121 121) u127 127)⟩,⟨⟨Z382,Z5333,Z382,Z382⟩,⟨Z1411,(R Z6284 u122 122),Z1411,Z1411⟩,⟨(R u112 Z2273 112),(R Z7149 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3437⟩,⟨⟨Z654,(R Z5686 u127 127),Z654,Z654⟩,⟨(R u96 Z1647 96),Z6460,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),Z7430,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3716⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5968,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1899,Z6668,Z1899,Z1899⟩,⟨Z2748,Z7643,Z2748,Z2748⟩,Z4775⟩⟩,⟨⟨⟨(R u5 Z256 5),Z5019,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨Z1197,Z6149,Z1197,Z1197⟩,⟨Z2136,Z6969,Z2136,Z2136⟩,(R (R u125 (R Z3153 u121 121) 125) u127 127)⟩,⟨⟨(R u66 Z496 66),Z5412,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨(R Z1490 u61 61),Z6330,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u125 Z2329 125),Z7232,(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3496⟩,⟨⟨Z716,Z5774,Z716,Z716⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6536,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2507 113),Z7466,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3827⟩,⟨⟨Z1018,Z6008,Z1018,Z1018⟩,⟨Z1950,Z6756,Z1950,Z1950⟩,⟨Z2797,Z7665,Z2797,Z2797⟩,Z4819⟩⟩,⟨⟨⟨Z300,Z5128,Z300,Z300⟩,⟨(R u96 Z1242 96),Z6193,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2185 u122 122),(R Z7013 u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z535 u9 9),(R Z5480 u127 127),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1546 96),Z6373,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),Z7334,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3566⟩,⟨⟨Z773,(R Z5816 u127 127),Z773,Z773⟩,⟨(R Z1812 u97 97),Z6569,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2615 113),Z7506,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3874⟩,⟨⟨(R u5 Z1045 5),Z6046,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1977,Z6806,Z1977,Z1977⟩,⟨Z2861,Z7749,Z2861,Z2861⟩,(R Z4900 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z161,Z4926,Z161,Z161⟩,⟨Z1130,Z6084,Z1130,Z1130⟩,⟨Z2028,Z6889,Z2028,Z2028⟩,⟨Z2959,(R Z7820 u122 122),Z2959,Z2959⟩⟩,⟨⟨Z353,(R Z5257 u127 127),Z353,Z353⟩,⟨Z1360,Z6245,Z1360,Z1360⟩,⟨Z2237,Z7095,Z2237,Z2237⟩,Z3399⟩,⟨⟨Z614,Z5581,Z614,Z614⟩,⟨(R u32 Z1627 32),Z6428,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2432 112),Z7404,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3651⟩,⟨⟨(R u66 Z926 66),Z5874,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1854,(R Z6620 u122 122),Z1854,Z1854⟩,⟨Z2680,Z7572,Z2680,Z2680⟩,Z4748⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4957,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1168,Z6120,Z1168,Z1168⟩,⟨(R u112 Z2073 112),Z6940,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3055⟩,⟨⟨Z401,Z5353,Z401,Z401⟩,⟨(R u32 Z1430 32),Z6301,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),(R Z7170 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3452⟩,⟨⟨(R Z667 u73 73),(R Z5704 u127 127),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1651 96),Z6465,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),Z7445,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3760⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5980,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R Z1918 u97 97),(R Z6680 u122 122),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7648,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4779⟩⟩,⟨⟨⟨Z267,Z5036,Z267,Z267⟩,⟨(R u32 Z1210 32),(R Z6160 u122 122),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2153,Z6975,Z2153,Z2153⟩,(R Z3181 u61 61)⟩,⟨⟨(R u66 Z500 66),(R Z5417 u127 127),(R u66 Z500 66),(R u66 Z500 66)⟩,⟨Z1500,Z6342,Z1500,Z1500⟩,⟨(R u125 Z2335 125),Z7250,(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3506⟩,⟨⟨Z721,(R Z5788 u127 127),Z721,Z721⟩,⟨(R u66 Z1756 66),Z6542,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u113 Z2551 113),(R Z7471 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3831⟩,⟨⟨Z1023,(R Z6020 u122 122),Z1023,Z1023⟩,⟨Z1955,Z6771,Z1955,Z1955⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7670 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,(R Z4848 u127 127)⟩⟩,⟨⟨⟨Z308,Z5148,Z308,Z308⟩,⟨Z1250,Z6198,Z1250,Z1250⟩,⟨Z2189,(R Z7019 u122 122),Z2189,Z2189⟩,Z3326⟩,⟨⟨Z545,Z5499,Z545,Z545⟩,⟨(R u96 Z1556 96),Z6384,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),(R Z7340 u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3589⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5837 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6577,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2645,Z7524,Z2645,Z2645⟩,Z3878⟩,⟨⟨Z1083,Z6054,Z1083,Z1083⟩,⟨Z1995,Z6821,Z1995,Z1995⟩,⟨Z2867,Z7774,Z2867,Z2867⟩,Z4906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25041 ok25041)
