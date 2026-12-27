import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s13399 : Store4 := (node (node (node (node (node (lf 1171593) (lf 48933166964805) (lf 3326221) (lf 78068681359374)) (node (lf 29139004497941) (lf 1098999269854716100) (lf 3293515) (lf 84670583029786)) (node (lf 31338833174565) (lf 6375989279) (lf 6641602572536254922782) (lf 8188166218)) (node (lf 12416639129) (lf 7986896947) (lf 891787497707847688) (lf 12416639129))) (node (node (lf 13490135177) (lf 181425459019851) (lf 3359007) (lf 1044913186124136462)) (node (lf 828750302635262088) (lf 5973385289) (lf 3162467) (lf 127550328815658)) (node (lf 33538124898341) (lf 1056857) (lf 7896017206044386557996) (lf 33538124898341)) (node (lf 4094124085) (lf 140204444672183) (lf 1098953083654127624) (lf 4094124085))) (node (node (lf 1215997190170869775) (lf 5436465229) (lf 3244331) (lf 84670582833174)) (node (lf 119859250954395) (lf 1794139) (lf 3375481) (lf 8187887666)) (node (lf 3288670225) (lf 1908841) (lf 639585916092006408) (lf 3288670225)) (node (lf 12819325087) (lf 69827243499579) (lf 666609716167868428) (lf 12819325087))) (node (node (lf 79724190736521) (lf 14027432081) (lf 3522881) (lf 135247849472022)) (node (lf 270353) (lf 14832853205) (lf 3539327) (lf 1044943972181098566)) (node (lf 64325524299813) (lf 2089201) (lf 8657649714) (lf 64325524299813)) (node (lf 178125984563269) (lf 1056881) (lf 1044912086343630860) (lf 178125984563269)))) (node (node (node (lf 1630351) (lf 99135164195684672269221896) (lf 3490065) (lf 1044913185855258638)) (node (lf 116558702772373) (lf 1761367) (lf 3424597) (lf 127550328553508)) (node (lf 31338833158153) (lf 17114587355) (lf 6862999530218191224862) (lf 134148204101714)) (node (lf 16711622825) (lf 2007157) (lf 693629112761401352) (lf 16711622825))) (node (node (lf 110512261243017) (lf 42336231399437) (lf 3490079) (lf 81367216078868)) (node (lf 1269787) (lf 5973286937) (lf 3342691) (lf 127550597431338)) (node (lf 59926403915789) (lf 1827025) (lf 9371756731943835041836) (lf 59926403915789)) (node (lf 12685107381) (lf 2039929) (lf 891787501197901832) (lf 12685107381))) (node (node (lf 96217938927759) (lf 5436448841) (lf 3359023) (lf 91264968343574)) (node (lf 85837127663781805736230924) (lf 67626072629275) (lf 3473785) (lf 135247849734194)) (node (lf 11879702673) (lf 62129453998121) (lf 882782501436162060) (lf 11879702673)) (node (lf 466993) (lf 68727732084845) (lf 76973061881868) (lf 466993))) (node (node (lf 188437) (lf 7718215763) (lf 3293509) (lf 108858899480598)) (node (lf 1315079681447624741) (lf 16980353237) (lf 7895981161854204739600) (lf 108859839103046)) (node (lf 30239992635415) (lf 2089135) (lf 17247649842) (lf 30239992635415)) (node (lf 116561924391109) (lf 2105585) (lf 891789700221157388) (lf 116561924391109)))) (node (node (node (lf 40133852274697) (lf 128107132035269) (lf 3490073) (lf 9002902898769591320590)) (node (lf 30238650343447) (lf 65427317907527) (lf 3318163) (lf 4966465578)) (node (lf 1044931881915957384) (lf 14967038111) (lf 6641611587432091074604) (lf 135248118464594)) (node (lf 67624193450027) (lf 138555110105268) (lf 74772293959688) (lf 67624193450027))) (node (node (lf 1207006484530167821) (lf 114362968211596) (lf 3227941) (lf 1044916484390141972)) (node (lf 50031738724379) (lf 16711885015) (lf 3309933) (lf 108857154650162)) (node (lf 26941189349391) (lf 9445732885817342951584) (lf 7896107278036934131756) (lf 26941189349391)) (node (lf 16980091061) (lf 136905775554793) (lf 74774039117832) (lf 16980091061))) (node (node (lf 1187857) (lf 5436416017) (lf 3359035) (lf 127550328487958)) (node (lf 86441664369572614550798350) (lf 122060556427418) (lf 3244411) (lf 127551536955442)) (node (lf 3691421747) (lf 136905372803241) (lf 3355713558) (lf 3691421747)) (node (lf 1564861) (lf 2089087) (lf 76971317166092) (lf 1564861))) (node (node (lf 221207) (lf 64327135158341) (lf 3408201) (lf 7248363542)) (node (lf 1315079681447624741) (lf 6376087639) (lf 6641602569237720039448) (lf 108859839316038)) (node (lf 3825655849) (lf 13577380161132188794928) (lf 630578720125583368) (lf 3825655849)) (node (lf 1630279) (lf 3449251) (lf 666610813532012558) (lf 1630279)))) (node (node (node (lf 1188989886728962057) (lf 8560262142083443769480) (lf 3440925) (lf 78073513459726)) (node (lf 1253401) (lf 5973401685) (lf 3473761) (lf 108856617779242)) (node (lf 163831125213227) (lf 778333) (lf 7379508371979579588652) (lf 163831125213227)) (node (lf 67623924883483) (lf 69827109511255) (lf 74771757154312) (lf 67623924883483))) (node (node (lf 918828892453732493) (lf 1695823) (lf 3211559) (lf 1044916485598543892)) (node (lf 6107389979) (lf 14564368537) (lf 3482023) (lf 108859839004722)) (node (lf 855780697969049742) (lf 7047274535) (lf 8043708252224643252268) (lf 855780697969049742)) (node (lf 4228341807) (lf 9445854497302812229816) (lf 1098953084057321480) (lf 4228341807))) (node (node (lf 44531361882121) (lf 16174948559) (lf 3408193) (lf 5503336470)) (node (lf 999903581619609742) (lf 6241869901) (lf 3383707) (lf 1044943972181033030)) (node (lf 1482805) (lf 1639378441600868428) (lf 10805198870) (lf 1482805)) (node (lf 1548465) (lf 1153061708849987774) (lf 1044912086343565324) (lf 1548465))) (node (node (lf 679963) (lf 119311307415701) (lf 3539273) (lf 127550597431318)) (node (lf 1324114369164197927) (lf 6376054863) (lf 6641602571436743295004) (lf 8187953226)) (node (lf 3825541145) (lf 7852679251) (lf 9002650693891923230728) (lf 3825541145)) (node (lf 1468229559387799623) (lf 3178761) (lf 78072573509646) (lf 1468229559387799623))))) (node (node (node (node (lf 1368201) (lf 57729259987013) (lf 3211535) (lf 891790796242960398)) (node (lf 46731190542357) (lf 990910679573102740) (lf 3342667) (lf 84670583291930)) (node (lf 22542605918217) (lf 8523603999) (lf 6862963501421172195358) (lf 127550597431378)) (node (lf 16711622839) (lf 8255332435) (lf 74772293795848) (lf 16711622839))) (node (node (lf 92919001391241) (lf 1679437) (lf 3408159) (lf 1044913187063660558)) (node (lf 972878685320454292) (lf 8120901717) (lf 3195235) (lf 7248429098)) (node (lf 24741897609229) (lf 106390194915959185433296928) (lf 8043591158634331406380) (lf 24741897609229)) (node (lf 4094124061) (lf 136905775308983) (lf 1107960283043086344) (lf 4094124061))) (node (node (lf 1216014783430770703) (lf 5436465225) (lf 3260715) (lf 3355738134)) (node (lf 85835946946058649289785356) (lf 52232909905995) (lf 3408249) (lf 127550328815666)) (node (lf 7583703081) (lf 62129454243913) (lf 666609719321985036) (lf 7583703081)) (node (lf 12819292335) (lf 13946306041455445950554) (lf 666609718852222988) (lf 12819292335))) (node (node (lf 7674638256168252850316) (lf 16174948553) (lf 3547567) (lf 8187691030)) (node (lf 1319071) (lf 14832853197) (lf 6641602564839673528336) (lf 108858899578950)) (node (lf 93091568025198314593337364) (lf 1974479) (lf 5503336481) (lf 93091568025198314593337364)) (node (lf 178126521434181) (lf 2105599) (lf 76973062111244) (lf 178126521434181)))) (node (node (node (lf 1630375) (lf 99135754527527676485877768) (lf 3408153) (lf 1098956382189010958)) (node (lf 954862087519273109) (lf 65426915254355) (lf 3424599) (lf 7248429092)) (node (lf 57727112224777) (lf 14967070879) (lf 8043591150937750011934) (lf 135247849947218)) (node (lf 16711622809) (lf 13724936101522781667380) (lf 693629114908885000) (lf 16711622809))) (node (node (lf 1155085) (lf 59928551710733) (lf 3522847) (lf 81369363562516)) (node (lf 32437673631771) (lf 8120901657) (lf 3178857) (lf 134148204101674)) (node (lf 12617908397) (lf 1810649) (lf 7379535393577343860780) (lf 12617908397)) (node (lf 12685107373) (lf 113643749955258445950943320) (lf 74772294221832) (lf 12685107373))) (node (node (lf 113810124972175) (lf 7583965261) (lf 3375413) (lf 3355787286)) (node (lf 86322065875085) (lf 104576584825608357357961242) (lf 3506553) (lf 8187953202)) (node (lf 11879653521) (lf 66527500509225) (lf 693635715132768276) (lf 11879653521)) (node (lf 1056825) (lf 139104664395965) (lf 693631311784656908) (lf 1056825))) (node (node (lf 221205) (lf 6107619411) (lf 3342661) (lf 1098987168514752534)) (node (lf 160531650773029) (lf 16980353229) (lf 8043555114444149587984) (lf 1044943972449714246)) (node (lf 65424633258023) (lf 17114456239) (lf 5239505895649074839560) (lf 65424633258023)) (node (lf 13691846853) (lf 3219847) (lf 76973062307852) (lf 13691846853)))) (node (node (node (lf 40134926016521) (lf 128107668906181) (lf 3522841) (lf 891790799732785166)) (node (lf 47830836387863) (lf 65426780905495) (lf 3375457) (lf 5503336490)) (node (lf 1044936279962468488) (lf 17114587343) (lf 7600842279266732589100) (lf 127551536988264)) (node (lf 32439015923739) (lf 1135043461982617780) (lf 1044909887320309768) (lf 32439015923739))) (node (node (lf 94568470151309) (lf 120960239378572) (lf 3309861) (lf 9076680871163843870740)) (node (lf 3959676955) (lf 14564384921) (lf 3285391) (lf 1044943972181000242)) (node (lf 34637770743847) (lf 23757471846) (lf 8043681230626878980140) (lf 34637770743847)) (node (lf 16980091053) (lf 136905775456473) (lf 1098953083654389768) (lf 16980091053))) (node (node (lf 9346855575561) (lf 7583965201) (lf 3522875) (lf 107756703334422)) (node (lf 122606218076303) (lf 122060556427418) (lf 3277179) (lf 8188166194)) (node (lf 7717953587) (lf 132506789159081) (lf 10804936726) (lf 7717953587)) (node (lf 1564857) (lf 115457138711704186634616894) (lf 76969169731596) (lf 1564857))) (node (node (lf 417815) (lf 102762089264516544363790356) (lf 3424585) (lf 7248429078)) (node (lf 1368103) (lf 6376087631) (lf 7822194189957278826520) (lf 1107994368172539974)) (node (lf 3825655833) (lf 13577380161131920359472) (lf 639585917232857096) (lf 3825655833)) (node (lf 47834058006599) (lf 3482023) (lf 78068681195534) (lf 47834058006599)))) (node (node (node (lf 10268844169) (lf 50033081294923) (lf 3473693) (lf 78072574001166)) (node (lf 84628054252200188107210772) (lf 5973401673) (lf 3490145) (lf 108857154650154)) (node (lf 163831125229611) (lf 778329) (lf 7527082324569524437036) (lf 163831125229611)) (node (lf 94905178124558541550665754) (lf 69827109511223) (lf 74772294025224) (lf 94905178124558541550665754))) (node (node (lf 1171471) (lf 44535523139655) (lf 3326247) (lf 84665750994966)) (node (lf 102265185861787) (lf 16711885001) (lf 3506545) (lf 5503533106)) (node (lf 3288719401) (lf 7986798663) (lf 8855419034664868462636) (lf 3288719401)) (node (lf 4228341791) (lf 9445854497302006923448) (lf 639588116256112652) (lf 4228341791))) (node (node (lf 82209907429036952849072140) (lf 14027448465) (lf 3440961) (lf 127550328553494)) (node (lf 270367) (lf 6241869853) (lf 3408255) (lf 1098987168514785350)) (node (lf 29140480991253) (lf 1639378441600868396) (lf 17247649814) (lf 29140480991253)) (node (lf 1515697) (lf 1056895) (lf 1098955282677317644) (lf 1515697))) (node (node (lf 679987) (lf 134705007206597) (lf 3162443) (lf 127551536955414)) (node (lf 100617059377319) (lf 8523604055) (lf 6862999529118679597084) (lf 127550597431370)) (node (lf 8120639529) (lf 7852679219) (lf 639585922064695304) (lf 8120639529)) (node (lf 117661570236615) (lf 3211529) (lf 78073513033742) (lf 117661570236615))))) (node (node (node (node (lf 1630345) (lf 40136939708425) (lf 3293455) (lf 78070292037646)) (node (lf 46732801187861) (lf 1098999269854716052) (lf 3457357) (lf 91262820859940)) (node (lf 57727112241189) (lf 14967070935) (lf 7600833264370896437278) (lf 1099005860212703314)) (node (lf 12416622745) (lf 8255332403) (lf 74774038626312) (lf 12416622745))) (node (node (lf 110511187435657) (lf 59928820162635) (lf 3440927) (lf 78073513738254)) (node (lf 972878685320454280) (lf 5973385241) (lf 3228003) (lf 134148203888682)) (node (lf 59926403964965) (lf 1827037) (lf 8855247897879028072492) (lf 59926403964965)) (node (lf 8389107771) (lf 140204310192311) (lf 74774978379784) (lf 8389107771))) (node (node (lf 10671497359) (lf 7583965263) (lf 3309867) (lf 5503221782)) (node (lf 85837127663781805736280084) (lf 67626341195859) (lf 3424633) (lf 7248429106)) (node (lf 7583703057) (lf 66528037642313) (lf 76969169657868) (lf 7583703057)) (node (lf 12819292319) (lf 13946297033705831219258) (lf 76969169567756) (lf 12819292319))) (node (node (lf 7674638256168252850312) (lf 14027399313) (lf 3178821) (lf 107757643005974)) (node (lf 1319065) (lf 16980353243) (lf 6862963493724590800912) (lf 1098987168514850886)) (node (lf 134702591025301) (lf 17114734767) (lf 10805198898) (lf 134702591025301)) (node (lf 178126521466949) (lf 2105597) (lf 1098955282677383180) (lf 178126521466949)))) (node (node (node (lf 1122313) (lf 99135754527527676485861384) (lf 3424537) (lf 78073513263118)) (node (lf 116560313385109) (lf 65426781003847) (lf 3359067) (lf 91264968441894)) (node (lf 828759099802173576) (lf 14967038159) (lf 6641602578033813061672) (lf 8188166226)) (node (lf 1531963) (lf 139104933028053) (lf 74772293910536) (lf 1531963))) (node (node (lf 42333143965709) (lf 100344237589254090412032012) (lf 3178789) (lf 81368826920980)) (node (lf 50029859676187) (lf 14564384981) (lf 3178861) (lf 107757643006002)) (node (lf 11812577420) (lf 1810641) (lf 8043618180232095678508) (lf 11812577420)) (node (lf 16980091067) (lf 113643749955258445145505848) (lf 74774039052296) (lf 16980091067))) (node (node (lf 113811198713999) (lf 5436448785) (lf 3391797) (lf 108856349114390)) (node (lf 1302559) (lf 104576584825608357357895706) (lf 3187075) (lf 127550597431346)) (node (lf 16174686353) (lf 13282160193960348811304) (lf 81367216168980) (lf 16174686353)) (node (lf 1056817) (lf 140754468896988) (lf 693631316616495116) (lf 1056817))) (node (node (lf 417813) (lf 12470512453668972429395) (lf 3211591) (lf 108859839004694)) (node (lf 160532187643941) (lf 14832738461) (lf 8855211853688846254096) (lf 9003056051943247773766)) (node (lf 104465954168998) (lf 139654084542638) (lf 630578716099051528) (lf 104465954168998)) (node (lf 14228717765) (lf 3318163) (lf 76973062373388) (lf 14228717765)))) (node (node (node (lf 40134926082057) (lf 128106595131529) (lf 3375389) (lf 78072573935630)) (node (lf 47832447000599) (lf 103367511432038939215052822) (lf 3408225) (lf 7248166954)) (node (lf 8560118009301034123400) (lf 14966972575) (lf 6715425585324827770924) (lf 134148606820460)) (node (lf 67623924949035) (lf 136355885252788) (lf 882780298319118344) (lf 67623924949035))) (node (node (lf 112160656195725) (lf 120960037978252) (lf 3326245) (lf 81371108884500)) (node (lf 6107160603) (lf 14564368585) (lf 3375473) (lf 108858899480626)) (node (lf 25841409253391) (lf 7986815079) (lf 8855337969871575646252) (lf 25841409253391)) (node (lf 16980091037) (lf 136905775456441) (lf 74774978641928) (lf 16980091037))) (node (node (lf 26939175854093) (lf 14027448525) (lf 3350935) (lf 108856349179926)) (node (lf 999903581619609754) (lf 1810525) (lf 3416479) (lf 134148606820402)) (node (lf 7717969971) (lf 136355549880520) (lf 17247387670) (lf 7717969971)) (node (lf 1564849) (lf 14093889002893577273406) (lf 76970780344332) (lf 1564849))) (node (node (lf 679959) (lf 102762974726248130400518164) (lf 3457353) (lf 134148203888662)) (node (lf 1324114368627277863) (lf 8523604059) (lf 6346391615862070296604) (lf 127550328815690)) (node (lf 8120639543) (lf 1153054011328954544) (lf 639585919380340744) (lf 8120639543)) (node (lf 1468229558850879559) (lf 3514795) (lf 891790796242731022) (lf 1468229558850879559)))) (node (node (node (lf 13490069641) (lf 181424653697099) (lf 3490077) (lf 1098956382189273102)) (node (lf 84628054252200188107210760) (lf 8120901719) (lf 3514795) (lf 1044943972181000234)) (node (lf 1417261) (lf 1056863) (lf 7600869300864496861228) (lf 1417261)) (node (lf 12752224443) (lf 69826975031351) (lf 1044909887320375304) (lf 12752224443))) (node (node (lf 25840603766799) (lf 43435743043599) (lf 3162411) (lf 84667898478614)) (node (lf 119857371906203) (lf 14564270233) (lf 3178869) (lf 127550328750130)) (node (lf 3288719377) (lf 7986798631) (lf 9150666019036560490540) (lf 3288719377)) (node (lf 8523341883) (lf 9445854496202495295672) (lf 639588120148426764) (lf 8523341883))) (node (node (lf 82209907429036952849072136) (lf 14027432137) (lf 3473729) (lf 7248166934)) (node (lf 270365) (lf 6241820701) (lf 3441023) (lf 1107994367903744070)) (node (lf 64324987412517) (lf 1639371844329504812) (lf 891797397272313882) (lf 64324987412517)) (node (lf 1613893) (lf 1056893) (lf 76970780409868) (lf 1613893))) (node (node (lf 1220629) (lf 121510330671253) (lf 3195211) (lf 84667361804314)) (node (lf 1384489) (lf 6376054815) (lf 8043591149838238384156) (lf 134148204101706)) (node (lf 8120639513) (lf 8255365235) (lf 666607517144612872) (lf 8120639513)) (node (lf 1646665) (lf 3293449) (lf 693632411296284686) (lf 1646665))))) (node (node (node (node (lf 1368207) (lf 57729259986953) (lf 3457297) (lf 78070828908558)) (node (lf 98966516727957) (lf 9003002018649834291348) (lf 3293523) (lf 5503336484)) (node (lf 57727112241161) (lf 14967070927) (lf 8043555122140730982430) (lf 127551536955474)) (node (lf 12416524441) (lf 7718199347) (lf 74774978150408) (lf 12416524441))) (node (node (lf 110512261177481) (lf 59928551710789) (lf 3473695) (lf 693635708220522516)) (node (lf 7969822190145161560200) (lf 8120901705) (lf 3309923) (lf 8187953194)) (node (lf 59926403964941) (lf 1827033) (lf 9150395803058917769260) (lf 59926403964941)) (node (lf 4094074909) (lf 139654621749462) (lf 9002902895471056437256) (lf 4094074909))) (node (node (lf 13892722831) (lf 5436465169) (lf 3326251) (lf 91262820859926)) (node (lf 85837127663781805736280076) (lf 67626072694859) (lf 3449251) (lf 134148203888690)) (node (lf 11879702697) (lf 66528037642281) (lf 76974471397388) (lf 11879702697)) (node (lf 17114325175) (lf 2072701) (lf 891789696731103244) (lf 17114325175))) (node (node (lf 7674638256168252833928) (lf 16174948497) (lf 3227973) (lf 108857154650134)) (node (lf 1319057) (lf 14832804045) (lf 7379472327789397770256) (lf 1107994367903809606)) (node (lf 134153036562613) (lf 2089167) (lf 8657715250) (lf 134153036562613)) (node (lf 117111747322053) (lf 2105593) (lf 76974001635340) (lf 117111747322053)))) (node (node (node (lf 22541666230281) (lf 128106595147973) (lf 3473689) (lf 891790798793261070)) (node (lf 116560313417877) (lf 65426781003799) (lf 3391835) (lf 1044926379994791974)) (node (lf 1044936280432255142) (lf 17114587351) (lf 7822194198753371848744) (lf 134148606820434)) (node (lf 67624059232299) (lf 138555110105300) (lf 747672310437429256) (lf 67624059232299))) (node (node (lf 1207006484530069517) (lf 120960239378628) (lf 3195173) (lf 81369363791892)) (node (lf 3959660571) (lf 14564384969) (lf 3244397) (lf 108856617779250)) (node (lf 12617883788) (lf 1777873) (lf 8855274919476792344620) (lf 12617883788)) (node (lf 12685058221) (lf 113643749955257345633878072) (lf 1044909887320637448) (lf 12685058221))) (node (node (lf 113811198828687) (lf 7583965257) (lf 3424565) (lf 5503270934)) (node (lf 86441664369572614550798358) (lf 14899970267) (lf 3219847) (lf 1099005860212703282)) (node (lf 32439284441139) (lf 13282196222757367775272) (lf 81372517908500) (lf 32439284441139)) (node (lf 96718788214909369626001440) (lf 140754468700348) (lf 76970780295180) (lf 96718788214909369626001440))) (node (node (lf 679957) (lf 1744981) (lf 3293511) (lf 5503533078)) (node (lf 160532187676709) (lf 1826911) (lf 9150359758868735950864) (lf 1044943973389238342)) (node (lf 135252682408119) (lf 1974385) (lf 630578717441228808) (lf 135252682408119)) (node (lf 14228750533) (lf 3350935) (lf 1044912086612508684) (lf 14228750533)))) (node (node (node (lf 1188989886728896521) (lf 7969930299079227113608) (lf 3391773) (lf 1098956382189207566)) (node (lf 47832447049751) (lf 1777753) (lf 3440993) (lf 8187691050)) (node (lf 163830319906859) (lf 17114587295) (lf 6862999537914772619308) (lf 163830319906859)) (node (lf 67623924949019) (lf 2023543) (lf 891787497708077064) (lf 67623924949019))) (node (node (lf 112161730035853) (lf 990906280989720716) (lf 3162407) (lf 81372048408596)) (node (lf 50031738740763) (lf 16711885013) (lf 3457393) (lf 1107994367903711282)) (node (lf 11142112670088899641358) (lf 7047274567) (lf 9150485875051465343020) (lf 11142112670088899641358)) (node (lf 4228341815) (lf 136905641238745) (lf 1044909888528777224) (lf 4228341815))) (node (node (lf 26939175837705) (lf 14027448521) (lf 3375425) (lf 4966465558)) (node (lf 8191210140627843104910) (lf 6241869909) (lf 3359103) (lf 135248118464562)) (node (lf 7718002739) (lf 131957033337000) (lf 5503197206) (lf 7718002739)) (node (lf 1548473) (lf 14093889002893308837950) (lf 76971317215244) (lf 1548473))) (node (node (lf 417819) (lf 134704738771141) (lf 3490121) (lf 8187953174)) (node (lf 1324114369164148775) (lf 6376087583) (lf 6641539521041959993372) (lf 7248429130)) (node (lf 3825639449) (lf 8255348851) (lf 8559928836122088685576) (lf 3825639449)) (node (lf 1468229559387750471) (lf 3547567) (lf 78070828679182) (lf 1468229559387750471)))) (node (node (node (lf 11342651529) (lf 181425459003467) (lf 3522845) (lf 78073513525262)) (node (lf 84628054252200188107194376) (lf 5973401625) (lf 3539297) (lf 108859839004714)) (node (lf 26941055131685) (lf 761945) (lf 7822230229749414133804) (lf 26941055131685)) (node (lf 1548349) (lf 140204444672215) (lf 74774038855688) (lf 1548349))) (node (node (lf 43432789811215) (lf 1712209) (lf 3195179) (lf 1044919782924828694)) (node (lf 981886983952629915) (lf 16711884953) (lf 3252619) (lf 7248363570)) (node (lf 7583703087) (lf 6912794663) (lf 8043618184630142189620) (lf 7583703087)) (node (lf 8523341871) (lf 68727731871803) (lf 666609714020384780) (lf 8523341871))) (node (node (lf 82209907429036952849055752) (lf 16174948557) (lf 3506497) (lf 134148203626518)) (node (lf 270361) (lf 6241755165) (lf 3506559) (lf 108859839037510)) (node (lf 64325255864357) (lf 1639378441399271468) (lf 84671052988442) (lf 64325255864357)) (node (lf 46734412161093) (lf 1056889) (lf 76971317280780) (lf 46734412161093))) (node (node (lf 3557007381) (lf 134704470204565) (lf 3244363) (lf 84667898675226)) (node (lf 26940786663461) (lf 8523604047) (lf 6420241643651337650206) (lf 135247849947210)) (node (lf 12416639145) (lf 7986896979) (lf 74770146312200) (lf 12416639145)) (node (lf 44535120453701) (lf 3293453) (lf 693632416128122894) (lf 44535120453701))))))
set_option maxRecDepth 524288 in
private def p13399 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x31c3cec2170f370fcc20d44c982fa0aac1d68373096e132207ac33f01e91e6611487168f2f0fc42494795819600da391c23d0e451de611187228967033c1fb83228237065408d421d8ef20872221c4b3088509b61bc827104d9136626c81188e4f1c9c22247238e4608723c9c203082d15560918554830f00a40c380a68907127c25244018802120a3c8c1ef04de0e2a3c7c25f06e91e3615c80a28ccb089c332447f894a0ccc23f846f09891e2e11e821c8f070b043c141f7851a07da323c6470dc11de63bc84828307060c1dc44c5847a13123c4c6b10f0f01cc33344c5898a07d2346c64900e61a323c2c189077117d603a85f48ca701d43294783831a12fa3c0c21503d9195603a86548ef701d43bd477f841e07aa3bdc07b0ca91de61f781168ee705f4230476f820603aa3b4c3f109b903e609a80f88b7f01bc2df476785620ee23b1c4a5026a110408b4751826a045a3a7c4cf07a91d26130806480a708ac029802e8cb7049432d472180f6190a2c0c0750b01196e08580ea8c8f01ec03a865a8c7f01d403c863e89b31cbc07544d5844e1c8410e446788ce127c1af44cd80f61332267c3f509bd133603a864686b30f1c1b78358898f049c115835e898b08740fe822303d512fe06580c0897b08ac10e44b9847a07e2257c0cb011d12ae13f81ee88270aa420944a781ba131224dc0dd0935127606e874e85af06f416b440781be101a0e1c17f03851246152876888f30b743b14477854a11e2231c0df0ee50f9e1f38750875f0f7c1d743ad87be0eb21d5c3df0755031e06e80c6818b037406240c381ba030a064c0dd01910f4e1ed83d287ab0f6c1ea405f81c2017a02dc0e100b5027e06f809e8137037c04d409d81be02721b8c3e106e1114e2318452883f118c20f4455893a11da214c49d0851100622a840087ff12441ff43fd89220ff2242c4b90909122e263848a8913131c2444473898e11ca247c4d5091d123626c848c893f12fc25743fb899e0fea24cc4cd0979125e26684aa8667129c1994323893e0c8a24ac4990645124e24b832288bf125419143e589260c8a0e7c45f039d033e06d80ce81a3036c068405d81c201721f1c3110ef5039e073877881cb03943b7421781c21d9a0d1c2db0345038e15a821680cf039c033406581ce0192031c0e700c5036607180d881ab038c06a414387c2050a053c0e5014d028e07280a2877b0f9c1de43bb87ce0eea1dcc3e70771035e07180d687b30f8c1ec43cf87ca0f3a1e6c3e5079911860e783230e9211823aac1250aa91b5e03c819a8c8701d4321445788ae073a2b4c10501ed0df61be85690dae0e1c388456987060e14364437d86fe0e041be86ca889313642244555885a03aa250c4a106650d261a4856900ea1552074c10501d1134e13881e281d30574074440589221012259c4b309a51c6638c844688cb049408c442d86661d5421641e588ca0792078c10501e11cb639680f6895312a419944a389460cca23cc0dd010605e404f4413813e082c23c84128efb0974171833086e70f841b9477b81ca03623bcc26500c51dde192832904651dd6157830d04ae0cc20d1c0dd034602c40624773853e024c04d477181c200b416f80c8880f05f41558323080e026a3b7c2b301451db6099845c8ed7083c1aa447988c611e23b4c08305ba1d7a204c4bb093a10223b3c14504a6016a20ec49d083910ae0f3823687ef0fdc215476583320462205c0dd08151d8e15180dd02fa020c205c09f081603123afc0df0ebd1036263840c88b7116c0e74411893a1042203c40d098e125a1f9c3f3080d108626c84208ec3008439e475f813e102c064475d80a2005a3acc21503d51c6e38d83328e2f0ccc38b821c882f07843ac80ea8817105c26a840a896f0fcc25b4475897211d23adc719023111ae0f2846b086a03ba21bc43701ed1d662198469892211a23abc3f70825119619984650eab133425043f9899a0fe23a9c3e306260cc23a8c35107791d3e16d82f109891d1e0e783ad07e2116a10bc25d042d13163a380c885af0f6c16b83c106460f4c26b84928387070c262421783ce085a1f4c2b505090dd61f483748e9b0b8417181ee88b311640e7474b853a1d1a3a4c3f7093d131607d816c87e30fc426247478646105c26a849489371d0c06143f587ea126c19144d789b2135a226c4d508991d160e7844d09aa1162227c4c7089d028607280a08e8710740e783f508bd1d06043808f05721cf239fc21d0e4b1c9408c40a581ca0af4052473d81ca029221cc333087203d2228c4d908a10f5e1ed82ff07ad1cee1ed83d68e73135420b445d87c20dcc0e784b709721172268c4bf09a11cde10781fa8e6b10f4256c4cd095911be248846e888f04d408d44378e5610da1f7c3ef088d1cce110872502351c8e39181f488770fbc21d4403899e100a394c729066511fe25f847e886b0fbc21a473181de1cbe395843c890f1244243472d866610e621c84cf09451cae266842c87db0fb410f47178e2e11fa394c4a70e4f120411047218e420782392c4450903124424043ed89020ccc1f684a68e4711b423e472188f61c7e266846487d710fc1f5843901e91c7611381e48e37128c236c4cf08d9110625f8440894b129419947198666110438bc4bf0949156e2678438869301ec039855a8287093c0a1834906e5) (ReplayFast.packedGroup 6 0x147a0bdc0dd09b6137c39c842907ea031c0688247005600ec2734097836606b40d88517037606d427c80ab033e076418283090a4214a41cc83d709b6137c39c842901a2033c01d803f012e024c271851509e2018c0c0802b00fa030a097c2ef06260c1c18685290a4614841e0839907a5035e1c683b8810b02ac05885010a460c2c06b4055833e108c39c80c700560fdc21081b303620214137808100fa075c0ec80550145036e0d981b103b208fc124824f0a361494050c2eb0f1e1e0411b4055865e0afc15e82b300ce149c28c852100460f7c286827b02f6147422b812f0276144201ec517037602ac06d81d7033e076406780d10076028c050837101ca0cbc14b82bd0a4e148428c83df012e145401e84e30046018c286802b02f60d2c0638419083a107c1f881cf04f60eb409d851d073214441b58528807b0f7c28b81bb0156036c0cf803d04a2144422f8739018e0154230817b03861432274c24908be1ce4063802b005a139e03184e28103020427880830a3d0206042808109e5008601080a483170afc0c583b8873b0e741e940df81be0aac1fa439f873e1d9a208c39f061e0f62129c2530821139612a8232813b024c04e449d87061eb2209c07b00f219f21f3c127098e0bf61df811885270cec1bf871b03ed041e083810302161a3a10ec12504390a4634a815d0d550a2603680c483270a242f381930b990a260cc81950b95072e1798241059905de03281770096013427f41778a0a01242894149827e052204cc297064e0cbc06f82890132020404185230a2e147c28c852505e202c415b83e10646124c293841f0eae0fc4239817d068a031c3da802b07ce0274149820a81330a5c197829102ee003404c853b09da0f8403280670056129c17e82f90a0e012c29c4099801a0a5c19780df05e2026424e83230056107c03381a30a56139204cc09907c214bc29e80b1056e022c060854a82ef0a5c06f841305e205dc19183e1039614bc058840a82ef107c3ab81a3013e05dc28b4413852e0c9c06f852d0a4614cc29d817707c2102c04f80a90156103c3ab84f507e609ec06b85390076012c2758411828a0172148c29701be0f7c0be84e7013e104420684cb09260bc4299853b068a1ed4148841289cf0f7c1d48289052e0c9c197800d07ce00ac253849d05fa0be428384ed0a72012c03243e781be003403384e909ce13b416d82f109de0f7c22f873907ce020428c801109c50f9e1f38093018a02a406a84f489df14dc00884ee89db14cc00884ea89cf13b429a825309cd13b6008824f09d913a6298801109d109e62a982788e6b154c39a42e18aa60b8213bc55304ed0d262a983488a07154c28143358aa61d4a198c5530661079619a81e48f8b0b1c10f43c586ee0f122b2c10301d90b060928482817b0b0405e4559841e07b22a9c55900f601d42a945598ab201cc2b247278e4e045a07ac13501e909e613c827d0661052e0a580668e6b0ab4174833087fb07ac14142cd84360b6422f848f0599078e10d82cc811b1cd408b401987fa11a400c81e3013209bc04647c384220d5a170c2e1055a0c1419847c18452087a1e1c2c7078507060ce81c101791a161c386848f7f09143d947bd819602ea3ddc3b1071d1e5e0ae8796816f056405b47b9895a0d6a3dbc2c7032a1c923a4c3b107290b26164821e8e871a9c1c286928e6b1cd41ae470f824a045a29fc3390a7d1ae61c186b88d131d0c3b8467180ea19c2342c37b070a1c3a05bc3c7016d15a636183850e0d056e0ad87968a7f05a42b4450b82b203b2083c689020e1a121a6c383070e183202dc05b0699142608281030aed13f6065808889f700cc3a4803689ef06bc09543c587920f1205bc0ef06be127c21840ad815a02dc27b80b10a1502de05b84fc815b13ec29f80ad0a110a1e196832f050d17ee0ca85fa8f630b941e645f180de17c23d4c0730bed17e603a85f88f2f06542324731832a0462232c1250e6211923a3c0750be50f3e06f83ce874b037c3a340e181c20e92209c0df08250b5e17a82d6880f037c3cb427b848609ea1f3c3df080d016e0a2805a83ef0cec0fb418983120f9a3bac2ab0f61044e13f81ec8223044c0ed81108303060405141c5838a1ea20c1c2b103050536133814c86e3062c3ba4187857a061a02dc25300b610241b847b5854e0d141d643e7856e0f9a3d9c13f06e51ec60be83ac8ee70f040de83d289fb02ac27e4371828a0dc21e7c2ab0ee5024604883ce8a57004429543a582f20e923d7c3b106a91eb616383ec8f2704143c9474782fa0aac3a343af89960eba3d5c4b702fd0e960078141074a027a3cbc3df02fa0aac3cb83ac8ac70d441ba45578aae01ec03a85508aaf155c03985628f530c4406a427b85360be4191427784ee09ec19847a787c60acc0e980a28f4b083c1ab47a3825203aa20bc2050206105a1c8c3b107211df61e483770907120c1af47258e4a087a1e7c0c5019e108420a43a5881a116a0a4c1b9039d04be12d8148825b04b40ec812e82ff0514129837281f705fc0a380fb022908d617583ce829305240268062846308d419682308747071418880d883070e8c0c141c7861e071c1d283d8829b05340334775857e028a0c2c08f0112061439e434986921df2281c3490ee90cc61a4833089eb13d428380b10a051e8603480c48f3f)) (q (ReplayFast.packedGroup 6 0x9ec24983f508a611cc26f819b041608241e9838103c900fe19382ef064a06ec027803f0a3a0cd418685290a420f6c04984b2809f0344213842107e60f940e6805c807b067c0da81b3036213e40d685170122003c28c8029018a01f40eb801d04a20bbc06e81d900ae140401e804f084e01541f9852704a6017429281410ac6143202bc32705de0c2c18b83110302148c29485210a2a0f041ed81bd0536133c1ce404f84a20c9c177832501ba00fc01e851d08420cd418685290a420f6c14d83e48053094428b84f9064e0bbc19280dd082a107c02784d700ae140401f851d066a0c34294852107b60a6c191401d864e0034008873d09e1003e0cf81b1036606b428b81b509f200a400e84e3001e0cc40488059018e00b428d802b0eed016628b84f906620244177841509ae1084246804f00ae14040dd803f019e14742818335060e1484294852307820f4c14782ca80af0bbc18583170a4614a40de81c2809f1054246842109ae107c28b84f901220bbc06e809d0a42025c280830b062e0c5429185290a3a0f6c0de83c107a6091c165828b0645003e0d881b3003a138c01481b509f206b428b819f03b20744193829705760abc15e82450a4e1484278817d006e00ec007875f013e00ac016840f0a360fcc129852506ea084c11b4037804a031420c840d08c60364280402581520212007c1b103660af427882bb0a4e05f41ef82af0a4206d427c8245052e0c9c06e81ad0a2e075c0cf81d903a200ec007805700b20094013c0270189009620c841d0e7210340e7845f08c606e417c85010a22013c28e400f857a13c4007850d001a0aec293817d055e148412282970192105420c841b089210341f9809b042e0254292851506a603ec08a851101e606e409e8136803b06d40d981b109f203740d68517033e07640e8802509e20074193829705760abc12285270a420f7c0be8037001a019c032802b0192106420e841f081a118c28080490096144428e81b902920be40e78525064604ec120850d0a360d4c3c7403782fa102c013c0a901560354280401d836206cc01284f1005206d427c81ad033e0764198801d01ce019c01d800d004e14340bc80ad00fa00dc04040ad8a2e13e4048840b018a0a7c20a852108420272048c0ab016214041858522806f06cc0d881d9003a019c013850d004a13c40bc802906620bbc0d981b103b20a0c1f481e70eb20e241c6851b06ea149c29283df068e0aac12580df075d007600e802906620bbc0d881b3004a13c40da84f9035a145c0eb819f03b207440328007008a002401b816d0a02038c28a80ab03760204048409d85de145c18883050a0202b404bc1bb01a100960eb8025014900a60da81b3036213e40d6851703ae067c0ec832b05d60ba4172851b0a4602c404b841908361ce420683f300520274012808f014d027627c851f09e2027401b8066813b003401384770a1900a627c851b013a148c28f80dd0072138c016824d0052022c27885c30a860a9422f82c50b8100a6052800d0052017c0a0850c813b01f404080a7030e0034012850d09c600b4126814100bd025e06380c5005a01f404084e3004a029a02ac047036606c406180970a3a06b428b81bb036a13e405580dd033e108c214873909be031c062812f013a1464122833105d60ba428d851f005a01542714245856a0af4040409d833e011c0d981ad0362145c0da84f90156108c39c80c700560fdc06183df01ba0a9c19182490a360bac1194047836606c406180970a3a06b428b81bb036a13e405581d905aa0c7c16e82db0a3e148c18382e10662148415c82b509e21464049817d019e1094206809d001a0044271804700c9030e0d981ad0362145c0dd81b509f202ac194832f01860b7c16d851b0a460d24130825f04aa146427185250a3a0d1401f80d10f56109a061c23f036606b40d88517036a13e405583df01ba075c0cf80c30846108439c83e5018a0a74155807d02f705ec29040c3847e0cb428b81bb01560f7c06e80d101861ce422f82a7053a1464290850304ca147401f84e28187145c0dd80ab019e067c3d040a18a2e02ac1ef80dd033e147c151845f06461ce41fb80c500fa00f40404097836606b40d88517037606d427c80ab07be03740cf81d90142148404b80c3082a1ce426b842101a200ec01f84e300ca0034122851f054611e422f84f10486009428c4245836606b40d8851703760b8439a8523061e14a40e1c3c107a9025e0d881b3014214840da84f905ba025c156851e818706c40d980a10a4206b428b81b509f202ac0eb819f018a01f406180e50101030e0d881b3014214841ef81d705c21cd4291830f0a52030c155817b81ca13c2061c1b3035a06c428b83c1037606d427c80ab033e07640bd83d4814306cc0d681b10a2e06ec0da84f901560f7c06e81d7033e076414e80c3084610841fb87390386031c13d83e50056146412382450482138c292851b00ce0284175842a838707640cf81d7036206cc0da84f9035a145c05581bb01861094245829d03a20b7428f8097064e0ae415a84f10a32024c0f98295072e0e641ec8528812f06cc0d881b509f20b6c29182d5012e0cc2061c29d07be037406880cf007600fc04984e309e2018c032802300560034012850d0a320d2c12181f3041611c423a8739092a030c16e807d0f1a) (ReplayFast.packedGroup 6 0xae0d981b1005614a4014800f0a320054292801d036a13e40d6851703ae067c0ec81d1052e012c02682b1057e1484278808107b20e8428a809502e6026c01b840f000e12dc08781430a1901360d981b1052e00ac294800f0a320054292824f003a00fc0da84f901ba07442938345009a0fd426584bb07b20e5c1b981c9075901360d981b1001e146400a85250a4e0d14025802b0a5200a400e81b509f206b428b819f03a2013429082b309e2020404583d90c720e5c3ba84c30c621ce40cb80c4809b06cc0d882f906ce1472025c1b3036200ac294800f0a320054292824f003a074439a82b70572148429384f1068a0f641cb84c9080e04fc17c851106d61472015c1b303620054292801d001e1464025833100560adc2938345009d00ae00e804b066206cc0d8800f0a320054292824f007e06d427c81ad0a2e067c0e8804d0a4e0d14015404d852e037415882bf0a42020417d80278646107c013404b807e06cc0d8800f0a3206d427c81ad0a2e067c0ec82eb05d20b9428d851f0a460a8402a402b836606c40078519054e007401f81b509f206b428b819f03b200ac19882eb05ca146c02a8522805706cc0d8804f0a3e06b428b81bd001e146415380150a4a093c01f81b509f203740cf81d903a20cac02b8521056613c4040802b05fe0c0c28e8501009614541cd83a50eea051409f84c309c6144439c804d004a0312015c17d01ba124c1e784a7081a0514015809f09c60034033405785f60e641fa84cb0105013e0d981b1001e146400a8525049e007417487350662148415c82fb0732101c2784029801e007400a802900ae0d040d981b10a46013c02cc1b30362003c28c80150a4a093c00e803f036a13e40d6851703ae067c0ec833105d60ba428d851f03be0a8402a852906d614443d984bb083a11540d1820d00fa020400680a6809f06cc0d681b1036a015c11c8341001e005401f819f03b207440278059057e0d5202cc51f052e145c27c852301621464292824f01ba13c404080990346148420d8739056212dc22f852702fe1ecc17b847909c600340bb404f836606c40078519002a1494127801d036a13e40d6819f03b2074439a804e80af0d040d981b1001e146400a8525049e007401f81b509f206b428b819f03b2074428e80290a46008c17487350662013e29082b9013213c2014c2e506620b941aa83b70799008e28f82a1049e037405882f307ea0c8c25d841f028605fc0d180c70a1a138c040802b0046052a00ac1b3036200f40d981b1002a149c00e81ad0a2e07640de804f06620dd41a080290e6a0ae429084f105f60e6439d87690ee900a60ec81b30362015c28d8375068200740278331005206b428b81bd001e146400a8527054e016429082fb07321cec26e83f101070eac1c483cc80b306cc0d881ad0a2e06d427c81d7033e074415984f101020164031c39b02de145202cc1bd0eea130426184d70e720f5c064851d0056139202bc01d009e0cc401481b303620054293800f0a3206d427c819f0446015c18182ff05f6140428e85210e6a0acc28f84f10102022c0ef804b0a2a0e6c0f4863280970e8c0e2804b0152138c008847880af06cc0d8800f0a32092400e804f066206b428b81bd002a149c153803f036a13e406e819f06460f9420f84d70e760e641cd85210a2a1cd415980a10102140406280a90389015612480dd01620f040e582f509d21474191803b083e0fdc04b80c70a0200b402584e2809f06cc0d681b10a2e06f40078519002a149c153803f036a13e406e82eb05ca146c291824907820bd43a74029836606c40078519002a149c153801d036a13e406e81ad0a2e0e5c014833105d60ba4172804e80530f4400a801d036200a402a87490e6a0e9a02ac32b079900560ec8375003a00fc0d981b1001e14641a8850d06c214a41b1851d00aa00541e583b70661015617f81b3035a06c428b81bd003a06d427c839707660ec41eb83310f62136c1758523091e146c05883c103c5013e28d851f0a46092416b4015836606b40d88517037a06d427c80dd03ae067c3b383b90316148414b82b709e2020417d851f002a05e40708491013e138c015840d029a036c249403f836206cc1f083db0a4a00f61b08528805307641ba401d836606c40078519036a13e40d68517033e076419283270122007428d803d00520f6c2948317066a0c2428e8523017e086c2af403d864e0c940d981b103ae0a8415382a90a3e149c278838d077a1cf43ac82808053092404882ef01ba13a4191803b07ee025c280830b062e0c5429185290a3a0f04166401d836206cc0d68517036a13e4048832705de0c94007851901ba067c00e84e3005214040dd803d09c200fc02783230486147419a83070a52070c291404f836206cc0d68517036a13e40488327064a14641ed8529066a0c24187851d017e14840f981fb0ab900fe19382ef036606b40d8851703ae0a84153829b0a3e149c29080d7060a0c3c1cb85230a520f041e9403d833e076420f83f7018e025c015803b00c500a604880dd06160c5c18a83110a4614a428e852107820f6c0de827b08a6107c144819a803b088c0d881b3035a145c0da84f901220bbc007851901ba075c0cf8251003a00a4062803d09e20aa4041803f0a020c2c18b83150622148c294851d0a420f041ed81bd03e6))) (q (q (ReplayFast.packedGroup 6 0x24603c863a81171eec1ac87ae810f04d41f58750810b032c0194083841e0d5415b855880a704a40294081864e0cac167406b87b606fc22d4067820604142c940638baa17ac09285ce80bf032c043405983a6075c0ce40578aea01ec2b9405580ea01bc313404f80f201ac038862a809b08f40fa404b828e04340e981388093048c08b4047824a19ca012c025070a011a016c15502a600b2023c105007b128c250855b0e5600f407b402580f601cc012403f83d607b412a8278807b0544076403980ee00de039863c805b10dc076402b82461cc2014c1d903b6059a013c2270e45009619b83390cce002c324402380f601cc337401d80f618f200ac22b0ef9004e1c183870d0100460bf840904a5003e0d981b1036a075c27c800f065e004400a81b30362003c00e84e30022147c133852507c207440cf81d7035a145c0da84f900260b74194823f065a03740118323083e03140d180a905a2148a011c1b30362003c00e84e304b61474132851904ce14940da84f90022147c16e8329047e03740d68517033e074417f82f9060214a429085010822071c1ec85270a2a0e5c0ba8345036e1ed422e84c3027e1ce428880c50092009200ec011001e06c40d981b509f206b428b81d7033e074400e8023063a009c28c825d04ae098c28d851d0a4a00b43b882ff05f2051420d85290a420fcc2088217038e149c01d851502ea00940db849a804f07440cf81d7036a06c40d981ad0a2e003c008801d004613e4009851f05ba08fc0138025018a106420d83f10912121425b80290a4a0514015851d04aa146c01681df04e609d4116837905861ca41a183728057003c19481b10366074417f82f9060214a4290850108220e8c1ec85270a2a0e5c0ba87b48053067c0da81b3036213e4008851f05ba06b4007801d03a2145c0138025018a106424481d70046004c12c825f0a3a146c17981df0a4609d41c487b0804f07440cf81d7036a06c40d981ad0a2e003c008801d00460c74194823f065a13e406e803b004e147417f82f905e614a429085230822071c293851502ea06dc014852504be0d9428d8511005a0b4c09e80a9093500a60a2834508b9009e12a82590a361494016879d0ee1008e27c80130a3e0b74194823f01ba008c29283e1004d008e02884f90a3e0b7411f826304be146428d803903be00b425381e90a9100760eb84f9065e005603e80a30101004e28f832f06360a8415182a50532146429384f10a42097413282630822146c27185250a5206f4009877100fa0392009c4150836135c25b873b02fe0e5c1a083ba8023003c0da81b3036213e406e81ad0a2e075c0cf80110a4a098c133825f0a32138c28d801306420a9c14d82a90a4e1484278838d030606243c685150a1a01f40db814102e21a22009c1b5036606c427c800f0022149412f851b05be096428e826709c608fc06e819f002a01f43b8841b083e0fcc009832305fe00f2009c1b5036606c427c800f0022149412f851b04ce138c01682630a3208fc1ef81cd0a4e017c1c681890026143200ac1b30362003c008852504be098c197832d07f90046007832f047e06d40d981b109f203740d6851703ae0f8400e852305b60054130825d04aa138c28c851d05e6008c290827b053607cc20f8493034611cc03e80110412082c0ee8345050e0e342934011801a004405384f0804706cc0d8801d0a46003c00a82550a3a0bcc12e851904c2138c0da84f905b60f8411f80dd0046149c153834507ea12ec0bf4023836606b40d88517036a13e400e85230046068c03e800f065e0cb41c68284804706cc0d8801d0a46003c00a82550a3a0bcc12e8519036a13e416d83e1065e08fc06e81ad0a2e075c0e884150e72135c22f82a70a4e035c20883970ee614a200ac1b3035a06c428b81b509f2007429180b105b6003c11f819f03a2146c00a82f105e60bdc290851d0a02096c12b84e30a3200b40a280c70f3e106c01d83f307c6017c00884f0802b06cc0d8851b035a145c0da84f9003a148c05882db07c2003c197823f01ba075c0cf80290a4e030c280802b002a138c0168037018e1d2c2904015836206cc0da84f9001e08fc1f0801d0a46008c29482db01ba099412d85190a3a0a9c1a283f509761efc00a403787c2037401680c70f3e1ce401d845f0f4e0aac278402b85b6037403e81a30e72117c15382ab0a321d842784029836606c428d80230a5206b428b81b509f2007429182db07c2003c197823f065a03740eb81d1071a10441de8521005201f40d1873908be0a6c28c8211050100a6197832d0509008e0d981ad0362145c0da84f9003a148c007832f065a075c0de83c105ea008c293838d01ae0e5c1e984db0e72068c03e828480470bd40d981ad0362145c1e081bd036a13e416d83e1001e08fc06e81d7033e0744011807d07aa137c1fa80df053a05ea011c2f5078206f401183d3072e018a011c2df047e037426d84df0e720fd43b882a709c6099428c401d801e0ca419682ce801f06c40d981b509f2003c16e82db0a3e148c00e8527071a1ec200ec1b3036206d427c800f05b6148c16e851f05be146c18c82d5008e140418587b104ee08ba00ac3690a21003e0da81b3036213e40d6851703ae067c0078519003a00fc00a8525005200ac19882e907960b941de85230a4e0d1402c80230a39) (ReplayFast.packedGroup 6 0x1b12041c0090105055e00181570672056c010863e82b7002400280290c7d055e0ab80210121055e00180ad009e055c004815b019217e20adc6cd0c4204bc389415789421cac002812502aa1dbc00485770af600942b9409b8b261aa404d85d882a700240a981570a1215542de41578ec603240e4415389421cac09281550ede061a041c115010e1d5430e83770c3d00fe1bc83830e29000e1078113000a00240568003005200dc01f8079038900fe01f809101b900fe01b8005024a02440e18765088a10f4240872b035a1dbc2d540038ab209f410781130efe00140048777046600fc12f87370ed61e940018083076a0e7c1b6415180f61b320a5c0790bfd007e00f805e827b0cfc3c4413b867e1dea098c339067e1bba08dc339067e191a025c33f08fd000e001804a821b06e43a14007800e000a084c3770279038603a867a81b30e0c0a540d7826a046a068c23d0e5102fe1bb847e817308f40cb408b86160362031c16d0d35000e00180ac808f16fc2ef40398246018a005c3850df1000e001800a804f038408686a280470e1c05f400b804605e401c800b0046011c01380b90306068a013c5950b3e166c013822701a216743c585a308f61c7c256871d011609c42d0406f8d760e0c360404f814e06ca01cc00b008e013c011803901ae036c084806f0c5e1a4c365817302b5042611e81f1022609fc255809d02a2097410c8337057a13f40a940d786fa035c364833b08fd035e03a80d10cc101a62cd83830b49013e0118047009e166c005823d00721b140f085df0cb201a43178029819600a409d84fa809f002c0238023047a029c06b807502ae192c331865d0cbe15441e482c7024a08840a6872708f6063c0c881310e5612b407581cd06b604240274157866e065a0a9c6cd03c2178206ac1230bb902e60bd86c4808f008c35d80b9004706240058181004601ec11e8073008e19dc0ca8673024a199439f4047801603540c0802300da01cc03d823d02a6055c19d833703960654023873f044612ac31541cb8e221c1c04e863682af054431b8635032a071a0a9c07302a6055c232867281ab0604039807b039619cc3cb80d4839701ec0e54183847a081426a405380a608ac1e483ff09620732005c00b0306077a010c27f022612bc01084fc83c312f420080528307002c0c1413b825613dc09d402983b600a43a041df8caa1ac20eec4af0572017a0ecc123024a17220e7c0750cd10736092835e839701cc33a41c9824617ba0e3c1250eb507160558692838702ac36540e780f2039a0dfc19909b106f606982ce837706740d4813a82b719640ad8672814316b405086fa83730e1c1c18696836b0e1c35c41b38d0a1b2c1bb86c682e701a4039862e815b1c8405640c381860f243dc40cd8c861a1a020c0cd008105be03d80aa817f0e142da40ab8156002c0b7817300e619cc09280090bee02fc3244173800a05ca0d8c1230231028e1bd80a281a30cec0684017866e005a0d6c2c904461dfa010c165004105fe0b1854f0a9a1d1201ec17f0cad00b6016803c8347194c356416b830205ac349419f80de18bc0348658832f128c394846d04d607e20c5c10506721cb20c4c07b0f51061e28485550ad5060e03d8786830301ec0b7417f80d218b20bec5f10c0d05ee03a865c82f31d1c30340d181a20dfc38d41778d7602e603a8656816b001410a81130dc902ce09a80b90806010c05980b50e6502e621f847d088e02e4110411581e6040c08a417580f616620b9c0730b0505be039864e80df01ec03780750c5105b603a864c80ab01d402a416b80ea192a0aac1250ec501c6038857e81c701e4071410b826a1c3a02dc1050ea9005e199846f0942125c39583f90216081c32d80170aaa013402d41498456087a009c0130291054613f811303de07f43bc414d8232110c1e240a3885a028a04ec4ab04fe027411a87ba82970b1c1998469090e134c39481f304d9052634183850cfd02de09280b6828f049405fc135028e1c3a05bc227016e09bc05f846b078e05641c841478e5e1dba07dc0fb0eb10396199848101ca087a041c7a50ed6020c3c240e5824a0bf4241401982b2006201bc0e5006d05162fe80010b11050e081816b0e590506081872c8133056404c413d8efa0f241118790813710b404d413b83ae1d02013c3370406009a007c00f046904e60ea81d9033904de0d4819c825f06541c287188253049409185e2824f19f40388656822b163c2d781050b19043e30f83c90c39043608685ed02461a2a086c12701c21742043c125010d03ee111849c81ef01d432840a7870e029a073c0750c81039603d80750c75038e03b80710cb100de01b867e81c304a409285d681bf1a9c1e486a481bb19cc03986c48073024401c80dc812301ec03a809081bb1964038867e81b7166c06bc0750afd03560398676816f1d2405b87ba81a30a3425c40cf824a1362064c105067204d421c40c78b8a01c42e540c386ee128205fc71d044e119a058c6250de208f438040ad8d0e02ae0398644814f0de41c186d48117089c38e81e104de07f404540a382ba028608580ec813f0e0c1e1409d87620e3c0d88748813704a43b740998e1e1cbc076409780e217ca04ac07b0b45024e12e81130461015603d864a809f089422e401d803a01cc03880550cfd0076027801d0c75)) (q (ReplayFast.packedGroup 6 0x1592010c33f09421cac2528441066612041ff81230aaa1e64114802f00621f040d8876f01de03fc11d805d015e0b6c0d3879b0189007e09a823d0439005e0918229006201fc07740038346000c0cf4015800217da008c1070d89003e2f383830bbd003606581c1097d002e03783870015000e001800d001e004419c833f0d390046006800f021a12a421d80ad00420154007c00d000602b40078339067e04c437586e10db2049416386b3032a1e5c39286ed044612aa007c00f001a000c0568011003e12ac1118017020e0ccc24080270192005401287c50d7d009e37d87c50e25007e0568003001a003c008804f002e05440648015004a05ea00ac0010c490046008801504fe044c25581fd0446007c2b48105010e00a41c280268053000430f401f824a128425482c10e56125c1f783c7003e1c1c07286f4802b049402784a102aa1cac00a818b01e2071c0a780278002181a00ac7070d861e5c3824011802a044c25581fd044600440da838700de1c8c000834c802312ac111811303fa09fc09284a105821cac24b83c70022007e08280f1069e05641d48392802b013c02d801182aa071c0008623032a1822007c00d0006046c0068003015a004400a827f022612ac12e82190576003c00bc7030d8a0094386400f824a0e3c1ca8159001d005602780150e0616c437180170ded005602781150ea900460068003002209fc08984ab04ba086419582bd046613f40484011801a000c056804f09421cac00a81cf0022028435f815d0df90056250872b024a1dbc00a81c700ea06542bf40158b4a16e407485b6802300fc03a8585002e19e2006c003001a007c00680ad002a0854089878104de043400184a109320044351869301be1a940ae838a8023043401c8001002100560068003002a007e19f8062802b003408680ad00aa1a4c2c8814102d2193a008c07b0c02012c348400d800602b400a800d067e014c00886b10dd21e5c05a4011842a044c02b878104fa1d641118001003e00a4119810b04be1f0c222843d01fa120439587a30f8a17a2006c00d01ba0054000800d002a0854089804f0eb2088c00180ad01260042006c015042a044c0278759044602b425084ad001a0004051400d802a00040568015042a044c02780030eb2055403a878104fa024c3bb8233059e08fc13081c70bf6003200ac003015a005419e833f004e014e35a807b0dc5009e09280270956027411186f30d6e1b743db86e6804f049401381030ede10c422087510052015c02980cf0d62065437440578d5e1b7c3cb86da80a70494029808c8053184430187970c25009e2d385970f2e16a200ac0ad0006005404e811303fa12ac111837d0052009c38586c5028616c2013c0ad0006005404e811303fa12ac111802700520df4044807880530df425483ef09421cac092876f005216d407285aa80530df4250872b024a1dbc2c082930129009e1be84a909460fbc2368027013207d405880290c36035c3624029894611b404d81f70dfd009e1be84a10e5604940aa876f00ad005600180ad009e00a4033802709421cac3b780150b6100a6014804f0106022406e4083809e1284395812501061dbc2d985b50f2e166a014c04f011e00a404c867106661204251846d098a17e204cc6b50c1e04bc37840398d3e03ec34c400d8eb2088c096800d002312a404d83ef0c2a00e43a8400d8eb2088c0068341024a055425481c7058212841f781a5095a045c1ae81330f66004425a84eb08a20efc36b408d8ede10c403a849f0cd6171c33683c9098d00562b885b30b6a00542d5406780ce00fc03cc0750b0a128439581d90edd019e0538125095210d43b7817509520fbc03a858701ca08ac2b6401f800201e401b801f026a17d200fc1250eb2088c10a808d06de0d5c07e8099003d014e09280670b4e16a4163814d031a066402940678206019c067405380a600da049c75904461284256809301461bdc38687090dc602fc30d40a382aa043c0e640938eb2088c049867101370ccc24087c501621c5a049c4a1095a05540e680930c2e0f2430c4093866612043e283ed038e1e0c0a5408f80521bdc30d847f0dc5022604186710666120425483ef0122032c029818d023204743ca80850446011405e821e8107049425483ef0232019e0c6809100a712fc3de874d037900a625483ef094212643958341024a05543b785790af61504061877d02121c3c125813f02c2057c3b640218c9e1a8429f86928007000c056800500a6071408680210052019c250809b0e56125c041827f022612ac04981fd04660d3c17583a90a160e4a041c0830f460a4407640838ade174c05185da8043014c0018021038a00a619c80f68043071401484ab0042088c073849d082500a600481c5000a00a40484053800a000c056808300a6070c013811502b603ac26c8433086206542408441093e1aec2ef83e70291014e0418003015a02ac19c815106720014029827f022612ac049823305da023c04481650149014e002800901c201ec35e86cf0bc2167402986088157020c00180ad015603cc083c383070e1b4a079c00502a502ae041812d01e6000c0028111015a04940a9804f070e01a413f810704d2143a041c003015a055c0ad8083067202ac3614083824a001408a81c3010600840df803681070014041415b8156) (q (ReplayFast.packedGroup 5 0x5bc0084013802201540e24011801a04ec09e800c801f040c016400d899a1a32005c12f000500260118068800b01cc0014001800a02140058013001a017c00780090f7a04e4032801103a60002008c00d000a017c00480cb001e0042006c013000a002c3ca8085001a0b8c198830b0f7a016409b81d5002e00240008064802f0034002800b00261e54171833106161ef402c81a902ce13f413f822e80270774040800d897e06a4006400f800a002c3ca8085095e017c0ee82e700120cc4069806503b61cf2002c00503a20754095400180021cf2002c0cb001e00140d5819c801f032c0078001002306ec3de400f8002032c008800f008a00d2008c0d3002206bc167800c80230004065874103b6075c095400f86560b9c0c2400b810a09843ca400980360212002c0c1011602ea001c003019a0014005800900ea17cc0a3865c8017033400280030012181c0a386c4800b000c00280da8007000c3bd86b10007000c06680310712002c0078011024e0cfc1998011003a12843958019007e009c01b40118022004c012817880270cfc01e817d02aa02e43624011867e004403e80130ec600bc06a40138c0a00842dd4011867e1284395833307fe00f4023802f0051003e19f84a10e560ccc0078011003a006400080710b110046008811d00260184042819e80270cfc250872b066612040cf87950032088c2cd85990f8a1692008c33f09421cac3b7800101b5003e01d8011003a01f40078123018d003e007803680230cfc09480a909421cac25284d108820ccc1ff80eb01de045c3ad810101fe04cc0d0801100fa058c2ab844b089a113c228845900d6066c1ee8567013e1582008c03d008e005c0bf400f867e1294220875b0eca064c01086c0801700c406680030016003c009400b8072002c1be801f0021003e0668003001e00cc01cc125002100ce0cf80cb006600040344033820608143b78417085e088c1fd875d0069007e11380b7003e1e4c304400f8062033400780028027038c009400f8016003c11481230f2600cc2b483830da100ce1be80b7002100c60bb819f000603340278031067e12843958333003200cc01c8001007e02e4013867e807f025c0a24039867e12843958333003200cc01280010c0e183406c860a8067166c2d280d90b4100c60bb807d067e00bc01085e70bca03642ef402f867e128c2ad84a508820ccc240840508de04d43b1823d01a201343c5844701f203d40248121023e010c16c82f7040207fc0db81710a8e15142304029802e0082013c23d01650096065833f094a11041998405026a1d8c223811d031a00cc3de80510081006608182050032) (ReplayFast.packedGroup 2 0x15a001c0018011001e0044001816b015a003400280090b6a01dc2c5806d095215f41f78001005615c2002c007002205ac00680050cee002c00a4005800e00140b5400d80f6000e003800302d5001e003800c8023001c00680130006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13399 : (runProg 5 (evenMask 217) (s13399,get4 s13399 0) p13399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h66 h67 h75 h82 h89 h105 h114 h115 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u119 (R u117 (R u113 Z2708 113) 117) 119)
  have u125 := (R u119 (R u117 (R u113 Z2718 113) 117) 119)
  have u101 := (R u119 (R u117 (R u113 Z2719 113) 117) 119)
  have u85 := (R u119 (R u117 (R u113 Z2720 113) 117) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s13399 := ⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1820,Z3380,(R (R Z7107 u85 85) u89 89)⟩,⟨Z471,(R Z2183 u105 105),Z3668,(R (R Z7443 u89 89) u125 125)⟩,⟨Z991,(R u48 Z2410 48),Z5209,(R (R (R Z7811 u101 101) u118 118) u125 125)⟩,⟨(R u96 Z1445 96),(R u49 Z2908 49),(R Z6770 u75 75),(R u96 Z1445 96)⟩⟩,⟨⟨(R u67 Z176 67),(R (R (R Z1897 u5 5) u33 33) u53 53),Z3460,(R Z7158 u118 118)⟩,⟨(R Z612 u75 75),(R u48 Z2253 48),Z3765,(R (R Z7667 u85 85) u105 105)⟩,⟨Z1100,(R u48 Z2466 48),Z5437,Z1100⟩,⟨(R u32 Z1520 32),Z3032,(R Z6836 u89 89),(R u32 Z1520 32)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R u48 Z2032 48),Z3521,(R (R Z7306 u75 75) u125 125)⟩,⟨(R (R Z669 u69 69) u73 73),Z2295,Z3858,(R (R (R Z7711 u89 89) u101 101) u125 125)⟩,⟨(R u32 Z1218 32),Z2628,Z5957,(R u32 Z1218 32)⟩,⟨(R u96 Z1601 96),Z3121,(R Z6910 u105 105),(R u96 Z1601 96)⟩⟩,⟨⟨Z380,(R u112 Z2071 112),Z3619,(R (R Z7351 u75 75) u89 89)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2375 112),Z3886,(R Z7776 u105 105)⟩,⟨Z1325,(R u119 (R u117 Z2815 117) 119),(R (R Z6503 u89 89) u101 101),Z1325⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R u48 (R u32 Z3284 32) 48),(R Z6986 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1840,Z3397,(R Z7122 u89 89)⟩,⟨(R (R Z507 u66 66) u73 73),Z2189,Z3710,(R (R Z7516 u82 82) u89 89)⟩,⟨Z1003,(R u112 Z2430 112),Z5236,(R (R Z7824 u105 105) u118 118)⟩,⟨(R u96 Z1457 96),Z2946,(R Z6782 u89 89),(R u96 Z1457 96)⟩⟩,⟨⟨Z187,Z1931,Z3465,(R (R Z7177 u75 75) u89 89)⟩,⟨Z618,(R u48 Z2260 48),Z3774,(R (R Z7673 u85 85) u118 118)⟩,⟨Z1114,(R u112 Z2474 112),Z5442,Z1114⟩,⟨(R u96 Z1546 96),Z3052,(R Z6855 u125 125),(R u96 Z1546 96)⟩⟩,⟨⟨Z334,(R u48 Z2041 48),Z3536,(R (R Z7325 u75 75) u105 105)⟩,⟨Z697,Z2315,Z3862,(R (R Z7716 u89 89) u105 105)⟩,⟨(R u96 Z1235 96),Z2647,Z6063,(R u96 Z1235 96)⟩,⟨(R u32 Z1636 32),Z3163,(R (R Z6927 u75 75) u118 118),(R u32 Z1636 32)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R u9 Z2093 9),Z3639,(R (R Z7365 u75 75) u118 118)⟩,⟨(R (R Z905 u17 17) u50 50),(R u112 Z2386 112),Z4807,(R (R Z7781 u105 105) u125 125)⟩,⟨Z1374,(R u119 (R u117 Z2828 117) 119),(R (R Z6508 u89 89) u105 105),Z1374⟩,⟨(R (R Z1759 u97 97) u114 114),(R u112 (R u96 Z3310 96) 112),(R Z7008 u125 125),(R (R Z1759 u97 97) u114 114)⟩⟩⟩,⟨⟨⟨Z159,Z1856,Z3437,Z7142⟩,⟨Z518,Z2206,Z3756,(R (R (R Z7635 u85 85) u89 89) u101 101)⟩,⟨(R Z1038 u82 82),(R u112 Z2434 112),Z5418,(R (R Z7832 u105 105) u125 125)⟩,⟨Z1481,(R (R Z2994 u114 114) u121 121),(R (R Z6822 u85 85) u105 105),Z1481⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z1973 u101 101) u118 118),Z3491,(R Z7242 u89 89)⟩,⟨Z628,(R u112 Z2274 112),Z3816,(R (R Z7698 u89 89) u105 105)⟩,⟨Z1151,(R u112 Z2487 112),Z5467,Z1151⟩,⟨(R u96 Z1558 96),Z3080,(R (R Z6864 u105 105) u118 118),(R u96 Z1558 96)⟩⟩,⟨⟨Z353,(R u48 Z2048 48),Z3589,(R (R Z7337 u75 75) u85 85)⟩,⟨Z748,(R (R Z2343 u101 101) u105 105),Z3869,(R (R Z7722 u89 89) u125 125)⟩,⟨(R u9 Z1257 9),Z2672,(R (R Z6249 u75 75) u89 89),(R u9 Z1257 9)⟩,⟨(R u96 Z1643 96),Z3211,(R (R Z6952 u82 82) u105 105),(R u96 Z1643 96)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z2144,Z3653,(R (R (R Z7372 u75 75) u101 101) u118 118)⟩,⟨(R (R Z909 u2 2) u50 50),(R u48 Z2402 48),Z4953,(R (R Z7790 u118 118) u125 125)⟩,⟨(R u32 Z1418 32),(R Z2864 u55 55),(R Z6724 u105 105),(R u32 Z1418 32)⟩,⟨Z1765,Z3333,(R Z7042 u89 89),Z1765⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z1869,Z3454,(R (R Z7151 u101 101) u125 125)⟩,⟨Z565,(R u48 Z2243 48),Z3761,(R (R Z7652 u85 85) u101 101)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u48 Z2456 48),Z5433,(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1486,Z3005,(R (R Z6831 u89 89) u101 101),Z1486⟩⟩,⟨⟨(R Z299 u66 66),Z1977,Z3500,(R Z7282 u125 125)⟩,⟨(R u9 Z637 9),(R u112 Z2281 112),Z3830,(R (R Z7704 u89 89) u125 125)⟩,⟨(R Z1195 u85 85),(R u49 Z2579 49),Z5483,(R Z1195 u85 85)⟩,⟨(R u32 Z1574 32),Z3101,(R Z6882 u125 125),(R u32 Z1574 32)⟩⟩,⟨⟨Z366,(R u112 Z2064 112),Z3615,(R (R (R Z7346 u75 75) u89 89) u105 105)⟩,⟨(R Z775 u75 75),(R u48 Z2350 48),Z3881,(R Z7770 u101 101)⟩,⟨Z1307,(R (R Z2755 u50 50) u53 53),(R (R Z6266 u75 75) u105 105),Z1307⟩,⟨(R u96 Z1649 96),(R Z3260 u125 125),(R Z6976 u85 85),(R u96 Z1649 96)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z2177,Z3660,(R (R Z7383 u75 75) u118 118)⟩,⟨(R (R Z962 u3 3) u17 17),(R u48 Z2406 48),Z5089,(R (R (R Z7802 u101 101) u105 105) u125 125)⟩,⟨(R u32 Z1430 32),(R u49 Z2901 49),Z6745,(R u32 Z1430 32)⟩,⟨(R (R Z1791 u3 3) u33 33),Z3351,(R (R Z7063 u75 75) u118 118),(R (R Z1791 u3 3) u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1821,Z3384,(R Z7119 u89 89)⟩,⟨Z472,(R Z2184 u105 105),Z3670,(R (R Z7473 u105 105) u125 125)⟩,⟨Z992,(R u48 Z2411 48),Z5211,(R (R Z7818 u105 105) u118 118)⟩,⟨(R u96 Z1446 96),(R u49 Z2910 49),(R (R Z6772 u75 75) u105 105),(R u96 Z1446 96)⟩⟩,⟨⟨Z184,Z1924,Z3462,(R Z7162 u125 125)⟩,⟨(R Z614 u75 75),(R u48 Z2254 48),Z3767,(R (R (R Z7668 u85 85) u105 105) u118 118)⟩,⟨Z1101,(R u48 Z2471 48),Z5438,Z1101⟩,⟨(R u32 Z1522 32),Z3035,(R Z6837 u89 89),(R u32 Z1522 32)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u48 Z2035 48),Z3522,(R (R (R Z7309 u75 75) u82 82) u89 89)⟩,⟨Z692,Z2306,Z3859,(R (R Z7712 u89 89) u105 105)⟩,⟨(R u32 Z1219 32),Z2634,Z6035,(R u32 Z1219 32)⟩,⟨(R u96 Z1603 96),(R Z3126 u53 53),(R Z6916 u125 125),(R u96 Z1603 96)⟩⟩,⟨⟨Z403,(R u112 Z2073 112),Z3620,(R (R (R Z7352 u75 75) u89 89) u125 125)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2376 112),Z4800,(R (R Z7777 u105 105) u118 118)⟩,⟨Z1330,(R u119 (R u117 Z2816 117) 119),(R (R Z6505 u89 89) u105 105),Z1330⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R u112 (R u96 Z3300 96) 112),(R (R Z6987 u89 89) u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1843,Z3433,(R Z7125 u89 89)⟩,⟨(R Z508 u73 73),Z2192,Z3719,(R (R (R Z7547 u82 82) u105 105) u118 118)⟩,⟨Z1005,(R u112 Z2431 112),Z5242,(R (R Z7825 u105 105) u118 118)⟩,⟨(R u96 Z1458 96),(R Z2971 u50 50),(R Z6786 u105 105),(R u96 Z1458 96)⟩⟩,⟨⟨Z247,Z1934,Z3467,(R (R Z7181 u75 75) u105 105)⟩,⟨Z621,(R u48 Z2261 48),Z3793,(R (R Z7679 u85 85) u118 118)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R u112 Z2477 112),Z5454,(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u96 Z1547 96),Z3073,(R (R Z6856 u101 101) u105 105),(R u96 Z1547 96)⟩⟩,⟨⟨Z335,(R u48 Z2044 48),Z3563,(R (R (R Z7332 u75 75) u85 85) u89 89)⟩,⟨Z702,Z2318,Z3863,(R (R (R Z7717 u89 89) u105 105) u125 125)⟩,⟨(R u96 Z1244 96),Z2648,Z6175,(R u96 Z1244 96)⟩,⟨(R u32 Z1638 32),Z3203,(R Z6935 u89 89),(R u32 Z1638 32)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R u9 Z2096 9),Z3641,(R Z7367 u75 75)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u112 Z2388 112),Z4808,(R Z7782 u118 118)⟩,⟨Z1375,(R u119 Z2833 119),Z6713,Z1375⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3320,(R (R Z7011 u101 101) u118 118),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨Z160,Z1858,Z3439,(R Z7144 u125 125)⟩,⟨Z519,Z2209,Z3758,(R (R (R Z7636 u85 85) u89 89) u105 105)⟩,⟨(R Z1039 u82 82),(R u112 Z2435 112),Z5423,(R (R Z7836 u118 118) u125 125)⟩,⟨Z1483,(R Z2995 u121 121),(R Z6823 u85 85),Z1483⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z1974 u101 101) u118 118),Z3495,Z7255⟩,⟨(R u9 Z630 9),(R u112 Z2275 112),Z3823,(R Z7699 u89 89)⟩,⟨Z1159,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u53 53),Z5468,Z1159⟩,⟨(R u96 Z1560 96),Z3086,(R Z6866 u105 105),(R u96 Z1560 96)⟩⟩,⟨⟨Z354,(R u48 Z2050 48),Z3596,(R (R Z7343 u75 75) u89 89)⟩,⟨Z765,(R (R Z2345 u101 101) u125 125),Z3870,(R (R (R Z7726 u89 89) u118 118) u125 125)⟩,⟨(R u9 Z1264 9),Z2673,(R (R Z6250 u75 75) u89 89),(R u9 Z1264 9)⟩,⟨(R u96 Z1644 96),Z3234,(R (R Z6971 u85 85) u89 89),(R u96 Z1644 96)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z2158,Z3654,(R (R (R Z7378 u75 75) u105 105) u118 118)⟩,⟨Z936,(R u48 Z2403 48),Z4959,(R Z7796 u125 125)⟩,⟨(R u32 Z1419 32),(R Z2865 u55 55),(R Z6737 u89 89),(R u32 Z1419 32)⟩,⟨Z1770,Z3335,(R (R Z7057 u75 75) u89 89),Z1770⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1873,Z3455,(R (R Z7153 u105 105) u118 118)⟩,⟨Z588,(R u48 Z2247 48),Z3762,(R (R Z7653 u85 85) u105 105)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u48 Z2457 48),Z5434,(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1489,Z3006,(R (R Z6832 u89 89) u105 105),Z1489⟩⟩,⟨⟨Z300,Z1978,Z3506,(R (R Z7296 u75 75) u89 89)⟩,⟨(R (R Z665 u69 69) u73 73),(R u112 Z2285 112),Z3831,(R (R (R Z7705 u89 89) u101 101) u105 105)⟩,⟨(R u32 Z1206 32),(R u49 Z2589 49),Z5499,(R u32 Z1206 32)⟩,⟨(R u32 Z1575 32),Z3103,(R Z6890 u89 89),(R u32 Z1575 32)⟩⟩,⟨⟨Z377,(R u112 Z2065 112),Z3616,(R (R Z7347 u75 75) u89 89)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2352 48),Z3882,(R Z7773 u101 101)⟩,⟨Z1315,(R (R Z2756 u50 50) u53 53),(R (R Z6268 u75 75) u105 105),Z1315⟩,⟨(R u96 Z1652 96),(R u48 (R u32 Z3274 32) 48),(R Z6979 u85 85),(R u96 Z1652 96)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z2179,Z3661,(R (R Z7387 u75 75) u125 125)⟩,⟨Z967,(R u48 Z2407 48),Z5116,(R (R Z7803 u101 101) u118 118)⟩,⟨(R u32 Z1431 32),(R u49 Z2902 49),(R Z6747 u125 125),(R u32 Z1431 32)⟩,⟨(R (R Z1812 u97 97) u115 115),Z3352,(R (R Z7067 u75 75) u125 125),(R (R Z1812 u97 97) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1822,Z3388,(R (R Z7120 u89 89) u101 101)⟩,⟨Z478,(R Z2185 u105 105),Z3675,(R (R Z7490 u82 82) u89 89)⟩,⟨Z993,(R u112 Z2428 112),Z5214,(R Z7820 u105 105)⟩,⟨(R u96 Z1451 96),(R u49 Z2911 49),(R (R Z6774 u75 75) u118 118),(R u96 Z1451 96)⟩⟩,⟨⟨Z185,Z1927,Z3463,(R (R Z7166 u118 118) u125 125)⟩,⟨(R Z616 u75 75),(R u48 Z2255 48),Z3769,(R (R Z7670 u85 85) u105 105)⟩,⟨Z1102,(R u112 Z2472 112),Z5439,Z1102⟩,⟨(R u32 Z1523 32),Z3044,(R (R Z6838 u89 89) u125 125),(R u32 Z1523 32)⟩⟩,⟨⟨(R u67 Z331 67),(R u48 Z2038 48),Z3524,(R (R (R Z7313 u75 75) u82 82) u105 105)⟩,⟨Z694,Z2307,Z3860,(R (R (R Z7713 u89 89) u105 105) u118 118)⟩,⟨(R u32 Z1221 32),Z2645,(R Z6057 u89 89),(R u32 Z1221 32)⟩,⟨(R u96 Z1604 96),(R Z3130 u53 53),(R (R Z6921 u75 75) u89 89),(R u96 Z1604 96)⟩⟩,⟨⟨Z404,(R u112 Z2074 112),Z3632,(R (R Z7355 u75 75) u105 105)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2377 112),Z4802,(R Z7779 u105 105)⟩,⟨Z1349,(R u119 Z2822 119),(R (R Z6506 u89 89) u105 105),Z1349⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R u112 (R u96 Z3306 96) 112),(R Z6989 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨Z141,Z1844,Z3434,(R (R Z7127 u89 89) u125 125)⟩,⟨(R (R Z509 u66 66) u73 73),Z2203,Z3733,(R (R Z7581 u89 89) u105 105)⟩,⟨(R Z1036 u82 82),(R u112 Z2432 112),Z5314,(R (R (R Z7826 u105 105) u118 118) u125 125)⟩,⟨Z1466,Z2984,(R (R Z6799 u82 82) u105 105),Z1466⟩⟩,⟨⟨Z262,Z1946,Z3488,(R (R Z7240 u89 89) u101 101)⟩,⟨Z622,(R u112 Z2269 112),Z3810,(R (R Z7690 u89 89) u105 105)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R u112 Z2478 112),Z5459,(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u96 Z1549 96),Z3077,(R (R Z6858 u101 101) u118 118),(R u96 Z1549 96)⟩⟩,⟨⟨Z336,(R u48 Z2045 48),Z3564,(R (R Z7334 u75 75) u85 85)⟩,⟨Z724,Z2319,Z3866,(R (R Z7718 u89 89) u118 118)⟩,⟨(R u96 Z1247 96),(R Z2651 u50 50),(R Z6189 u89 89),(R u96 Z1247 96)⟩,⟨(R u32 Z1640 32),(R (R Z3205 u118 118) u125 125),(R Z6945 u125 125),(R u32 Z1640 32)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R Z2104 u33 33),Z3644,(R (R Z7369 u75 75) u125 125)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 Z2389 112),Z4809,Z7784⟩,⟨(R (R Z1407 u75 75) u89 89),(R u119 (R Z2838 u115 115) 119),(R Z6715 u75 75),(R (R Z1407 u75 75) u89 89)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z3326,(R (R Z7017 u105 105) u118 118),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨Z161,Z1860,Z3451,(R (R Z7147 u101 101) u118 118)⟩,⟨Z522,Z2214,Z3759,(R (R (R Z7638 u85 85) u89 89) u118 118)⟩,⟨Z1040,(R u112 Z2436 112),Z5431,(R (R Z7847 u118 118) u125 125)⟩,⟨Z1484,(R (R Z2996 u114 114) u121 121),(R Z6829 u89 89),Z1484⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z1975 u101 101) u118 118),Z3496,(R (R Z7273 u105 105) u118 118)⟩,⟨(R u9 Z631 9),(R u112 Z2279 112),Z3826,(R (R Z7700 u89 89) u118 118)⟩,⟨Z1160,(R u49 Z2577 49),Z5469,Z1160⟩,⟨(R u96 Z1561 96),Z3087,(R (R Z6868 u105 105) u125 125),(R u96 Z1561 96)⟩⟩,⟨⟨Z356,(R u112 Z2058 112),Z3613,(R (R Z7344 u75 75) u89 89)⟩,⟨(R Z773 u75 75),Z2348,Z3875,(R (R Z7731 u89 89) u125 125)⟩,⟨(R u9 Z1270 9),(R (R Z2675 u114 114) u115 115),(R (R Z6252 u75 75) u89 89),(R u9 Z1270 9)⟩,⟨(R u96 Z1645 96),(R Z3235 u55 55),(R (R Z6974 u85 85) u101 101),(R u96 Z1645 96)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z2162,Z3656,(R (R Z7380 u75 75) u105 105)⟩,⟨(R (R Z959 u3 3) u17 17),(R u48 Z2404 48),Z5058,(R (R Z7797 u101 101) u105 105)⟩,⟨(R u32 Z1420 32),(R Z2892 u118 118),(R Z6741 u105 105),(R u32 Z1420 32)⟩,⟨(R (R Z1788 u3 3) u33 33),Z3337,(R Z7059 u75 75),(R (R Z1788 u3 3) u33 33)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R (R (R Z1894 u5 5) u33 33) u53 53),Z3456,(R Z7155 u105 105)⟩,⟨Z590,(R u48 Z2248 48),Z3763,(R Z7654 u85 85)⟩,⟨Z1095,(R u48 Z2459 48),Z5435,Z1095⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z3018,(R Z6833 u89 89),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩⟩,⟨⟨Z308,Z1990,Z3517,(R (R Z7300 u75 75) u105 105)⟩,⟨(R (R Z666 u69 69) u73 73),(R u112 Z2286 112),Z3842,(R (R Z7706 u89 89) u101 101)⟩,⟨(R u32 Z1209 32),(R u49 Z2590 49),Z5503,(R u32 Z1209 32)⟩,⟨(R u32 Z1576 32),Z3104,(R Z6896 u118 118),(R u32 Z1576 32)⟩⟩,⟨⟨Z378,(R u112 Z2067 112),Z3617,(R (R (R Z7348 u75 75) u89 89) u118 118)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2361 48),Z3883,(R Z7774 u101 101)⟩,⟨Z1316,(R (R Z2757 u50 50) u53 53),Z6315,Z1316⟩,⟨Z1712,(R u48 (R u32 Z3280 32) 48),(R (R Z6984 u89 89) u101 101),Z1712⟩⟩,⟨⟨Z459,Z2180,Z3663,(R (R Z7436 u89 89) u101 101)⟩,⟨Z989,(R u48 Z2408 48),Z5122,(R (R Z7809 u101 101) u118 118)⟩,⟨(R u32 Z1432 32),(R u49 Z2904 49),(R Z6757 u105 105),(R u32 Z1432 32)⟩,⟨Z1818,Z3357,(R Z7071 u89 89),Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1828,Z3395,(R (R Z7121 u89 89) u105 105)⟩,⟨(R (R Z506 u66 66) u73 73),Z2188,Z3704,(R (R (R Z7515 u82 82) u89 89) u105 105)⟩,⟨Z999,(R u112 Z2429 112),Z5217,(R (R Z7822 u105 105) u125 125)⟩,⟨(R u96 Z1456 96),(R u49 Z2913 49),(R (R Z6778 u75 75) u125 125),(R u96 Z1456 96)⟩⟩,⟨⟨Z186,Z1930,Z3464,(R Z7173 u75 75)⟩,⟨Z617,(R u48 Z2259 48),Z3773,(R (R (R Z7672 u85 85) u105 105) u125 125)⟩,⟨Z1105,(R u112 Z2473 112),Z5440,Z1105⟩,⟨(R u32 Z1531 32),(R (R Z3046 u115 115) u121 121),Z6853,(R u32 Z1531 32)⟩⟩,⟨⟨(R u67 Z333 67),(R u48 Z2039 48),Z3525,(R (R Z7321 u75 75) u89 89)⟩,⟨Z695,Z2312,Z3861,(R (R Z7715 u89 89) u105 105)⟩,⟨(R u96 Z1232 96),Z2646,(R Z6059 u89 89),(R u96 Z1232 96)⟩,⟨(R u96 Z1605 96),Z3158,(R Z6923 u75 75),(R u96 Z1605 96)⟩⟩,⟨⟨Z405,(R u112 Z2076 112),Z3635,(R (R Z7363 u75 75) u105 105)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2385 112),Z4803,(R Z7780 u105 105)⟩,⟨(R (R Z1355 u82 82) u89 89),(R u119 (R u117 Z2827 117) 119),(R (R Z6507 u89 89) u105 105),(R (R Z1355 u82 82) u89 89)⟩,⟨Z1749,(R u112 (R u96 Z3309 96) 112),(R (R Z6991 u89 89) u125 125),Z1749⟩⟩⟩,⟨⟨⟨Z158,Z1847,Z3436,(R Z7140 u118 118)⟩,⟨(R (R Z510 u66 66) u73 73),Z2205,Z3735,(R Z7582 u89 89)⟩,⟨(R Z1037 u82 82),(R u112 Z2433 112),Z5320,(R (R Z7831 u105 105) u125 125)⟩,⟨Z1475,(R (R Z2993 u114 114) u121 121),(R Z6811 u105 105),Z1475⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z1971 u101 101) u118 118),Z3489,(R (R Z7241 u89 89) u105 105)⟩,⟨(R u9 Z624 9),(R u112 Z2273 112),Z3813,(R (R Z7697 u89 89) u101 101)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R u112 Z2481 112),Z5460,(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u96 Z1556 96),Z3078,(R Z6863 u105 105),(R u96 Z1556 96)⟩⟩,⟨⟨Z346,(R u48 Z2047 48),Z3566,(R (R (R Z7336 u75 75) u85 85) u105 105)⟩,⟨Z747,(R (R (R Z2342 u101 101) u105 105) u125 125),Z3868,(R Z7720 u89 89)⟩,⟨Z1255,(R Z2652 u50 50),(R Z6191 u89 89),Z1255⟩,⟨(R u32 Z1642 32),(R (R Z3208 u118 118) u125 125),(R (R Z6951 u82 82) u101 101),(R u32 Z1642 32)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z2136,Z3649,(R (R (R Z7370 u75 75) u101 101) u105 105)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2401,Z4810,(R Z7786 u125 125)⟩,⟨(R (R Z1409 u75 75) u89 89),Z2840,(R Z6719 u85 85),(R (R Z1409 u75 75) u89 89)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3328,(R Z7022 u118 118),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z1866,Z3452,(R Z7149 u101 101)⟩,⟨Z531,Z2242,Z3760,(R (R (R Z7642 u85 85) u89 89) u125 125)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u112 Z2437 112),Z5432,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1485,Z2999,(R Z6830 u89 89),Z1485⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1976 u118 118),Z3498,(R (R Z7277 u105 105) u125 125)⟩,⟨Z634,(R u112 Z2280 112),Z3829,(R Z7703 u89 89)⟩,⟨(R Z1173 u55 55),(R u49 Z2578 49),Z5470,(R Z1173 u55 55)⟩,⟨(R u32 Z1573 32),Z3092,(R Z6873 u125 125),(R u32 Z1573 32)⟩⟩,⟨⟨Z365,(R u112 Z2061 112),Z3614,(R (R (R Z7345 u75 75) u89 89) u101 101)⟩,⟨Z774,(R u48 Z2349 48),Z3880,(R (R Z7732 u89 89) u125 125)⟩,⟨(R u9 Z1273 9),(R (R Z2677 u114 114) u115 115),(R (R Z6265 u75 75) u105 105),(R u9 Z1273 9)⟩,⟨(R u96 Z1648 96),(R Z3236 u55 55),(R (R Z6975 u85 85) u105 105),(R u96 Z1648 96)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z2176,Z3658,(R (R (R Z7382 u75 75) u105 105) u125 125)⟩,⟨(R (R Z960 u3 3) u17 17),(R u48 Z2405 48),Z5060,(R (R (R Z7798 u101 101) u105 105) u118 118)⟩,⟨(R u32 Z1425 32),(R u49 Z2898 49),Z6742,(R u32 Z1425 32)⟩,⟨(R (R Z1789 u3 3) u33 33),Z3339,(R (R Z7061 u75 75) u105 105),(R (R Z1789 u3 3) u33 33)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3458,(R (R Z7157 u105 105) u125 125)⟩,⟨Z591,(R u48 Z2249 48),Z3764,(R (R Z7659 u85 85) u125 125)⟩,⟨Z1096,(R u48 Z2461 48),Z5436,Z1096⟩,⟨Z1519,Z3031,(R (R Z6834 u89 89) u118 118),Z1519⟩⟩,⟨⟨Z309,Z2030,Z3519,(R Z7301 u75 75)⟩,⟨(R Z667 u73 73),(R u112 Z2287 112),Z3854,(R (R (R Z7707 u89 89) u101 101) u118 118)⟩,⟨(R u32 Z1210 32),(R u49 Z2591 49),Z5603,(R u32 Z1210 32)⟩,⟨(R u32 Z1581 32),Z3115,(R Z6906 u89 89),(R u32 Z1581 32)⟩⟩,⟨⟨Z379,(R u112 Z2070 112),Z3618,(R (R Z7350 u75 75) u89 89)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2363 48),Z3885,(R (R Z7775 u101 101) u125 125)⟩,⟨Z1322,(R (R Z2759 u50 50) u53 53),(R Z6319 u101 101),Z1322⟩,⟨Z1723,(R u48 (R u32 Z3283 32) 48),(R (R Z6985 u89 89) u105 105),Z1723⟩⟩,⟨⟨(R u9 Z465 9),Z2182,Z3665,(R (R Z7437 u89 89) u105 105)⟩,⟨Z990,(R u48 Z2409 48),Z5208,(R (R Z7810 u101 101) u118 118)⟩,⟨(R u96 Z1444 96),(R u49 Z2907 49),(R (R Z6768 u75 75) u89 89),(R u96 Z1444 96)⟩,⟨Z1819,Z3378,(R Z7081 u125 125),Z1819⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13399 ok13399)
