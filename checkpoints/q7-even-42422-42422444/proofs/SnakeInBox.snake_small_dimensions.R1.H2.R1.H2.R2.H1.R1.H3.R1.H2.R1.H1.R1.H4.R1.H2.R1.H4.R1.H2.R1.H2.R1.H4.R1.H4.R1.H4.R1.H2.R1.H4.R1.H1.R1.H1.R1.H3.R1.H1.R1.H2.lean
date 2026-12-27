import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s25995 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 8043492070646436053020) (lf 1155209) (lf 1155209)) (node (lf 16174686353) (lf 88520752709654) (lf 16174686353) (lf 16174686353)) (node (lf 134704470319301) (lf 8781596011980690964492) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827377979451) (lf 891803990382428198) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 113260302041231) (lf 7822257243650597011486) (lf 113260302041231) (lf 113260302041231)) (node (lf 94905178124558541550600218) (lf 141303216980018) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584816600607743361050) (lf 909817289648668692) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3457297) (lf 137447141638186) (lf 3457297) (lf 3457297))) (node (node (lf 981886983952629915) (lf 9371864822732938641460) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1613893) (lf 6125057697579801018376) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 1098960780235522070) (lf 1827033) (lf 1827033)) (node (lf 3457357) (lf 1126035154961088620) (lf 3457357) (lf 3457357))) (node (node (lf 1384489) (lf 9372063014101892137072) (lf 1384489) (lf 1384489)) (node (lf 61028197523471) (lf 9002686724887965515788) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161132323242032) (lf 1107970178648211482) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 9371630615761105649680))) (node (node (node (lf 11342585993) (lf 7379517370382741323804) (lf 11342585993) (lf 11342585993)) (node (lf 134153036562613) (lf 1157540563290570778) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441748119) (lf 675618016679084046) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372076526007534436538) (lf 9076680881059448520742) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 7674638256168252850316) (lf 9371927861033094037534) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 141300532609094) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675210) (lf 108856349179924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 1098987168514752562) (lf 3391773) (lf 3391773))) (node (node (lf 990895282853224602) (lf 9372026953419035902006) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 13826064583) (lf 1071931485487185928) (lf 13826064583) (lf 13826064583)) (node (lf 958573) (lf 9003083047152732979222) (lf 958573) (lf 958573)) (lf 3318163)) (node (node (lf 3154485291) (lf 891801246032773128) (lf 3154485291) (lf 3154485291)) (node (lf 131405532684431) (lf 7305649320498383061004) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867061) (lf 909817289648717860) (lf 68727597867061) (lf 68727597867061)) (lf 9371765723749927010320))) (node (node (node (lf 614415) (lf 9371900838335818137628) (lf 614415) (lf 614415)) (node (lf 135802505322647) (lf 1157560355171254308) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 747675610717143054) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975227999) (lf 115454224252970) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1252047977422454807) (lf 8855274919476792344620) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341871) (lf 1157562557281550418) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 693636808805924886) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 9224263857341322543172) (lf 3244331) (lf 3244331))) (node (node (lf 122606218043535) (lf 9371909862027747311674) (lf 122606218043535) (lf 122606218043535)) (node (lf 14564270217) (lf 9076897037348888281096) (lf 14564270217) (lf 14564270217)) (node (lf 16040943819) (lf 7231871359099246788634) (lf 16040943819) (lf 16040943819)) (lf 3506545)) (node (node (lf 846773498580074636) (lf 88520081686540) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948559) (lf 76969169731596) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511255) (lf 7453367401470543560740) (lf 69827109511255) (lf 69827109511255)) (lf 7379409281792660979736))) (node (node (node (lf 112711552966797) (lf 8043555122140730982430) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639145) (lf 107762944606250) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 9224254820455253835790) (lf 16711885013) (lf 16711885013)) (node (lf 2105593) (lf 1098987168514752554) (lf 2105593) (lf 2105593))) (node (node (lf 84628054252200188107194376) (lf 9150404811357684154414) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 5534653800828964536328) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 9002758787979561713686) (lf 14967070927) (lf 14967070927)) (node (lf 3440961) (lf 1071965570348187718) (lf 3440961) (lf 3440961))) (node (node (lf 1315079681447624741) (lf 9150548944137946316878) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 42336231399437) (lf 9224011624975863758860) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648386740367253550) (lf 945840589646479386) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3244411)) (node (node (lf 8781505959783715618958) (lf 1157536164438687758) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119861130461395) (lf 7453367388276404027404) (lf 119861130461395) (lf 119861130461395)) (node (lf 1117028513516011702) (lf 9076707901557701165092) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 8043681219631762702360)))) (node (node (node (node (lf 1613965) (lf 9371657643955939688476) (lf 1613965) (lf 1613965)) (node (lf 168229171806259) (lf 141297311383574) (lf 168229171806259) (lf 168229171806259)) (node (lf 1098999269854716114) (lf 1098955282677858316) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1702429936701104186) (lf 1098969576328478758) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1187857) (lf 9150422816960100646942) (lf 1187857) (lf 1187857)) (node (lf 137451705696443) (lf 891820489163980868) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003542139083) (lf 1107975676205760532) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293461) (lf 1108019656671526954) (lf 3293461) (lf 3293461))) (node (node (lf 15944730714125) (lf 8043618185729653817398) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 7453223270889304653832) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 8781532967083465801750) (lf 1810649) (lf 1810649)) (lf 3195219)) (node (node (lf 10920724719606218145800) (lf 10805583892) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912858300559) (lf 6125012663782550487052) (lf 114912858300559) (lf 114912858300559)) (node (lf 16174948529) (lf 747687700915863588) (lf 16174948529) (lf 16174948529)) (lf 8043483056850111528976))) (node (node (node (lf 13490266249) (lf 7896044218846057807900) (lf 13490266249) (lf 13490266249)) (node (lf 1499191) (lf 90170758348836) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 693632415188598798) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732019261) (lf 9076689888258703278118) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 46731190542357) (lf 7379517376979811090472) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107357) (lf 945866983227408458) (lf 12685107357) (lf 12685107357)) (node (lf 9224362949183415074970) (lf 107759387836436) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440927) (lf 1107996566926999602) (lf 3440927) (lf 3440927))) (node (node (lf 17044242358287) (lf 7822320309438543102010) (lf 17044242358287) (lf 17044242358287)) (node (lf 40136939708425) (lf 909801896485994504) (lf 40136939708425) (lf 40136939708425)) (node (lf 958501) (lf 738675004639838234) (lf 958501) (lf 958501)) (lf 3473761)) (node (node (lf 1417261) (lf 725157614727577612) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 8781388846397831544844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664576213) (lf 1098968476816850980) (lf 139104664576213) (lf 139104664576213)) (lf 7822320286348798918672))) (node (node (node (lf 1155085) (lf 9150566931048665137180) (lf 1155085) (lf 1155085)) (node (lf 1107989974287310998) (lf 141298384584742) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901719) (lf 909805195020812302) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889967) (lf 135247849472042) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 118209782161559) (lf 9371864818334892130348) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325087) (lf 141303753916524) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 7305649325995941199894) (lf 14832738461) (lf 14832738461)) (node (lf 3195187) (lf 9002920942854914785348) (lf 3195187) (lf 3195187))) (node (node (lf 8191210140627843072142) (lf 9371927876426256826426) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1486237360290627659) (lf 6051171644292049518604) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7584194637) (lf 9002758790178584969242) (lf 7584194637) (lf 7584194637)) (lf 3277175)) (node (node (lf 61026049810447) (lf 909815644810723340) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432081) (lf 945832893065019404) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537923154006) (lf 9002893903664964468772) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 6641602569237720039448))) (node (node (node (lf 3154255887) (lf 7822203200455068467230) (lf 3154255887) (lf 3154255887)) (node (lf 12416622745) (lf 141300800765994) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 945833994321805326) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 1071967769371164714) (lf 3350935) (lf 3350935))) (node (node (lf 972878685320454294) (lf 9297996778346138517550) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105535) (lf 630578717978099720) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 909809593067323414) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 1098989367538319434) (lf 3547567) (lf 3547567))) (node (node (lf 12148121765) (lf 9372026966613175435342) (lf 12148121765) (lf 12148121765)) (node (lf 100344827939109294114897932) (lf 945832893064839180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192090799) (lf 7453367395972985421850) (lf 132507192090799) (lf 132507192090799)) (lf 3416479)) (node (node (lf 3288702993) (lf 90170758299668) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 9002893890470824935436) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950812216) (lf 9002956954059747770404) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9372080980121890029592)))) (node (node (node (node (lf 22541666230281) (lf 8043555121041219354652) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 738678859909857306) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 9224470992137856385036) (lf 1761367) (lf 1761367)) (node (lf 139105067163867) (lf 891803990382493734) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 82209907356971112272592904) (lf 8043681222930297585694) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 137451705688218) (lf 141300398391364) (lf 137451705688218) (lf 137451705688218)) (node (lf 138003676356819) (lf 108856349114388) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293463) (lf 909834881834975282) (lf 3293463) (lf 3293463))) (node (node (lf 51129237069837) (lf 9371864823832450269238) (lf 51129237069837) (lf 51129237069837)) (node (lf 116561924391109) (lf 9076536749378697986056) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 9002902903167637831702) (lf 1777873) (lf 1777873)) (lf 3342675)) (node (node (lf 11342766245) (lf 725157614459142152) (lf 11342766245) (lf 11342766245)) (node (lf 122609439695047) (lf 7305604284502109274124) (lf 122609439695047) (lf 122609439695047)) (node (lf 16443662547) (lf 7453232293481722200100) (lf 16443662547) (lf 16443662547)) (lf 8043492064049366286352))) (node (node (node (lf 110512261243017) (lf 9297996768450533867548) (lf 110512261243017) (lf 110512261243017)) (node (lf 65424633159703) (lf 891802896977936420) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 7305649321597894688782) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792886373586534460) (lf 9002920926362240368678) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1243039680132481045) (lf 9372026945722454507560) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12684992669) (lf 1157559258209747018) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 1098987168514752532) (lf 6241869853) (lf 6241869853)) (node (lf 3211559) (lf 134148204101682) (lf 3211559) (lf 3211559))) (node (node (lf 52228882915343) (lf 9298077849736501100602) (lf 52228882915343) (lf 52228882915343)) (node (lf 13490512069) (lf 8781532959386884407304) (lf 13490512069) (lf 13490512069)) (node (lf 16174882985) (lf 7748371185964799000602) (lf 16174882985) (lf 16174882985)) (lf 3211631)) (node (node (lf 59926403964941) (lf 1157507577001721868) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465169) (lf 747674506776330252) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 891802890870865956) (lf 136905641074869) (lf 136905641074869)) (lf 9372026932528314974224))) (node (node (node (lf 24740957921293) (lf 9372062967922403770396) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655833) (lf 1157536166049300518) (lf 3825655833) (lf 3825655833)) (node (lf 8120901705) (lf 1125977980355821582) (lf 8120901705) (lf 8120901705)) (node (lf 9445881518900173848766) (lf 945863679390810154) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 117659959230615) (lf 9298140892434703007788) (lf 117659959230615) (lf 117659959230615)) (node (lf 12819226783) (lf 1157560360137310318) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 8781388851895389683734) (lf 8523604059) (lf 8523604059)) (node (lf 3326259) (lf 9002956971651933814852) (lf 3326259) (lf 3326259))) (node (node (lf 270361) (lf 9298276008120105762874) (lf 270361) (lf 270361)) (node (lf 129207314800843) (lf 7231763265011608305676) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389501005) (lf 882790193923702810) (lf 8389501005) (lf 8389501005)) (lf 3408249)) (node (node (lf 131403519221927) (lf 1098966829160628236) (lf 131403519221927) (lf 131403519221927)) (node (lf 8855378520966094717072) (lf 1107962482066276364) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204444672215) (lf 891802893421166628) (lf 140204444672215) (lf 140204444672215)) (lf 7822230218754297856024))) (node (node (node (lf 3154370575) (lf 8043591150937750011934) (lf 3154370575) (lf 3154370575)) (node (lf 16711622809) (lf 17247862826) (lf 16711622809) (lf 16711622809)) (node (lf 52232909905947) (lf 1125977980356362254) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 115455969345578) (lf 3514795) (lf 3514795))) (node (node (lf 2080612379) (lf 9298239972726016966702) (lf 2080612379) (lf 2080612379)) (node (lf 2105533) (lf 8781280757807751200776) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 1098960780235456534) (lf 17114587295) (lf 17114587295)) (node (lf 3211591) (lf 9224471026222716846154) (lf 3211591) (lf 3211591))) (node (node (lf 161631296618535) (lf 9298140915524447191126) (lf 161631296618535) (lf 161631296618535)) (node (lf 112713566560397) (lf 6051207673089068548108) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485263) (lf 9076680874462378754074) (lf 140203773485263) (lf 140203773485263)) (lf 3539325)) (node (node (lf 7583703057) (lf 108862456250388) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158293) (lf 891789699281633292) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 1098968476817391652) (lf 136905775554777) (lf 136905775554777)) (lf 6641539521041959993372)))) (node (node (node (node (lf 1188989885655154697) (lf 8043564128240474112028) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 134702591025317) (lf 882794047985975322) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 78072573493262) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372081034555501134010) (lf 7453367402570055188518) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 79724190736521) (lf 8043744273325080887326) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107771) (lf 1157559257807093828) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 130849266024468) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473689) (lf 1098986069003108402) (lf 3473689) (lf 3473689))) (node (node (lf 103914386186381) (lf 9371900852629469298742) (lf 103914386186381) (lf 103914386186381)) (node (lf 179226167279687) (lf 882780298319052808) (lf 179226167279687) (lf 179226167279687)) (node (lf 1712289) (lf 945838392368316438) (lf 1712289) (lf 1712289)) (lf 3424599)) (node (node (lf 11342766217) (lf 1157515273314795528) (lf 11342766217) (lf 11342766217)) (node (lf 122609439694991) (lf 6125057699778824273932) (lf 122609439694991) (lf 122609439694991)) (node (lf 1126035163149394130) (lf 9224119724561060380708) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 9371720687753653223440))) (node (node (node (lf 352269) (lf 8043681221830785957916) (lf 352269) (lf 352269)) (node (lf 135802102669479) (lf 141298250907684) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068439) (lf 9002749776382260445198) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089087) (lf 1125991174495895590) (lf 2089087) (lf 2089087))) (node (node (lf 47830836387863) (lf 7896026213243641315372) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341791) (lf 141301337915474) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 135247849947156) (lf 8389369885) (lf 8389369885)) (node (lf 3326247) (lf 7453376426261984362564) (lf 3326247) (lf 3326247))) (node (node (lf 87421577519247) (lf 9371873833230728282170) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027399365) (lf 945830695786921992) (lf 14027399365) (lf 14027399365)) (node (lf 16107765928) (lf 9076536759274302636058) (lf 16107765928) (lf 16107765928)) (lf 3408241)) (node (node (lf 103365905588388) (lf 1157515273583230988) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436416017) (lf 7453232280287582666764) (lf 5436416017) (lf 5436416017)) (node (lf 1117027414004367540) (lf 1071946878650040356) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 7379400274593406222360))) (node (node (node (lf 10537279629) (lf 7379454321087469649950) (lf 10537279629) (lf 10537279629)) (node (lf 3825541145) (lf 1157559255793827878) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 882783599538503694) (lf 14564384969) (lf 14564384969)) (node (lf 1056889) (lf 1107993268392067114) (lf 1056889) (lf 1056889))) (node (node (lf 13745439023113) (lf 9372080991117006307372) (lf 13745439023113) (lf 13745439023113)) (node (lf 516145) (lf 1157562559563251828) (lf 516145) (lf 516145)) (node (lf 8523604047) (lf 7231871356900223533078) (lf 8523604047) (lf 8523604047)) (node (lf 3506491) (lf 1126007667170312260) (lf 3506491) (lf 3506491))) (node (node (lf 1319065) (lf 9372081006510169096264) (lf 1319065) (lf 1319065)) (node (lf 128657491853515) (lf 639588120148426764) (lf 128657491853515) (lf 128657491853515)) (node (lf 69826572574799) (lf 1098962979258712090) (lf 69826572574799) (lf 69826572574799)) (lf 3506553)) (node (node (lf 855780697969049742) (lf 747686058359308302) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823505596499) (lf 945832893065084940) (lf 185823505596499) (lf 185823505596499)) (node (lf 135805995245751) (lf 7748542328248197529636) (lf 135805995245751) (lf 135805995245751)) (lf 8043618169236979400728))) (node (node (node (lf 113810124972175) (lf 9371765731446508404766) (lf 113810124972175) (lf 113810124972175)) (node (lf 32439015923739) (lf 141304022384682) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 747687700647411732) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 1126015363751493674) (lf 3211529) (lf 3211529))) (node (node (lf 6107160603) (lf 8043618184630142189620) (lf 6107160603) (lf 6107160603)) (node (lf 1450145) (lf 74769609424904) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 891795194289471510) (lf 1056857) (lf 1056857)) (node (lf 3342663) (lf 1126015363751706706) (lf 3342663) (lf 3342663))) (node (node (lf 100067236446375) (lf 9372062999808240975958) (lf 100067236446375) (lf 100067236446375)) (node (lf 990906280989720716) (lf 7305586270103599759372) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1080995317913600174) (lf 909811794372542490) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3473791)) (node (node (lf 16174686383) (lf 134151224066068) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 9002920912068589207564) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712114361) (lf 9224443983734231646244) (lf 16712114361) (lf 16712114361)) (lf 7526983236581629083676))))) (node (node (node (node (node (lf 1351817) (lf 8855148809891132719132) (lf 1351817) (lf 1351817)) (node (lf 1378133375436881971) (lf 882794047717539862) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134704738771141) (lf 9076743917160580661260) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727731871803) (lf 909818389160345638) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 113261375783055) (lf 7896044219945569435678) (lf 113261375783055) (lf 113261375783055)) (node (lf 138001394393243) (lf 141303619682354) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439179) (lf 945846087204503572) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490065) (lf 1099009158747635754) (lf 3490065) (lf 3490065))) (node (node (lf 119859250954395) (lf 9371900851529957670964) (lf 119859250954395) (lf 119859250954395)) (node (lf 5704851525) (lf 738665108498317320) (lf 5704851525) (lf 5704851525)) (node (lf 1827025) (lf 7305793441184017317910) (lf 1827025) (lf 1827025)) (lf 3490125)) (node (node (lf 22542605918217) (lf 9372081028500401651824) (lf 22542605918217) (lf 22542605918217)) (node (lf 100948774286038799349235726) (lf 9076473701182937939980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577380161132323012656) (lf 1125984577426128922) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 5829873768000938803216))) (node (node (node (lf 13490069641) (lf 8043600157037493141532) (lf 13490069641) (lf 13490069641)) (node (lf 134152768102564) (lf 88521021685786) (lf 134152768102564) (lf 134152768102564)) (node (lf 135804250415303) (lf 6051225688587089690638) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 9224254833649393369126) (lf 2072701) (lf 2072701))) (node (node (lf 7674638256168252850312) (lf 9372026940224896368670) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107741) (lf 1157555959406379078) (lf 8389107741) (lf 8389107741)) (node (lf 8191345281055680184474) (lf 111055640870932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490077) (lf 111057922768946) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939724) (lf 9298276005921082507318) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14362935495) (lf 1098953083654062088) (lf 14362935495) (lf 14362935495)) (node (lf 892997) (lf 9076897045045469675542) (lf 892997) (lf 892997)) (lf 3375457)) (node (node (lf 3959791659) (lf 141296371859464) (lf 3959791659) (lf 3959791659)) (node (lf 131406606491791) (lf 7453223273088327909388) (lf 131406606491791) (lf 131406606491791)) (node (lf 66528305913909) (lf 945846087204552740) (lf 66528305913909) (lf 66528305913909)) (lf 8043618164838932889616))) (node (node (node (lf 352283) (lf 8043744272225569259548) (lf 352283) (lf 352283)) (node (lf 135801968320663) (lf 1125990077601628196) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 9076545759876487626766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457138711704186634747966) (lf 7248166954) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1252047979033067543) (lf 9297996777246626889772) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341855) (lf 141303216980076) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 693636809342795798) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 7748542345840383574084) (lf 3506477) (lf 3506477))) (node (node (lf 8191075032088930599054) (lf 8855419042361449857082) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7969930299079227113608) (lf 9224479997138087886856) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250187) (lf 7305658335394219212826) (lf 16846250187) (lf 16846250187)) (lf 3539313)) (node (node (lf 1433647) (lf 882794047046451212) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 882782497342308364) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511223) (lf 7748515306650433257508) (lf 69827109511223) (lf 69827109511223)) (lf 8043492068447412797464))) (node (node (node (lf 918828892453732493) (lf 9371720695450234617886) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639129) (lf 141300398063658) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 891790798793261070) (lf 14564368537) (lf 14564368537)) (node (lf 2105585) (lf 1107994367903711274) (lf 2105585) (lf 2105585))) (node (node (lf 119307280507017) (lf 7896044228741662457902) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564857) (lf 5682227753418909384712) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 82466727870486) (lf 17114587355) (lf 17114587355)) (node (lf 3473729) (lf 1098987168515063878) (lf 3473729) (lf 3473729))) (node (node (lf 99517413531813) (lf 9371909873022863589454) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551710733) (lf 738667307118788620) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648379043718479918) (lf 84669643505690) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3342715)) (node (node (lf 1071961176664227982) (lf 945844441963970574) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133055269994707) (lf 7748515293456293724172) (lf 133055269994707) (lf 133055269994707)) (node (lf 1144050661371592886) (lf 9224281854147646013476) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9371909843336049639448)))) (node (node (node (node (lf 1613989) (lf 7379454319987958022172) (lf 1613989) (lf 1613989)) (node (lf 1482805) (lf 1098966829831716886) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109380) (lf 1107962482066817036) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1702429936633724986) (lf 1107976775717437478) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 26939175854093) (lf 9297996769550045495326) (lf 26939175854093) (lf 26939175854093)) (node (lf 1126004373065261210) (lf 909834887673495620) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510733373595) (lf 91262283989012) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162391) (lf 1126034055449444394) (lf 3162391) (lf 3162391))) (node (node (lf 33537051025429) (lf 9297996782744185028662) (lf 33537051025429) (lf 33537051025429)) (node (lf 13758963909) (lf 7748371176069194350600) (lf 13758963909) (lf 13758963909)) (node (lf 1810641) (lf 9002893895968383074326) (lf 1810641) (lf 1810641)) (lf 3227987)) (node (node (lf 10920724719606218129416) (lf 137449759055994) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 131405666967751) (lf 693631311247785996) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731607728) (lf 747687701452734500) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 9371648630159615164432))) (node (node (node (lf 92919001391241) (lf 8043618171436002656284) (lf 92919001391241) (lf 92919001391241)) (node (lf 30239992635415) (lf 141298250367012) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068499) (lf 738668407033200654) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727329366109) (lf 9224263840848648126502) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46732801155093) (lf 9371765736944066543656) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091067) (lf 1157540566511796298) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 1098986069003108372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490079) (lf 1126010965704917042) (lf 3490079) (lf 3490079))) (node (node (lf 34636696870935) (lf 8043681238323460374586) (lf 34636696870935) (lf 34636696870935)) (node (lf 12101460473106039078920) (lf 7305793433487435923464) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 565285) (lf 7231862351899992031258) (lf 565285) (lf 565285)) (lf 3490145)) (node (node (lf 59926672416811) (lf 88520081440780) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125265038) (lf 9002749775282748817420) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664576181) (lf 1107975676205809700) (lf 139104664576181) (lf 139104664576181)) (lf 7896107262643771342864))) (node (node (node (lf 1946296333) (lf 9298140883638609985564) (lf 1946296333) (lf 1946296333)) (node (lf 1107986675685179542) (lf 141298384650278) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973401625) (lf 78072573673486) (lf 5973401625) (lf 5973401625)) (node (lf 9445881521099734106334) (lf 137447141163050) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782210711) (lf 9371900847131911159852) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 137449758998636) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 7453223278585886048278) (lf 16980353181) (lf 16980353181)) (node (lf 3227955) (lf 9076707919149887209540) (lf 3227955) (lf 3227955))) (node (node (lf 1318945) (lf 9150666026733141884986) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 6124958620587021942796) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 9076545766473557393434) (lf 68727060930637) (lf 68727060930637)) (lf 3309943)) (node (node (lf 61026049777679) (lf 945844441829752844) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 76973062045708) (lf 16174948553) (lf 16174948553)) (node (lf 1684412239320891446) (lf 9076680879959936892964) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 9371720692151699734552))) (node (node (node (lf 25840603766799) (lf 8043564129339985739806) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622837) (lf 115459526115370) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 1071934784022609934) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 1098989367538040874) (lf 3416479) (lf 3416479))) (node (node (lf 7969822190145161576584) (lf 9371783754641110941742) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548473) (lf 7231754255613330292744) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 945838390623158294) (lf 14967038111) (lf 14967038111)) (node (lf 3178821) (lf 1126010965705195594) (lf 3178821) (lf 3178821))) (node (node (lf 98967590600869) (lf 9372062995410194464846) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912724082885) (lf 76973061865484) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735759) (lf 7748515301152875118618) (lf 140203907735759) (lf 140203907735759)) (lf 3441021)) (node (node (lf 7583703085) (lf 141298250317844) (lf 7583703085) (lf 7583703085)) (node (lf 51132995625029) (lf 9076680866765797359628) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259286072) (lf 9076743930354720194596) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 6198817663272125448220)))) (node (node (node (node (lf 40133852274697) (lf 9371720694350722990108) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412501) (lf 88521021145114) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 9224479999337111142412) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067032763) (lf 91266713272358) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 82209907429036952849072140) (lf 8043699237328807100446) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 1071964474259128388) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 111055640805396) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 945863679390810162) (lf 3326231) (lf 3326231))) (node (node (lf 85837127663781805736280084) (lf 7896134305132256542774) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 9224110701968642834440) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 909809595349286934) (lf 2105561) (lf 2105561)) (lf 3391829)) (node (node (lf 97318121824393) (lf 141296371138568) (lf 97318121824393) (lf 97318121824393)) (node (lf 131405532717255) (lf 693631315676971020) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846348531) (lf 7748380198661611896868) (lf 16846348531) (lf 16846348531)) (lf 6420223621556246741008))) (node (node (node (lf 900812294652559497) (lf 9371783744745506291740) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93696104730989123407855638) (lf 909817295487451172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 7453223274187839537166) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153060609606975676) (lf 9076707902657212792870) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1243039680132513813) (lf 6641611587432091074604) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091037) (lf 1157560357721391178) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 1071967769371164692) (lf 8389369941) (lf 8389369941)) (node (lf 3227943) (lf 135247849947186) (lf 3227943) (lf 3227943))) (node (node (lf 52231030431771) (lf 8043708259921224646714) (lf 52231030431771) (lf 52231030431771)) (node (lf 14027399367) (lf 9076680864566774104072) (lf 14027399367) (lf 14027399367)) (node (lf 16711753897) (lf 738675008532152346) (lf 16711753897) (lf 16711753897)) (lf 3244399)) (node (node (lf 59926403915789) (lf 725164211797442572) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965261) (lf 747674507313201164) (lf 7583965261) (lf 7583965261)) (node (lf 139104664330421) (lf 909817289648783396) (lf 139104664330421) (lf 139104664330421)) (lf 9372080975723843518480))) (node (node (node (lf 42333143965709) (lf 9372080982320913285148) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639543) (lf 1157540564095877158) (lf 8120639543) (lf 8120639543)) (node (lf 5973286937) (lf 78072573739022) (lf 5973286937) (lf 5973286937)) (node (lf 2105473) (lf 107759387836458) (lf 2105473) (lf 2105473))) (node (node (lf 963870386419859607) (lf 9371927868729675431980) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325167) (lf 1126030759531855982) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 9002749780780306956310) (lf 6376087583) (lf 6376087583)) (node (lf 3391797) (lf 1071964470836559940) (lf 3391797) (lf 3391797))) (node (node (lf 270353) (lf 9372062984415078187066) (lf 270353) (lf 270353)) (node (lf 1053962173398221003) (lf 7305550241306580729868) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8389500973) (lf 891797393312661530) (lf 8389500973) (lf 8389500973)) (lf 3424633)) (node (node (lf 105015105872015) (lf 1157562552583929868) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 1125976880844193804) (lf 1728595) (lf 1728595)) (node (lf 140204444672183) (lf 8781541981979301953572) (lf 140204444672183) (lf 140204444672183)) (lf 7379517368183718068248))) (node (node (node (lf 5301854223) (lf 6863008537417445982238) (lf 5301854223) (lf 5301854223)) (node (lf 1531963) (lf 141303216980010) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 82470620020756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 1071972167417741354) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 9372026949020989390894) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515697) (lf 9224002615577585745928) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 1107967979624415254) (lf 778329) (lf 778329)) (node (lf 3227975) (lf 1071972167417954386) (lf 3227975) (lf 3227975))) (node (node (lf 161631833489447) (lf 9371927891819419615318) (lf 161631833489447) (lf 161631833489447)) (node (lf 121509793849485) (lf 6124994649384040972300) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203773255855) (lf 9224254827052323602458) (lf 140203773255855) (lf 140203773255855)) (lf 3359103)) (node (node (lf 11879702701) (lf 141301337702420) (lf 11879702701) (lf 11879702701)) (node (lf 64327135043605) (lf 7748542315054057996300) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130777) (lf 1107975676206350372) (lf 16712130777) (lf 16712130777)) (lf 6715326497336932417564)))) (node (node (node (node (lf 1188989886728896521) (lf 7379508363183486566428) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 134702859460773) (lf 909815645750247450) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151126) (lf 6051207674188580175886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372081034555501002938) (lf 882796793678037030) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 97316511015053) (lf 8855419026968287068190) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074909) (lf 1157560357318737988) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 134148203560980) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 1107993268392067122) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230797) (lf 8855401025763917086774) (lf 121506572230797) (lf 121506572230797)) (node (lf 179226167328839) (lf 909801896485928968) (lf 179226167328839) (lf 179226167328839)) (node (lf 9445732885817342951584) (lf 1098960780235997206) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539287)) (node (node (lf 12416524453) (lf 88519813185544) (lf 12416524453) (lf 12416524453)) (node (lf 131405532717199) (lf 738667307521572876) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 90163309264932) (lf 2007157) (lf 2007157)) (lf 7822203192758487072784))) (node (node (node (lf 614413) (lf 8043699236229295472668) (lf 614413) (lf 614413)) (node (lf 135802102669463) (lf 1071946882073083940) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 747675606287958030) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827243729007) (lf 107756703334442) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 47832447000599) (lf 9371765739143089799212) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341883) (lf 1157555960211685458) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 137447141638164) (lf 14832853205) (lf 14832853205)) (node (lf 3424553) (lf 7748524331441874059332) (lf 3424553) (lf 3424553))) (node (node (lf 105014032031895) (lf 8043735281518988918842) (lf 105014032031895) (lf 105014032031895)) (node (lf 14564270277) (lf 1098953083654602760) (lf 14564270277) (lf 14564270277)) (node (lf 16644636840) (lf 9224110711864247484442) (lf 16644636840) (lf 16644636840)) (lf 3441009)) (node (node (lf 96768634421388) (lf 747686058225090572) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965201) (lf 747674511205515276) (lf 7583965201) (lf 7583965201)) (node (lf 1135041812513849524) (lf 1098968476816916516) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 8043483061248158040088))) (node (node (node (lf 13758505101) (lf 7822176178857304195102) (lf 13758505101) (lf 13758505101)) (node (lf 8120639529) (lf 1157562554328760358) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 8781532962685419290638) (lf 16711885015) (lf 16711885015)) (node (lf 1056881) (lf 1126007667169984554) (lf 1056881) (lf 1056881))) (node (node (lf 31337759301653) (lf 7379508373079091216430) (lf 31337759301653) (lf 31337759301653)) (node (lf 499761) (lf 1126035157578367094) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 7305658333195195957270) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 909835983628353606) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 9372026965513663807564) (lf 1319057) (lf 1319057)) (node (lf 128657491869899) (lf 8781289767206029213708) (lf 128657491869899) (lf 128657491869899)) (node (lf 69826572574767) (lf 1107970178647670810) (lf 69826572574767) (lf 69826572574767)) (lf 3539321)) (node (node (lf 1071961176731410598) (lf 88520215838734) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 120410953392339) (lf 76973062111244) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310192311) (lf 909817291930681380) (lf 140204310192311) (lf 140204310192311)) (lf 9371783742546483036184))) (node (node (node (lf 113811198713999) (lf 7379535385880762466334) (lf 113811198713999) (lf 113811198713999)) (node (lf 67623924949035) (lf 107762944606258) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072694811) (lf 90162772344852) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375377) (lf 130849266565162) (lf 3375377) (lf 3375377))) (node (node (lf 50031738740763) (lf 9150422829054728552500) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 1125974681820758024) (lf 2105521) (lf 2105521)) (node (lf 729121) (lf 909809593067388950) (lf 729121) (lf 729121)) (node (lf 3424585) (lf 1099009158747635820) (lf 3424585) (lf 3424585))) (node (node (lf 11678318759) (lf 9372081014206750490710) (lf 11678318759) (lf 11678318759)) (node (lf 1695823) (lf 7453160222693544607756) (lf 1695823) (lf 1695823)) (node (lf 1144046262788145326) (lf 945840591391571994) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3506559)) (node (node (lf 16174686381) (lf 141303619682324) (lf 16174686381) (lf 16174686381)) (node (lf 134704738771155) (lf 9076707888363561631756) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445854497302812229816) (lf 9076897052742051069988) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7600770212876601507868))))) (node (node (node (node (node (lf 1613961) (lf 9150296715071022415900) (lf 1613961) (lf 1613961)) (node (lf 168228903354419) (lf 1157536164975558678) (lf 168228903354419) (lf 168228903354419)) (node (lf 134705007206597) (lf 9224317869750525509644) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827243499579) (lf 91266713206822) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 927837191354318991) (lf 8043618172535514284062) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001528610971) (lf 141303753916466) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139091) (lf 90167201529876) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522833) (lf 1108016358136594474) (lf 3522833) (lf 3522833))) (node (node (lf 119859250970779) (lf 9372026952319524274228) (lf 119859250970779) (lf 119859250970779)) (node (lf 5704884293) (lf 738665109035188232) (lf 5704884293) (lf 5704884293)) (node (lf 2105567) (lf 7453367393773962166294) (lf 2105567) (lf 2105567)) (lf 3359055)) (node (node (lf 26940786663433) (lf 9372081032898448162936) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 9224047653772882788364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132188794928) (lf 9076870025646728658970) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 6862891436130552741904))) (node (node (node (lf 11342651529) (lf 9371765730346996776988) (lf 11342651529) (lf 11342651529)) (node (lf 134153036538020) (lf 141297579819034) (lf 134153036538020) (lf 134153036538020)) (node (lf 119311441649815) (lf 693632410759413774) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084845) (lf 891803992932794406) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7674638256168252833928) (lf 7822203205952626606120) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107381) (lf 1157559257941311558) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 891820483057057812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359007) (lf 1071967769371164722) (lf 3359007) (lf 3359007))) (node (node (lf 990895282853224588) (lf 9372062982216054931510) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14362984647) (lf 1125974681820938248) (lf 14362984647) (lf 14362984647)) (node (lf 892965) (lf 6125057707475405668378) (lf 892965) (lf 892965)) (lf 3408225)) (node (node (lf 3959808043) (lf 1157559253780561928) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297862) (lf 7748371178268217606156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389566517) (lf 90167201579044) (lf 8389566517) (lf 8389566517)) (lf 9371783738148436525072))) (node (node (node (lf 614427) (lf 9371909845535072895004) (lf 614427) (lf 614427)) (node (lf 855785096552431766) (lf 1157562554194542628) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9076798002144061472918) (lf 78068681359374) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138711704186634616894) (lf 130849266090026) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1252047979033116695) (lf 9371783753541599313964) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325111) (lf 134151224066156) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 738672805079711766) (lf 16980353237) (lf 16980353237)) (node (lf 3506479) (lf 909834884116725828) (lf 3506479) (lf 3506479))) (node (node (lf 8191210140627843104918) (lf 9150566947541339553850) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 5534662810227242549260) (lf 1663051) (lf 1663051)) (node (lf 137454927306954) (lf 7453232287984164061210) (lf 137454927306954) (lf 137454927306954)) (lf 3211639)) (node (node (lf 25841409253391) (lf 1157532865769537548) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432137) (lf 891789696731267084) (lf 14027432137) (lf 14027432137)) (node (lf 66528440148023) (lf 882795694166409252) (lf 66528440148023) (lf 66528440148023)) (lf 7379454317788934766616))) (node (node (node (lf 1171471) (lf 6715398556030482104350) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 108862456250410) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 909805197302775822) (lf 16711885001) (lf 16711885001)) (node (lf 3219847) (lf 945866977925742634) (lf 3219847) (lf 3219847))) (node (node (lf 828750302635278472) (lf 8043618181331607306286) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564849) (lf 6051162634893771505672) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 882787994900447254) (lf 14967070879) (lf 14967070879)) (node (lf 3506497) (lf 1107994367904022598) (lf 3506497) (lf 3506497))) (node (node (lf 11611218085) (lf 9298140911126400680014) (lf 11611218085) (lf 11611218085)) (node (lf 44535388872717) (lf 76968632680460) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648386740299874350) (lf 1107970178647736346) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3375485)) (node (node (lf 3288719401) (lf 141296774512654) (lf 3288719401) (lf 3288719401)) (node (lf 133055538430163) (lf 882782500026875916) (lf 133055538430163) (lf 133055538430163)) (node (lf 1144050111280234678) (lf 945846088949710884) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 9372026936926361485336)))) (node (node (node (node (lf 107763146522760) (lf 8043537106642709839900) (lf 107763146522760) (lf 107763146522760)) (node (lf 33538661834773) (lf 1157560354231730198) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653364932) (lf 1125976880844734476) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204713140467) (lf 1125991174495354918) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 26939175854089) (lf 9371783745845017919518) (lf 26939175854089) (lf 26939175854089)) (node (lf 1126004373065261210) (lf 1157536168062566468) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139035) (lf 3355787284) (lf 138003542139035) (lf 138003542139035)) (node (lf 3211543) (lf 1126035154961088554) (lf 3211543) (lf 3211543))) (node (node (lf 51129237069845) (lf 9371783759039157452854) (lf 51129237069845) (lf 51129237069845)) (node (lf 14295834821) (lf 738665112927502344) (lf 14295834821) (lf 14295834821)) (node (lf 2105565) (lf 9076680872263355498518) (lf 2105565) (lf 2105565)) (lf 3277139)) (node (node (lf 97318121824421) (lf 725156514947497992) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858267791) (lf 693631311784656908) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 7231871364596804927524) (lf 16577896691) (lf 16577896691)) (lf 6862900443329807499280))) (node (node (node (lf 110511187435657) (lf 8855274910680699322396) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424633258023) (lf 882795697723179044) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976631447) (lf 738668407570071566) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852675792889672658288700) (lf 909818391442309158) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46732801187861) (lf 8043618178033072422952) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 141300801044554) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 1126007667169984532) (lf 6241869909) (lf 6241869909)) (node (lf 3178789) (lf 115455969345586) (lf 3178789) (lf 3178789))) (node (node (lf 52228882915351) (lf 8043699252721969889338) (lf 52228882915351) (lf 52228882915351)) (node (lf 114912455614661) (lf 7453367386077380771848) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712081609) (lf 7305649328194964455450) (lf 16712081609) (lf 16712081609)) (lf 3514795)) (node (node (lf 24741897609229) (lf 141296639574028) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465225) (lf 9076536751577721241612) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028053) (lf 1125990074983727140) (lf 139104933028053) (lf 139104933028053)) (lf 8043681215233716191248))) (node (node (node (lf 5167521805) (lf 9371927859933582409756) (lf 5167521805) (lf 5167521805)) (node (lf 9076653869361651826838) (lf 882796797234806822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 1098956382188945422) (lf 8120901717) (lf 8120901717)) (node (lf 9445881521099733975230) (lf 891820483057057834) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100066162573463) (lf 9371909854331165917228) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819292319) (lf 141304022384748) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 7748371183765775745046) (lf 6376087639) (lf 6376087639)) (node (lf 3277107) (lf 9224281871739832057924) (lf 3277107) (lf 3277107))) (node (node (lf 270367) (lf 9298239979323086733370) (lf 270367) (lf 270367)) (node (lf 129206509478091) (lf 639588115719241740) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930605) (lf 9224119719063502241818) (lf 68727060930605) (lf 68727060930605)) (lf 3342711)) (node (node (lf 91277957943850287122169870) (lf 1157540562351046668) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027399313) (lf 1071933684510441484) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537855774774) (lf 9224254832549881741348) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7822203197156533583896))) (node (node (node (lf 43432789811215) (lf 6862999530218191224862) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416524441) (lf 141301337702442) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978131) (lf 1098956382189486094) (lf 67626206978131) (lf 67626206978131)) (node (lf 3449251) (lf 1107996566926999594) (lf 3449251) (lf 3449251))) (node (node (lf 972878685320454280) (lf 9150548926545760272430) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548465) (lf 7453115184498247565320) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 82470620184598) (lf 17114587343) (lf 17114587343)) (node (lf 3342661) (lf 9003083075740035301450) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 9372026969911710318676) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 1125976880844013580) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735727) (lf 882790196608270362) (lf 140203907735727) (lf 140203907735727)) (lf 3473789)) (node (node (lf 3288670225) (lf 8657387540) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158341) (lf 9224254819355742208012) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710125068344) (lf 9224317882944665042980) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 6346391615862070296604)))) (node (node (node (node (lf 40134926082057) (lf 6715398554930970476572) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987297813) (lf 141297579278362) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 738668406630416398) (lf 47834326425623) (lf 47834326425623)) (node (lf 138004481663163) (lf 1098969576328544294) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 82209907429036952849072136) (lf 8043708244528061857822) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 1157555959272161348) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 115454224187412) (lf 138003676356811) (lf 138003676356811)) (node (lf 3408153) (lf 107759387836466) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736280076) (lf 9150512902146787754038) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468220762757857351) (lf 747672307753074696) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 8781559988681230073878) (lf 1777825) (lf 1777825)) (lf 3424597)) (node (node (lf 11879653543) (lf 725162012505718792) (lf 11879653543) (lf 11879653543)) (node (lf 113813078204559) (lf 9002704739286475030540) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 747687705345048612) (lf 16577880275) (lf 16577880275)) (lf 7822176171160722800656))) (node (node (node (lf 122893) (lf 7527172387765978988572) (lf 122893) (lf 122893)) (node (lf 93696104730989123407757334) (lf 1157536165915082788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068487) (lf 7748371179367729233934) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153060609606779068) (lf 9224281855247157641254) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1237015) (lf 8855247897879028072492) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 1157562556744679498) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 1098989367538040852) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 137447141638194) (lf 3260711) (lf 3260711))) (node (node (lf 86441664369572614550798350) (lf 8855364999165921312826) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14564270279) (lf 891787500258377736) (lf 14564270279) (lf 14564270279)) (node (lf 16644964552) (lf 8781388854094412939290) (lf 16644964552) (lf 16644964552)) (lf 3285391)) (node (node (lf 90673421238059478307602444) (lf 1157509776025010188) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436448785) (lf 7231871351402665394188) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982863572) (lf 945846087204618276) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 5829873772398985314328))) (node (node (node (lf 42334217707533) (lf 6420223629252828135454) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639449) (lf 141298385125414) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 7305793436785970806798) (lf 8120901657) (lf 8120901657)) (node (lf 1056895) (lf 1071964470836232234) (lf 1056895) (lf 1056895))) (node (node (lf 117659959279767) (lf 9372026947921477763116) (lf 117659959279767) (lf 117659959279767)) (node (lf 17114325151) (lf 1157562559160598638) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 9224110709665224228886) (lf 8523604055) (lf 8523604055)) (node (lf 3359031) (lf 1098986069003436100) (lf 3359031) (lf 3359031))) (node (node (lf 1319071) (lf 9372080998813587701818) (lf 1319071) (lf 1319071)) (node (lf 119860593524939) (lf 7453124193896525578252) (lf 119860593524939) (lf 119860593524939)) (node (lf 68726792233005) (lf 84669643440154) (lf 68726792233005) (lf 68726792233005)) (lf 3449251)) (node (node (lf 131403384938639) (lf 738678859104550926) (lf 131403384938639) (lf 131403384938639)) (node (lf 185823237144659) (lf 882782497342373900) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775308983) (lf 9002902910864219226148) (lf 136905775308983) (lf 136905775308983)) (lf 7896026202248525037592))) (node (node (node (lf 5301985295) (lf 7379517371482252951582) (lf 5301985295) (lf 5301985295)) (node (lf 67624059232283) (lf 141303619682346) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626341195803) (lf 738675003700232212) (lf 67626341195803) (lf 67626341195803)) (node (lf 3383707) (lf 1098993765584617514) (lf 3383707) (lf 3383707))) (node (node (lf 50029859676187) (lf 9372062977818008420398) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515681) (lf 6051171642093026263048) (lf 1515681) (lf 1515681)) (node (lf 778321) (lf 1125982378402332694) (lf 778321) (lf 778321)) (node (lf 3260743) (lf 1098993765584830546) (lf 3260743) (lf 3260743))) (node (node (lf 161631833538599) (lf 9372026971011221946454) (lf 161631833538599) (lf 161631833538599)) (node (lf 990906280989769924) (lf 675616912738271244) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1144046262788374734) (lf 891797395863027738) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3383707)) (node (node (lf 11879702697) (lf 10805411860) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 909804097791148044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130745) (lf 1125990074984267812) (lf 16712130745) (lf 16712130745)) (lf 6862900449926877265948)))) (node (node (node (node (lf 1188989886728962057) (lf 8043591149838238384156) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 103366442524836) (lf 1157536165243994138) (lf 103366442524836) (lf 103366442524836)) (node (lf 119311441748167) (lf 675618012249899022) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372081034554964132026) (lf 8781532975879558823974) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 114908697059469) (lf 9150566932148176764958) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107765) (lf 1157562556342026308) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855771) (lf 135247849406484) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522841) (lf 1126007667169984562) (lf 3522841) (lf 3522841))) (node (node (lf 121508719730843) (lf 9298122883533751631926) (lf 121508719730843) (lf 121508719730843)) (node (lf 118211393167559) (lf 945830694041763848) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 1107967979624955926) (lf 1990891) (lf 1990891)) (lf 3359067)) (node (node (lf 11342749833) (lf 882794046778015752) (lf 11342749833) (lf 11342749833)) (node (lf 131406606491847) (lf 738667308058443788) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389599349) (lf 882795691481841700) (lf 8389599349) (lf 8389599349)) (lf 7379508356586416799760))) (node (node (node (lf 221199) (lf 8043708243428550230044) (lf 221199) (lf 221199)) (node (lf 105015642742935) (lf 1157555957124677668) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 7231871352502177021966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243663455) (lf 108856349179946) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 47832447049751) (lf 7527109346167288709164) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 1157559258746617938) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 6051225692985136201750) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 891820485607211076) (lf 3457321) (lf 3457321))) (node (node (lf 105014032031887) (lf 8043744288718243676218) (lf 105014032031887) (lf 105014032031887)) (node (lf 13490495625) (lf 1107960283043561480) (lf 13490495625) (lf 13490495625)) (node (lf 136355549610152) (lf 747682203357724698) (lf 136355549610152) (lf 136355549610152)) (lf 3457393)) (node (node (lf 103365905588364) (lf 1157516373094875148) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448525) (lf 9002758782482003574796) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982617780) (lf 1125990074983792676) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9371648634557661675544))) (node (node (node (lf 112711552868493) (lf 8043537107742221467678) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639513) (lf 10804936746) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 9002893891570336563214) (lf 14564384921) (lf 14564384921)) (node (lf 2105599) (lf 909835981346619434) (lf 2105599) (lf 2105599))) (node (node (lf 84628054252200188107210772) (lf 6863008546213539004462) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 466993) (lf 1157562559697469558) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 7453232285785140805654) (lf 8523603999) (lf 8523603999)) (node (lf 3375425) (lf 9002920943954426413126) (lf 3375425) (lf 3375425))) (node (node (lf 1351717) (lf 9372062994310682837068) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 9002650696090946486284) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 1125984577425588250) (lf 62129856700463) (lf 62129856700463)) (lf 3187075)) (node (node (lf 1071953480082833550) (lf 882794047180668942) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 133605361377491) (lf 1098955282677383180) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144050661371822294) (lf 8781559996377811468324) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7822320290746845429784))) (node (node (node (lf 113811198828687) (lf 7527109338470707314718) (lf 113811198828687) (lf 113811198828687)) (node (lf 67623924949019) (lf 141300800766002) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072629275) (lf 882795691481792532) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408145) (lf 134148204101674) (lf 3408145) (lf 3408145))) (node (node (lf 102265185861787) (lf 9371783757939645825076) (lf 102265185861787) (lf 102265185861787)) (node (lf 2105505) (lf 6051225685288554807304) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 945838390623223830) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3342667) (lf 1108019656671527020) (lf 3342667) (lf 3342667))) (node (node (lf 12215189671) (lf 9298239996915272777818) (lf 12215189671) (lf 12215189671)) (node (lf 61028197556295) (lf 7748308127873434304524) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144045712696787118) (lf 1071941381092376602) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3539327)) (node (node (lf 11879653521) (lf 1157509776696098838) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785989) (lf 9224281840953506480140) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056315) (lf 91262820892710) (lf 2056315) (lf 2056315)) (lf 7822131141761518780444))))) (node (node (node (node (node (lf 1351821) (lf 9297870667660967264284) (lf 1351821) (lf 1351821)) (node (lf 168229171789875) (lf 88520753250326) (lf 168229171789875) (lf 168229171789875)) (node (lf 990910679573217476) (lf 1071933684510982156) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1702429936701104218) (lf 1071947978161602598) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 113261375897743) (lf 8855274911780210950174) (lf 113261375897743) (lf 113261375897743)) (node (lf 104466222637210) (lf 141304022384690) (lf 104466222637210) (lf 104466222637210)) (node (lf 121510733439131) (lf 1098968476816801812) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178773) (lf 1126030756914511914) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 9372080995515052818484) (lf 1286173) (lf 1286173)) (node (lf 1459212463857270853) (lf 7231862342004387381256) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 882787997585014806) (lf 1826977) (lf 1826977)) (lf 3162451)) (node (node (lf 31338833174537) (lf 88520216551438) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858300615) (lf 6051225687487578062860) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194321) (lf 9224480007033692536858) (lf 16175194321) (lf 16175194321)) (lf 7379400270195359711248))) (node (node (node (lf 13490135177) (lf 7600896313666168111132) (lf 13490135177) (lf 13490135177)) (node (lf 1098981675520925860) (lf 1157562553523453978) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804250415255) (lf 7231817309306648477710) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732019293) (lf 8781541983078813581350) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 29139004497941) (lf 7379508369780556333096) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107373) (lf 1157562556476244038) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 909834881834975252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408159) (lf 1098989367538040882) (lf 3408159) (lf 3408159))) (node (node (lf 1302559) (lf 9372080996614564446262) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 891787497708077064) (lf 1646665) (lf 1646665)) (node (lf 958533) (lf 738675004102967322) (lf 958533) (lf 958533)) (lf 3440993)) (node (node (lf 1342104577880981547) (lf 1125988426656464904) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8191291231262545068174) (lf 738667311950757900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329169461) (lf 1071946878649974820) (lf 68727329169461) (lf 68727329169461)) (lf 7527172381168909221904))) (node (node (node (lf 614443) (lf 8855419025868775440412) (lf 614443) (lf 614443)) (node (lf 1107989974287311014) (lf 91270269976614) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9076798001593970114710) (lf 882783596853936142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186097745982) (lf 134148203626538) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 118208171548823) (lf 8043699245025388494892) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325103) (lf 141303619682412) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 7231862349700968775702) (lf 14832803997) (lf 14832803997)) (node (lf 3162419) (lf 8781560013969997512772) (lf 3162419) (lf 3162419))) (node (node (lf 8191210140627843104910) (lf 9298140900131284402234) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6107553867) (lf 5682236762817187397644) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 747682207786909722) (lf 8389533805) (lf 8389533805)) (lf 3252619)) (node (node (lf 61026049810471) (lf 891801246301208588) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948557) (lf 909804095509184524) (lf 16174948557) (lf 16174948557)) (node (lf 69826975031351) (lf 8781532974780047196196) (lf 69826975031351) (lf 69826975031351)) (lf 7822176175558769311768))) (node (node (node (lf 2080514063) (lf 6862972508620426952734) (lf 2080514063) (lf 2080514063)) (node (lf 12416622761) (lf 111061479538730) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 9002920913168100835342) (lf 14564270233) (lf 14564270233)) (node (lf 3285391) (lf 111057922768938) (lf 3285391) (lf 3285391))) (node (node (lf 972865490711134344) (lf 8855274920576303972398) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564833) (lf 630578717441228808) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 891795194289405974) (lf 14967038159) (lf 14967038159)) (node (lf 3522881) (lf 1126008766681940038) (lf 3522881) (lf 3522881))) (node (node (lf 12148088997) (lf 9371927887421373104206) (lf 12148088997) (lf 12148088997)) (node (lf 100344237589254090412032012) (lf 909804095509004300) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735787) (lf 1125984577425653786) (lf 140203907735787) (lf 140203907735787)) (lf 3391869)) (node (node (lf 3288719377) (lf 141297579147284) (lf 3288719377) (lf 3288719377)) (node (lf 133055538446547) (lf 8781532961585907662860) (lf 133055538446547) (lf 133055538446547)) (node (lf 2039929) (lf 8781596025174830497828) (lf 2039929) (lf 2039929)) (lf 9372062965723380514840)))) (node (node (node (node (lf 1122313) (lf 6862963500321660567580) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 1125988427595989014) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269854716100) (lf 9076897039547911536652) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204713140459) (lf 882796790993535014) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 44533509398537) (lf 7896107270340352737310) (lf 44533509398537) (lf 44533509398537)) (node (lf 137451571470490) (lf 945863684692525124) (lf 137451571470490) (lf 137451571470490)) (node (lf 122610245066955) (lf 107756703268884) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 891820483057057842) (lf 3277079) (lf 3277079))) (node (node (lf 33537051025421) (lf 7896107283534492270646) (lf 33537051025421) (lf 33537051025421)) (node (lf 14295867589) (lf 9002749773083725561864) (lf 14295867589) (lf 14295867589)) (node (lf 1810593) (lf 891795196839772182) (lf 1810593) (lf 1810593)) (lf 3293523)) (node (node (lf 101716168335525) (lf 1157502079175065608) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405666967695) (lf 7231817308207136849932) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846332147) (lf 7305658340891777351716) (lf 16846332147) (lf 16846332147)) (lf 7379409277394614468624))) (node (node (node (lf 110512261177481) (lf 9150422815860589019164) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633258007) (lf 1157532867380150308) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 7231862345302922264590) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 8781559997477323096102) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1243039678521868309) (lf 7822320299542938452008) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16980091061) (lf 1157555959674814538) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 108858899480596) (lf 8389369947) (lf 8389369947)) (node (lf 3162407) (lf 130849266565170) (lf 3162407) (lf 3162407))) (node (node (lf 34636696870927) (lf 8855355991966666555450) (lf 34636696870927) (lf 34636696870927)) (node (lf 119310502125765) (lf 882780301003620360) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712081577) (lf 7453223280784909303834) (lf 16712081577) (lf 16712081577)) (lf 3539297)) (node (node (lf 59926403964965) (lf 725162012774154252) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965263) (lf 9224110704167666089996) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028021) (lf 882795691481907236) (lf 139104933028021) (lf 139104933028021)) (lf 9150485859658302554128))) (node (node (node (lf 5167620109) (lf 9372026939125384740892) (lf 5167620109) (lf 5167620109)) (node (lf 1107989974220062870) (lf 891803996489564198) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385241) (lf 1107963581577904142) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099197104318) (lf 909834881834975274) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 117658348617879) (lf 8855419034664868462636) (lf 117658348617879) (lf 117658348617879)) (node (lf 17114325175) (lf 1157559260625666158) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 738672809508896790) (lf 6376087631) (lf 6376087631)) (node (lf 3309875) (lf 945863681135755332) (lf 3309875) (lf 3309875))) (node (node (lf 270365) (lf 9372026955618059157562) (lf 270365) (lf 270365)) (node (lf 129207314784459) (lf 639588116256112652) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722466349) (lf 84665751126042) (lf 62129722466349) (lf 62129722466349)) (lf 3375481)) (node (node (lf 97318524477583) (lf 141296640294924) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948497) (lf 1098955282677317644) (lf 16174948497) (lf 16174948497)) (node (lf 136905775538391) (lf 7453376408669798318116) (lf 136905775538391) (lf 136905775538391)) (lf 7379508360984463310872))) (node (node (node (lf 43433863553039) (lf 7379508364282998194206) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622825) (lf 10805411882) (lf 16711622825) (lf 16711622825)) (node (lf 67626206978075) (lf 1107963581578444814) (lf 67626206978075) (lf 67626206978075)) (node (lf 3482023) (lf 1126010965704917034) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 9371909855430677545006) (lf 1269787) (lf 1269787)) (node (lf 1548449) (lf 630578721870413832) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 1071939182068580374) (lf 14966972575) (lf 14966972575)) (node (lf 3162439) (lf 9076870052035007725642) (lf 3162439) (lf 3162439))) (node (node (lf 1324087980348211239) (lf 9372081013107238862932) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 121509793849541) (lf 5682272791614206427148) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507191861423) (lf 9002893898167406329882) (lf 132507191861423) (lf 132507191861423)) (lf 3506557)) (node (node (lf 7583703081) (lf 107762944606228) (lf 7583703081) (lf 7583703081)) (node (lf 46734814781461) (lf 7453376395475658784780) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130805) (lf 1071946878650515492) (lf 16712130805) (lf 16712130805)) (lf 6420178592157042720796)))) (node (node (node (node (lf 1188972293469110281) (lf 7379481341585722294300) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 93091568025198314593222676) (lf 141297579343898) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003799) (lf 78068144308238) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372081034555501134042) (lf 7305793449980110340134) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 82209907429036952849055752) (lf 8043735266125826129950) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 1098986072023400516) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 7248101396) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424537) (lf 1071964470836232242) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736230924) (lf 9371873831031705026614) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179225630408775) (lf 74770146476040) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105553) (lf 9002920917566147346454) (lf 2105553) (lf 2105553)) (lf 3359063)) (node (node (lf 12416524455) (lf 738678858701897736) (lf 12416524455) (lf 12416524455)) (node (lf 131406606491851) (lf 9224065668171392303116) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846315731) (lf 9002758795676143108132) (lf 16846315731) (lf 16846315731)) (lf 6862963493724590800912))) (node (node (node (lf 221197) (lf 7822320292945868685340) (lf 221197) (lf 221197)) (node (lf 101717107859607) (lf 945846092506480676) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 738668411462385678) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153060609204125884) (lf 1098969576329019430) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 30238650343447) (lf 9371756731943835041836) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341807) (lf 115459526328402) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 134148204101652) (lf 8389369933) (lf 8389369933)) (node (lf 3309863) (lf 1108019656671526962) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572614550765582) (lf 9298086856935755857978) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13490512009) (lf 8781559980984648679432) (lf 13490512009) (lf 13490512009)) (node (lf 16644964520) (lf 9002749782979330211866) (lf 16644964520) (lf 16644964520)) (lf 3375473)) (node (node (lf 846773498580074636) (lf 738678858970333196) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965257) (lf 7305658327697637818380) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982863540) (lf 90167201644580) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 6862891440528599253016))) (node (node (node (lf 42334217805837) (lf 6862945487022662680606) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639541) (lf 1157555957258895398) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 7453367389375915655182) (lf 14564384981) (lf 14564384981)) (node (lf 1056893) (lf 1098986069003108394) (lf 1056893) (lf 1056893))) (node (node (lf 1253401) (lf 9372062976718496792620) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 1157560360539963508) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 747680004334469142) (lf 6376054815) (lf 6376054815)) (node (lf 3506487) (lf 1107993268392394820) (lf 3506487) (lf 3506487))) (node (node (lf 1319069) (lf 9372026963314640552008) (lf 1319069) (lf 1319069)) (node (lf 128656686547147) (lf 7748272099076415275020) (lf 128656686547147) (lf 128656686547147)) (node (lf 1957999) (lf 1071941381091835930) (lf 1957999) (lf 1957999)) (lf 3473785)) (node (node (lf 131404458745999) (lf 1157515273717448718) (lf 131404458745999) (lf 131404458745999)) (node (lf 185823505580115) (lf 909804095509250060) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204310421719) (lf 9224263839749136498724) (lf 140204310421719) (lf 140204310421719)) (lf 9371765728147973521432))) (node (node (node (lf 96217938927759) (lf 8043600158137004769310) (lf 96217938927759) (lf 96217938927759)) (node (lf 67624193450011) (lf 141303753916458) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626072694859) (lf 84665214124052) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178761) (lf 1108000964973576234) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 9371765743541136310324) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105529) (lf 738665108095533064) (lf 2105529) (lf 2105529)) (node (lf 761945) (lf 882787994900512790) (lf 761945) (lf 761945)) (node (lf 3293511) (lf 1108000964973789266) (lf 3293511) (lf 3293511))) (node (node (lf 100617059377319) (lf 9298276023513268551766) (lf 100617059377319) (lf 100617059377319)) (node (lf 990906280989769868) (lf 7231799293808627335180) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1144046262788374702) (lf 9224263834251578359834) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3441023)) (node (node (lf 11879702673) (lf 17247862804) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400518164) (lf 8781559983183671934988) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712114393) (lf 9003083054849314373668) (lf 16712114393) (lf 16712114393)) (lf 7379409283991684235292)))) (node (node (node (node (lf 10268844169) (lf 6863008536317934354460) (lf 10268844169) (lf 10268844169)) (node (lf 1098981675520925860) (lf 945844442769276954) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804250415315) (lf 7231799294908138962958) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 9002893904764476096550) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 114908697059465) (lf 9298140884738121613342) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094009373) (lf 1157536168196784198) (lf 4094009373) (lf 4094009373)) (node (lf 138003407790235) (lf 137447141097492) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375389) (lf 108858899480626) (lf 3375389) (lf 3375389))) (node (node (lf 990879889489084556) (lf 9371909859828724056118) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117661570236615) (lf 74774038790152) (lf 117661570236615) (lf 117661570236615)) (node (lf 1982698) (lf 1125982378402873366) (lf 1982698) (lf 1982698)) (lf 3490139)) (node (node (lf 6789194545579406164104) (lf 1157532865501102088) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 122609439662223) (lf 7231862344203410636812) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867093) (lf 891802890870800420) (lf 68727597867093) (lf 68727597867093)) (lf 7379517363785671557136))) (node (node (node (lf 352271) (lf 8043735265026314502172) (lf 352271) (lf 352271)) (node (lf 135802505322663) (lf 1157559255659610148) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 7305658328797149446158) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243663423) (lf 111055640870954) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1252030385236410391) (lf 8043618180232095678508) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228243487) (lf 1157560358258262098) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 6125012669280108625942) (lf 16980353243) (lf 16980353243)) (node (lf 3506473) (lf 9076689904751377694788) (lf 3506473) (lf 3506473))) (node (node (lf 122606218076303) (lf 9298122885732774887482) (lf 122606218076303) (lf 122606218076303)) (node (lf 14027399305) (lf 1125974681821478920) (lf 14027399305) (lf 14027399305)) (node (lf 16846282987) (lf 747682203894595610) (lf 16846282987) (lf 16846282987)) (lf 3482023)) (node (node (lf 103365704188044) (lf 88520081621004) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027448521) (lf 9224119711366920847372) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 7305793448880598712356) (lf 2023543) (lf 2023543)) (lf 6862900447727854010392))) (node (node (node (lf 13758603405) (lf 6862963501421172195358) (lf 13758603405) (lf 13758603405)) (node (lf 12416639157) (lf 17247387690) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 9076680867865308987406) (lf 14564368585) (lf 14564368585)) (node (lf 2105597) (lf 108858899480618) (lf 2105597) (lf 2105597))) (node (node (lf 84628054252200188107210760) (lf 7896026214343152943150) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 5239505895649074839560) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 747680008763654166) (lf 14967070935) (lf 14967070935)) (node (lf 3408193) (lf 945864780647383110) (lf 3408193) (lf 3408193))) (node (node (lf 3557138469) (lf 9372081008709192351820) (lf 3557138469) (lf 3557138469)) (node (lf 59928551710789) (lf 9076437672385918910476) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438094895) (lf 882790193923768346) (lf 69826438094895) (lf 69826438094895)) (lf 3219847)) (node (node (lf 1071961176731410574) (lf 1157532865903755278) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1089990970954121427) (lf 7305793435686459179020) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1144050661371822262) (lf 9002920925262728740900) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 7896107267041817853976))) (node (node (node (lf 95668115996815) (lf 7600896314765679738910) (lf 95668115996815) (lf 95668115996815)) (node (lf 67623924883483) (lf 17247862834) (lf 67623924883483) (lf 67623924883483)) (node (lf 104576584825608357357895706) (lf 891802890870751252) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440913) (lf 135247849947178) (lf 3440913) (lf 3440913))) (node (node (lf 119857371906203) (lf 7822320306140008218676) (lf 119857371906203) (lf 119857371906203)) (node (lf 9445588753034933305504) (lf 693629112224530440) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 82470620250134) (lf 1827037) (lf 1827037)) (node (lf 3391821) (lf 1126034055449444460) (lf 3391821) (lf 3391821))) (node (node (lf 12215238823) (lf 9372026973210245202010) (lf 12215238823) (lf 12215238823)) (node (lf 43435743043599) (lf 675616917167456268) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 1098962979259252762) (lf 1974385) (lf 1974385)) (lf 7379382255796850196496)) (node (node (lf 16174686377) (lf 738678859641421846) (lf 16174686377) (lf 16174686377)) (node (lf 134705007206611) (lf 945832894810177548) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827377979483) (lf 882796790993469478) (lf 69827377979483) (lf 69827377979483)) (lf 7895918118056491204636))))))
set_option maxRecDepth 524288 in
private def p25995 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c32e86631242197c49385170a2614342a68fa311763e543d084b306f2012403088250cfa246439d89170b011cee02e800f0cba1984492851305fa0bdc22a8f968b03197c32e8927054612e43318921077607c40a98661124a194c17e85808cfb197c32e8927054612e43318921077607c40a98661124a194c17e859f089a16062f687510ea619ac33686a10cfe1c9c08a809309fa03bc09880651f0a21e2259c65d0cc6248432f89270a9a22ec7d1805d001e198449286530a26143417e82f705e20c0418489190b3e113425985ed0ea219ac38983f701da1f5c0548f9e8243197433189210cbe249c2a589cf00a63e24412405d8cba198449286631242197c49385170a1a16042a6854b117624447d189a51f4a0de4024805d00c21e84412815303e212e4151873b0cfa19ac3508115022e048422a87d71e963e9a7d1c65d0cc2249428982fd05ee09747d78f96934b197433089251232113432f89270b3e198c49085810a9624442a688bb0ca60bec17885ed0ea619b433f8fa31f2a26943d081f10b7a1cec7c981c09f47197433089251232113432f89270b3e194c2f687530cda19fc33189210b02152c488854d1176145c2868fa90e760cf41bc473b809201743d081531f45160632e8661124a198c490865f124e194c4d18337067a3ea42c0873b0cda1d4c7d78fad1232167c22685ec9f5b1974330892513463ebc19b833d0cc624847d485810e7619b435d8a911f5a11543eb8031115614ac0c546eb8dd61bba7d7c25b04ba22ac01887d69f5b268c19b833d0cba198c4908fa90b021cec33687530cc2249432985130a1a3eae2f689178b36103a2c0c65d0cc6248432985170a1a14142c2858107660ebc1dd85571222245c3d0837901320eaa7d4c1ef03e222ac01787a09f4f144c17e82f701d93e9632e86631242197c49383091222152c19e89a2824303bc32e8661124a198c490865f124e194c28b85130a1a0bf4178840f0242166c41285ed1f3a04243a9854d0a9619b445d89110cfe0de402e87a103e23e8e1dd80969f4307c41dd8584853b0a743184f9f904a01840924f9d854612e42f686311f371d447ccc7690ecd3e5e07687d69f2b145c17e82fb00ba029234ec6730d393e4e0b185369f23198c29a4f8f8c06289a7c6cad914ea09ec5414f8b94e2273c0d68a389f13143417e82f102493d0e13d8f328ebb04e407f46af8d5e19de3ae86768d731ae47a183189f0f10c41924f7b878a3dea7c2c2e90a0a051a7b7c4fd1ede1c9a7c1c4fd0c8a1dcc3914f8182ae0aa416282fe9eff163c28f4f7d83e606f27bdc309068527164e189c505fd27ae2c9824893d327ac4f482fe9ef31b7c16f4f7786960dda7bac17f033d3db67b682de9ee716342ef4f7184f60822796c6730e5d1a36796868c9edf17ac395c66d0ea51c0e3b487128d8719c439584fc836b12dc2aa81b506d21b0c39687029edb1b743b9c7750ee529163af868c8da737b423c8de2842f085c16f86d30ed21b7a4dcc27d1c7526de4dc89b705fd290e5218a4505fd3dae0ac80eb0a260bfa7b4c5930a3d03960ac80e49ecf390c2908e469ecb297c52e82fe9ec738542908e129ec314847024a47948e292417f4f5f87b22896512868c9ebb14846ed40eb82b203aa7adc52117b53d662f785e09eaf1da43504f558cb6160c16f873d0e7e1b8a7a9c70b0ec31d1c3b047178eea1c5a7a8c7370eea1c127a7c6b50d1f1cd43474f4d85f60ba42a081da9e97145c28680051e9300041bc4f2b8b2a3caa79fcf3f062d1bde39086f69e8f1ab435746698cd21ae27a2c6b906363d0e33486f88ccb19940ba4f23845a3c8c5314f418cc6198429a8537064e060418b81711e7f1bdc39086b69e7b3c4c18d4f3b8a7e3ce6331865d0ae93cde2098f3586360f64789c6f1144b1d7c38446678cbe197451286671e2e1872531c22d0411199e3338a251e6a163c5314aa5945614945384a639506148453f46878eba1a1a491c22d08263cca48ec5a10b3e246e1038f3107ad1c3e390870e8e1b1cd4386466794c63cdc2c785930cce3c22366c3310a69199e79c8667158e05b417482f7048e2b5c33186610cbe144c2828523153214d4198843d154a104c48d85471239199e79c816d05d20bdc123846b0cc6198436686670d6a3c4a366c6610cbe1b34386820512460f5a79cc22d15ae14845644f37944a3cd632f865d05e20ba414386189e670f641048f318e1e1c843674f2f839605d2531c5970932298a796c75f0d913cae330865d05ee0ba42ee85df08660912794c1090165248e2d185a712451ac60b986658d62199436482089e4f02ac4fd4f2584063c8e0ba8f219e0e1b2278fc2050d92199435881729e37149451f46ad8eba1ab2558c7350d9923d62e388f492d717144b54a639562298c5384ab18086011c50e4a258cbe197428e85431e2e186c5588f1b008a289278dc50d0a0a128c28e8f1b14c7298c78ec52114e9298e330865f0b6a10042918a628dd71d743754f1b808e2ac278cc52315292ac628685050946147455686610cbe148455885b508022a362918a8c9e2f0ba417882869e173c2c5674f15835e28f2789c173030214da788c75f0de11b063a386c09e1f1474786c43107cd3c2e2908ac29e132af42908ab89e0f1d7c3584f0586fa0c6a781c1c702e9294e55d81c714a5) (q (ReplayFast.packedGroup 6 0xc2c187895712da023406440c785e20ba42a1828c8063176428f402b836a00ac33586850cc6197428b850d06f200c47a5808b018e25b4184895680630d9c32e86630d0a0bc417d8031038223540d881b314550d9e32e8663006200ac33587670cbe260c15184b90cc22604329829d0c620ecc48241b580621a14331865d05f60bc42c281c111aa21e402b89ce8063000c331865d005619ac045896d0d4206d4018865d0cc60bf417b851301da1f9405389050a2e0bec34280a50f62255c45580c702c6014446a41b58cba198c28b82fb05fa1a1405287b10cbe260c25c814f0a1a045c029882506f20c244ab80c98cba198c28b82fb05fa1a1405287b10a260bdc076899300261f92045c65d0cc6145c17d82fd0d0a02943d887130d42197c4c184b9029e19844c0850d0b3e1134046811707ee014c180808a811b198c32e851305fa0bdc054808c818f1974331851705f60bf434280a50f62144c17b898f0026023607687e480631c0432e86630a2e0bec17e8685014a1ec4015866b0dfe1a8432f8983054612e40a7850d0a0a00c418083090b0a014c1da8115137a0d9c0778667068a274c25389a480631c0432e86630a2e0bec17e8685014a1ec4289850d068600c4029808b86f22092018c5130a1a0bf417b89b101da101c2078431123e0342015c65f0cba198c4c182a3029e1a1433089810ca6145c289850d05fa0bec34a87510116241401587e508aa097406f80dd001e02a4052896d0f62004400988b112ae00c40ae816311aa01447d581e906020c242c283b5036900c632982f705e20232015c51305fa0bdc074865d0cc2198c4c0802b04b600c4458402b8cba198c0458905005625d432e86630ca61d4433089810892144c17e82f705e203b4001808d844e166c2f6403185fa0bdc289802501d900ae32e86630dbe197c4c182a3029e19844c08653018e0324451805d04a60af416f865d0cc6198428982fd05ee03b4018808d0f6200ac29e408d8cc619740f68025116100c6331865d005a00c43d881ed1161022e36f86a70d2a197c32e866313060a8c0a786850cc22604329851705fa0bec12b8f8f0fca1da4279844908a225d44ab895d018e0324451805d057a0b7c09b806501421ec404686630cba144c17b82d903da022c45881370062228c06380ea811b1974331866113021da42288957089225d427986951f1e1f9412b86df0d4e197c4c182a3029e1a1432989b1018e0324451805d057a0b7c09b81ed011a22c4018898e8ed3197433186611302095c32f89830b421da27cac6530bd93e3e12b814f08aa029c06e4f8b82a212e405381168e7f03d47c746bd8e7e1af27bdc42f04913dce17b82f10e020872793c6610cba3dca4afc6610cbe10042c885b48d2f1d5434b46858cba198c4af87e505ee0bc400380090d0a08742de46858cbe197433189830cc22604289850d05ee0bc434246e18dc20b7a145c28b129d1cf6335873c8d0b103c113896d0d0a241252ac15101c2025c34b87550cfd269623e897e8eeb072452b46d58eea1b524afc51305fa0bdc00080ec92bb0bf417b851301d11cde3ac869b8e5a1a6a08bc2a3022d0a762d0829c8d031a5c3aa87268cdf19bc34046a58e6e1dd4352495b8b9a1b243a2c75f0e89249e330865f0cba16342ee85df0b6e1044114820b124b0f5479882049243282453f82f705d20924564822f00b9247e330865d05ee0ba412282470b1a10ec2ee48bb95422ae42098ac890f3198c32f865d10f222ec4c1491988ee3d0a48bc51d0b6919f653f8ac905ee0ba433e49118fce17143f149018cc2197c32e89850b8a25ea47bc4fd0bda1cac39348bb8a9e236243cc6630cba21e2455c6630cc214f243cc54b0aaa2352342c5a11e4d1616331865d12b6197c4af854714fe161451c865d0d0a240410789f68d0b0bdc178821c8ce719cc342482585f6161432e865f12be198c4ad82f1038223243d0c54d1f1516f6330865f0a2614342db85bd0b22101a3b4c6530e7b1d442f6473b8a2e0bf417d802f014916162c286630cc214da2c2c65d0b0a059c48047018cc619840c885368b0b198432e895d0cbe257c33182f705d2082c2d08585158e16dc53f858d0a6e2b240c8867d8b0229522c2c65d0cbe257c331854712b51606123822d00b912de35087690d2912ce337873c87670bdc178859b044d0da622a8f9c860b0bec178816905b700040e041ef82ba089a02ec05d00c3198c330853480bb197433089250cc6248432f892700c224442a5805d1232167c56381eb060a2a420f5c6610cbe0bdc17881218b7a002c10e405d89660c0432e86631242018448883b30cbe249c2a584b70cc2249432982f705e2017402483690dfe1c04335866f0e721db42c282db03d607bc31888bb1156166c2d088f702c6089a02ec65d00c2244402e800f0a2e0bf417d80a502421e82259c05d001e144c28b83430cba198c490865f124e0184488854b0a1a0bf417b89f701da101c3eb80d9141210c4068406180c212cc56385810cba198432f85130a0a24642da858d0b222b2455c867d15220cc4550843d0826247a33ec3ef13ed160603084b3158e0174007865d0a2e144c28682fd05ee0c247bd837513ee03b420387d70b22036428f8a09069a3e1a259c65d0cc2249432f89270a2614342cd859f12320c24207406180ba) (ReplayFast.packedGroup 6 0x27dc32e85130a1a101c54883ef1082015c46541b5875a022c28282fd05d2257c0b4858510f2273c5488361155a126c07f83670291048e1d682291e4e048c4af81690b0a21e449041698a2e14341bc412384523c9c17e82f70a2603a4178850d024a0eb42cd802b0cc21974282844102d20a2c150854d036a214409188448543198432e88d7119a048e2e28122836b08a479385130a0a11042cd83ad05e2143417e812505ee03a40b4828b0cc219740da897901762822145c65f0cba2404091897a836b194c14541698056198432f865d0ca61f2c3de87e70fd21f8c0b482a10972094c2a68449036a18c21d6c2fb05e206f21c1c58d124e0fa42da436982a2097422a80dd0e6e17b2146c76f0e5a1a8a145c25d06d106de2c6851e82d3198432e8910824702ec506408b9e2e022a046c08d109a20cc07d8808811b023444680f51291031e29589b68117143417882fd0246198432f85170a0a0bec063828d094a044c2c881b70b6e000c0b4828b014a022a146c0c70a1a0bc417e81230cc2197c32e85170a0a0bec2c786190a8616d42518377037a0f6c045832300460292145c5170a1a257c1bc41b785e20bec0db802b0cbe197414640c78516031a146c9550f422312145c65f0cba163c30d40c78a1a0bc417e81230cba145c17d828b0226252414680a11f0a1e9444680f5136a01440de80c6851b197408989490a1a0bc417e81230516144c28282f705d20a345138367143a11dc510816501d205144fe87db111a02dc05c805d1ef625021b3c6610cbe145c286839506aa0d6c28e83210b6a0d961848378851b019432e865f12aa0a8c25c89490b360c4c01586530a0a0bf417480f5111a05140b2828d158218b423c84710eca2ad433a83950e0a24e41d78382851b11ec4e6810913e505962c88f0c8227044c0b2827d04fe297a145c65f0cba214c42688330c06044c0b2ca7904f22a1a089ca15144e09ec50b40c78cbe197446c886311a61cfc462408b8b0a21e4045408d81ee03cc450408b8cba0bec17889cf037a01e6016878b00ae1e62016c05300aa204a015c6630cba143417e82f10d0a00ac092884e80571a1432e86630a2e0bf417d82f705e20ba401580b5005a02947b587b10fca031c2c28053131e03644d6403190f2273a016c02d0d0a145c286808d029e197c32e8663130612e4151800f006225b403c808b022a1a1417d82f100ae06f446a40c78a1a00b4342851706ed02361bb88248117197c32e8663130612e4151800f006225b403c83b30fca19844c0845504ba022c046859b014e241417b82f104410236350866b0ea2197433183b30fca19844c0845504ba3e52045c14f011501e6016802b016a198c32e85130a1a141417e82f705d203bc0a288a301e603d44a7897f094e18541b34031805a00ac05a865f0cba198c4c182a3097219844c086530a26143428282fd05ee0ba42cf844d006203bc0a288a301ea25fc25384a30bfa0f4c316876b0cda1c541fa80a906c900c632e86610cc6260432f8983005602d415184b90a260bf417b808c805b00ac05a865f0cba198c4c182a3097219844c0851305fa0bdc01680ef00f2003c018896d011b0d94226814f04ba02a4045c0e1096e044a018c079005a198c32e803112fe126c289850d000a101a03cc6630cba022c03c896c81171974330866313020bec17482f105ee00ac05a8f6b0fca097422a865f1306194c2cf873d011501e632e866305f60ba417882f7005602d47b587e50a2e0bf434280a50f6200b4018897f093601e44ab88ab0026263c028805311aa20940b2808d133214ac4cf40798a26143418684068063198c32e8031099a25d401580b50a261414267896905d20bf426988a302920e5421f83d30cbe260c25c802d01de0d1427a806500f21ec403e88f303ce031c33a871d090217f4235810702060bc414440c7805602d432f865d0cc6260c15184b9029e0bec17b82f105d219ec34f80950226003c06c8f6b0fc900c632f865d0cc6260c018894f0c06031a018c03105e20ba414440c7805a03bc1a2865f0cba198c4c182a3097219844c0865305ee0bc423f871d0cea1d94316859b0b420884482403188d600ac05a865f0cba198c289850505fa0bdc17485430c2e164c2cb8249088201744ba80bb06c900b601580b50cc6197c32e850505fa0bdc1748145114600b44bf80f507661f9405b805d0062289c2a189eb0c2d00c632f865d0cc6260c17882e90bfa180c145402d805602d432e86630a260bf417b8365005a197433182e90a0a00ac05a82fd028a228c32f85130a1a02e405b897500ba00c4146896d07b6129422085430bb21862018c65d0cc600b4063803112da0a3605489e6805b197433182e90a0a00ac05a82fd028a228c178812d01e6253c1d6896d07661f94054802d0bfa0a321d9c02b016a25721d6c65d0cc60ba4282802b016a0bf40a288a301e6253c063851305ee0d9e018836581d21f92018c65d0cc60ba4282802b016a0bf40a288a30a2602e405b897500ba0f6c0188440836b3e6c2f4402d8cbe19743318983054612e40a786850cc22604329851705fa0bec2cf844d0c5a1d9c3b5876f0cd619b433886950e4a1c5435184fd07ee045c1b28825069625a41d883ad0f62255c052873b005a003c45887e504b60382064c3db080d0236331865d000a))) (q (ReplayFast.packedGroup 6 0x165c1f34863832e05ea429c197046e05f2428cf111e0907461e0858a82f30b9417981d1032a09240bc484f95620822426c5211871211629f8f7e908314846ea483383a220960ca817a902703fc0ab811b0a35203e1f883d49013148c6e347e983ee076a3f3c32d0641187619883208c37187428e861a8fcb08c40ba47e3948a03123edc6ab05bd1f2e2918c2e8f7b0cc419147b38a42365a3d8c45b0bf51e962928d8e8f4314943ccc5231b191e2e18c87819e260f523afc3e907a91d560bf817b027a1d461308248850b0a0c14244cb840a02ac1ea4285850a0bfa159c4cb05660492397c7511f3218b2396c37b06491ca60ea817a8e430fc410989248e3f07542d446fd8d861dea1d6c2090da21bf2091c15102450da622783ac854319641b4429d8cae0a820a7c6590539045e0a781168bdb19642f645eb8cb217aa08ac14f0229191632a86448c8f195432346438caa190a048c153012117a632c85e8812f054c04b409382a6024a070c15101c103760a880dc81bf054406f462d8cae18b2318c6570c6118be32b862e8db71cb438f46ab8e5a1aaa368c6db0da11a4e36d86928d231c8434846898e421a2238cc7550e311bee3aa86fa8cf31d7c33c44fd8e5e13f2393c72909f91c9639384fc8e471c9427e46e58e4613f216fc6e505bd1b8e37182de826b053409a409582a6025209bc14d026d1d262a187488eeb0a9c7be407982a601e2374c65b1f4102960ad80a48147056c05140a182b6028208fc157023d05260aa8148828b05540a2458b8cc6162a076c15901d9039e0ac80e681d3056407446378cbe18da328c65d0ca117ee33085fa828705540a1414782aa051a327c65d0c9d193632e864c8c97197432546358cbe18d2319c65f0c651aee3aa86ba8dcf0b7c27e8f2d0dcd1b7636e82de876b0b7c37486e686c304e404041e3882611dc79a41dd83ba0b940f1405d80ba0ed41b047698b22147a3a9c75314ad1d9e0bb85368ecb2acc2098aaa8ceb165c28f405d80ba198432e867482d3197c32e8168890309cc799444d889a128c32f865d09011d4e540822d15a11d2632f865d093e164c30b47479e221b2239fc5a712ed1cf613986648e6f08a4208855e8e6b106418d473388f60f62398cf1514e50176330865d0e6225ac02e47318b82171c48a471d89360d6a378c6f10ebe1b2453147158cbe197424c86168e270c6c2e586f50e0b1cd43a44667893e199a33ac67512c51b163628ad08dbf2a9c36f8adc8dff1bfc0e281cb14e51bfe3ba8a488dbf104c56046c59546104c55d46b984fa18ec23d89488d4f198c32f802b12fa18044a146a39e7e05d225bc65f0cba12dc25189410bfe24fa33dc67b06351a863a387328d3f18ec34ac02d0d0b151c01546838c76182a25bc65f0cba12dc49e46818a422af233dc6f30c7615963a387330ac907360e686ab0e5a1b1233ac9130b862582338c5c31e6519b63058f5307b119ae09c80d48ca704e40824615876a198c32e89350ab624e22c0ca7705f60ba417b82f1148e16047b245d991ce180447845c58c7615921b0c6610cba0d842e285c30b82237a2e2c65d0cc20d8402e85c511dd16a609c80868b071d7c398455f9e8a05d22aecad7157e257c54d44b792e218044b944a38c0a180c0164481889a259c3008964889b197c32e8933127217fc49b4449917a203c029879687eb181446343b7917e180446843b58abe157401543b380da01bc43543ad829e02a412c80e086cf16a428f436191c223d44764305878a12f428d42fd8cb6160a135c65f04d616bc2fd412582ae0492150c2a30c5d0a2e27f850306ed085622c84e7077e146a0dac211042a3282091c25d08aa13f434080dc805b00b41458001000e048a016c65f0cba3e24016885282d3164c30c402d851600b432f865d0a26143417b82f1081e25bc0da80ad02d106d632f865d005a144c145850d081e25bc330898505ee0bc40da89fa851700b432f865d0cc2261417e85170a26143417d82f705e20014004800b024a029411380ed10a61ecc48387e9014e27ec4c985a3002625bc186895884b71ae40b94123805a197c32e82fd0a26143417b82f1044e03b4091840f120e1fa44fd80ab12dd018619880608063165401841eb84b6062a0dac5a302d308844834123805a197c32e8661130a144c28682f705e2089c20789070b4625ba090c74101171cb4341407983e20eec049402d805a003c2cd865f0cba19844c2802b0cc6194c17e850d05e2001400085bd024a214c0a7807912b214f41db8451004a00843f487b304ba07c42f687530eaa19fc04b8051060a236203cc65f0cba0bc428682fd00020494429814f0006003c2cd8661130a00ac32982fb004e008c3f487b304ba11540f883bb0bda1d4c3aa867f012e01440e088d8805b145c28982f705e2018403c85bd068600b4003821c80f3018402bc30d03d500c6330865d0bb900b61d6808b0cba145c28682fd05f60bc4092802d0242161401880790142029409c865d00f2001400f80570862033a090c12102d100c601885848243198432f82f705e20c3c090402d8a1a0eb417882fd024a06d4016812300ba0bdc174816904921634330865f0b6a0c247c8402d85fa0bdc28980e905e21434092865d0a2e0bec2c2887913ee28244e7802d00ae001405289a301b21e0202bc8791572) (q (ReplayFast.packedGroup 6 0xbc4174805d0aaa0a2410f859512d60e0c32f82fb0372230c0d789b10c7628f22aac21f00ba2ae42c08554843f01741c1802d043e16342ca8abd0c4a2ae210fc02d0056087c2a38ab8843f00b402e83830cc2197417b82f105d21644144869514e229fc563867d04f61c044a9821f0b4223f22dec625159d16062c686808abb18ec542455592da2aea2a7c9b5113d152607a88308a1b28e455c8a910cba144c28682f705e227dc10e840707de083c481444d8a82147a02ec05d035729c401c89cf000e06aa1d7c8e911d617fc47241ab9472198c330852b0a522a4456380570a69017628f838300ba0bc41748289035600bc33186610cbe0bec2a08a8114e609ec1d78625159e16dc22688c109473e4c0dc444d8a8e0ebe02e802f0a8229cc1c18a8104f60bc417482890356197c17d88c3037a197c1c1827b0cc625342a4802f0a820dc478c43858ef20bf20d5c02f0cc6197c28f85410b7a2a04539827b0356128c4a6854f069a0d3c2268947099e1c0432f8663129a0ebc0178541068a3d3447486ff12020e12251c02f0cc615342aa802b125e17fc1a786a680bb147c1c1805d094617fc34244a3805a0e0c02e84a3005e198c32f82f105d20a244a68559126e0d342a4c5491261044e1c1802d0c761c04089451785122532089c5251481017629083830cc2197c32e81130bba1a7c2da85b707d2082c2c0805d150a09ec48d85230ab9017632e86610bba155c01782fb05ee0ba431d802b005a145c2a686df048e076c02e8731869a147a36fc02f0cba0bec178851f069e00c446945818aae0e0c017865d05f60bc44b5802b005a145c2a685810a3e06e41a788d28227044c29186950706144c282863b0aba2a6c1e9806108791a7e1c1869f15ad044e20883830cc219742ef8229022629d45418f43157a3cac122c52512e9044e330865d0bbe0bc417482890aae197c286850505f60bdc2da83e90dbe076c79582451302032c3988927094a044c47249278a26143417880fd024a002420345d98bb200aa398cf2b0aae071c529892714951b7e330865f1ee616da2dec02f0a821cc21c1cacd0b7a24b45538acd0cc6198417d82f705e20ba429a83270a46149454e8a4312be25c45608a870d6e0e0c37b86df063125c633086630a6e06043808a5b02e608a4793897092e70e541ad492d959a148c4b94893800e06e2430c4dd05863e0a3b2c5230ec920ee41d889301e624b23f6c49d01fd1cee3f6886101ee217a2dec52115b116163808a388a2f26942c2402f8a2e16f401780610e76149451745bd805e16f4291851700c21d962908a988e77148c01745bd8a2e018433186610a6e059c2de402f8e7600ba1c1c6610cbe0e0a39dc04714e1145e28b873b02da198c33082fb05ee14dc29a8029033d145e33186610a2e144c29b8535033a002c1a1473b805e0bec17b82f105d21cec0238a468e7700bc3808047154900c638081b8805f00bc3808a350a4a2ab2017c9cd0e76070c4de8a510cc61984286850505f60ba454f81db0a6e14d47a08181064e0dec0b88f390d6e147429f86f70632266420880310eca28141f3802f06c2129a39dca510cc6198432e873b139a2a7c53481c70a6e14d45578181064e15dc2bd851d06f60c5c37c866902e608a42ef8ab3045a29f239dca6914a226f433186611306273454f85370a6a060419381710d6e1bdc18c8031140a16a40218a1c8063104420a8419155600c4559402f8a2e144c017873b00120d0a4e6c9cd1559260e4c18aad0a2e14141d289cd80c22a324c1c9bd14a2198c32e857b07420dec4c149bd93c200fc53449b5928e03cc42549b1959206bc52049ad824e070c04349a58056152c016466d8c7619b24d1c49b06b1267e441887301761efa362c37106ad153e2a7854d126112de2828513087a1b1425b8ad49333198432e85dd08220c624c9c63b159d263e31d85c8930b08b42af49839e822a7a4c0c6610cbe16342da83e914da249c52f496b92d629ca3b2c765153d1d26331865d05f60ba40ed81d9073615d20b4c2f105d205a43a482868e2b165c38a497f8cc619741c9857492fb09240be45d98cc6197c2ec497b804602924bccf990e450486374812100f125de07e805900fd25d63808a3e92e7018454e497194b62b741168a8692df0d2c250496d957e18ec560496b94f218ec53b458194ee18ec38085808ef312cc3bc42dd84e6186a0a9c1530e4e1c943378697012a0b7407049698976129a4b3c2b1037925960fc858a92c70b440a3496193ba277c28d495d8b2e12741f24959810e02044abc1f70149172e2f385ca92ab1d1c102494f859609224a0c4ed074924fe09e81d3010d24e606a8935819a248622e80ec8db718b47cc8f788db31b6c36c491f8a7e147a48ac49d10f1244e117820892230dec18d4907828a021a482c9cd13960bfa480cf5105f923d6116820491e714845f441fb83f6162a478c7050d6923be066845d087923b639585ec91cf105c11880c491c3104c18c48df87820c8246cc19102f5235e7b6864691a310041f248cd88623e1c19183bf064621e419a88a09197165c1f283e3083a2282463c38b0fcd22f63108617055618da458c2650bf522ae1998320849f148c6e1424b849e0b8c12548a38b2e0ccc19a88a110f20f9421483ff0a35228624284910a35223620083e290f3) (ReplayFast.packedGroup 6 0x145417a815505de143c17c82e702b202a4053852b136e000c0b3898d11fe036420389af019e1044218825b138d003e00786950a2a0bd40ad815502ae143c17c81590f0e1ee4008880b0d3e070c353822902ee067c4dd816702de26ac40d86b701b202ac37b89af106e033c203841108620c644e346a782b2055c3dc81550fee033441080b7135d1a7e0ab81550fee056c34f87868d2b0bd40ad815502ae0be40ac800b000a00244d5898d0d2a1e1c3fb87b901b200444d7880b019a067c0bb869f80fe1a9c40b4695800a00244c6869f03021a5234fc005001226344d5800b05ea056c0aa82ef05f2056434f80d9014e26bc066821d0f3a21bc453819f02ee01fc46d86a780d626a234fc00900161a9a34ac00900161a5434f86a793560b9c17c82f505de26dc0ac821d1382083c3e7469f93560bd40ad82ef014e004410e879c8d2b26ac17a82ef02b21a52027c2f502ae0bbc17c82e702b2013c0058009136e067c4d5898d1376060c40586958f8a029c10e88a6809f145417a815502ae0bbc28782f905ce05644e28a4d133a001c516819f13de060c40588590f8a03c406c80a91432280c45780ff0192033a026c15b02ae013402787868d0b098c0be40a187860282340c26704be05f233ec1390ca619c607e84c1024906fe19b8320837706ec17681be888f07c41dd82fc8887111c28084428ccf116421e466388be115c191457b89fe142c1d44579872a0d5a17fc3250af215ec29f82fe8cc315041cd83568cbf08f40bf465d882a0f5225fc4bf0c6918fe0b3817a8c7b0644132817c814307dc03d80a08c43186c310858f0c6d1866190832502d3137c0b4461792f218b230ac4c9024917a60ea817e8bb306440be45c388ee0f622e0c3bd075116f6276864e8b5709b406645a581b200722c2c3e90b71126624c88788b0306640bd416988b205a22aec36f065e015a2aac1910a75154e20a8f348aa30a2407e451b89d6050a28bc0c50636144e34986f88a1b115c282c4e700ad13ee2ea88b0896f13dc27c84fb0c020aec36d4383886616541f1430584ae16842f442ff89d20b3c2ed864c84e311a413880ec8403080405242fb88b2119c06842f78ad2162a178c58b05d318d429f82dd9efe18da148c00102490a3e21d8324850b16ac157851f0a7e18d2129c33b0a75091625e84c307c908d60cb823902f900ae01588a2844b00ac46642238056204a10fc02b1195085601588a0835700ac142416980560c12030c02b042901760158f8080af00ac28d403180560bfa017c28f05c20a42016c22505d6088a015c02b005a163c0d5805d1e3600ac016858f00ba2a0c017854302d22b5c0188acf00ae197c32e870114b2199c0e3822d0e7a186a02ec521035500c60158f3b06f6141401785430e2a144c0b4897f087a0174016858f0cbe19740308aa114fe22ec563831b1e6a1bd423582dd00610186017802b0a86198c32e85770e9200b42c7852104890176015802d0b1e00bc2a187151e11015e0158a71005a163c78e40318cc2197c558870d040e0f542d1873e805b00bc01585430cbe197417882e90c2e186424f8286805700b42928031005e017428e86630cba00ac2bb87490e0228aa018c02d005e017428e86630cba00ac2bb87491e720e6c01f85250e02275a016c05d0a3a00ac0178f39073629c401f89e4805700c4016802b0a8e01740308031043e0f4c53f858d0cfa198433185350e02015c286406185e20ba41448060822711ac1bd835a80c300c4016802b00c2151c5634061870600c4016811300c21894538827b14fd044e2de8ac280c300c4016802b0cba0bec17882e900c22b1c53a854d118a06e438081db14b2071c47540618cc2197401889530b3a00b2018c38300ba198c32f82fb05e20ba4018858d051201840898a7114fe2b1c13d8235129a156c47485290b0a076a11ac11314e20e0c02e803114fe09ec10f858d158e0bc417482890cc20bdc2ff891d0b4a088447d411380ba00c417882e9051216341c1823502261804017866305f60bc43b285530aa223044978371037908d62a3811380ba00c4089858d0a423e32089c38300c218fc31e82f105d200c4144821f07a600bc33186610cbe0bec4a6855b0ab223a449b81db03be05b4032839500fa222c3b3865f0cc225442df865d0a2614142f1890b087e094c05a8235026e1aac36b406180ba00c42c68f0a806300c456881130b86170428b8ac3043e0f4c1c182f105d20a242ae8f3308d6148c25b80611529044e28b811300622b0c330865f05e20ba4144854712a1145e1c180310a2e25aa089c03112d60e0c089851784f62a02089c03115a2087c1c186630cc20bc417481130bfe0a242ae894b0b8219c2089c6630cbe0bc41748516806325ac1c1802f0cc60bc4174863b15920a242ae827b022617fc2a386a7006218541a58551125d00c61c181130c762b242a982fb05d20e0c4b5863b1592157413d81130a8e0bc414485d903b6198c01888c0822725ac1c1863b0aba09ec17882e905122b24331865f05f625342ad811303b623a210fc05d0706087c2aa85910b2a1a042c08ac30c762b22340c99315ad160610f805d0aaa16544b583830aba09ec31285808abb1574540458185e20ba402e85550512165410f86630cbe0bec17b894d0b021c040ed824711d2242c2ad87528b03)))) (q (q (ReplayFast.packedGroup 6 0x741c98a64803b00fc52e804d000e00241a880c905f20b9c23581df0039019e2918a18803b00fc01e815502ae05fc00e827301fa284a00ec22905ea055417381591e66082420886cf019e1c3c12483d7036e1cf41f78714801f01341a5835105ea0bbc17c82e7001e15e400e89d9007e291a00ec04d06960d442bc839301921c0417c82e703c20f4c28a82f50a1e00240038001033e101c2a880ad02b6056400e89d5145a265c0e583ef114a1f34008879a803b056c033801d0f2a1e6c0c181cb132100761e9815b003a0fbc0e5899d03061e4a033c3d302aa01a400e83ef0396019c4ce818310a901a60aa80690306216c452852b00d501a60aa899100d2019c4344551952614ac51d400f8192018c52783d30a2a0bd40ad85190a1e0be40ac804900122a240038001033e28c44f8840713420d0c0c183ef001e1e5400987c6862b0c54544406394ca00e44e3404d8aa2056c0ab82ef05f20d3c02687011126018a025c04b001d1cfe4d7803914011546064873f07a6141c287874902ae055424f85508e933dfc252473f8e7e056c0aa80810e031c044d4803f137d1cfe0ad81550012020439f85270a462b1239fc5150a0e14642878961007e298239eca970a5228b238ac3ed13f1154617782e70aa11c0601c803513b51bfe29589d48dbf105411587208db70c9c0c0853a88131024188404d82b60554040404b82b6055c02687a7009620d236bc15b02aa1abe1ca8080862b14ac51840c9862a1abc02180390dae002436d80c9143d1b6e021849b1432148c51146d785ea0bbc17c82e7120a126c4d946af862a29ac24d8a13006e26fc0048a610a4629ba34fc00700121abc02386d6862b05540ab82ef05ce1a7c36d8047062a29aa36dc15502ae0bbc1738aa9062b1fb42a84203862a080a36bca8b0a5628ca357ca610a5628a2353c20f040d1a7e34f8a670086286a34fc045008e284a34ac5ef0b6d0c5602380391391080e4df803b14cd03c6194899a81930bd417782f905ce00e424d890500122a3c2918ab6803b145428385190a1e25841f789e2801f056c0aa815702b21a540078007003a1e1c3bf878f01e202a43d48315019203fc3d680f50406286218ac15b02aa1e3c0ac877f019e1eac05c89ff0a56280a12dc6970dc1093626e82c3026903c600780070d2a02b64f782ef05ea0be417380ac803b003c003869505ea0bbc17c82e7003a27bc056c52b13d1013e151862c803b003c00386950a2a141c0ad815502ae14642878159003a1ee43e0806701e209340278961143202b40408a0314c2011c545849b072a2a3c544843f082a1f7a126c15902aa00743e081570f721a5400780f1000e14ac50880ff04b61f741f7824d146d096e0aa815701fe14542878407049b126c51980471451080e2958a1082df14ac4ff40ad82b2055c3dc82f502aa0bbc06780c90fba02b410e87ce80d71454283815b02aa146428781c300d6080a027c15902aa1f040ab87b901fe1f8407a8a18803b05640aa816f0d2a003c000899d01b2280c0668011000e007428a850705ea056c17785190a1e013c53d821d041e21bc453806702ee080e03f896082df003c00380010a560072034c15b02aa070c034807f1321031e2f7853a803b0bd40ad815502ae0be40ac899701b200444ff80cd003a1fdc405819f02ee01fc0638816803b05640aa899701b227fc066801105ea056c17c80a7003a229c437819f02ee01fc46d80c780d6275200ec2f505de0872007c69505ea056c0aa815705de0be417389c304b6003c3c787f70d3e21644d580a70a5621bc0b389b6801f26ac12d86950a2a0bd40ad815705de143c0078787003a02a405387a90f3a103c2d885550439003e34a89c305ea0bbc17c82e702de26ac007825b02aa056406c89af019e104418a400f8dea2ac412d869513860bd417782f905ce26ac29589b70006263400780c7049a270405382028d3f056c0ac8181002200cc4c6425b82b605540ab81590efe1ee43e0801d018e27043e9824d0d4e090c4d7825b08220c8c4e3869f062e056c0aa837b00da02044d446ab86f6020212dc0c300ce1a3c4d486f504b51a9e0ac81570f7205543e0824d018e1f4c4e086af08d60bd41738249019e104479989cb0862271c18c869f909e1bd2126c15502ae09cc07980fd1365031e00e8229018e06040be40c782b2055411480cd135e093400e81910d2a270c17a82ef05f20b9c063431580ce26a412dc15b02aa02041bd89bf062a011c4e38395139109360aa815910b202dc3e2401d9356056c0ac801d006626344dd86951386145417a850f05ce1a7c355825b0dae093429d85ef0d4d1b5e12d86af003a056c0ac8033131a26ec34a869f0d56270c17a815505ce033c06487dd07de272c1c182468193145428780c88d5f05640aa87c102ae03fc3f080f51365096e00e815b02b200cc4c689bb0d2a1a7c355851502aa143c05480d9135e033c20886af002222bc12d84070862271a357c51505ea056c28782e70f52101c21982468d57056c0ac88a90fa600443cf469f82aa056434f46a7881e27441f987dc803b26ec0aa81591356007434fc229019a26bc11589c0803b06040ad815502b21a7c3bf87c1003a070c035807f1351007634a89c305ea0bbc17c82e7003a05be4c68003018d007600e86af02dd1a7e0c086951386) (q (ReplayFast.packedGroup 6 0xbbc17c83af113e0a7431685a10a9a21c439d819d82c606e207ac0130772037e07080bd8212025a055c1550cb6196444d852f1139023e0a9815b02aa052c0ab82ef0a1e20043c482b9011e212c31b80bd0b5e16b440e883f05260954055844f1312034c406852f108e07c4370869701c2004c299883881a700440f6825b01c102f60ab808f1096054c424825d08aa055c42486590a1e0bbc31a86370b36055440082b902b61e240a5851905f221142f6858b0eb6211c0f883b5052a0a4c40884a31039024628382e70c1e06dc37f408f82aa055c40082b902b61e240a985190c460a64047884904ba1154048861b017a07a40f381f110222064423856d03f502f622a825d0cae055c17a814b05de0ed43ad85ed0b361684110881c8123055c0aa806d0a0e0b9c56580910c9a02340aa81571002137432b815b0f12052c05e884703e20eec1da86e70eb618ac2f640bd82aa055c40084dd0cae056c3c4814b0a320be42c585570c8e1ddc3bd877d0e560ed42f681e70c562064361856f076220f2048c65702ae056c3c4806d02aa052c28c85bf0bd61d3c3ad8773076a07a40f381f11022206442381fb0ada155c321808c811f188c0a9808f0c3601b4565815702b61e240aa8091108e152c2a6883b102202f44d38013002220e4299880c817b146428780bd067a3d2205ec15b05de0be40ac8033033a0b6a048c15702b61e240ac852f0a5a20340198011134d023e31185150a0e0bd4173808f0ca219342fd853f0b1e187a047c2990cae05540ab88010572056c3c4815300da052c28c82f902b216fc2e985d11046034c05b8251141e19242c58847140207c413c86dd0daa08ca036c50702aa055c17381590bfa01b432680910ba61744069808f01be09fc0a980f501e6210c41180bd140103d60aa815901a621dc44c80bb1401037e0aa815901a6143c17785fd0c6a22144a3893d121202f450386250bde282a047c5fd0a0e0b9c32685bf0c9e143c177863502aa052c0ac846f08f611d413b83b70a92195c04780f50a9e267c441844b0e4a1c6420d408f8cae05540ac80d302b6052c0ab87f50f0a207c41480b704a20af4225841b140e1c6c38b86290d3a1b74372808f01bd09de0aa81570bfd0246036850f05de17f431a815502ae024413b85ff81f603dc301880684ef17f428382e70c9a16fc327815b02ae167413b854f01ea1e141dd83b1105a15ac413427784ee0eda2edc15b02aa1e340f888868b3b05540ab888901ea20ba2a4c15502ae15222a7c15b02aa1e341dd83b1110e15ac43f43b782aa055c0ac87b701ea1efa13bc47508de052c09b427580f2042406e40918bfa141c173806d0c9a16fc327850f05de18d40aa8157012209f413a8277076e153c42480f31139153e0a985bf02b6052c0ab865904ba11542f5874f0eae1d6c36a84b3076a153c09b859d01e6136c26b812d0f1220f4421823303ce15cc2ed88148b3b155c0ad81550f22111c0f3889b0ada21aa2a7c55702b605542a780f30f22111c1d8889b0ad622522a7c55702b6055c3c484470762211c2b5883c876f09fc28782ef0bfa18d40aa8157075e212c3138a6e875f03cc25c889e82a705540ab81590f8603cc3dd41378cb2097422a8f6e8123155c0ad81550296055c0ac88850f46251c41587d9128a195c25c825d08aa17ac3ab87590966111c4a1856b1266136c1d886c280db143c17785fd0c6a056c0aa814b02ae14640ac808d0caa153c2ff88850f46251c41587d909ba12e409b859d03d207c40f681e7076e250c45683af03f614bc298856f128a24ac499845500260ee4036872702a619bc08480908b3b055c415850f05de17f431a894709720a8c0aa888509ba0b0c0ac87d902b61e8c32a814b0c020ed43ad86e3128616744a2852d12560ee422986e68b3b143c17785fd0c6a251c0ac87d908aa16742f646e382960ed43a1815b088e1e8a300c155110a13740ac87d902b61e8c32a814b04b2097445689450a5e250c1dd853305fa24ac3a084530d8504de28782ef0bfa18d40aa8157011a153c2ff882b128e0a8c44284dd0586056c3d186550a320be42ab858b1286156c0f883bb075e05643ec815b0f460554442814b05f20b9c0ed81df00ca04dc4848177115a004412c8095812a19bc3714137816e09443ed81368a9f05540ab86050c02153a2ffc15502ae17fc2a4c54911151cfe33180568e7b1cf464383ef1b911cf61f683f118f91c5626f843e8e03118c07646ff8c9a2114328469f819613ac0a245518806101402b450d848617a218ac323077e0c92101c359077a0d6a0f0c4bd06ed05be278864c81e31c7424d80c98a3a0f9a056c543117901ae1de8597048a165c43c850d07c901a61f783d680c715041ad400f801e1a7c101404d866214e2025c1910a71003e026804b0012003c1bd80c908d601a40aa8159003a033a025c46b019201341a5800f00c6012c035837b02aa056479a8411082a033c0b7406b80722982025c37b1e6a104420a83130a2a055428c8159019e26bc501800106862654194804a80c7003c026834b00c501a679a84150e7d018e00383130a2a146400183430096018c01c80f114c1018e4e18329131900762088f34801f003c38086d700c5003e0048007001e1b5c18a400f8012145428780070a0e146400786ff12c1003e026800f007e) (ReplayFast.packedGroup 6 0x144267887f0122176c2668883076e013c2ce845504ba056c3c681570fea141c17785190a1e0b9c05486510c9e16fc2eb85eb0eb2029c43d831d1282150c0db86370c3d02a604285db02aa221c02883b7009e167422a825d02ae1fd4258815b0f1a01b42ab80ab088e15243a087390546022c7cc80bd053a166c2cf85a10a961534440886d10fa02a439d40918a320be42b5858a809f03740aa808500a2055c04880d3009e13342688883012a023206ec155010a01b40ab82ef0a1e195432b898b011a09dc44540d382aa02140ab8051076e113c22584531102220c43d8095011a014c29685db02aa221c048815b0f1a0be4173853310ae004412c80970cfe022c35d874103120bf40b685570ab6076c433405382aa056c3c681570fea1464287804900a60d9443e409182aa056c3c683bb0772221c296887a809f01440aa8157010a1fd4258815b0f1a0edc0a586c30e4613f43b786bf1eae1c0c339869d009e221c297852d10ae21ec0f6825901e9013e028815502ae02143fa84b102b61e341db806d05de1464287857f03e2013c2cd86370a920a742a5854d10fa1cec0488881015221b412a8f8b01ea01241b2887a815305540ad878d05ea0bbc0548049012e0044113816310ad02a617785190a1e0be40e0837902c60c2429c409182aa056c3c681570fea0bbc17c80a90b4e045c4368049038205740b18857002209640c5404f82aa055c3fa82ef0a1e013c44586370b5a220405483f70a4627d2047c3850c8d021607c805182aa055c02888850122250c04282c3057e023412d88e4810b055c028882b02aa221428c82f90122250c2c580ab136a0a8c25c855702b21f64042894508aa0974047815b0f4601b40a580d3011a1374323877b0efa1b0c1da83b103ce24cc2b788e481a7146417c858b02b61e8c0aa88850296096c2b588e51266079c26d83b10dcd02f639785ec81570bbc28782e88123056402887d9010a251422a825d011e055c415815b0f460554442814b05de143c17c81f1077602ac4da86350c6e024405e829b053e042c08788f9117e2954008819d115902460aa888502ae0b0c048808c817b02f41dd81f10dce0b7c086811101161a6c03c812901b902f60f880bc815707c422a825d054602ac05ec133026204b416f808b0d3609d2055c2a309720eec0f8845504ba1b9c27e812f025619cc03c810902450216047805102b21f640ab882b02b61e8c0aa888500da145417a814b05de143c05e808504b2094412a88ad121223e42978295128602341dd84dd015618dc2fd8533136a16fc49584b908a62182055c1590fb2055c4158155110a052c2cd85b10b5e24ec4da84b5089e185a047c05102aa2214036815705de143c32a8657131602344da860f05b9021602880d3017a02140ac87d902ae20ac0ad87a302aa2214036814b05de143c17c82df1ef21b84045869b014e3e6435d892b015622b400883691276023c31b89b50a5a12e414e818b128605741dd854d012e22fc02481c08157014406980bd010a02aa069c155110a055c16182bd011a0a5448440bd82ae01444158155110a0bbc287829b054623e416d89b4815705643ec81571056056c3d1814b05be029c299892a814f1a6c045845301e9023e2cd85ad136a12e4316408582b61e8c0f681f1115a14bc4a1405180da056c0aa814b02ae054c04780f3052e1e4402884f309f213dc227844b08a6115444b8899112222740428095011a029c05583b503da07c442e8531113502ae0aa82590a662172053c51505ea05543be87710c8a16fc2fd859b0b5a08ca04ac5150a0e0bd417385d10dfe17ea042c15502ae0ad415d8877052a0232028c155011e03cc0ad8791052e054c03682f50296055c17780ab10ba00440f6825903d20234042889b0cb60eec04a82b510ee0a5444e805114aa025c053867f10e21cac35d85ed03d6166c0f7405184b207b4008815502ae0bbc17c804900a2042439d80e103821a640ae86bd03d5025612c81ed00220b7c069808b017902160ad81550f22052c28c82f90b1615ac12d8895010a21ac1d883b3056e261c04a41e982a609640ad815501e61e440f68011052e052c28c82f90caa0aec06983b505be04243be808b012e13d41dd86471136155c2c540ab82aa023c079815b0f22054c036814b02ae0bbc28780ab03d20b5c128825d04aa21dc44e88710a5e226c1dd8295011a09ac2df85d511321354322877b0d860ebc16dc5af0c6d09ae0aa815701e60a54046815b0f220eec14b8515029609ac45883af113e186c2cd8adb0c5a1db43b784b30d86190422342958a2a141c17385d30dfe22c20f4c08f01e60554036815703d20adc15a82bb10d621dc046817704b6226c14a889f05b6106c17a82e7048d106e324833d8a8e2b2a16dc2f905ce076a14ac2ef0a1e18d413bc0910c6d096e28c82f90ada162a0f4c08f01e602ac0ad81550f2201b40a5815705de146428782f903d2079c0f8886b11360bdc2c585310aae15bc2b68891112a023431083b909b218d432383af0df907a604780f30156056c0aa8791052e054c0a586e105be1a5c04580f5112207a4299889c846718b444f41e9811e03cc0aa815302b61e440a580ab052e1b8434b82df011603d4448853111360ed43b8875b05de143c0f486370b3617b20f4c08f052e03cc036815502ae))) (q (q (ReplayFast.packedGroup 6 0x49c040414585a20512113c4150631080627f8509087d07c6270896883df10c419141ed81ea015c1c3835683d70e4407a41e988ae103a0f3cf3107a9070617282f3032a25f20dcc5110889067616985de83130b1401840f586da03d20b7c39108520c920b4c3290631058e0bf875102f5056e0cc817c826f04dc111415986b6080c2824153846e16ac0be414b858e05fa09bc50b0a22103a074c26301d104c61f1813107cd04ce1688148814707dc05141318976103a097c41d066a0c8a096c2d30c9d04ae1c9812386b618641ab4117866a109419141138976130c1ac411188420f8a087c31b02260f62086c3370645042e52280c2821310ec1914101881a142420540fb8be614f207bc41504fa11ec79940f586e6015a079c27d08f6246a070c16906b5037e162824881bb0cb42ae40d38b22223205ec53f1ed102ae0f982f681530b3434f40a785aa05ba04bc45b09f502561e782008127086c0b54091895613fc254408f88320c62046c24302fd022e17982ed04390216271864e80f312e4318406f8c1a147a036c59111a1019e1cd806280ab18ec2e6401182aa055c08080111446284c02a803913650156004806680a717bc29a40518bde14da027c7810635004e20989848023056c0aa815700da014402780fb01ee1e0c009880303e20eec02980110aae015404682bb011d0156008855700a6055c028804f01f6056c0aa80f70f06004c40183bb0cb6052c177850f00f2111c3a086c3095e12b440387fd0c6a18dc30783668023014c0ab8051009e03ec0ad815501ee1e0c0098803077607c432d81590f6a01b428a82f505de146428780550c6e201c25782990022023430d82bb15962b4c2a585590ff21fec037844f0896114c22a87fd0ffe1fdc40283090bf6173c398837480df05540ac81570f6a14540a586e50dce1dcc128825d0c8a1fcc40285bf116100460ab8051009e03ec0aa80f700de1fc428782ef0c6e201c14c84af00a6056c3c1801310060eec0f8865b02b21ed403685070296146417c82e70ca2193c03c85930c3e1c8c39385431f3219bc317854b0a9a1fe439d8377037201240b1809700221faa037c04f02aa014407d80f702ae143c1778637100e0a64257805302b61e0c0098803077607c432d81590f6a141c0a582e704aa01bc32885bf00f21c94373872b056a0c143f98295100901e60ab815502b21ed422584550ffe0254402406f80a2013c07d815502ae03dc28782ef0c6e201c009880300da186c19e405580a6055c028804f01f6056c0aa80f70f06004c40183bb03e2196c0ac87b500da052c2cd8055100e12bc14c862d0ede1b0c227844b08aa1ff43ff88050b6202543f8808d04aa12da02ac59b00a6055c028804f01f6056c0aa80f70f06004c40183bb0cb605643da814b00aa16bc2d988050ffa097422a84ad11ed015628782ef0c6a014c0ab8051009e03ec0ad815501ee1e0c009880303e2196c0ac87b500da052c28c82f905ce1fc4149825500de023431082bb0a860b7c1da808b0efa191c2ad87ef03be019403c804906ee06f43fc80550e7501be28782ef0c6a163c307851e80a7014402780fb02ae055407b850705ce1334268847308e2133c3ff808d0ff602a40ab8051009e03dc07d815505de143c02982990526201c3f882850c6d014e027805101f603dc0aa815709a2023426787fb0ae61fbc15b855702b21ed426687ff012a201412e815b0f06004c40183bb03e2052c7aa401380a2013c07b80fb02aa055c28c82f90b16004c26884cf011a15ac3fd401380a2013c07d80f700de014c0aa81570a320be42c580ab100e0a64257865702b61e0c0ac87b500da145417a814b0d861c943b786bf0df618b42cd80850fee004c19583010122201429785fb0066269c324861a8123166c0aa81570a2a143c2cf840f0ff902162cd815502ae146417c858b0156201c0ad878302b21ed417a82ef0a5a14c440287eb0b4200440f681eb03de1fc2037c15502b2055c3da845308aa1fdc296880480a7013c0aa805101f603dc0ab851905f2162c05588070532195c2ab815b0f0605643da806d029613d41d883b90ff61fdc048856f0a5a02343f788050576079c12e88d6809f0144036815b02aa052c0ab82ef0a32143c17c83b7010a1fd43c680dd009e167412e805309ea0eec1d8888710fe162c048856f05e2155c04688670a920b040f382a311ad014e02883b7009e167422a825d01ba05540ab80850fea12c40ad878d00da052c28c82f900a6023426886c309fa1dec339869d00de162c2ab864705b203d405e887b002214c442b406f80a20edc027859d08aa052c0aa8157010a1fd425880dd00a6023426886c30e821d6412e815b0f1a221c2f685210dd1014e02883b7009e16740aa8157010a1fd4258850702960b9c05380530ca216fc09b405381ba01441db804f0b3a11540aa8157010a1fd4258814b014e13f434e86730d861d6412e815b0f1a037c43f80d304b602ac43385ed0a92079c037859f01ea024c440805310f5034e0aa80850aae037402883b7009e167422a81570fea12c40a580a70d861d0406940df8aae037402883b7009e167422a815502ae02143fa84b10296029c36187410122034e44385db05f902f634e867301bd02a6328864f0bae02a42a1851e8153141c28c83a5085e2aa2053c08502aa) (ReplayFast.packedGroup 6 0xfc410980b1076511ce1f8847289f3090c0be44db89b634ec69884771a5d136e369847d08f6376222ac73f07550566089815888970f042b78964869712f41a584a687db12f425343eb9ebe03121d8c4430882116419043af8b220f921b3c2cb03f200c2055c19102d602ac46c42f5884a03b4066415988ae056215cc4bb08ae137c02b429388ee181a140c33311be14d212ace55039637fa0f2c3ed075d062e2918bf0830f148c58f414d8a462bba095c3950535036e11583d306020bd406d8415076204ac28e85410a86149c22a85230d9e1d2c73d8e811cfa081416e820b050104ae20a815d0456191414a86930cd21b440a680c3018a05cc0ba82050412095415c81e500e204ac128878b09b60ca409a818b0d761aa2095c3ef07da08ac1028209052605cc0ae800315f227b40c340db85ea04ac2a0854301b6148c01c8007180e0bc460640db8256149c1b3864501b617421b3c2f504560f4c00183670416081436785230d122c7c64b83ef07490d9e2a0851d0602148c73e8281889639fa095c5270256191414080db0b590a06291860b0257149c095864505ae148c01f83668257149c322828109f202d41e9816d02550a0614083ea89f319bc06d8c9087d7191429185271dc606dc77280db195d0a0616b822b0c8a0d1429385231cf60fac79781cb0d6e1ad433286910e1e2ac43828205052639f427c841705ba0a0227cc1b71cfd0fae62681b7189e036c60b428185020fac1ea436798da06dc63780db18310bd628c852b05ea150c2a086170a4613e217ac52b05ea189c16b821685eb14ac17a83670c4d0bd6295862718f60fbc16b82f50a0d134e01a8b9a850303141ec82b909a60a0206dc3ef01b5146626883b18456115435b86cf0a310bd633482f486d30da41d842178a4600fc61b4187830e061410b466f9cc606dc730465b88d6041232ccc31007e367a32bc523161919562918c628ca30de41aa42f598560bd46d34649866e14ea323cf7d02d51916291852b008600dc6d280071795190e1e581fa8c830f2c22c83428c6f010c6284631872a0c92317c395064118b60228ce88c57011471f44d18a461342314c0431b3d189e2918dd08c4b0dec12842fd8a860bf214dc543053518860cc853a8c3f148c72f461988ae178230bc5231b49183611f81d302fd054601d8bc4829b05340a880be8c173b8c0db8ee48c070f1c2f6412d82fe177c2f084e90259180623b837d0aa5115637b870f044e0c0c32e444b8bde112c22a845f0a22014c2ffc53b0bdb07fc2c545eb8a4638e22eec541036d176e2918db68baf104c33645d38b1a1a522e8c523192d173e29385231cf917162918e368b7316342f785b48b67148c74f45af8a82162a2d6c523195d16ae31d860685ef105c17b459f8a46167a2d3c5270a5636ea2cfc5271d61167610584f48b1f23c402a457d89d2192a16fc58d0bde0b7a17bc23105ed15b62918e4284bb0974305420d8e5a171206dc22b082e0f543848711148a3c1c3a286d111ce030c3f281730b9a23d4489814d0572036c03881e50caa093410687da8ad70b54328455d8a4630da2acc5231be9153e2918df28a9b149c6fd454b8a4e36a22a4c5231909151e2918d948a7b04a40e588648a5f0e44192452d806a2dd228cc175034a082228ac54305ad143e2a18f7e8a0f1c44376806907aa11ac208835906460d74193830685ef11dc02a82f707b1141606c80c289fb148c68944fb8a4638b227ccdf505e237ba27bc54106cd13d62c68454899b148c26644f38d1a0812271c5231bb513760238da489b300e45aa44d58a463812268c52b1b49133e06c820501630ad405844cd8a56379225bc27d1d0112b629184ac896b122c1ac42f184560bc2259c4110ebd0bc613d82f08963010c73844af8a4e31b2256c527196d12ae01f8c648953148c2938d1a8947149c67844898a46351a23fc52319bd11d62938ce088e7084c0794471872a0a3a237c6d111e911562f7844b0b6e1314203428188fe1b64140445387b218142e642e985d217721c9c5ef00a614ec0ff81d085f3259429b41e7882e079c48941d98b1a112a095c3930a8204ac192851f05ce0be428385150dae076422085d70af9113e2a18f68889717bc2dc40e18dae0e540708578883717bc2ee440f845a0152085c6c901b2042a206c3330b15102e07a805707ef122c1aa43bb84f6353216fc5e10bba0b7c19242ff8742075417f85e883d7150c0f5412b8a8204aa1dcc5430ce90ede1098dd4876b0b4c2b985bc8767084c10243b1860a35e21d7c3f319290e9606c80b0870b01140218e3e86eb010c7354369808a010c733436782560e4c007835a867b0e7c1c68056865710d41cf8324860b01140238d5485fb127c1ac41ed80722f5a0f5c1eb092a12240f642f78e1e1d2a0f5c35b03d60d6216bc6d705ad0bd61158f2e85e3071c33242e98bc20b7e16785bc85bb08bc02a42db866a0b66211832285af15e41ca832101c20c92161c1990e510b0601c804317190af660480371afd0aee3448f28856f089c789865c856b1a1c363429f87de0fb464d429d883208bc28b429b893e0d6a14cce5b1ae609e474e42978fc61b2214ac6f90e22043a142cf1111c109de194831684eb08bc4ad426b842602c212ec6d10ec5096e27f850b0749096620a831a84a3105479e865c8467)) (q (ReplayFast.packedGroup 6 0xa2e25e828b094d1df612180d48ef717bc028853b07960d0a3bcc41d0c9a01b21b1c46506c50b9e28182e68d331a64326441b8b1a106a361c4bd0d850d2e270834a8c270e8419042ab8556184a35ec5950d79193625e864c8da7117c369456b89e215aa157c5ef0b1a16d415781d889d3178427485de8bf3065c2fc85368eef08bc71047278e4e0ae23b9c043008e35123b8c5e50bbe080439384eb08b6015a3b7c3c912ad1db60238c2a8ed7149462c47678086393a3b2c0471bfd0dde1e4805b06ed1d8e2928c4a8eb7084c3ad44238846316a3afc459079a015a211c1c7188d02de04083a3016d08462118056836b084475081b51b611d6e1078df68eb30e6c14d475787de0d9a3a9c04715d91d464048dee8e9f060c57743b7879614da108c3b7041e084465843b7876e31fa3a4cd9b0e8f1494721474399ee148c67f438f808200fc71f4215842a21e205bc38f00ad005600a80b68e8312f426f80568e7f10bc18f473b8e4a124c02b460f89be111428484a6847f08fc11c803084bb0974489406f8c1e01ba2d0c42f0722168419147398b2a0f9a23ac47519b11cd624d89a306aa14741c8838707ca0f9c0a48457098e015a398c22d02e51cbe1e2872d88ca0d0a395c52317b50516040814501051a66280850912dd052e162814a84af1a640b541e583ca095c73a46138c2612fa393c5030a2210fa308c611122d07fe1b58056833f17bc029853b03fe067a328c48f0a0613fc3284567870e159a392c3e707ca1c8e214871b87fa015a045c08b03111c661df83cd010110e62c685ef0bc2109c21c80568e2f0e241ab4633864618cc190413389de01f4099471388021644187831081e3104407841258eba194c1548124873b034413885e0828f0e740a3470383060e2a1e1c3950c3901ee1e1807a8dff16347ac468b8cee1a2a2d1c4130e260c6c02785a312a91bf65868521161d1bee2938b0e8cbf074c32f46ed819a109c07646e78b2e247a370cc6b0a46316a272c4e50dc21294048807d097a0d5a370c4e512c51af621786b787ce1a961f18325062a138425d866300ad062615281888c9b13841de80568c3311942fd440d8a76103429b4615866210bc19144c58bde16340ec84c50b6d181623086188aef10dc1c8831e8ae7105406142b5856a0e922b7c7350e8e244a25cc59507ca0f8c241841f00ad111e24d837106d60dbc1fc8057014613ac27780f08147041407f82a90c2901ee03d80a287eb01fc35e808685a3197c11e82d10199052607f814902050e9e09380fe85471cd420c86f50e0a0b7208ac4b9054604521b1c51108b60c8c1d5435985c20bb40ef42d39efa07cc17081de849b0cc430e87bd022e139c1c3855100ae0dbc18841d785a619320d8c3fd06220f84208800b0a16142427f837b063a00241f280050a3a165c2c8859506b2111412d83a70aae019437086e30aee070c2b7857300f601f40eb81b10eba194c08e8288836300bc33a81b11aee359c6a689851b0d06c60dd81b10c0a09341b18d811a8e35d44c28d62849b23143cb885f049a1a9422343638d6e0d8c1fa88c88d6f1adc5c54605919e230430288d48aef142c18e84ff0a12111412d83a70dce0254052857705ca1932373c07f02721b9c33a46e98a4a35fa373c03b170e1b962928b928dc720cc2f481d5014a032c03f46e1808a00dc5d186dd8a522fe236cc183045a0e2a36bc6cd009a09bc3d887bc8dab116402b4079854601e2354c64f0bba1932164c5f700ad06c63548b871a4e06c4699414985920522369c4c3078a015a0d9c6d50da6397c0d98bc48dab37445d081b11b3d1b4e0d781ad17e11b0e1de8f768857165421583e68d7f08c420c80c28d7b0f0c2d64113840610c427b839507220f84089845484eb09d448945a188ca0efc02b450782720332228c3db0b750e2e1078f1e828f0e2c02b41438286051a14fc73d1b8637a41f98c8283cb079472883f1191d095e14f8e56829f114412b814f0b42141a35ac6b51b491aee3cc8d948d6f09fc13d8b8c8d6b148c6ce46a98d5206cc0d68d548d532e4c0d78b8a8d3f148c5c9469d8a563b1234dc523173d1a6617682f304411a5e270832482ab033c06a846302a91a5609c80ce8d1b03fc15482888bc705d47a780c48a67090c21d8011864a0c8c0bf817d0a6600441da85e289971b2438484ca8cff14ac2928d6c83e30f8c0f883e68ceb35e42928d2e8ce7148c6f2466f8a563942322c52b1aa10d9e19482b6801f003c1b34159801e056215cc00f05710626007818888ab003c22a440b801e102a091c00f02450cf6007833c83d7003c0f540f5801e03d22a8c00f0aa101ae007806a81bb003c06e402b801e00aa112c00f0449087e007821e842b003c10a41ab801e06aa030c00f00c1015e00780568063003c018456786d60d5a177c8e7135a1f92173c13f12b10a1e09c866b02af033c0aac26301d900462c985e0801f003c008815502ae0bbc17380ff050d0c3e18783e48213060c0b840bb8662042205cc5df0ace14d205bc0b7121e02e443a40b7817602dc4474635848610f2319c4e70881182e289831883eb05f40fa817e8327064c0e7817a8c0f18cc25f83ff0c69117622e846307c516b60fe80a48a3309fc13d8d2882870b3406881428a0f23b43b543ff87fe0eba09ac2bf0269062612f81888163) (ReplayFast.packedGroup 6 0x1e5c322486f845610542af486d8a562e3a435c7970f6d20be435882f007e15e2435c039006a1d8a434c03f17152186430803f00722d42433c03f1aa1218662380351785217e01c8bd490bb00e45a3479790b200243cb485b8f26331a42cc04310661ad242bc2771e2601a242ac6271b7d21364268c36909f045c0f5410f8e1e1bdc209810e8f2f20cc3cb484b807a010c61540fb868203ea424cd9b108f00e45ce48438a5620fe2928ece907b14ac2928d06907714ac41cc5251d2911be107846f098520ce41980090a56010c3df48378a56149476b48358a522f3a419c043106300dc417c525179520b62928ef29057149464b48298a4a3bf2413c5291da120962928e709047149462948218a4a2f6a40fcf6917d51efe2928e528af314945ac44958a52395a18fc52b0a523172070c54312e612543df83950af2038406e831e903b00dc021803d1699206e29485251dc520662928bf0902f149477048118a56204240ac5251d3d204e2928c629023149475e480d8a4a31a2405c5251dbd201e30f8e4c900314ac5ef46558caa31523ffc03b171d1f1e01d8047171504b62c685ef02591e061f482ae8c27073c41245318a4630a219bc1990b020cdc0df844b0a710bfe30982ff0a621ca217dc2fb068519260cc86488dd3015c199833c885f10bc16f46118b2a1e442f886108db714946b146a5800a0cc403744bf8b2a100415785b9097e0f922b8c5ef0b1a1a942c6851f051e10ec2b8841a8d4b0a3c21d82e88ceb083c10243ed88021c4c069831109be0fb21a5c33108021f1c30e834b0621172e1be81e2860b1e0418282608aef14a437445698a4a35ea182c5250609087e1de821e89d31d14274455188622002274c5cb0db50cf619e8322886b1ee4695426788621a9478642618cea002c3ff419f8322067a0cec417047d06562f7858d0f7a01341408235086a06540ce8551055d08fe2bb8054809b18740bd844b0099067611f8031033a05fa0cfc17b0b1a01442f7851f03f215a42064169882605a205cc41504562492037c58d0bde06dc0cf853b05c6098413384e90bbe02e42e9806f0c9d144e10783ef1249023e20c808f0a261412402c0030322002c3bd4641832214dc320855490070abc10e81d88db73c4478383190db605ca3ffc7ff1ad120062c886a502c90cf619e832087e70fcc26747ff8a4635e2242c41105bd0a360bd896500a1045624283fe80f3045414680788ffb09ec35847fb808e320236ac4df0da91fe62938eb68fef011c71947f58a0203b23f9cddd008e369a346c68d02091fc617282ed05111fbe17282888fd70a9414447e99a3a148c68647e380722bba3f0cd0d0a4e348a3efc2890ce319c4082433d883a0cf23eec523096d0eee11583ba8c9713b432543bb9e8a05ca13cc0451cdd06be13c83ba835b06bc0d68bda8fb314ac74841438286033a3e0c59507ca056439c44b78f821f6425b8d548fb309ec13c8d828f83390c75a827f1ac5076e16381da8f2b16a43f483608e6b10c40ab432d865a0e1c19045678fb2268a25cc5950972123c1f240c98192268a030c40101a60184188452f86720c421a9c3890f290cbe197835287fb126c4d183551e1e1cd210aca631e421cc20d8c48303620d520f8c3fd0e46085439d81f1063d0cbe1fc832f06210d4e297856706a60b3c1c887c08a5f1f4c28e83e307f20ff4191832d0a5e015a0abc15701a91f6e2ca83e483fb07f41e4805b00420292354c63b04b913c627886a887bf10042c883de8b4316542d082e88fb314741f2471b88ae1c6a3e9c7d3085210740ff8387063a1c8c18847d38fce10a420e81ff059e0d521a9c567059e0d4a3e7c2cf00ae09141aa4735872a1cd23afc1450ebe0c82362c4c902911a2e282868b0b4915de3a586910a090ef61968311077a1f9a070c5430ace25cc1ca857901c2137c24f86c50aee00143e24211886a08423e6c33104a91f1e19887128f8b0514052895705ca241a0ffc36f03fd1f0e74e863b1d2d1f060d8805683ef16a404081f712f51efe2bc84bd12e515de1ca857706d60c7c21280568f771414512880e86b7122c1ad47b98a4634ca3dbc5251aa91ed62918cec87b30f6451285048f6300fc60f47ad86f20d5a167c48f059d0a6614c87ad04fe09ec6af47ad937235422e6c2310fca23c42e647ab8a4614842928dc88f53148c73847a7807e010c61147a38662184a3cfc09704ca186419141418cc2019c1cd84bd0b52021c0a084a48f3b139c040479b882219aa3a0c0d70199130e2098294823f047c26083fe86cb130c1b245f588b60f243a043cd84d203b21bfc023079a029203acc711dce0dfc77540738a3a214c0cb85f50bc213a429d8459087d01c603885e300ea145a038c0710df201cc18d40718cd201c40ba479988261e2a3cbc03700862e6a3cac39900ad1e4e2918cce8f230fec20f83de8adf09cc2b7478f8a4e37a23c6c6731b85153e2a78dca8f1300fc617478785ba1d2c3a286910f0b132c0614783985e00fc6ce4685865e107419140e58d0a03923c0cd27008e34ba3bfc04300722e423bbc3710cc10b6619782d88d0b09b4342447988f211ec75546038452133a2ffc22b0eed108e29d86030a6909562ff8534839307242118c3c839309540e281c91c390b3e2418056810b17bc20d85e1059e021217ac2f501a9))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c12482eb04be191a3e3c03d06091de62918c3c8c83000c32045a189ee1682030c7d300c1067e0cf880486cb0f141b24073847201ca352c77901a5044e0898f868c230fec30844f1832a1a9216ac2d509e11c8e1fc872286c714041b1469789be1a5a3c8c0450f8d032624d80c883630dbc0d847278b2a1e421edc3db0e4d22460ae88908dd316441ff86b70daf107437440618c2a0182179c6d70f9a074417985fa8b8b171470f48d189aa37fa467ce0f119b148c70946a988fa1aa2458c5251db1152e2c8854a8e77395c2908e528e4b14ac2928e1a890f1cec24387248f9715646e646c58f9630da2e0c5fb1162065c0be457b8a8a1da21ffc48707fd0ef63de861d080210a41de83a887831ef4030c61d085215ec2e083a90782018436b4147918e0cc43de861d08521c8c0a38311090e1b123f3c5251c251e161c687e68d1f1bd4788868f0f091d06114874091972fd42918be0802f036400b48c9893a22944ae48c5827a0412461c52519d923060238746917f223c72748bd80860c1245dcea30a463a420b8c1711e8e0582457c0c70c860142374c4290dd122b600488a49153011c34e48a78a5233c2452c75d098e0492451c22b0715225e2928896912700e45fc48919126224429280470026225e01c88969123224c00488911143149444fc03b179507de09c81f68abf0df40e3855e9127224c3dfc52b008e1efa44ec0450609226e2928eda913301143b3433d808600dc5e3402b822a00ac19e489780122fd244ac5250a563b4a24ac52b0929224e009869d8a4a1a72448c0130c2d223e2918e66874f11ac1d343718a560dc232dc1270cb522362958be0911714ac64748898a4a14a47584887808e312c442c523188d220e676852319c922062918e4c90ff14942948efa90fb14942948e7c90f3307c43bc5231841213e2918c4a8b2f14a42958ec88b133a5c2918eae8a7f148c73d421f82aa0f8a0f8c5970a3e1854198853f043e10041fc86d703e216240e8861c906714a468548278a56341240cc52b194d20362b68e3a9017149459c47378bde106c39b85de8f2f14ac76147838a563b2a3acc5251d4519162948e6a8c2f149473345938a4a14a477a45698a423132276c5250a5231b2237c52b0ed50eae2958eb886e714a463343718a4a2f92056c5291da901ae2948ec8802b148c5ff401387720054009806b015a004c00a824f80722e92056c0150026368a035cde50012093a00ac0130756005424f82fd06e20a6c0358842802b14ac23783ab093e0a6c17e806b002a0e5405680130a86202c1b98f6906de04941bd80a3024e00e45be829d180511be1d5829b093e0bf4035801310490eae1dc8833002615a2056c013015a0a6c17e849f00d639042958e9306e200e45ec40ad877220cc0098d60802b0ee40098833002a02b417e8371108502b629580091ad50056009801505360bf424f806b101a004c00a803f01590dce2878826815b127c14d82fd00d6209200ac833002a217401f80159066309441980351715004e00a846f05360bf424f837b06e219143c180130eb220040568d9d1b5e371c43c8cc6815b1e5c2ed40138f060c4c322801508de0bf41b6837306e20a6c1bd849f0a86185c6ce8c2f1b5e07140098dcb0b2602f40db83ab09da02b23cbc0db0f251e0e322801508de0bf41b8849f05361e0c1ca88011b7e36c406d8cc88f07191400a846f05fa0dc43c186451032213c3cb80db10db00fc60d484f9b3620be06d8cc490330054237864505fa0dc430b884f1b7d185e32282170c2d1e5e32285da8c2f185c322c01508de0bf41b8829b06f6127c32287970eb2200429587bf1072149468388791da51e5e17e83710a561e5c3df4645802a11bc17e8371053619141ca88109003017c3ae4645802a11bc17e83710c8a14ac3cbc03f0ed5191600a846f05fa0dc42d3c52b0f7d11be00a800908de206228bc3ef18e911be3cb83bb8a863dfc2bb40e19aa613dc6ab401588de0384322801507760a6c17e8759093e145c1b7812506f6211c01c8ba910f22dc228bc46f01c2191400a83bb0eb20a6c1bd85a70a8600e45d481c700263da45d643bb8f2e11bc00a829580722e1a00ac64501c20c4c23783d30a8605b4400829b05fa127c1bd83991b3620bc1b781ff024a331420a822b052a0eec28b8693024e3da4002833b0186092c2218015160520be23786451002366c17e849f1b3a036c4368cc49043104434a480188de1e5c693464588de191443b846f007219122d3cdaf0a1e169a070c46f100220bc41080e110f52086417880108de208414d839510f700e45d0482f900211bc4178877807e2d22417c0391001208623788198f2e150c69585271efe34da400c46f1002206414d83951b3d20663cb846f1002150c16b8d2c900311bc322c4d3185511be417880105361d64322846f06f6150c01c8f69104214946058c07038e004a237c6450a863da42928e431cfe11bc64b46458c8a20bc07088770072206243bc82f0c8a038443ac5251cbd20063cb886b0dcb00e43724645905e1914400829b06f6127c17e852b10ea21da43cc1c710dd21d61bd80a3024e04e401c8bd510ea2dda43bce3b0146049c09c8ce510eb08ac438c4150a2d2006322882f05360e54400882f0c8a0a6c1ca852b00723932436c139014519163cb886d0072) (q (ReplayFast.packedGroup 6 0x1c0cb40e781ce050c0e083bd1d12149c72c414382922392073c1f111c9029e0b780a701ce050c0e083bd008e0dba0a1c3c101cf029c07c822d0056092c67780e707fa33d431d814303820ef41a6414399ea103466040e782de07c444140a781f208b40b780a701ce07041de814303d3011c0f485271de20bc477641e99d9a0bc476340e78782029e07c822d02de00ac12580a703820ef40a183fd028607040b7812f03d209742938e831d162c8c64d80e70c7603643eb425d83820d2a0f4c1c11cae14a46ce800704e9050e0e081e900c1029e12e8149028600bc2bd85271d0635640538e8a8697000c0ee41438286395212ec1f1117e07c40d7852306d106be0228d5081f300ac07c8e0b02de1fda0a4c34b077903e601580f9029207041de8474829305bc66e8045197d03e60b7802b04ba06bc0e083bd01f2011c0a443bd80c204bc20e41af805609741de83fd045e05bc12581af005e243402383f2883b1e14179861c87e738bc31d8e34877b08bc03083b903e20ef40e081e9922a25740f484110dae131c13987ed1226049c14b43bd87721dca12ec22f0056092c70383bd1c1a0fcc704825d000a1ef458a8c8b082208fa206c02f04fa24321fec57d0c960c921f9ce07077a38340e08d3d005e029a1dec3b903e223420f4c915093a257408184c703d1050e0a18d5084bb149c6ff40f9808e386206ec04305e2361a015c06100560374342878501f207c412e40f985fe0182015c06105fe00ac2c4816f005603e468a804719dd03e60b7812f00560ef42e0864901f223c41f9822f07f90fce0238b371dda00e45fb8cb3000e1d6c1f943fd808e3bba1e0c16f070d0ef60b7802b01f2070429f8387808e0e16021826081f33b1c0238e54805701842ab802b01f21a143c2825d8c3a09740e082f282df04bc0b7806086e72314124434d89463392197c04703d909d672781ef80762f0a0e0c6e900c1065e023803917f503e607c81970056155c2a28769025e070413a419780c20b5c28e834c81f300ac07c855700c204bc0e0819702df0e5416b820302de14743e74197860a15140c885d90ed20cba015c0f90aae0ee4030812f0382065c0158304832f04bc0f780608057245424e895d00561b5c2e084c7020606ac0cb840c865f1e7c20641ef8322103401585c081f307bc07c80430c5909d62e0840d032202b20f7c0ef00c20e5416b86310a3a1074214875f0a161f3a07cc0ef0aae03e40f7825d8d0a0d2c2e08331050209520f7c1f101f3010c47280f902860e1413c827d0c76071412e84110a4e11f435b85911cd50776293852b1b51050e07782991cb638ec3548e4e81f3010c09180f90b9d048e0228e4e8227169c35a40f980560182070c5cf0e750186030814306e50186070837300c207bc22784f7085e12ba030c061001603e407081230a62309a07cc0610016038407c8043188903e6070837309ee1b8407081130496077443c80e10bfa03bc01780a718860bc462740a784fa17f431d80a701f209720eec0e106e60ee431b40dd8fa6037419741c58c7609d2070c06100160382094cce10a42337a053c22f0c7621cc053890c8227018435e864681c300f4070812906e6044c0308007072104a6091803f1981044e24d8f0f0225038635e80b502460e1c1b984f7077a038401e8d4b1b0a356c6c382f11ac90386189837309ee0e1c1de80b5024604a412581dd007a038401f8d4e81c300bc11783c101c21f7446e40e18396071407043c1807e34f2091c37309ee048a094c1c9016a092c0ee802f02520a64053851b11d623742e388e2877b02d43238060872300d4434438787720dca094c1dd039216fc29e812910cd0dce432800b00c10dbe68283098a4e148c774426789f638620a3c5231d4501861338061028e099c2b48c3306120dca18ac03517450c260f883bc828f099c030814683df1f4c197849906de0cb42d0873f061212e20a3c2670c2a1a1419883c103de051c3e3406189ee018206ec323064a0e4406e4203870e22aa0a4c5271c61048e24d83fd069a1474091820307220522133c2670d8a11bc133c8e704ce00f401f8d271b3a152c1a642678ad223ea0a1c43104ce0c540f78f870a3a0e44089849b02860b3a0a4c1490992115402b841d07c10d361fe849b0d6e147c1f28429069a1b4c19048b18a5622c247fc52b1d9923f60218d9a91ef010c69546198bb636ba2a8c6190a6d01ae682855100d521962b488f710c923ee2718dc091ef00fc45f486598ae148c63244fd89fa34122ffc5211c3514f674d8d5f1d2e383c118853c825317fc0948864906710c408643bd90660ef2443cc870a4232122b4c8870dce15a4443c061110d12be2578c590a423172257c523095d23b62918b588ad3010444388330ad1221e02088868ad3011c2b48c4a895312a447b459f8b3e23b247ccca90a4232aa47bcd0b0a42341a478c5271d0523b674c85211d2920ce2c888328edb01043b6454f906e153a474c8e7007e1ad22a4c54918f9239e2958525007e394a472ce5911bf148c73f48c78a8a147a419c34b0d0a231a3d5c7ab0a5620ca3d5ccd30a4e331a030c0610f7902b63d588db015a371246dc5270a5637c246bc03b0082011c5a648d58082011c62348c7918e121a0a1c4670285234e75985231d3520162938e148c8f001c2ec819102f6) (ReplayFast.packedGroup 6 0x125c28e82890556102c15285b708c216ea2b9cdc30826372a2b5c27304f6194c24f8b128acb0f243268360835f10640d74481808e36ca1edc3db088a13ac07f439d8b2a090c219839c87033d746ef428185023762039c38100e6368422ac03b098d0e0603981cb808e042e01c8009174501ce03985651b4d030e32e8f311ee101ce00481cb0afa01cc0618455080a00e40028ae5174a143c5d78b63007e2d241c08481025a15cc1148b711ee21054085448196c62b945d28313175a104c11f8b7110a60b7222ac56908f9030e039848100e600242908039175501ce0048da50afa14846d4856b080a368c0e5850f1b5a00145818c7b0626030c22a8cc5082a08fc6d581b700e6200a11fc22f047d11560e580050a1e2e6c1898853006a15cc61582dd08a91016288833b080717dc12a42dd827203b40ab82dd073210f2061cda30396143c0028b9b18f60fa42018405006e349c2c48cc50cba1c245228745018516265cd831310a61c0401a8c2b06a60b7609c828705ce18d406640c39b4600145818dad01b2105406182dd045204b46d5457d801221222b9c243025907de06c857280ab104c02a41cb839607dc2b2c009094507de0e581f7007200245cc41f7839607dc009803900122eba0fbc1cb099207dc23ec00905290e060218b8683ef072c01c80090702072c178827b038e2dc40028665045a00fc23e8b4903ee01ba264c03900122e721c0c1cb07021484240c03900122e9a1c0c03900122eaa186c5211b29072e2648d9b1b12369c0098c7b1b5a36942908da90afa368c2408dab000a01bc19381cb18560acc0fb8cc4856708ac11384150d1d07de19c81b70272002418681f70b720d4415980fe839716341c081cb062e1cdc37986390ac91206116841309020154615874b0e9a1d1437b86910cd2132c18d81750d7e0dec0e185a9198915f6004856b973611542b4c49b00d9152e23386948a7f14c46d2453d807e30d2298c5211b51146e01c8bac89f724d433544cd808634c2264cd27006e131e0048b9a897300e45cc44a380722ea224ccba7090f14845d544818702072c33d447d9b5600e40048bac852b010c14a447580722d2222ac0371a4d10c64ab8360885f111c214c35306a910763d98d94881b002401d8bbe833b08bc0ce43f58f7e149401d804707e700245e543c18076011c5b2438d82060414159856b0c350dce3298372870b0ccc0fb43758076011c57342df8942130407e42db87ea05ea112c02b0502011c1124281808e368a112c02b1049087616d82350056163416f85ef09ea177c140821d055a022c10882af0976040a0e0c003014f0014053822503820dbe000830980722e8a112c0a71b42070634e80a7800a000c0538001007614ac2918ba682cb00ec5cd40a780060004053852500762f9209fc4110901033e10788f480d700ac1b08325010204fc1d840618056018401584cc80c320fc6e1402b805610c4030863102ca033c035826082cb0c24015843100c21a541918467050d01ae035800b019e0c240b287670a4e0dd2035c06b005610c43de406b86120594067806b0a4e14ac6ef406b819e00ac05a806b1b81033e1a281c106120594067816d044a149c02280471ab1070601584310f7a033c0b68309044a0da400381c086d30d1444e422580c200ac35e843102721a543358263048e0b9416582c5010e01fc4bb838d0149033e1a28225061205940678061005610c42938117050e01146a440cf868a033c1c28368819f00ac2188323064a0184014802702f601f40674225805610c43de836f061201840158431070a045c14380451a810596112802b086201842c8816507c61a5c4b483bd827205521c2c02b08620184192811711b201f439a436f86120dba1b4c061005610c408b836886df00ac08b834500c200ac2188369850e22721a5c2290cd50c26419802a844b0894015c6bd0055097601d8bce84631e4419e8260841b07c4023803b176107c65dc80391c0507be0f48be10072393a0f4c04703dd070602287fe835f08c411f416f9b82011c6ce411d823a040a0a4c0471bb9051e0238ecc82871d646d9412f91e62f9207cc5231b81039e2928b3e814f2e7c01d8dc080570184053802b01ce1e8c46940e78056029c0738e49025e3a6c0218d6503821fe2073c0a7005605bc0f888d28057029c030802b01ce1e8c3a140e7814e00ac67180e7025e33dc2938d010382010c66140e782de07c43a1402b814e05bc030802b0f4620340738147014e018401587a3008e2032073c16f008e3a42015c02b014e039c0b7812f01f2050c0a485271d4e07041c24149808e03e20a1c7c31d3a3a5c0e387e50b9a1acc20886a1041903e605380e701f204be030812f0f0a0cc43de83bd0292121c1ee871281f3029c406402b8056029c03080f90f46233a07cc06101f21e1419887bd0c3a0ef439186a5062103e6053802b1c1e37f40218d3f03822012073c16f03e2039c02388ba81cf07c440640dd8a46383a053c061014e1e8c0b780dd008e00e41c381c1061202b40038be081bb05bc03087a301ce037445f40e78226070400385cf04e903760d78523008a3552053c0a701ba039c07c81c1077a1f8207cc1490fd1039e0b781f10fd1037605380f902de039c0a180dd03820ef40f440dd81ba010c6c2414382de039c44880471bc2))) (q (ReplayFast.packedGroup 6 0x71628f84050b3104ce0228da0823708d440140c18832071200cc07300321d42027c04f04810096219824309f200941ce401980320302088c3fb022103d66638daf1b9a0bc46c64019808e0062068c23b00190266329875d05520a2417182e5047a0b1c7ba817c803302642718019042e026200cc099003208ca02fc419044500660688099003201cc02f80010bb6046c24d831301ea0a5439c842b083e04ca14ac26d0b22153207ac3130b7e03d4136c49b07ca0f9c22b844509ce194202fc01901a201cc02f4133815a126c1ff85ef06a6015c1aa83c5084503d628e85910265017e02f849b001a153c2ca873908560f9422b80f506aa0d4c1ff80ac80bf0c4c02f41338e3a0dec15187aa80bf16fc24d800d015a16441ff83af07f60f9c1a983db00be0d52068c0d106de04ca128c8a507c90346099800103b604cc000801904820a52012c02501a105660ac83e68483126c09c80a3114a159a099c0990266138a11dc1390ca61d74154805905120b1c03f423380861ee2099c099003201cc09941f5838e3c8a099c2170086003402787b882370ee42ac4099803201cc6e080991b82331c1dc8daf1b9a1e2413d8043007234ac5cf849b1b8a14846e4859107fe0ebc1f383fb08220d4c0e283551b96030e21580f4813301cc00c804300721e246958b9f009f04e424d80ff1002046c064835508420d4a00cc23300e61e340398113009e006403980c3008e04cc2ed803f007207d420a823b1b2230cc5d181c70456178c04c886f024e1aaa11dc0db00022e620fac00116e104ce6638daf1b1a105411582f10abe37340098dc08187011c00c81f50032013c03982410186332c2938ddf02b606642c08133046a031c0288327001e1e0415b413382b616041658249029e17e419f89648187006402780010b0208ec09980c3007e30b2099c29b026609b211dc0010b02022c2ed80c382b608a401c8b7116c62ebc1f780c2829f056c132862081170a6c03e826c809f013c6d180190002093a027c14f003201cc150804f008a349a027cd9d06fa31ec1f78251009e36ac20881dd0b1a17bc02085e1185608ec34a880301c6101c27a84bb0116194a128c41304a10a86023814e84a30f54428870881ab04e406a414f8182053c00c81f580020a5206ac0cd01aa038c00f879d0879053e128814f00310236121808d09f20a840fa802505a204e40ef414f86de176c000814f007e00e45a48b6302720fbc1368baf04f60a845cc81c70cca08a433580cd0822007c355804e829f00fc01c8b4916c62eb409c83ef082609b41ea8baf0a461c24385871104f618ec78887450ec21b442eb82070c121724470846d029d0a8612184f9004a0332136c2fd093e028a128c0730032090600082a080330064119c0730ea1048604d800c80330064060c0730225006602380730032030447b84cd0242010c65e851706cd030600c8073070e133447b80c10243010c57e40c1818210442098121008634946948d390026071c69d85190a4e199469b82290dfd048606084130822010c69c824309f20344293826d0e02200c69b40c186520c6437a80430e1a145c1ea401980e600646e08dd9161200fc61980c1199604841b340c180e600646e08b09065237640608b09065208ca060c1390822104c060866b1bc236441148241038e1a8c1bd879484670c6437a870d07aa04861f78c8081831044209877d1bc100660398019018214f43c4886d02420d9c1f7803f1829030606086730cae1e4c1b383ef0a91088e13d81c48183370c6d78b07198e1054060854305360dec12c8f691b9608bc3478c7c8183370c66384151b5e0c4c6e6827b05e207146c68dcb0c1a00e45cf8c7d01820dec1cc83890b7a09642a982510d1e11ac39e82290b1a1dc42ef85f10445030663e80d91b8a14846e48053882a08d42f7880307d2197415b8709064e2914029825501820f3c11942a180722e7a14fc13911de19aa00cc019042e01cc3c441db807e11d2090c03f15e9006e10b8788803301cc00d800d01360dec090800d0b12076c3c780190df5076e14f8dc31b1a36bc6e48c7d1b9a013c0e3821304f610441a58f2482430e241bd800d0b1204e40908db51b862c2c6f68d93065209ec0e386a31e4608a46f580cd0cd610e421383cd098904861c4837b001a16240ed8019160a2bdc580856b07de071c332804f04521e6a00cc32904ee1bbc37986f50df23c4433b86a1156219a42918db7009204e403282a10386158c090801901ae1a54066841104523c0c2658c78854304e403f8977011209cc00c87410411076e1bd83131b1a36bc6e681c704f615cc332822905f60e4a04dc139010e0d8402c809b03b603f200dc0ad007200342c4813908c20dec1cc801b1b6a370c5858ded04ee1bd455888531ee208a427d407b924219aa00dc59b076a0dec09c857d038601ec00d8af707de013c20884130efa2c4200dc065016a0c4c19482770dde1bcc33b86a10ac6148c09080190036035c0c0869509f2104421e866708b6013c3d783ef054115f609c808d00fe01643ae846b1e6e2c4442b8c88876b0dec09c83b50af9162617e849f10010ed60e1837b1b9a0ed42b982430b1a033413885de8ae715cc33d8dca8afb04e4046807f0ae6016479a846b0eb9118609c829b010e0d840e9805b013a01641aa835701fa) (q (ReplayFast.packedGroup 6 0x193c21f817b083617b40da802d116e22d42ad88b281f700342ab80fb0c1a028207dc19901f63b7a0ccc525002103ee59a8ee71d3e32bc687819d1dc9008609c8853062a0d4419b40178aae008400b81c5006706640ad80330b02074c002896501d201f418a87df09160bac1a980fb049103a61ad87ac8067144419f809f01d200ca0e2c017001a02942ab815f81aa0712052c0a507320d4c0ff84b4814b0b9c0ff8356802f005c01080050aae16040ad81d3014a09240568199018e0cfc14640e38a4a044c295803917c902960ad81990b02053c132833f05f1005e006851d004200442ab80170c1a0354050837b07320d442de843f062a106c2f281270452164c43885290a4a346a050c0d505ce193c05083550916029206ac5110be60cec12a40a58e2a015c20d83390811028618582a303fd005e0108011012a005c2928ef91ce23464756805f1ded02561a88315011304f403e8162802f0084221800d0376004419a81c305ce155c2948525014210140ff835508d6122c02b833906220fa41eb87090e0e1c4433c85830e8a1a1c36880d5002e049c03b83d10afe158404480e30c7632e459e8d1d041e0e92044c205065a083c63940178a4a0cd40e980810fbe022404a82eb0a7214d412481810bce029407180170826263a00bccb9167a005c68e40e39a3e08bc78040d597b600e472140a58a4a08140af820f1172104c65c40a19dfa2cec68d8eb1196e067477f40218aae04e418a8021014a023406a823d0fbe0bb400fc48b0b020664050836106ae0dfc00f86950bea14ea050c35301420d0407140a5804204e418a848b092e0034121829f046e08f419b82dd0fbe0e2417680a500fe05dc28f825305921662010c139062a0d440a985a906c2073c1bf8337013e00842d78538866f090c1e2851105b90cd63aa8086865b10541f541fd810607f40bd4315820a0aa607f82a90297052c144405d820a017407f42f785ee1292184c08701021dbc1aa42f78a060e644ac42df842e12842808286844b13fc284843d02ad08462c781748407011c18441eb8f0a0cc43de825508b618ca008c5570021009e233802701d90776196830b07ee0842086c32505ce0ec2058c0431a590046008802b0032089400c801100560b7c32c401183ba01e40e08011002602c435d81c10c920434287809702b5077600c88550163001403cc07905ee1db203cc29700f20bdc00888fb03ba0a6c006820303d60d8c19a825480f30bdc14b801106620c840048079065a02c422787cd06c618ca17bc29700220b7c0898515008e23ea16fc29700220b7c22a8011052e011c16f42f380fa028a16fc51507690a5e00c82939b3e00641498854848704e4121877d02a61bb2149c01906dd08961128dbe849b14846e840af90823742008c011005600640578dbf00220064112c02b0c4d02be00c801100560e4a008c0af0022077642587a71a4d02be00880af11fa34a2057c0af0022216421a40af815e077411283c31bb1077600881dd015e0f0c26d824d0ff631ea126c30504fa11cc3de80450822377c33684f11bc107760578dad008e378c1ca861d0f9506fe6cf813f808e373a057c019002218a46964079862a30ca030c4e1094100460088061068a0702030c0110eda01840df8011049a0a5c112807908ee011c63d8b031b1236740348709148a1d140ee80af198a0bdc1158dab090a1412057c1170ae20a1c6d58411081d018600880610ed901e60238dac80c3004414b824d037e00441a280ef00c2011c63d8dad1606367423b83ef00d20034291870b0e0e01243b0868701a2331406c80af04d601e46d482930b5618e410e8daa81a304e40688853022e11ac34b84a109820bd414380fd045204fa14bc0471b3509360088455008e00420f3c2df06e5076e26084a0837f004400c8121808e367a008c01100370484089801b024303d46158035098d03d600481da81630cb430e824d0176045c179409b865a0c941908425086e0c2c1fb8056802300641e780110136373c6d08db31bc636440e0827b038e0bc466581170cca0a1c116843b1bc1026e2038395037e186420380b1072a003404d80f50242368c4178d888243048466682f11b2504863c980db0a8d03d607a8d9c81630e546f68dbd1b9a366406d812119a900461e78019052e373c6d08dd91b6632046f18dc1038209ec1f78b09066e332c0f380d91bc20cac306864f08720f542088011045202c420d8dde887332046d980191b9e1c1c343826b043a377a19bcde31b66368413d81c11b8214cc0688de108d61a0c7a98068852f1f2c2038337087100a61ca832508220c8401180290d5e05f40938229052e3dc221cc395064a0c8430c800d0862044c2a4827b072a0c94208832110b6116421c867307de0f540f387110da2149c29182071be216746f94439872a0c94190845908222c1c11f8dcb0656080c20544318272034438c848b0da9101e00c8854879f0ed400c83c307250f1621885a8876b042c6d043939b3e0dbe004887a81c7038c019436d8a461da446d434b86da1c5a17dc00108660ef41c142e586721b52171c49b0f810b4620c823e852b15bc14a42c78a02139c2778156856f08bc3c342a38be6108a150c5090a02128214ec1b701590a562a9865b053909061be82a2846711ec13e85d6842f137c25085090879) (ReplayFast.packedGroup 6 0x1a609f80470a563ae4004806180722fba019c01700c20c140198069008a3992019c061002e0294182806901aa09e4022847b192638fc13e820f08e6246c0198e6a81ab00646d68d9b0bd2143411480f7198902960528069018b20946d140a580c2005c03480a5060a0314022852b000a393a062c01700c201a418280451cda39bc1308b1b08261ccc384833d1e2200240b48e4e814b01a400b80610266349a034c017070e01860528061018a001433780c5058601a400b819680d301840628005014a005c16180d500d2399473b8e731cf239041208cea80d303ec20a814f02b611dc300812700d208bc74240d5800a051c23582170cd608a43378069820a01a464c8c9f0b963272034c0d5024e19d4367870f0b8601a42098e58824f39142e58e4881ab3a3472580d51cb504167368c931c7e393c06ac4130a25031603080a5002e03140ea85e9045203542868105192a390458e8ceb041e133c29483e9023639d2082c8c3082a04b40cc8c8d193e11dc1968f33024e09cc043810501fa0e8c0ed4199882a066423b85c302be1c4458b86d10ce9066620a8e4b164a1a3c0af834704b104b66498b1b1c7e141410784f281ab0354062c061014a031400f8199192a390458e8ceb041e14a473a811b025a0fa43014199802e03140cbc01f00c202940cc8415032e324c71f820f0a5239ac08d812d07d208a4492419999d200ec2958b75001233920cbc15b0c0200ec5e6852b001239520adc52b1cb600ec0048bd2818b018400b80c502b639dc7398c951cf2390458e82d119d5056e07d8415029e056c23b8601164232647428e45045e057a0adce871d1a392c1be8294829f39a47368e6f19260adc71f40fb99d233cc67a85cb19dd018603081d50b0201840528017032e14340ad8729030217a40ea886301f6002402388ff0c26053a07dc5e9045203ea0cbc0d500c1064e2928bf481ab075443185e9002e03140b180d5066901860308017014a056e023814b80722fcc0048796828f04e41548652818b04e400b822505be194c09280ff0232052a030c017014a01840028001008e00e4446406180c2005c052804704860314114814711fe20643ec827b104e083c10386cf0e1e19741f4811b0b2d051e004812d00721b72062c2430c26183411a803101f6002408c81470fb23dc441386c9082a29147a183a70189053e114814f19f6328c5948e91082a0ca4345414f84523dc43648a45104e10540628f43024e11ac02e40fb838a011c0f68f710d92291401c8aed16ce07dc5bd4061802e01840e980a501f6110c0c9800502b608a4124814f064e00040cc8147039611dc3ec419383ce065c0c981fd0467011c3ec41fd808e1e0c1178826832f0394004832f03fa065c100c0470401065e1178196840300e45bd41fd808e065c01c841315da2dec5b380d90fa9079e0e9822902ee092413281e70327051c295819308ee3b1c7488ca71a0a3b2c0ce8b2c828f14ac0a341e7801214ec193832f039607120f1c04717ad072e7b886c9050a065a0e2c04700722ff207dc6130272214c07d800502b608a402e846b033314ac0c9c14703263a4474d85cb1d2d064e7a18413008e3b2a07dc13901f60a7c3fa80cc80c3184c0bf88630b0203ec19a80df04b601841b940fb8272089416f805c814b005c1408019002e02946d68da108ee31ec2f4822903aa1604581815f198a143407d415f882a0f6207dcdab03c60dec2d48334814b006400b80a481ab037c1d182cd03cd02960ea80a50a1a16041018009015a046c02383e9161237041b38cca814b12040ea85810bd208a40e5854f08261f2c7b889190d922c246e08f1102d1005e02980fb00a6029400c801701a9029600b80a500a621ac00c40f3979600dc6aa40a5814a005c02980190a4a14ac0af8ed90a56149433f8ca91d2a02b4107811b07d203ca0afc053002e002400c80430dc9029602980a501f70a4c00b85251cbe010c6ba40218032008444a40a5802e02940298019108603ec0298895003103ee02980190a9e14ac2928d6d1db208cc41d40a5802e00240298019014a14946be8037180d02960298019014a035629284b11af502960298019014a14946c080431cfd029602980190a4a029401c8d551c8608cc74040a597262f6c1198c0c8143182c28240958aa214e2046c0391811017e01c8c0c803f02341214017802e014c02f80530032005c00f889480a70e6c0ea81fd0cc1007e00f80050486002430680170032035405083530b7a080420d887e803f005c00f805300bf205c6e94053803e006400b805300122252029c017003e006400f85251cf600e4603401f8736075438f8334802f007c00b800910220042019c3e90235007e00b8001003e090c2ab8011001214942958843015a32a46838b2f023603641f4862500a5007e00f80170012000400880330a563a3c75d8ca51d822cac681819d1d7d00ce0048011004314ac2928113107620dc683805f1db1007e00b8009000204e411d8225092e0a7c11d84970aae007c1a580570042100c05640218cce152a00fc49706a216a41b081cf02ee02742d785390a6e11942054017802e155c00f80330041007e09c83150042064c00f4021801a057c0524017802e004401080051021008600b81b30376155c006802101f60e641c48351012a0c5430680d500fa)))) (q (q (ReplayFast.packedGroup 6 0x19e400c80530a1a332c6d087290302008c6e0802f16120004101402f86521694640402380a60ed2010c01700461b9c0118021005e0d1400b889d000200ac48a895d093a23241c68457088a0f6c14184ff052100be01083450046227400b802b122a25740178069080203ea017c457088a0f6c27584e701020164173402380ba005c01580231b6200ac40a402381160234011802f0c2601740108345002e1494019883b111212dc004806d07da047c0d68bdb03760a2c1bf84488047008c045408d80ba36dc6cd8523099236ba045c01900ba2304010405d811a022c02e803383aa16040108345002e00ac089887d001200cc1f680d300da0ce4371860e811b011c01040238066008c056408b80420d1400b854500ba1da443e8021068a005c2a2851f0b2201742928529015a002404640878a52149477f405d80420d1444e80170056008404c80af0bd208a40ea88630b02184c06f808b010e0b6c02e897706f611ac13983ad008e0d246d2835f1b3902be00c80ae81bf005c0158033052d02660108369004700841a280170b22147c2a281d510c616042f486130046022c4bb805d05560b1406f8031002e00042c8813901320464054821f054a1142054c13901f901a648a895d093a04e4464842d084222b409b4021804201a42948f5c80d3014c00b802b0a5200641264021804201a46ef85251dd101a600b802b00a601a440d801700a600ac034888900a6005c1dc85251dfe3bec77e8e7d04f6030468d804f008635fa034c0191ba9008603480210a1e005c292869d1cce10044ae88bc80d3008428780170056373c37380188043008403480530a4a1a74004803317ea00dc18240698042014c6ed8da1021603e2010c069004215ec00b4021802e029c0898017014e00ac4088021009e010c33f40a78b22147c2008405001200140d8835300d60d5418483df09d607fa035c34f0a5e0b3a034c01700560a5a00bc0a90a5601ac03480170a2a029c72980471d89029e29280a880ff03640dd87c880d701a43c2801700fe0cac16c80570c1a14540048613046a00c4053806b0609029e24681ab023901fe00b80690a2a029c17f80090f0a184c198861d0f9a07ac0e8853904de01fc0bb807d05e9049e0088db88153005c034851505fe00443f9407f8f0a05ec2d6817f0f7a1b342ea807f004602a2091c529105104361e08c92820b00646cf41018a4a01e6294808c80670024002803280e721d46cf406980e601e4080812110ea01cc03c80688203226c6e740fb8c2604e4429865f035600c407e8119001901e607d807300f2185c29281130012227a07dc04700e601e434e8073112e01e2045c1d5011501e603c8019002e3694077c521108a36a203cc019002e01cc30980bd04060e1c0ea88630356022c4bb4073802e01cc03c408b82721d5203cc50f015901ce03c8053000a01cc00b80090a1e03bc2948525057901e600b85431ed2014c0028073002e0eec00280090116008a039c07300f2374a07bc0111b8d03960088df881a3226418240c581aa375a052c8310f6d028e0218b928137104c20a8b828123149474040898a4a2dfa035c045067900ce0ea8023804604e416d40298a560062011c17f02c60b3416d401f8c1a184c11a82af0061005e00b82ff003e00a400888250022008c00b801f117a0f0c4214023803e0314023801f002e0bfc0118029905a379a011c01f0022052c0088017003e0e54318802306420774421401f8066005c014801f00d60c14295838701a2048a035c01f0052024400b8033005e0c1417f806b0c5611e41fe80451d4a3aa4755863b04fe2522035c2ff07fa00bc18283f5070e39a473686b91cdd007e00f80290066029400f802901350136023806a803f00a401980a30112028c00b802903820bfc026801f01ca1834195864f006614ac10780d119ca2c6406c821d005a04040f287d081a300240688195007620d2068c1950c89028e00b804d005200cc0518233008e14a40ca8ea68147005c17f8029009a007c306832b0c9e00cc29580a3008e083c0e08b2d1a0a3b3413d82070d9e1a241d283f1043a3b22051c2ff0146011c107827b040e1b3c387852506620c8c208880f0a8a06dc77440a380120712026c0290066013405180a587ea324a051c029009a026e01983f510320024035c03916cd013600b8029038200cc035804d011338fc2958e3b001201de01d8bc0809b0bfc29583f51c9e39a47368e6f163600240ce8ce902720b6c0a9804d02ee0bd2035c029006601ac11980170662002400b8321073e01dc31985090cc612841888089014501de19083230f0a00240e081390cbe1f7c0a982ed05ea017434c82b9062101ae00b82ff00520704019852b07ea01ac7658b2d1d9a3b1c0ce80d11a0901ae01983f5112e00a600b802900660e54035861d022501ae1ca852b0c3a14940218d6c8053005c1ca83210c6200cc01181dd022618c421d839506420774195806b10760e54190863108b214ac2928d0700520034199840a80d718c41ca832103ba22c2019c01705fe00446d3814905fe369c1ca86311bde0c840218d350046077440440238c620e54190845900d624fc0118033021a058c220805900ee125c07f4033872a0c84318809b0861005e0528033002e39746cf852b1c9a00240a840d58a4a3b9a052c0170066) (q (ReplayFast.packedGroup 6 0xd5207fc4f502ce1dea02ec5410bba0172053c015013600e45f68be3014e1c3c0218b8f02a600fc5a8827b01fe2f9c0e382f10cca3c8c5bb822917d604e4335858d019a10442138271079a16141ea40ff8a8217740878bea814f09ec3678f71040e298c114820b17d61634083409b80722f7a02ec4c31cb1005602e809b002a051c01c8527007e150c16b8f7f16b9005600a80a38072062a04dc01500ba026c395818b02ca00ac0538c0501460602053c4f704f600fc05380db01462d6c0a481c71e462d7c293857116b9028e1ca80db06420ccc29180a3078a2dfa053c03f04f613dc0158b5718020e540e382f116fa3c8c1478c02813700e402e4089886602ca02ec1630276005402e802b0c3d01762b68035006e148c72f805d18960e5419083851aa901760b78e70802b0054044805d01362b9c1dc8752813700e40c3805d8112005402e81630772078c1948047070e021c5b389151192104407f8b7a80bb00e404480150ada0ca4053803b00ba08c464988c9122a026c6744089811205340ad81658602011c465415b82c6053601c80890277148c0aa40ff84560282059c591010a0f9a044c015027602240a68ae915e600fc56f80b30936013c0338ae105e22bc2044c13b002a053439580ff0936149c291815b0e3a0b8c044837b1822303c13b827b0de1056e2a08c0d180e00fc1788b59009e2dfa0a6c0390277058c0c380150ada029e2918329006a00dc2938c971cfa16446258d55009e126c67683e7013708ac20880a0802b00540a6813a802b04ec00a809b0276029c0a3c523028d029e0b283ef014e04f209dc7a90136061c0b185230276055601d8e6682770ca42a18c9707de149c3cc80a7006e04ea053c32905360bf41bd835d04ee1bac183409b81360054053410783b2181427a409b8136041c053414b878a0f241b0409b813604f405340b380862b8a04dc0a70166052c04d80390ea5026e194804d07de149c159878b0a4600e460684110f320c040b6827b007e011c04d8b5517f22dec27a869508c607620a5c0a70166052c0a6c0390299052e06d832902ca0fbc293878b0f32104429180390295026e208809b16be04e414386950cd605541318467048e0b14494414b981630245bf803f098a17745ac80850249029e3d4856d014e03ca09dc15b1ab1029e0b185d107de02cc09d814b014e00ec58d40a78b360ca41b3878b0f32104402e803b19d20ef4053413b8a4600d40598b1f0ba20fbc194878b0f3210441808c4b0b9e05bc73f84f50d2a177423380e2816704ec059813d807203fe021869e816704ec059801580720052059c13b01fe0cbc02683ef0072021c02380b304f62ff207fc13b01fe041e01c872a81ff036c0b283ef007205dc059827304f62e14293867d04363042059c20b040e246c367846b0d1202cc083810301fe0a9409e8288830300fc5b04177807e23b20b2c0390a462daa09dc13b01e7148c079415b836e356a09dc15b02ee082c0a5821b043204ec0b28181179200ec732418183020814115817e83031b24788817f01720c0c113417f96ea00ec67441778ada056c2e7821b043204ec3d4816f81b61ed209dc67d0fde04ea0b2cc8d1c822c5c3ab8ce2827700c409d8671031224e20a5c527029505660ac8bca82b7056c0b1c5231795056e2918159806a312a0a9c04700722f820a8c0471125053e11586b0829709747354149829200fc01c8b44829314b460e4087810e01720a3c039008e2fd20a1ce67008301046254137808e12aa02ec8d700ba3122099c039170104b62908ea0823f148468b40e38a22100a042c58d0109023604686fc807b00f4071411d8a22159208cc4ed1099042e44a8750810f00fc043403d807a0e42080c0191ba5007e00f8068804300840344017802e01a207dc22d0b4503e62ca851e81eb33340158cc881c7207461240d58056035206fc03916b102f62928529196d01a605e80690aba02f40348c2f01ea30aa05ec8e9001201a401f84d2814f39ac0ec8e6c80d3029c03480a70ec502be2f785910b6a0abc30340a7807e044c292803507e5026601f887c811b14a42928b3a8117107c3bd40898b2205641d74087808e1362034c0690a5600243b54069807215e202ec035178d0166292852b165d008e0088750803f008c00f8e430046149400f8d9a8047011c011801f00a6050a011c043003e006401187d9001207b2011c01f003220ec00b8021003e0064011849b0db5008e2ca842b0e720f94187871b07120d5200fc017003e0ee40118305008a008400b801f0772016405e86170031016600f801707720e1c011c021003e02f400c8023002e044c4ae840110f9008e010801f017a006400b8023077222a2011c01712ba00242008100803f007c01180590226008c00f805900a60024450861680b3014c454803900a600240238192803f007c0008023000a038a00fc059003e008400b8595118d007e011801f0226005c053887c803f008c010805d04f601a4292852b015a2cbc00f83e91952083c15a86a680d3008c00b80090072149429480a71811017601188b10046005c053808680b3008c010801700b200944614059802e009401c883d00120222011c0190042008c029805902de148c26e40598042008c019c009005f011c0b24023803217a411480531bc6368413d82090d92) (ReplayFast.packedGroup 6 0x2ce00a80b31b3503160c6825681230644025872f0a6d01d6001819100961cb429b406d808a078a035c63d0a6d01160058075008a01ac0048076808b0014005800900d601d40628045041a04340bf822b005e36843818b1a805f08ac017870306e90116048806b01a601142fe859100d90316048806b01a601142fe8591018a01b6216842100da091432684a70296021a062c07500d6011413d80c5007208340238b7b15da060c0a740c580d6080a03ac40100e902460698401062201b4004806b06721b541ff823080ef08341978077024e38fa03ac11b0041011603a80450056002c00f80d51bad01d603a8045012207042b480091a9a00dc5df409180ea1034022c07503160024200859100da0f8c08a82e500da12441dc840112ba002c182811506220ddc36181450706008402240758056005403a88910dce0a5a03ac02b002a031403a8009019d01d600485910802024437c83e500d60f8c2088319064e0c440f085110b22100404886f907ca01ac25f802b07c6104418c831b064e0c441f6824502be149403a406b8b2210042268769080a01ac1f240e597a600ec73740cf8b2200540724091802a16443688005097e0244067817501cb039422682031b5905d633481830e6205d2067c01515f62d0c0678b128123024409380151b59079e0e685270bfd078e29081cc83bb3d840e641db8f4a3892095c12b0191074629381cd838a17120e5c0470381011602281c0838b382401c8009177907060f8800904cd06c62918e24835f13dc0e041ad8a2217ec2aa419580d206440ca817b10a617641ac800f012906ae0b58681044106760c7868102d505060058141008e22120cdc419045e02820ccc0070079065e257800b02310656001839c830330ec0c0800900722d2a09ac0690016065409a88d5032b0ee40348c650283002c0a0419380a601a20c5c00b00d1047e3bf811e807b033401e4013802a004a0c4c4e90d910616001801683031de46204177802e3622019c0150226005401940ef802a22446d2817701de369a0bbc01500210246093809082eb14947804063872e125c031405b80b60d820b9c5290a4a38da0b7c5251c4905b601d8bba82cf005408940418a4a0102093c1270a56049c41c800902ce00fc01c8b4e82cf02cc1e1832e824f00540938015016613dc24040e5802a03920b1c0150c4d02ce0b1852b02c600542ed408b811602ca0b1c03f002a058c411801a82cb00fc00a88130035058e0b181671075058e00a8daf1b6200640b2816282cf149401c800917b505963bb884682c700542404111802a0c1205bc03916ed02761ff85910221015e000859107fe04e410f842d0842015c04e80b68223094409c84930222027e02b809f016d057e26f8057088a0474297415b8362126c1f283f9085d053600c8dbe81870ffc24d80c30e4e10a2061c49b0e4e030a0a0c52318ad04d6023884e821f0864087412f8936268c179871c8257126c22383e0802b001c00a411f978a00dc6a940cd807e0332087c19b02d5041e0928509050d03fe2a0813500ce19840a084bd09ca0bda06cc4ad11f1035e01c812f01b2035a07dc03917c50186023806081db047c68940e3807e195206cc59b0a4e04ba06bc523181102fe29b853b0b0e0d0a02ac0ff178500560018014806b105c15b4015806a00540058aeb00722c6201ac03500aa041c7b34035817e00d402a801501ae002c39d40d78016043c07140bf802a02e606c800b02a500d602a8035017e3d9a01ac055006a005400580b8819b010c42e40b983de218406b8e4d178603fc6478e5704260ee40f28e510172033467240d7814e150c1dc829b06f6035c01c8bdf17c603ec40f40d780722fa201ac055006a3d9c01a8055017f00e47ad8bdc806b015400a81070256002c72b8e4d1cb62f0c6478861006a00dc1098d51019a339411586df017e133c72881af07d2126c3ed8e58819b395c6478213009e079472880cd0d9e1a24387826b07aa035c41040cd8272081410388f5045209cc72c866b019a19f421382eb01d904d61cd866100ce04741e2412b820e005406cc00b04e902fe11583b301b21b245228f070a0a02fc0ba817309ae0afc0c281cd0269041e0058055002a00e4097405580aa041c00a814d00162f0c43081e9006e393c0958d50829b002c087c043007221840a9812b171d041e02a8015020e043c0058e3a821f005402a81070016217a083c107001600ac7288bc31cb6323c01b8d510076393c27b8e5510c20e540878e59033a33940a3c8ab0789043e1ca8c8f00560a3c318832119ca104422c822b09ea141410584f2820f002c0a980e389ee00e45f68be704f600fc0e382f11e462d445bb847117d50176115815e80ab002c02a801500ba038a07fc0371aa1038e2878274814f00e40218b8e80bb143c0a94055802a01545ea80391c75015600a80550b2201745e1886103d200dc7278d5107fe126c02783e500ce09b41fd85ef06a60d541b28422810b15043b4405d808600e44308153171e2fb424d804f00ce2ddc1788be680ab00540538bc31ca2396c01d8e4f191e00dc6a88e4d10c2017472a80851cb208b4209819d00aa0844672874b03861bdc48885a880bb15042ee805d00ce19841cd8e590d2619a407482ef023a3392042c58d0bde03fc284851101c611641bc808505d2))) (q (q (ReplayFast.packedGroup 6 0x2f0c0428b650652066c5e8877b0c22022a046c03300c2007c5e7852700162f0a038c03300c2007c05b800b00e2054c43083b900a62fb45f3827b01822fac5f28521015e2fa2038c03300c2007c0058003008e010c05b802b0bb208a4038808d065202845fe8b67070e023c48a8bfb0baa1902050c3b916da2e5c04780a10936304c2088738811b2bb41dc8af280e300cc030801f11b217641658229038606440058003008e010c01585fd04f63dc436486cb1e221b040d381a902d606743f5894f01f20214045807103562bb457182ad0936040a042c7290a82021a038c5fd0056022c1948043062e149c18c837b02a203c45ca4061806600ac0428061011a01c41dc80530006002c08f849b032223642ec812f0a3a09b41f3808b012e1902038c02b00e202345a9802b00e2023401f8bc4811b001c0424061810a01c4015808d000e0182046c02b000e2f12042c201006600ac09f8d9e8063073c0e9803080e300e40158807005600e4100800b1b3d00ce05b8033018601c41008013002a00ac6cf801b1bae07dc0808067093602c2038c0c3006602dc1158015010a0114099849b025605042088071032e00140ad8595024602f436c808c8267011400a813310fa14fa099c045008615dc23e4085818600cc00980b70456005409981490532199408980ad038e02140854149802a126c0a08149022602b40fb87690a8222520a4c0131161050600d8067003104ce0618033002a14ac00c854106d9030e0618133026f01140ee413391a2030e0618133007205d2099c0c3008a071429080f580722eea076c03f01a1030e00380330186035400c8085083903560048724818700ac7008033018600ac5db802b00723802019c0d5006600ac712852302e5035606a8033002a011c10840d5806600ac700802b002a367c29480d51cc100ce07680f5026600cc0008b148267083407ac03301da03d4022814f0a562c6400081ee81eb21f40a740ed8066072c0768015011a001405640ed802a029c00c8045016e14ac02380ec806702dc07a8133008e011409b822b0066060c1c5888a826f0114468413381ea02dc0998015039a3d8402380f4826707ac0998047029d04ce11581830a520e2c023818d092903d605b81f1038208ac07a8381030614a41c58cb481eb02dc0228137003214ac076ce4f02fe07dc76340b7828202dc07681f1199614a429581bd1a2d03b607a8141016e007c00584fc816f02dc0998877007e03b2099c0ed016e1ec405b8009029103b605b80f50f6a33940768cd70253002c00f40ed802a05e400d40b781ea03b400f800b110602dc07a80ed003e001c00583b90b2200ac021803916de02bc13640b781ea03b400f800700160d3405b80f501da007c003800b069a149c09940ed825200540a581bf01da342c2948cc681db05b4033848f0a820e6c38e866101da1ddc1b587c48253052c094416d829605b40dfc30103a200543d5416d82da335c66c803900122dca0b6c0f5002a00640bc814b0a5200e468580091701052e07a8045010a05b466c8015029505b604280f508fe00a600a802881eb03d40158ce7000e00e45bc40ed828205b40df81d5014e03b20eac003000a02143d541bf8006334429585291a12011469041798a5605e20b6c00302da03d61e980f4837b0114682416d8aae000c002814b907a00620a0c141068a001c0a5414182820d1400f8047043e05b40bccce5008a229a0b6c141068a149c2958019014e334a07ac0f50056085a0a0c02b008e339a06ac52b008a3932068c52b01a637fa04ec09d0322001c3948086813b005402281f10eca07c4003801502d9015e06a8dfe801b011402b809d0019029e09b8047014d02fe0938d8a814f029c0228112814f03440a080a70dce02fa053c015108a029a0a0c01501a201142fe88d1017f1644022802b015e02fc1d783e3092619042fb8444817f05e40c88003008a00ac1fd80bf0c7a16c42ec816b0492001c17081bc815f06440574137808a04dc45f40af833e02bc22f80c6826f011409b814082ff37044488ecc82831a7447d413782fe04dc01f814082ff07540f840d181a206fc00a804502fe0754468417f81a206fc00a804303aa05fa0d8c045036107560ea88d8837f0664068c305008a00ac068801f037e14ac0218e4c837f00ac0df40d1860a03442958043043f053c6c440d1808a034210ec00117d90866022846e842f14a42958d11008a340a108c02b1b9e14a42958edd008a3ae2100c02b1036011440841ff846e08f4018406b80d606720fdc3cb0b1506b60358191012a190c0d681fa83fb14442fd406b80d618f4321855482eb05d45da41b1805606c470b41eb839a14a4186417f808a05fa086c085015901ae0c7806a814f07ac2f580091c450136026810c80ab029c02a41f785e2049a0f8c015038105b6291816c83db005c6c741eb977e00e470641e98036019c14b41e1802a049c3a4419396820114599418d808a326a0a2c1451bfd05fe2448d4082eb148c5dd413f852e064c09f417380da385a0afc03f0301053e00a80331b41052e100817e828b01140e6411b99fa00ac67c40bd817a221a08ac0431a81035601c8bb481a701140b940c39c4a010c01f8d43187e078c24d80671c4e013c66d83b91c5616440618e1107ce38a42088222819f0ca43cc83ef0781) (ReplayFast.packedGroup 6 0x13c028801702dd012e027804b1b9e00241d54053976e014c0258bee80a7011c5e2404f809e201c027801500663802027c00b009d014600681ec809f013c003809a809f001c051404b802a01140b2804b02c636fc14b877710f5012e01c852517e214ac0048ebc808b0054039403d801a0612019c00d0016005a015c00d002e01942ec4029858e0c741d4807d02ad009e0068017032205ec190844b009500961098527099e2c62010c01b074218746ce401f8eee2eca007c00d002e0644028817d018e06dc1e582390156086c007863e801b007c292800d003e008410c81968043007c0108025008a239a012c03f1cf90086294801f801a006c00a801f030200fc00a801f1c0a148c2908144801b009c0068021002a00942918d9d008a14c2013c525004900360128525007200840138025002a003434d4027804200940068045007200542434025804200540068025174e00e46d24025804a023401281670041009601c8025001a0dc2012c00d008a01e2010c021003e00946ca8725003e008401280d31b29009600f806d0042007c3d04021801a0084022801f009d0086006801f00ae009c00f802103821984006806709060de41e483c7091e0ee41cd8541004a009c04181d70ae90096013801f004207042a081b703a1008600f8027068a02740f3400d800e007c006800911a2008400f81cb001b00342cd8009015900360048021005200940898027070e011c0068ec8804b00840128029804e00cc05381271c8d00960108027015a003429583050086053a010c0270eee001c086401f804e00a439480210322007a010c02b004200940198e9f004e00a402980a7025900a60c58021004a00cc03480290b3d0086010800b0042001c0108029005b035c0704029804e1644226809c804f00f4014802700e22334014802d00c101c6014803d005a009c038804500c2383a038c029004e167c0148129007a00a40138f6280c3176400f403d8052009c01581270e8e02ca016c029004e00f400c802d024e1d1a016c029007a006401680270fcd013e0e6852101ea381201ec015005a00a40138e1301ba00a4013801500da384a016c0290056007c01680650b2a002c02785550c8200f422f83e2809f165404b85f3026100f60018555010a0d0a016c029003e1da4016819f0c2202ba016c029008a007c0018191005600b40278061007a01c4087816b012618fc007804b012201d41df835509360332038c029003e0b4c46c40618052001c00f404f8052009c01687690a8a0e3c09a402d8052007c0c8800700d623644a7803101260a9c15880a9008a00b401ec029004e2032016c029004e0b02014c029005a013c2ec8020805b013c0128033005600f411a802d1d1d00a6027802b0052009411c8033005a3a3c01ec02b0b6500b6012803307a6046c2ca802b008a00140058009007a2c9c01681b5194206cc03f4029809e0194022804f00ca1da4010802b005201d44b2863f015500a6015804f00c200a430980e28053013c010808504ca01940148070810b06441db855480e300ac0278021032205ac003896711b20b2c4a7877503be02a408f40298b2200ac10d85b103fe00a41f14065804206440d680c502d6097c04a806503fa162a032c09503f614ea030c04f00c200ac01280331c7901860158e5f009e00840058880809f00ac02781b1002a0182027c04f002a00ac030c201052d013e01581e31c4900f622e80ea8053140c0dc4027809e00a4027802709aa00cc0138061007a0062030c52b009f009c030801900e2019406880330a52073402280470382013c08a406580ca018400c8087010a0236022887c81132d9457386d917a1021e019807100c2006404380450012010c2948039172a013c0a8408780c20064448803300e2021c02180471ae6013c766408780c200cc03880650032224402185290072021c0448d6f05f62fa2043c27b0a52021c59881f50325021e021827b0066060c02382151ae2013c765407180c20064013803300e22244043808f011a0724630827b1e460c7c0448c5e811f311c046c0450231021e030801900ca01c401f8085008a0262042c89100662c6464785290db2395c0448e5880e3018400c802701da0602032c065000a00044304065800200cc00281ef009e0152030c015004e018409b8dfe80c300540138033007b00fc01c8043008e06040f88007009e2e22013c01f0016001c01e8061004e015400f803d00c2009c003813d01e5009e01985d9047a001c0018853009e04e4464868d00ca1a540ab802708d21552032c3dd118d018601985d9047a001c00188d9001600ac0ef8359032a04d40fc8769033215143f880910192032c338403d8066007c2ec823d000e064446c806503be06540fc81f30b2214dc0b585b107ca021c24d803c806700cc030801f000e01c40198061005600e401b80850602023404780a104da1644180803901c102861dc803300c2007c05b803d1aba356c02980030832355c57f823f18ed023e1dc8301003e02bc070408d810a01c401c813a810b00cc030801f0116021405c408b80160152042c3b900e200e40198061003e02dc00580031cb6218458c80531caa323c04282d11cb102160198061003e002c01c849b0e72107c0cf873a80e301c40198061003e02dc015800303222b9c04680450ed2)) (q (ReplayFast.packedGroup 6 0x342928039045a1d3c00d4001800e000c2928039000a00045f2400d800e14940098cbb000e004c00585250a56005c0068f00802f000c0098039000a0872006c011000e003c00986d901cd002e003800d0026002c2928ef90006003401c801d0016005c0048b68802f00440078007000609ec00c8183041e1a9c36486c71e0e1ab400b8108803b001c005801c8033001c00680190016202a00cc005000e000c00680010a5603ec005c00b0002001c001852b0a4a00e40028be48017001c00780030016007c292801903061f8a00cc011001e08ac00d8018803f00840018007001e00e42948525007e010c5c98b7f15de2d646048183003608a4013850704d2007a010c0070a4a0066001801300bd002e0088003001e001c29580210032060c011820f071608a40058207034a068c0b84023802600246564021800e003c00c8183003608a4005800900060044003827b040e082c35380d9003f000c008858d04f617bc2e9801f0bbe188c38586390ec21822005c00f0006001c005801903061b2436786c71e0e1c3c3568109034205841058009015a007e2c685ef03b212cc2f0401b8022000c3fe800e8033002402c8006802f06840b040158012001c0078183165d004e0078891000d00460f0800f801e013c003400f8016003400b400b82ba001e003800b000e00240018011001e080c01c8ba90bba1262007c003000e003c02280190036002400887a30945003e0078005000d003e001801f0032003c00a8013008e00340018dd91bc23204209822d0e42377c4228de303123dc2009c00d0006007c00380330032006c00780150626004c3bb814101fe06ec235824b0886008c010824e8047146c0014021800608b42098923034622e200fc0070066006400780210382000c00d800700661ddc25c40198016001a00ac003000e00cc09380bf008e00e40af801f03e1003e003800b0031001e00a8023001e00a400180070a46037a00ac0150046003c01285d8804f01ec2834025804e001c01288d90062086c0164027800606440b5802511b2074c01882b1000e1dd40138249015204f2013c729115e00b2012c18f0e5201aa007c023002a06440138035001e00ac27c84a8801f003c01a80250322214c0bd8007005e2184018813901260ac415380fc805f001c0454027816a001c001819102fa236401c886117ca1ca4290806b17d2003c4a74015804e008c00a800700ad00a601f8002804f008c0038003002a148c07a4023801a008c00b86ba804700343c680030046049c0108dc10026373413d8027008a05340a0854108d6248c14e8dca804f13dc07b40238006049c01380290026036c0178037008a13dc0114037801a006c00c839b0cc21e4c02d80fe805f000c093802901b6004c00d802700020044017829703d215041cd866100c6149c24580e90a220f1c08e809f0aea0b54669402f835e042a014c02109c5009e0148045004e000c00c81270222004c0a08d3b08d609ec29389231a6e177469c40298006049c00d80270222004c06d84f7072a34ec65e8d3504f60a3c0e38f231a71009e02180028043011c001401d801a210a001c00309a20072001c01d0006001c01e802f0082003c287804b004e01144478021003a033c0c34027807a176446c8041001e00bc422806b129e001c2878003003a009c08b833312ae00a419280cb0102148c0a1402f8006176411480070082003c0258049008a00742918bcb006e35540aa8007000600ec01781588093007402481868097237c00e4049803a0ca4010816908261e6437a83ef15621c343828c9f191a114c10440418b9e007201ec01509aa007201dc4f7001e00962ec88d900d6253a010c00d0f5200760068021003a368c0058e508043007401280211bfe00546ce40218042003401e800d008a007400a80b3029e006c0828c7b01de00140f48777160611ac07f805d1989008600e8041002a00ec0104041801a00f600e800b02ed00ee00e8010804b003400b800b004a39540068017006b0644394803a804b00940198e3b001a005c01a8007178500d60208ce5007a2c640248c8f045e105c3dd803503de395c2878e5a8083003400b819110a605ec00380410062012c15382b101520152025c00d002e06440bd88530062001c5e18c8f0bb208a40b5809304160a9415681e5040a02a436782bb1aa1010600680170077001c43040258066003400b81911cb213e4672800f1cae38ec01e85d90452323c0f28024804300846d3402f872a051a00ec15d02260014006805300c2057400b804f112203940298617001a057400b806100a601dc027804d046201044488065007611dc017808916ea02ec028804b008a0dec00e40418082014e03080530a4a00340338045000a01b40ae8017009e20ac0308747041e2c7c0c186d91e3e228c73f887d0452230c037866b084e04e4193833900d22562036c061014901a6006815d002e013c448837b06a60c5c37a8ab1040e149413984b719da122c3294067866218bc292806102b10196006882480c30574004811280a714940ac40418082185a028c00d000a00241e2850b0a061284092404f81aa14945dd852500723812025c00d050e0a840834045801a013c00b81db001a013c00b804b00a600e4022404b809621d4028404b808e012a028c04b009e0482025c04b001a) (ReplayFast.packedGroup 1 0x1c29580070022003c0068005045a006c00180010a4a0052002c0070016000c29280091dad000e0038003001600042928039181600440018007001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25995 : (runProg 6 (evenMask 217) (s25995,get4 s25995 0) p25995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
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
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h67 h74 h85 h89 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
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
  have good : Claims4 f s25995 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5068,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u96 Z1247 96),(R Z6246 u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2170,Z7018,Z2170,Z2170⟩,⟨Z3109,(R Z7569 u85 85),Z3109,Z3109⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5261,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1490,(R Z6520 u89 89),Z1490,Z1490⟩,⟨Z2320,(R Z7207 u74 74),Z2320,Z2320⟩,⟨Z3395,(R (R Z7681 u85 85) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R Z668 u69 69),Z5624,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1712,Z6793,Z1712,Z1712⟩,⟨(R u112 Z2473 112),(R Z7350 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3675,(R Z7848 u118 118),Z3675,Z3675⟩⟩,⟨⟨Z989,Z5870,Z989,Z989⟩,⟨Z1996,Z6929,Z1996,Z1996⟩,⟨(R Z2862 u52 52),(R Z7481 u118 118),(R Z2862 u52 52),(R Z2862 u52 52)⟩,Z4750⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5128,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6324,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2219,(R Z7063 u118 118),Z2219,Z2219⟩,⟨Z3157,Z7595,Z3157,Z3157⟩⟩,⟨⟨Z403,Z5306,Z403,Z403⟩,⟨(R u32 Z1534 32),(R Z6584 u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2342,(R (R Z7239 u74 74) u89 89),Z2342,Z2342⟩,⟨Z3452,(R Z7702 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R Z720 u74 74),Z5704,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6825 u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7392,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3756⟩,⟨⟨(R u5 Z1045 5),Z5994,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z2022,Z6950,Z2022,Z2022⟩,⟨Z2959,(R Z7504 u85 85),Z2959,Z2959⟩,Z4848⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5177,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1405,Z6396,Z1405,Z1405⟩,⟨Z2238,(R Z7102 u118 118),Z2238,Z2238⟩,⟨Z3228,(R (R Z7636 u85 85) u89 89),Z3228,Z3228⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5460,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),Z6652,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),(R Z7295 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3521,Z7740,Z3521,Z3521⟩⟩,⟨⟨Z768,Z5742,Z768,Z768⟩,⟨(R u116 Z1864 116),Z6881,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2719 113),Z7413,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3831⟩,⟨⟨(R Z1147 u118 118),(R Z6058 u89 89),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2064 112),(R (R Z6971 u85 85) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3005,Z7523,Z3005,Z3005⟩,Z4927⟩⟩,⟨⟨⟨Z293,Z5217,Z293,Z293⟩,⟨(R u96 Z1444 96),(R Z6454 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),Z7136,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7657 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z591,Z5529,Z591,Z591⟩,⟨(R u96 Z1643 96),Z6715,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z7329,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3616,(R Z7787 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5825,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1931,Z6900,Z1931,Z1931⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7437 u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3869⟩,⟨⟨Z1199,Z6140,Z1199,Z1199⟩,⟨(R (R Z2131 u73 73) u97 97),Z6993,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z3049 u115 115),Z7544,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5072,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6276 u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2185 u74 74),(R Z7028 u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7575 u85 85),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z353,Z5265,Z353,Z353⟩,⟨(R (R Z1514 u85 85) u89 89),Z6534,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2329,(R Z7213 u74 74),Z2329,Z2329⟩,⟨Z3418,(R Z7685 u85 85),Z3418,Z3418⟩⟩,⟨⟨Z676,Z5658,Z676,Z676⟩,⟨Z1749,Z6798,Z1749,Z1749⟩,⟨(R u112 Z2477 112),Z7358,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3699⟩,⟨⟨(R Z1014 u52 52),(R Z5887 u74 74),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2007,Z6933,Z2007,Z2007⟩,⟨(R u116 Z2885 116),(R Z7489 u85 85),(R u116 Z2885 116),(R u116 Z2885 116)⟩,Z4763⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5142,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1360,(R Z6354 u85 85),Z1360,Z1360⟩,⟨Z2226,(R Z7077 u118 118),Z2226,Z2226⟩,⟨Z3167,Z7603,Z3167,Z3167⟩⟩,⟨⟨Z472,Z5353,Z472,Z472⟩,⟨(R u96 Z1548 96),Z6602,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2346,(R (R Z7252 u74 74) u118 118),Z2346,Z2346⟩,⟨Z3463,(R Z7710 u89 89),Z3463,Z3463⟩⟩,⟨⟨Z735,Z5710,Z735,Z735⟩,⟨Z1822,(R Z6831 u89 89),Z1822,Z1822⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7400 u89 89),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3761⟩,⟨⟨Z1095,Z6030,Z1095,Z1095⟩,⟨Z2027,Z6955,Z2027,Z2027⟩,⟨Z2978,(R Z7509 u85 85),Z2978,Z2978⟩,Z4861⟩⟩,⟨⟨⟨Z247,Z5184,Z247,Z247⟩,⟨(R Z1409 u89 89),(R Z6404 u85 85),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2248 48),(R Z7110 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3248,(R (R Z7641 u85 85) u89 89),Z3248,Z3248⟩⟩,⟨⟨Z548,Z5480,Z548,Z548⟩,⟨(R u96 Z1601 96),(R Z6684 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),Z7311,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3555,Z7745,Z3555,Z3555⟩⟩,⟨⟨Z775,Z5746,Z775,Z775⟩,⟨(R (R Z1892 u33 33) u53 53),Z6887,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u50 Z2746 50),Z7420,(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3855⟩,⟨⟨Z1164,Z6070,Z1164,Z1164⟩,⟨(R u112 Z2071 112),(R Z6975 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7528,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4953⟩⟩,⟨⟨⟨(R u5 Z303 5),Z5228,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R u96 Z1451 96),(R Z6464 u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),(R Z7153 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3328,(R Z7663 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R Z614 u74 74),Z5540,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1647 96),(R Z6720 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),(R Z7335 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3620,(R Z7809 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u66 Z926 66),Z5834,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1950,(R Z6910 u74 74),Z1950,Z1950⟩,⟨Z2817,Z7445,Z2817,Z2817⟩,Z3875⟩,⟨⟨(R u32 Z1215 32),(R Z6178 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2136,Z6998,Z2136,Z2136⟩,⟨Z3075,Z7549,Z3075,Z3075⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨Z158,Z5097,Z158,Z158⟩,⟨Z1316,Z6294,Z1316,Z1316⟩,⟨Z2189,Z7035,Z2189,Z2189⟩,⟨Z3139,(R Z7579 u89 89),Z3139,Z3139⟩⟩,⟨⟨Z375,Z5272,Z375,Z375⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6552 u118 118),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2333,(R (R Z7229 u74 74) u85 85),Z2333,Z2333⟩,⟨Z3428,(R Z7689 u89 89),Z3428,Z3428⟩⟩,⟨⟨Z680,Z5679,Z680,Z680⟩,⟨(R (R Z1759 u97 97) u114 114),Z6804,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2481 112),Z7367,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3706⟩,⟨⟨(R u116 Z1019 116),Z5958,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2014,Z6937,Z2014,Z2014⟩,⟨(R u113 Z2927 113),Z7493,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4779⟩⟩,⟨⟨⟨Z187,Z5146,Z187,Z187⟩,⟨Z1380,Z6366,Z1380,Z1380⟩,⟨Z2230,Z7086,Z2230,Z2230⟩,⟨Z3184,Z7609,Z3184,Z3184⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5414,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1559 96),Z6620,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R Z7262 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3500,(R (R Z7724 u89 89) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z739,Z5723,Z739,Z739⟩,⟨(R u116 Z1847 116),Z6844,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2673 116),Z7404,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3820⟩,⟨⟨Z1105,Z6040,Z1105,Z1105⟩,⟨(R u48 Z2039 48),(R Z6959 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,(R Z7513 u89 89),Z2988,Z2988⟩,Z4900⟩⟩,⟨⟨⟨Z261,Z5191,Z261,Z261⟩,⟨(R u32 Z1419 32),Z6420,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2259 48),(R Z7117 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3262,(R Z7645 u85 85),Z3262,Z3262⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5501,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),Z6696,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),Z7316,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3561,Z7751,Z3561,Z3561⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5750,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1911,Z6891,Z1911,Z1911⟩,⟨(R u50 Z2751 50),(R Z7424 u85 85),(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3859⟩,⟨⟨Z1181,Z6090,Z1181,Z1181⟩,⟨Z2079,(R Z6980 u85 85),Z2079,Z2079⟩,⟨Z3031,(R Z7534 u118 118),Z3031,Z3031⟩,Z4984⟩⟩,⟨⟨⟨(R u5 Z314 5),Z5242,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u96 Z1458 96),(R (R Z6476 u85 85) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2308,(R Z7166 u118 118),Z2308,Z2308⟩,⟨Z3337,(R (R Z7668 u85 85) u118 118),Z3337,Z3337⟩⟩,⟨⟨(R u5 Z620 5),Z5582,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1651 96),Z6727,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),(R Z7340 u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3644,Z7816,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5855,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1957,Z6918,Z1957,Z1957⟩,⟨Z2827,Z7451,Z2827,Z2827⟩,Z3879⟩,⟨⟨(R u32 Z1221 32),(R Z6198 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2146,(R Z7004 u118 118),Z2146,Z2146⟩,⟨Z3081,(R Z7558 u118 118),Z3081,Z3081⟩,Z5060⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5110,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1348,Z6310,Z1348,Z1348⟩,⟨Z2209,(R (R Z7048 u74 74) u118 118),Z2209,Z2209⟩,⟨Z3153,Z7589,Z3153,Z3153⟩⟩,⟨⟨Z380,Z5298,Z380,Z380⟩,⟨(R u32 Z1523 32),Z6560,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,(R (R Z7234 u74 74) u85 85),Z2338,Z2338⟩,⟨Z3436,(R Z7694 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z705,Z5692,Z705,Z705⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6819 u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z7378 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3719⟩,⟨⟨(R u116 Z1025 116),Z5976,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2018,Z6946,Z2018,Z2018⟩,⟨(R Z2942 u89 89),Z7500,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4812⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z5152,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1395,(R Z6384 u118 118),Z1395,Z1395⟩,⟨Z2234,Z7092,Z2234,Z2234⟩,⟨Z3211,(R Z7626 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z519,Z5448,Z519,Z519⟩,⟨(R u32 Z1575 32),(R Z6636 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R (R Z7285 u74 74) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3506,Z7733,Z3506,Z3506⟩⟩,⟨⟨Z761,Z5731,Z761,Z761⟩,⟨(R u116 Z1856 116),(R Z6864 u118 118),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7409,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3827⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z6048,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2048 48),Z6963,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2996 u114 114),(R Z7518 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4911⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5198,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R u32 Z1430 32),Z6440,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),(R Z7132 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7650 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z567,Z5508,Z567,Z567⟩,⟨(R u32 Z1629 32),Z6708,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2409 48),Z7322,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3595,(R Z7762 u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5788,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6896 u118 118),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2795,(R Z7431 u85 85),Z2795,Z2795⟩,Z3863⟩,⟨⟨(R Z1195 u85 85),Z6118,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6985 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3041,Z7539,Z3041,Z3041⟩,Z5007⟩⟩,⟨⟨⟨Z335,Z5257,Z335,Z335⟩,⟨Z1483,(R Z6492 u85 85),Z1483,Z1483⟩,⟨Z2313,(R Z7202 u74 74),Z2313,Z2313⟩,⟨Z3352,(R Z7672 u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u5 Z633 5),Z5603,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1655 96),(R (R Z6752 u74 74) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),(R Z7344 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3651,(R Z7826 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5861,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1976 u118 118),Z6923,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2836 u115 115),(R Z7463 u118 118),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3884⟩,⟨⟨(R u96 Z1236 96),(R Z6222 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2164,Z7013,Z2164,Z2164⟩,⟨(R u116 Z3093 116),Z7563,(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z5064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5069,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R Z1275 u9 9) u17 17),Z6254,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2176,Z7020,Z2176,Z2176⟩,⟨Z3115,(R Z7570 u85 85),Z3115,Z3115⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5262,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1502,(R Z6524 u89 89),Z1502,Z1502⟩,⟨Z2326,(R Z7208 u74 74),Z2326,Z2326⟩,⟨Z3397,(R Z7682 u85 85),Z3397,Z3397⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5637,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u50 Z1726 50),(R Z6794 u85 85),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2474 112),Z7353,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3677⟩,⟨⟨Z992,Z5871,Z992,Z992⟩,⟨Z1999,Z6930,Z1999,Z1999⟩,⟨(R Z2865 u52 52),(R Z7482 u118 118),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4751⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5133,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6330 u118 118),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2223,Z7068,Z2223,Z2223⟩,⟨Z3158,Z7596,Z3158,Z3158⟩⟩,⟨⟨Z404,Z5309,Z404,Z404⟩,⟨(R u32 Z1535 32),Z6588,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2343,(R (R Z7240 u74 74) u89 89),Z2343,Z2343⟩,⟨Z3456,(R (R Z7707 u89 89) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z721,Z5705,Z721,Z721⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6826 u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z7395,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3758⟩,⟨⟨(R u5 Z1050 5),(R Z6012 u118 118),(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z2023,Z6951,Z2023,Z2023⟩,⟨Z2962,(R Z7505 u85 85),Z2962,Z2962⟩,Z4854⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z5178,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1406,Z6398,Z1406,Z1406⟩,⟨Z2239,Z7105,Z2239,Z2239⟩,⟨Z3233,(R (R (R Z7638 u85 85) u89 89) u118 118),Z3233,Z3233⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5462,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),(R Z6676 u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),(R Z7296 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3533,Z7741,Z3533,Z3533⟩⟩,⟨⟨Z772,Z5743,Z772,Z772⟩,⟨Z1866,Z6883,Z1866,Z1866⟩,⟨(R u113 Z2724 113),Z7414,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3832⟩,⟨⟨Z1148,Z6062,Z1148,Z1148⟩,⟨(R u112 Z2065 112),(R Z6972 u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3006,Z7524,Z3006,Z3006⟩,Z4932⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5221,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1445 96),(R Z6456 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),(R Z7140 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7658 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z600,Z5536,Z600,Z600⟩,⟨(R u96 Z1644 96),Z6716,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),(R (R Z7332 u85 85) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3617,(R Z7788 u118 118),Z3617,Z3617⟩⟩,⟨⟨Z920,Z5827,Z920,Z920⟩,⟨Z1934,(R Z6903 u74 74),Z1934,Z1934⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7439 u89 89) u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3872⟩,⟨⟨(R Z1200 u85 85),Z6142,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6994,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z3050 u115 115),Z7545,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5078,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1307,Z6282,Z1307,Z1307⟩,⟨(R Z2186 u74 74),(R Z7029 u118 118),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7576 u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z356,Z5266,Z356,Z356⟩,⟨(R Z1515 u89 89),Z6538,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2330,(R (R Z7215 u74 74) u85 85),Z2330,Z2330⟩,⟨Z3422,(R Z7686 u85 85),Z3422,Z3422⟩⟩,⟨⟨Z677,Z5661,Z677,Z677⟩,⟨(R u66 Z1751 66),Z6799,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2478 112),Z7359,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3701⟩,⟨⟨(R Z1015 u52 52),Z5951,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2009,(R Z6934 u85 85),Z2009,Z2009⟩,⟨(R Z2890 u118 118),(R Z7490 u89 89),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z4767⟩⟩,⟨⟨⟨Z184,Z5143,Z184,Z184⟩,⟨Z1374,(R Z6356 u85 85),Z1374,Z1374⟩,⟨Z2227,(R Z7083 u85 85),Z2227,Z2227⟩,⟨Z3175,Z7604,Z3175,Z3175⟩⟩,⟨⟨Z475,Z5362,Z475,Z475⟩,⟨(R u96 Z1549 96),Z6604,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2347,(R Z7254 u74 74),Z2347,Z2347⟩,⟨Z3465,(R Z7711 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z736,Z5712,Z736,Z736⟩,⟨(R Z1844 u52 52),Z6839,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7401,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3762⟩,⟨⟨Z1099,(R Z6034 u74 74),Z1099,Z1099⟩,⟨Z2028,Z6956,Z2028,Z2028⟩,⟨Z2979,(R Z7510 u85 85),Z2979,Z2979⟩,Z4862⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5185,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R Z1410 u89 89),(R Z6408 u89 89),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z7113 u85 85) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3258,(R (R Z7642 u85 85) u89 89),Z3258,Z3258⟩⟩,⟨⟨Z557,Z5493,Z557,Z557⟩,⟨(R u96 Z1603 96),(R Z6686 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2390 112),Z7312,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3557,Z7746,Z3557,Z3557⟩⟩,⟨⟨Z777,Z5747,Z777,Z777⟩,⟨Z1899,Z6888,Z1899,Z1899⟩,⟨Z2748,Z7421,Z2748,Z2748⟩,Z3856⟩,⟨⟨Z1167,Z6074,Z1167,Z1167⟩,⟨(R u112 Z2073 112),(R (R Z6977 u85 85) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7529,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4965⟩⟩,⟨⟨⟨Z308,Z5230,Z308,Z308⟩,⟨(R u96 Z1452 96),(R Z6466 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,(R Z7163 u118 118),Z2295,Z2295⟩,⟨Z3331,(R Z7664 u85 85),Z3331,Z3331⟩⟩,⟨⟨Z616,Z5541,Z616,Z616⟩,⟨(R u96 Z1648 96),Z6721,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R Z7336 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3632,(R Z7811 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5836,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1951,(R (R Z6912 u74 74) u118 118),Z1951,Z1951⟩,⟨Z2821,Z7446,Z2821,Z2821⟩,Z3876⟩,⟨⟨(R u32 Z1216 32),(R Z6180 u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2141,Z6999,Z2141,Z2141⟩,⟨(R Z3077 u52 52),Z7550,(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z5057⟩⟩⟩,⟨⟨⟨⟨Z159,Z5101,Z159,Z159⟩,⟨Z1317,(R Z6302 u85 85),Z1317,Z1317⟩,⟨Z2203,Z7036,Z2203,Z2203⟩,⟨Z3141,(R (R Z7583 u89 89) u118 118),Z3141,Z3141⟩⟩,⟨⟨Z377,Z5280,Z377,Z377⟩,⟨(R u32 Z1520 32),Z6554,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2334,(R (R Z7230 u74 74) u85 85),Z2334,Z2334⟩,⟨Z3430,(R Z7690 u89 89),Z3430,Z3430⟩⟩,⟨⟨Z694,Z5681,Z694,Z694⟩,⟨Z1765,Z6805,Z1765,Z1765⟩,⟨(R u112 Z2482 112),(R Z7372 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3708⟩,⟨⟨Z1021,(R Z5964 u74 74),Z1021,Z1021⟩,⟨Z2015,(R Z6941 u118 118),Z2015,Z2015⟩,⟨(R u113 Z2930 113),Z7494,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4785⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5147,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1383,Z6370,Z1383,Z1383⟩,⟨Z2231,Z7087,Z2231,Z2231⟩,⟨(R Z3206 u118 118),Z7610,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5418,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),Z6624,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R Z7268 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3501,(R (R Z7725 u89 89) u118 118),Z3501,Z3501⟩⟩,⟨⟨Z740,Z5727,Z740,Z740⟩,⟨(R u116 Z1850 116),Z6846,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2674 116),(R Z7406 u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3821⟩,⟨⟨Z1114,Z6042,Z1114,Z1114⟩,⟨(R u48 Z2044 48),(R Z6960 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2991,(R Z7514 u89 89),Z2991,Z2991⟩,Z4903⟩⟩,⟨⟨⟨Z262,Z5192,Z262,Z262⟩,⟨(R u32 Z1420 32),Z6424,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2260 48),(R (R Z7123 u89 89) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3264,(R (R Z7647 u85 85) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R Z563 u67 67),Z5502,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1607 96),Z6698,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),Z7317,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3564,(R Z7759 u118 118),Z3564,Z3564⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5751,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1918 u97 97),Z6892,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u50 Z2752 50),(R Z7425 u85 85),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3860⟩,⟨⟨Z1191,Z6100,Z1191,Z1191⟩,⟨Z2083,(R Z6981 u85 85),Z2083,Z2083⟩,⟨Z3032,Z7535,Z3032,Z3032⟩,Z4992⟩⟩,⟨⟨⟨(R u5 Z315 5),Z5247,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1466,(R Z6480 u85 85),Z1466,Z1466⟩,⟨Z2310,(R (R Z7183 u74 74) u118 118),Z2310,Z2310⟩,⟨Z3339,(R Z7669 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z621,Z5583,Z621,Z621⟩,⟨(R u96 Z1652 96),Z6730,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),(R Z7341 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3645,(R Z7823 u118 118),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5856,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1959,Z6919,Z1959,Z1959⟩,⟨Z2833,Z7452,Z2833,Z2833⟩,Z3880⟩,⟨⟨(R u96 Z1229 96),(R Z6208 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2156,Z7009,Z2156,Z2156⟩,⟨(R u116 Z3086 116),(R Z7559 u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z5061⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5117,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1351,Z6318,Z1351,Z1351⟩,⟨Z2212,Z7054,Z2212,Z2212⟩,⟨Z3154,(R Z7592 u118 118),Z3154,Z3154⟩⟩,⟨⟨Z382,Z5303,Z382,Z382⟩,⟨(R u32 Z1531 32),Z6564,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2339,(R (R Z7235 u74 74) u85 85),Z2339,Z2339⟩,⟨Z3437,(R Z7695 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z706,Z5694,Z706,Z706⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6821 u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R Z7389 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3724⟩,⟨⟨(R u116 Z1030 116),(R Z5982 u85 85),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2019,(R Z6947 u85 85),Z2019,Z2019⟩,⟨Z2946,(R (R Z7501 u85 85) u89 89),Z2946,Z2946⟩,Z4819⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5160,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1396,Z6386,Z1396,Z1396⟩,⟨Z2235,(R Z7095 u85 85),Z2235,Z2235⟩,⟨Z3222,(R (R Z7633 u85 85) u89 89),Z3222,Z3222⟩⟩,⟨⟨Z522,Z5453,Z522,Z522⟩,⟨(R u32 Z1576 32),Z6640,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R (R Z7286 u74 74) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3510,Z7734,Z3510,Z3510⟩⟩,⟨⟨Z762,Z5733,Z762,Z762⟩,⟨(R u116 Z1858 116),(R Z6875 u118 118),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7410,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3828⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z6050,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u48 Z2050 48),(R Z6966 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2997 u114 114),(R Z7519 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4916⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5201,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u32 Z1431 32),Z6448,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),Z7133,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7651 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z568,Z5511,Z568,Z568⟩,⟨(R u32 Z1633 32),Z6710,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),Z7323,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3613,(R Z7771 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5813,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6897,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2796,(R Z7432 u85 85),Z2796,Z2796⟩,Z3864⟩,⟨⟨(R Z1196 u85 85),(R Z6122 u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2110,(R (R Z6987 u89 89) u118 118),Z2110,Z2110⟩,⟨Z3044,(R Z7541 u118 118),Z3044,Z3044⟩,Z5011⟩⟩,⟨⟨⟨Z336,Z5258,Z336,Z336⟩,⟨Z1484,(R Z6494 u89 89),Z1484,Z1484⟩,⟨Z2314,(R (R Z7203 u74 74) u85 85),Z2314,Z2314⟩,⟨Z3392,(R (R Z7678 u85 85) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z634,Z5605,Z634,Z634⟩,⟨(R u96 Z1656 96),(R Z6763 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2467 48),(R Z7345 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3654,(R Z7843 u118 118),Z3654,Z3654⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5862,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1977,Z6924,Z1977,Z1977⟩,⟨(R Z2838 u115 115),(R Z7469 u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3885⟩,⟨⟨(R u96 Z1242 96),(R Z6224 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2165,Z7014,Z2165,Z2165⟩,⟨Z3101,Z7564,Z3101,Z3101⟩,Z5065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5070,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6264,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2179,Z7021,Z2179,Z2179⟩,⟨Z3121,(R (R Z7573 u85 85) u118 118),Z3121,Z3121⟩⟩,⟨⟨(R Z350 u69 69),Z5263,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1508,(R Z6528 u89 89),Z1508,Z1508⟩,⟨Z2327,(R (R Z7210 u74 74) u118 118),Z2327,Z2327⟩,⟨Z3399,(R Z7683 u85 85),Z3399,Z3399⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5649,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u50 Z1729 50),(R Z6795 u89 89),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2475 112),Z7354,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3680⟩,⟨⟨Z995,Z5872,Z995,Z995⟩,⟨Z2001,Z6931,Z2001,Z2001⟩,⟨(R Z2866 u52 52),Z7484,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4757⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5137,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6332 u118 118),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2224,(R Z7070 u85 85),Z2224,Z2224⟩,⟨Z3163,(R Z7600 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z405,Z5333,Z405,Z405⟩,⟨(R u96 Z1546 96),Z6592,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2344,(R Z7248 u74 74),Z2344,Z2344⟩,⟨Z3460,(R Z7708 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R Z723 u74 74),Z5706,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6828 u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7398,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3759⟩,⟨⟨(R u5 Z1056 5),Z6020,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨Z2024,Z6952,Z2024,Z2024⟩,⟨(R u50 Z2964 50),(R (R Z7507 u85 85) u118 118),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4858⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5182,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R Z1407 u89 89),Z6400,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2240,(R (R Z7107 u85 85) u89 89),Z2240,Z2240⟩,⟨Z3234,(R (R Z7639 u85 85) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5463,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),(R Z6678 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),(R Z7308 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3542,(R Z7743 u118 118),Z3542,Z3542⟩⟩,⟨⟨Z773,Z5744,Z773,Z773⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,⟨(R (R Z2731 u85 85) u118 118),Z7415,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3852⟩,⟨⟨Z1160,Z6064,Z1160,Z1160⟩,⟨(R u112 Z2067 112),(R Z6973 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3009,(R Z7526 u118 118),Z3009,Z3009⟩,Z4942⟩⟩,⟨⟨⟨Z300,Z5223,Z300,Z300⟩,⟨(R u96 Z1446 96),(R Z6458 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),(R Z7147 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3320,(R Z7660 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R Z612 u74 74),Z5537,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1645 96),Z6717,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),(R Z7333 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3618,(R Z7789 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u66 Z921 66),Z5830,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1937,(R (R Z6905 u74 74) u85 85),Z1937,Z1937⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7442 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3873⟩,⟨⟨(R u32 Z1206 32),(R Z6152 u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6996 u118 118),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z3051 u115 115),(R Z7547 u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5053⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u74 74),Z5083,(R (R u66 Z87 66) u74 74),(R (R u66 Z87 66) u74 74)⟩,⟨Z1313,Z6288,Z1313,Z1313⟩,⟨(R Z2187 u74 74),(R Z7030 u118 118),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3132,(R Z7577 u85 85),Z3132,Z3132⟩⟩,⟨⟨Z359,Z5267,Z359,Z359⟩,⟨(R Z1516 u85 85),Z6540,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2331,(R (R (R Z7227 u74 74) u85 85) u89 89),Z2331,Z2331⟩,⟨Z3424,(R Z7687 u85 85),Z3424,Z3424⟩⟩,⟨⟨Z678,Z5662,Z678,Z678⟩,⟨(R u66 Z1753 66),(R Z6801 u118 118),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2479 112),Z7360,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3703⟩,⟨⟨Z1016,Z5954,Z1016,Z1016⟩,⟨Z2010,(R Z6935 u89 89),Z2010,Z2010⟩,⟨(R u113 Z2921 113),Z7491,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4773⟩⟩,⟨⟨⟨Z185,Z5144,Z185,Z185⟩,⟨Z1375,Z6362,Z1375,Z1375⟩,⟨Z2228,(R Z7084 u89 89),Z2228,Z2228⟩,⟨Z3181,(R Z7607 u118 118),Z3181,Z3181⟩⟩,⟨⟨Z478,Z5368,Z478,Z478⟩,⟨(R u96 Z1557 96),(R Z6612 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),(R Z7256 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3488,(R (R Z7713 u89 89) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z737,Z5720,Z737,Z737⟩,⟨Z1845,Z6840,Z1845,Z1845⟩,⟨(R u116 Z2671 116),Z7402,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3763⟩,⟨⟨Z1101,(R Z6036 u74 74),Z1101,Z1101⟩,⟨(R u48 Z2035 48),Z6957,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2984,(R Z7511 u85 85),Z2984,Z2984⟩,Z4863⟩⟩,⟨⟨⟨(R u5 Z251 5),Z5186,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨Z1411,Z6410,Z1411,Z1411⟩,⟨(R u48 Z2254 48),(R Z7115 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3260,(R Z7643 u85 85),Z3260,Z3260⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5498,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1604 96),(R Z6688 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),Z7313,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3559,Z7747,Z3559,Z3559⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5748,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1900,(R Z6889 u85 85),Z1900,Z1900⟩,⟨Z2749,Z7422,Z2749,Z2749⟩,Z3857⟩,⟨⟨Z1172,Z6076,Z1172,Z1172⟩,⟨(R u112 Z2074 112),(R Z6978 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7530,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4972⟩⟩,⟨⟨⟨Z309,Z5236,Z309,Z309⟩,⟨(R u96 Z1456 96),(R Z6468 u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2301,(R Z7164 u118 118),Z2301,Z2301⟩,⟨Z3333,(R Z7665 u85 85),Z3333,Z3333⟩⟩,⟨⟨(R Z617 u74 74),Z5574,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1649 96),Z6723,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R (R Z7338 u85 85) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3641,Z7812,Z3641,Z3641⟩⟩,⟨⟨Z936,Z5849,Z936,Z936⟩,⟨Z1954,(R Z6916 u74 74),Z1954,Z1954⟩,⟨Z2822,(R Z7448 u118 118),Z2822,Z2822⟩,Z3877⟩,⟨⟨(R u32 Z1218 32),(R (R Z6187 u74 74) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2144,Z7000,Z2144,Z2144⟩,⟨(R Z3078 u52 52),Z7551,(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z5058⟩⟩⟩,⟨⟨⟨⟨Z161,Z5103,Z161,Z161⟩,⟨Z1327,(R Z6304 u85 85),Z1327,Z1327⟩,⟨Z2204,(R Z7039 u74 74),Z2204,Z2204⟩,⟨Z3151,(R Z7585 u89 89),Z3151,Z3151⟩⟩,⟨⟨Z378,Z5287,Z378,Z378⟩,⟨(R u32 Z1521 32),Z6556,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,(R (R Z7231 u74 74) u85 85),Z2335,Z2335⟩,⟨Z3433,(R (R Z7692 u89 89) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z695,Z5684,Z695,Z695⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6806 u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2483 112),Z7373,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3710⟩,⟨⟨(R u116 Z1022 116),Z5966,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2016,Z6943,Z2016,Z2016⟩,⟨(R u113 Z2933 113),(R Z7496 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4792⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5148,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1385,Z6372,Z1385,Z1385⟩,⟨Z2232,Z7088,Z2232,Z2232⟩,⟨(R Z3208 u118 118),Z7611,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z512,Z5439,Z512,Z512⟩,⟨(R u32 Z1573 32),Z6628,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),(R Z7269 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3503,(R (R Z7726 u89 89) u118 118),Z3503,Z3503⟩⟩,⟨⟨Z748,Z5728,Z748,Z748⟩,⟨(R u116 Z1852 116),(R Z6851 u118 118),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7407,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3823⟩,⟨⟨Z1121,Z6044,Z1121,Z1121⟩,⟨(R u48 Z2045 48),Z6961,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2993 u114 114),(R Z7515 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4904⟩⟩,⟨⟨⟨Z263,Z5194,Z263,Z263⟩,⟨(R u32 Z1425 32),(R Z6432 u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z7128,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7648 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5505,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1608 96),Z6700,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),Z7319,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3572,(R Z7760 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5752,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6893,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2754,(R (R Z7429 u85 85) u118 118),Z2754,Z2754⟩,Z3861⟩,⟨⟨Z1193,Z6114,Z1193,Z1193⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6982 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3035,Z7536,Z3035,Z3035⟩,Z4996⟩⟩,⟨⟨⟨(R u5 Z316 5),Z5248,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1476,(R Z6484 u85 85),Z1476,Z1476⟩,⟨Z2311,(R Z7188 u74 74),Z2311,Z2311⟩,⟨Z3341,(R Z7670 u85 85),Z3341,Z3341⟩⟩,⟨⟨Z622,Z5585,Z622,Z622⟩,⟨(R u96 Z1653 96),Z6734,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2458 48),(R Z7342 u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3647,(R Z7824 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5859,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1971 u118 118),(R Z6920 u85 85),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2834 u115 115),(R Z7456 u118 118),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3881⟩,⟨⟨(R u96 Z1232 96),(R (R Z6214 u74 74) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2159,(R Z7011 u118 118),Z2159,Z2159⟩,⟨(R u116 Z3087 116),(R Z7560 u118 118),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z5062⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5122,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6320,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2217,(R Z7056 u85 85),Z2217,Z2217⟩,⟨Z3155,Z7593,Z3155,Z3155⟩⟩,⟨⟨Z383,Z5304,Z383,Z383⟩,⟨(R u32 Z1532 32),Z6568,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2340,(R (R Z7236 u74 74) u85 85),Z2340,Z2340⟩,⟨Z3439,(R Z7696 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z707,Z5696,Z707,Z707⟩,⟨Z1796,(R Z6822 u85 85),Z1796,Z1796⟩,⟨(R u113 Z2515 113),(R Z7390 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3733⟩,⟨⟨(R u116 Z1031 116),Z5990,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2020,(R Z6948 u89 89),Z2020,Z2020⟩,⟨(R u50 Z2957 50),(R Z7502 u85 85),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4828⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5167,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1403,Z6388,Z1403,Z1403⟩,⟨Z2236,Z7097,Z2236,Z2236⟩,⟨Z3225,(R (R Z7634 u85 85) u89 89),Z3225,Z3225⟩⟩,⟨⟨Z531,Z5455,Z531,Z531⟩,⟨(R u32 Z1578 32),Z6644,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z7293,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3512,(R Z7736 u118 118),Z3512,Z3512⟩⟩,⟨⟨Z764,Z5738,Z764,Z764⟩,⟨(R u116 Z1860 116),(R Z6876 u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7411 u85 85),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3829⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6052,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2058 112),Z6968,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2998 u114 114),(R Z7521 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4920⟩⟩,⟨⟨⟨Z289,Z5203,Z289,Z289⟩,⟨(R u32 Z1432 32),(R (R Z6450 u85 85) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),Z7134,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7652 u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z588,Z5521,Z588,Z588⟩,⟨(R u32 Z1636 32),Z6712,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z7324,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3614,Z7773,Z3614,Z3614⟩⟩,⟨⟨Z883,Z5815,Z883,Z883⟩,⟨Z1924,Z6898,Z1924,Z1924⟩,⟨Z2797,(R Z7433 u85 85),Z2797,Z2797⟩,Z3866⟩,⟨⟨(R Z1197 u85 85),Z6130,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2121,(R Z6989 u89 89),Z2121,Z2121⟩,⟨(R Z3046 u115 115),Z7542,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5014⟩⟩,⟨⟨⟨Z346,Z5259,Z346,Z346⟩,⟨Z1485,(R Z6504 u89 89),Z1485,Z1485⟩,⟨Z2315,(R Z7205 u74 74),Z2315,Z2315⟩,⟨Z3393,(R (R Z7679 u85 85) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5607,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),Z6779,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),(R Z7346 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3670,(R Z7846 u118 118),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5864,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1989,Z6925,Z1989,Z1989⟩,⟨(R Z2839 u115 115),(R Z7479 u118 118),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3886⟩,⟨⟨(R u96 Z1244 96),Z6236,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2167,Z7015,Z2167,Z2167⟩,⟨Z3105,(R (R Z7567 u85 85) u89 89),Z3105,Z3105⟩,Z5066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5071,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6274 u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2184 u74 74),(R Z7027 u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7574 u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5264,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6532 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2328,(R Z7212 u74 74),Z2328,Z2328⟩,⟨Z3412,(R Z7684 u85 85),Z3412,Z3412⟩⟩,⟨⟨Z671,Z5652,Z671,Z671⟩,⟨(R (R Z1734 u2 2) u33 33),Z6796,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2476 112),(R Z7357 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3697⟩,⟨⟨Z997,Z5883,Z997,Z997⟩,⟨Z2004,Z6932,Z2004,Z2004⟩,⟨(R u116 Z2872 116),Z7488,(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z4758⟩⟩,⟨⟨⟨(R u66 Z182 66),Z5140,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R Z1359 u74 74),Z6348,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2225,Z7072,Z2225,Z2225⟩,⟨Z3166,Z7601,Z3166,Z3166⟩⟩,⟨⟨Z471,Z5342,Z471,Z471⟩,⟨(R u96 Z1547 96),Z6600,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2345,(R Z7249 u74 74),Z2345,Z2345⟩,⟨Z3462,(R Z7709 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z724,Z5707,Z724,Z724⟩,⟨Z1818,(R Z6830 u89 89),Z1818,Z1818⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7399 u85 85),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3760⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6026,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2025,(R Z6954 u118 118),Z2025,Z2025⟩,⟨Z2965,(R Z7508 u85 85),Z2965,Z2965⟩,Z4859⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z5183,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R Z1408 u89 89),(R Z6402 u85 85),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2241,(R Z7108 u85 85),Z2241,Z2241⟩,⟨Z3235,(R (R Z7640 u85 85) u89 89),Z3235,Z3235⟩⟩,⟨⟨Z545,Z5476,Z545,Z545⟩,⟨(R u96 Z1600 96),(R Z6680 u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),Z7310,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3553,Z7744,Z3553,Z3553⟩⟩,⟨⟨Z774,Z5745,Z774,Z774⟩,⟨(R u5 Z1886 5),Z6886,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R u50 Z2745 50),(R Z7418 u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3854⟩,⟨⟨Z1161,Z6066,Z1161,Z1161⟩,⟨(R u112 Z2070 112),(R Z6974 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,Z7527,Z3018,Z3018⟩,Z4945⟩⟩,⟨⟨⟨(R u5 Z302 5),Z5224,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u96 Z1450 96),(R Z6462 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),Z7149,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3324,(R (R Z7662 u85 85) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z613 u74 74),Z5538,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1646 96),(R Z6719 u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),(R Z7334 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3619,(R Z7790 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u66 Z923 66),Z5831,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1946,(R Z6909 u74 74),Z1946,Z1946⟩,⟨Z2815,(R Z7443 u89 89),Z2815,Z2815⟩,Z3874⟩,⟨⟨(R u32 Z1209 32),(R Z6176 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6997,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3052,Z7548,Z3052,Z3052⟩,Z5055⟩⟩⟩,⟨⟨⟨⟨Z141,Z5091,Z141,Z141⟩,⟨Z1315,Z6290,Z1315,Z1315⟩,⟨(R Z2188 u74 74),Z7034,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3133,(R Z7578 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z372,Z5271,Z372,Z372⟩,⟨(R (R Z1517 u85 85) u89 89),Z6542,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2332,(R (R Z7228 u74 74) u85 85),Z2332,Z2332⟩,⟨Z3427,(R Z7688 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z679,Z5666,Z679,Z679⟩,⟨(R u66 Z1756 66),Z6803,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2480 112),(R Z7365 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3704⟩,⟨⟨Z1017,Z5956,Z1017,Z1017⟩,⟨Z2013,Z6936,Z2013,Z2013⟩,⟨(R u113 Z2924 113),Z7492,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4774⟩⟩,⟨⟨⟨Z186,Z5145,Z186,Z186⟩,⟨Z1376,Z6364,Z1376,Z1376⟩,⟨Z2229,Z7085,Z2229,Z2229⟩,⟨Z3182,Z7608,Z3182,Z3182⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5375,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),Z6616,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R (R Z7260 u74 74) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3498,(R (R Z7723 u89 89) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z738,Z5721,Z738,Z738⟩,⟨Z1846,(R Z6843 u118 118),Z1846,Z1846⟩,⟨(R u116 Z2672 116),Z7403,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3764⟩,⟨⟨Z1102,Z6038,Z1102,Z1102⟩,⟨(R u48 Z2038 48),Z6958,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2985,(R Z7512 u89 89),Z2985,Z2985⟩,Z4865⟩⟩,⟨⟨⟨(R u5 Z256 5),Z5189,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R Z1412 u89 89),Z6414,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2255 48),(R Z7116 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3261,(R Z7644 u85 85),Z3261,Z3261⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5499,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1605 96),Z6692,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2403 48),(R Z7315 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3560,(R Z7749 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5749,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1905,(R Z6890 u89 89),Z1905,Z1905⟩,⟨Z2750,(R (R Z7423 u85 85) u89 89),Z2750,Z2750⟩,Z3858⟩,⟨⟨Z1180,(R Z6084 u118 118),Z1180,Z1180⟩,⟨(R u112 Z2076 112),(R Z6979 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3028,Z7531,Z3028,Z3028⟩,Z4981⟩⟩,⟨⟨⟨Z310,Z5237,Z310,Z310⟩,⟨(R u96 Z1457 96),(R (R Z6474 u85 85) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2305,(R Z7165 u118 118),Z2305,Z2305⟩,⟨Z3335,(R Z7666 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z618,Z5576,Z618,Z618⟩,⟨(R u96 Z1650 96),(R Z6726 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R Z7339 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3642,Z7813,Z3642,Z3642⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5852,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1955,Z6917,Z1955,Z1955⟩,⟨Z2823,Z7450,Z2823,Z2823⟩,Z3878⟩,⟨⟨(R u32 Z1219 32),(R Z6194 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2145,Z7001,Z2145,Z2145⟩,⟨(R u116 Z3080 116),(R Z7557 u118 118),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z5059⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5105,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1333,(R Z6308 u89 89),Z1333,Z1333⟩,⟨Z2205,(R (R Z7041 u74 74) u85 85),Z2205,Z2205⟩,⟨Z3152,Z7588,Z3152,Z3152⟩⟩,⟨⟨Z379,Z5293,Z379,Z379⟩,⟨(R u32 Z1522 32),Z6558,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2336,(R (R (R Z7233 u74 74) u85 85) u118 118),Z2336,Z2336⟩,⟨Z3434,(R Z7693 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z697,Z5686,Z697,Z697⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6818 u85 85) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z7374,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3716⟩,⟨⟨(R u116 Z1024 116),Z5974,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2017,Z6945,Z2017,Z2017⟩,⟨(R u113 Z2936 113),Z7498,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4802⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5150,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1394,Z6374,Z1394,Z1394⟩,⟨Z2233,(R Z7090 u118 118),Z2233,Z2233⟩,⟨(R Z3210 u118 118),(R Z7624 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z518,Z5442,Z518,Z518⟩,⟨(R u32 Z1574 32),(R Z6634 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),(R (R Z7284 u74 74) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3505,(R Z7730 u89 89),Z3505,Z3505⟩⟩,⟨⟨Z749,Z5730,Z749,Z749⟩,⟨(R u116 Z1854 116),Z6859,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7408,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3826⟩,⟨⟨(R Z1142 u85 85),Z6046,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2047 48),Z6962,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2994 u114 114),(R (R Z7517 u89 89) u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4910⟩⟩,⟨⟨⟨Z267,Z5197,Z267,Z267⟩,⟨(R u32 Z1426 32),Z6436,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),Z7129,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7649 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z565,Z5507,Z565,Z565⟩,⟨(R u32 Z1628 32),Z6704,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),(R Z7320 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3578,(R Z7761 u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5785,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6894,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2787,(R Z7430 u85 85),Z2787,Z2787⟩,Z3862⟩,⟨⟨Z1194,Z6116,Z1194,Z1194⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6984 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3037,Z7538,Z3037,Z3037⟩,Z5001⟩⟩,⟨⟨⟨Z334,Z5253,Z334,Z334⟩,⟨Z1482,(R Z6488 u85 85),Z1482,Z1482⟩,⟨Z2312,(R (R Z7190 u74 74) u85 85),Z2312,Z2312⟩,⟨Z3351,(R Z7671 u85 85),Z3351,Z3351⟩⟩,⟨⟨Z628,Z5597,Z628,Z628⟩,⟨(R u96 Z1654 96),(R Z6750 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2461 48),(R Z7343 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3649,(R Z7825 u118 118),Z3649,Z3649⟩⟩,⟨⟨Z967,Z5860,Z967,Z967⟩,⟨(R Z1974 u118 118),Z6922,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2835 u115 115),Z7460,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3883⟩,⟨⟨(R u96 Z1235 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2162,Z7012,Z2162,Z2162⟩,⟨(R u116 Z3092 116),Z7561,(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z5127,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R Z1355 u89 89),Z6322,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2218,Z7058,Z2218,Z2218⟩,⟨Z3156,Z7594,Z3156,Z3156⟩⟩,⟨⟨Z386,Z5305,Z386,Z386⟩,⟨(R u32 Z1533 32),Z6572,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2341,(R (R Z7237 u74 74) u85 85),Z2341,Z2341⟩,⟨Z3451,(R (R Z7700 u89 89) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R Z719 u74 74),Z5697,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6824 u85 85) u118 118),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z7391 u118 118),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3739⟩,⟨⟨Z1036,Z5992,Z1036,Z1036⟩,⟨Z2021,Z6949,Z2021,Z2021⟩,⟨Z2958,(R Z7503 u85 85),Z2958,Z2958⟩,Z4839⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z5173,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1404,Z6392,Z1404,Z1404⟩,⟨Z2237,Z7098,Z2237,Z2237⟩,⟨Z3226,(R (R Z7635 u85 85) u89 89),Z3226,Z3226⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5459,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),Z6648,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),Z7294,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3514,Z7739,Z3514,Z3514⟩⟩,⟨⟨Z765,Z5741,Z765,Z765⟩,⟨(R u116 Z1863 116),(R Z6877 u118 118),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2718 113),(R Z7412 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3830⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z6054 u85 85),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u112 Z2061 112),Z6970,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2999,Z7522,Z2999,Z2999⟩,Z4926⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5211,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u96 Z1440 96),(R (R Z6452 u85 85) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),Z7135,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7655 u85 85) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z590,Z5526,Z590,Z590⟩,⟨(R u32 Z1642 32),Z6713,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),(R Z7327 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3615,(R Z7777 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u50 Z901 50),Z5816,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1930,Z6899,Z1930,Z1930⟩,⟨Z2807,(R Z7434 u89 89),Z2807,Z2807⟩,Z3868⟩,⟨⟨(R Z1198 u85 85),Z6132,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2130 u97 97),Z6992,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3047 u115 115),Z7543,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5015⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5260,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1486,(R (R Z6516 u89 89) u118 118),Z1486,Z1486⟩,⟨Z2319,(R Z7206 u74 74),Z2319,Z2319⟩,⟨Z3394,(R (R Z7680 u85 85) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5610,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1658 96),(R Z6781 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),(R (R Z7348 u89 89) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3672,(R Z7847 u118 118),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5865,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1990,(R Z6927 u118 118),Z1990,Z1990⟩,⟨Z2840,(R Z7480 u118 118),Z2840,Z2840⟩,Z4741⟩,⟨⟨(R u96 Z1245 96),Z6238,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2168,(R Z7017 u118 118),Z2168,Z2168⟩,⟨Z3108,(R Z7568 u85 85),Z3108,Z3108⟩,Z5067⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25995 ok25995)
