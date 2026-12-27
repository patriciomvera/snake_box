import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s36112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 111062083518506) (lf 57349)) (node (lf 1053944579064422538) (lf 7600896313666168111132) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14027399365) (lf 1071945231530573838) (lf 14027399365) (lf 14027399365)) (node (lf 1892547) (lf 9224317870850037137422) (lf 1892547) (lf 1892547))) (node (node (lf 927837190414786698) (lf 3195211) (lf 9224317901636362715206) (lf 927837190414786698)) (node (lf 16174686383) (lf 9372026940224896368670) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297862) (lf 1157516374705487908) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091621) (lf 8781596016378737475604) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1270064574955225115) (lf 927848735823216664) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16845873339) (lf 9298077843139431333934) (lf 16845873339) (lf 16845873339)) (node (lf 119311441748167) (lf 1044942874347372612) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057660081) (lf 9224416954439885979670) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 24741763391493) (lf 9371729694952907980816) (lf 24741763391493) (lf 24741763391493)) (node (lf 2105535) (lf 9371873843126332932172) (lf 2105535) (lf 2105535)) (node (lf 6241820749) (lf 7453151216593801478158) (lf 6241820749) (lf 6241820749)) (node (lf 14093889002893577404510) (lf 129753378816036) (lf 14093889002893577404510) (lf 14093889002893577404510)))) (node (node (node (lf 13490266265) (lf 3326247) (lf 9224434979833511772202) (lf 13490266265)) (node (lf 130304007577765) (lf 9371927859933582409756) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 909808497246945300) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071984270166769830) (lf 7231799298206673846292) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 14027202705) (lf 3375457) (lf 945866980207509578) (lf 14027202705)) (node (lf 11363716799950966136868) (lf 9371864816135868874792) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448525) (lf 11007172644) (lf 14027448525) (lf 14027448525)) (node (lf 1957999) (lf 8560027923010472411158) (lf 1957999) (lf 1957999))) (node (node (lf 51129237069845) (lf 963877534318641198) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074909) (lf 9372062977818008420398) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 141300532674630) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077753) (lf 7748380193164053757978) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1324083581899038726) (lf 9298140877041540218896) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1613893) (lf 9150666037728258162766) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 7231817309306648477710) (lf 6376087639) (lf 6376087639)) (node (lf 2105593) (lf 8781532975879558823974) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10537279627) (lf 3359023) (lf 8707773037675025088580) (lf 10537279627)) (node (lf 97318524510375) (lf 6863008537417445982238) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906480331) (lf 945844442500841494) (lf 15906480331) (lf 15906480331)) (node (lf 136904835670185) (lf 7231889370199221420052) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 17044108140551) (lf 3408241) (lf 8781695129655400267858) (lf 17044108140551)) (node (lf 12416639127) (lf 8855247897879028072492) (lf 12416639127) (lf 12416639127)) (node (lf 117661972979906) (lf 1157554857747251238) (lf 117661972979906) (lf 117661972979906)) (node (lf 132507191861423) (lf 8781415873493153955862) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 52228882915343) (lf 963883583041880142) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564735) (lf 8043744286519220420662) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 1157554860700041298) (lf 16711884953) (lf 16711884953)) (node (lf 69827243499579) (lf 1044919783730774042) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 57728185999397) (lf 8043744270026546003992) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 9298276037806919712880) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 7231889366900686536718) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 8707908129171172032550) (lf 3482023) (lf 3482023)))) (node (node (node (lf 17043571204103) (lf 3195205) (lf 1071964471239229508) (lf 17043571204103)) (node (lf 8781505959783715651726) (lf 8043699237328807100446) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104501263) (lf 909815645750247450) (lf 52232104501263) (lf 52232104501263)) (node (lf 15772246187) (lf 7453376399873705295892) (lf 15772246187) (lf 15772246187))) (node (node (lf 84628054252200188107210772) (lf 3375485) (lf 1126027458379677800) (lf 84628054252200188107210772)) (node (lf 16711622839) (lf 8855419034664868462636) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785989) (lf 945849391041364010) (lf 121510330785989) (lf 121510330785989)) (node (lf 62129856913489) (lf 108861718052886) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7010483411371519295630) (lf 7526974222785304559632) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325175) (lf 9298239979323086733370) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 1157555961956515948) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727329366109) (lf 7748398213060121411620) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 128105521160357) (lf 9297870667660967264284) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964805) (lf 1157509776159227918) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105567) (lf 7453376396575170412558) (lf 2105567) (lf 2105567)) (node (lf 3277079) (lf 882798993238163498) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 2483200005) (lf 3473695) (lf 8781596028473365381162) (lf 2483200005)) (node (lf 59926403964965) (lf 9150422815860589019164) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638077641) (lf 10805690382) (lf 15638077641) (lf 15638077641)) (node (lf 15638241477) (lf 127552879132686) (lf 15638241477) (lf 15638241477))) (node (node (lf 1225005489071464462) (lf 3342667) (lf 127556637229126) (lf 1225005489071464462)) (node (lf 11879653521) (lf 8855220874082240544808) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125265038) (lf 1157532867380150308) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091565) (lf 127553281785876) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 102815008792731) (lf 878304192388087836) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325083) (lf 8043708253324154880046) (lf 12819325083) (lf 12819325083)) (node (lf 122609976631447) (lf 1071964472111644740) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445818464106941382832) (lf 130851950936086) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1315079681447600132) (lf 7600896307069098344464) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 2105533) (lf 9298140910026889052236) (lf 2105533) (lf 2105533)) (node (lf 6241755165) (lf 81373390077966) (lf 6241755165) (lf 6241755165)) (node (lf 140204578824383) (lf 137449960325156) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13423149208) (lf 3506473) (lf 11409457194) (lf 13423149208)) (node (lf 15906218149) (lf 8043537107742221467678) (lf 15906218149) (lf 15906218149)) (node (lf 1679437) (lf 1157555956050935828) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 82473304375316) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46731190542357) (lf 3490145) (lf 8781695125257353756746) (lf 46731190542357)) (node (lf 12685058213) (lf 9298140890235679752232) (lf 12685058213) (lf 12685058213)) (node (lf 14027432137) (lf 765703206922960934) (lf 14027432137) (lf 14027432137)) (node (lf 69826438094895) (lf 9224110709665224228886) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10537361557) (lf 963877534855512118) (lf 10537361557) (lf 10537361557)) (node (lf 8389107741) (lf 7527172400960118521908) (lf 8389107741) (lf 8389107741)) (node (lf 8120901705) (lf 945866983227408458) (lf 8120901705) (lf 8120901705)) (node (lf 140754200232120) (lf 9224119719063502241818) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 127005875314855) (lf 6862891440528599253016) (lf 127005875314855) (lf 127005875314855)) (node (lf 1459208065542299652) (lf 9372062995410194464846) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376054863) (lf 7453223274187839537166) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 7453376409769309945894) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13758603403) (lf 3391803) (lf 9224281871739832057924) (lf 13758603403)) (node (lf 131403519221903) (lf 9297978755151535980574) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738501) (lf 141297311449110) (lf 14832738501) (lf 14832738501)) (node (lf 9150634525732254580904) (lf 8781415872393642328084) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10256777031044749778950) (lf 3506545) (lf 1062964968565866578) (lf 10256777031044749778950)) (node (lf 855785096552431766) (lf 7527172396562072010796) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 51132995625029) (lf 141298385190950) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773452495) (lf 7305793441184017317910) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 52231030431767) (lf 1117009268907638868) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341883) (lf 8043681238323460374586) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195803) (lf 14093533217) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204713140411) (lf 129752707727386) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 97318121824421) (lf 6346391615862070296604) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468220762355195910) (lf 88520216551438) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9371950412022486253726) (lf 8707628892800135020558) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211535) (lf 1062940779310055462) (lf 3211535) (lf 3211535)))) (node (node (node (lf 43433863667727) (lf 3162439) (lf 1126007667170377796) (lf 43433863667727)) (node (lf 3288719401) (lf 8043708244528061857822) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300615) (lf 1157554856941944858) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 8781541973183208931348) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12416393367) (lf 3473789) (lf 137454792163436) (lf 12416393367)) (node (lf 12416524441) (lf 9372026947921477763116) (lf 12416524441) (lf 12416524441)) (node (lf 121510330671253) (lf 1157555957527330858) (lf 121510330671253) (lf 121510330671253)) (node (lf 111225898279995991999184944) (lf 8781559988681230073878) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 8191210140627843072142) (lf 9297861653864642740240) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9371806279240076607646) (lf 8855355999663247949896) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 120410684874907) (lf 1157562559026380908) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 93469494558756) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1400875) (lf 6862963500321660567580) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 1157516373229092878) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105565) (lf 891790799330131982) (lf 2105565) (lf 2105565)) (node (lf 3408153) (lf 7748524317148222898218) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 2617368583) (lf 3227941) (lf 8707908131370195288106) (lf 2617368583)) (node (lf 97318390292645) (lf 8043699236229295472668) (lf 97318390292645) (lf 97318390292645)) (node (lf 50033081294923) (lf 725164212334313492) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369543845) (lf 129751902421006) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023082331373585) (lf 3457359) (lf 9224434995226674561094) (lf 1225023082331373585)) (node (lf 12550856885) (lf 9371765736944066543656) (lf 12550856885) (lf 12550856885)) (node (lf 7583965263) (lf 1157536165915082788) (lf 7583965263) (lf 7583965263)) (node (lf 130307497500845) (lf 130851816718356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 120409073868939) (lf 927848736225869854) (lf 120409073868939) (lf 120409073868939)) (node (lf 12550758555) (lf 9371873826633658515502) (lf 12550758555) (lf 12550758555)) (node (lf 8191327264458147414166) (lf 17248583748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007699) (lf 6125057707475405668378) (lf 1007699) (lf 1007699))) (node (node (lf 125906229502117) (lf 9371783738148436525072) (lf 125906229502117) (lf 125906229502117)) (node (lf 1450145) (lf 9372026965513663807564) (lf 1450145) (lf 1450145)) (node (lf 16980353243) (lf 7231799294908138962958) (lf 16980353243) (lf 16980353243)) (node (lf 1153061708313116862) (lf 7748398214159633039398) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1400971) (lf 3244331) (lf 8560181070686570725444) (lf 1400971)) (node (lf 26941189349391) (lf 7600842271570151194654) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710789) (lf 738678859641421846) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404841) (lf 6125057704176870785044) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117108525703317) (lf 3178861) (lf 1062960570519355466) (lf 117108525703317)) (node (lf 103915996881045) (lf 9372026945722454507560) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855378520966094717072) (lf 891803996489564198) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1648386740299874350) (lf 8707610882799672016918) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 12684861589) (lf 981891933633462330) (lf 12684861589) (lf 12684861589)) (node (lf 16980091067) (lf 9150666023434607001652) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 1071967772794011722) (lf 14564384969) (lf 14564384969)) (node (lf 8523849851) (lf 8781532969282489057306) (lf 8523849851) (lf 8523849851))) (node (node (lf 126455515512999) (lf 7895918115857467949080) (lf 126455515512999) (lf 126455515512999)) (node (lf 125907840344261) (lf 9372081013107238862932) (lf 125907840344261) (lf 125907840344261)) (node (lf 6375989279) (lf 9224110705267177717774) (lf 6375989279) (lf 6375989279)) (node (lf 3260675) (lf 108862791794726) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13758734481) (lf 3375425) (lf 115461874925636) (lf 13758734481)) (node (lf 131404458746027) (lf 7600896314765679738910) (lf 131404458746027) (lf 131404458746027)) (node (lf 1695823) (lf 747686059164614682) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 7305793440084505690132) (lf 16846266603) (lf 16846266603))) (node (node (lf 118209782161559) (lf 3408249) (lf 130855977467986) (lf 118209782161559)) (node (lf 3825639465) (lf 8855355984270085161004) (lf 3825639465) (lf 3825639465)) (node (lf 64327403610181) (lf 1125991177113255974) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372026984762366017742) (lf 8781532967083465801750) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 105014032031895) (lf 1144052856904466556) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341871) (lf 9371864826031473524794) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 1157562557281550418) (lf 67626072629275) (lf 67626072629275)) (node (lf 138004481663163) (lf 7231871364596804927524) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 11879653543) (lf 7379409283991684235292) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 10805583988) (lf 127008023060679) (lf 127008023060679)) (node (lf 761937) (lf 7305793436785970806798) (lf 761937) (lf 761937)) (node (lf 3408145) (lf 9224443984833743274022) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9961593105864873598982) (lf 3293511) (lf 8707773038774536716358) (lf 9961593105864873598982)) (node (lf 3288702993) (lf 8043744273325080887326) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 141297579884570) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639378441600868396) (lf 8560199058696801173524) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 14564139161) (lf 3383707) (lf 14564139161) (lf 14564139161)) (node (lf 34638576050203) (lf 9371765740242601426990) (lf 34638576050203) (lf 34638576050203)) (node (lf 972894631594852500) (lf 17248370730) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192107241) (lf 8707809041183276679190) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 270361) (lf 9297870661063897497616) (lf 270361) (lf 270361)) (node (lf 499769) (lf 8855365006862502707272) (lf 499769) (lf 499769)) (node (lf 9224371956933029609626) (lf 1126030759531855982) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180221) (lf 108862657576996) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 163830319906859) (lf 7600842270470639566876) (lf 163830319906859) (lf 163830319906859)) (node (lf 119310502125765) (lf 1157532865903755278) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777825) (lf 8707773007988211138574) (lf 1777825) (lf 1777825)) (node (lf 3522841) (lf 891806192492920874) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 4765048839) (lf 3211559) (lf 9224416965435002257450) (lf 4765048839)) (node (lf 130303739125925) (lf 8043744272225569259548) (lf 130303739125925) (lf 130303739125925)) (node (lf 181425459003467) (lf 1157518572655034388) (lf 181425459003467) (lf 181425459003467)) (node (lf 15638257831) (lf 9530408974) (lf 15638257831) (lf 15638257831))) (node (node (lf 14026940559) (lf 3424599) (lf 137452242026566) (lf 14026940559)) (node (lf 1523894) (lf 7527172394363048755240) (lf 1523894) (lf 1523894)) (node (lf 5436448785) (lf 1071946882073083940) (lf 5436448785) (lf 5436448785)) (node (lf 8855504637150434525356) (lf 7231817313704694988822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 981886983818403978) (lf 954870334929666092) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1548349) (lf 9371927869829187059758) (lf 1548349) (lf 1548349)) (node (lf 999917328870719638) (lf 1157552660871446598) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7852433461) (lf 90170288537626) (lf 7852433461) (lf 7852433461))) (node (node (lf 125356406571173) (lf 7896134284241535614992) (lf 125356406571173) (lf 125356406571173)) (node (lf 1614019) (lf 8043744299713359953998) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 8707538820807587446798) (lf 14832803997) (lf 14832803997)) (node (lf 1056889) (lf 9224137740059081523238) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13624270987) (lf 3391789) (lf 108864805060676) (lf 13624270987)) (node (lf 34637770743823) (lf 9297942726354516951070) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724082885) (lf 882794047717539862) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 7231871355800711905300) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 116558702772373) (lf 3244399) (lf 13556940874) (lf 116558702772373)) (node (lf 11437260579666835849238) (lf 7600842279266732589100) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 6107603027) (lf 945847192018108454) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 9224119716864478986262) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 17044242358287) (lf 954875284275494988) (lf 17044242358287) (lf 17044242358287)) (node (lf 12684992669) (lf 9371846809433940754486) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 13557047370) (lf 16711885013) (lf 16711885013)) (node (lf 8389615675) (lf 108861986488346) (lf 8389615675) (lf 8389615675))) (node (node (lf 26940786663461) (lf 7600842268271616311320) (lf 26940786663461) (lf 26940786663461)) (node (lf 954875284611965122) (lf 9372026973210245202010) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114587355) (lf 8707610878401625505806) (lf 17114587355) (lf 17114587355)) (node (lf 3326211) (lf 9224281855247157641254) (lf 3326211) (lf 3326211)))) (node (node (node (lf 112161729937546) (lf 3506497) (lf 127556503011396) (lf 112161729937546)) (node (lf 131404458745999) (lf 9150422816960100646942) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556295) (lf 882794047985975322) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 8707745989688981749780) (lf 16040943819) (lf 16040943819))) (node (node (lf 963870386419859607) (lf 3506553) (lf 8781713156148537688168) (lf 963870386419859607)) (node (lf 8120639513) (lf 8855364991469339918380) (lf 8120639513) (lf 8120639513)) (node (lf 64327135043605) (lf 891806195512819754) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762097385646) (lf 7453376400973216923670) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 105014031999119) (lf 7600743184681767469072) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325087) (lf 8855419042361449857082) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439131) (lf 141302814376040) (lf 121510733439131) (lf 121510733439131)) (node (lf 1135045110511911098) (lf 9224119724561060380708) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 15637749927) (lf 7895918118056491204636) (lf 15637749927) (lf 15637749927)) (node (lf 1035941177416278210) (lf 1157506477624295438) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 106390194915959185433296928) (lf 8707745986390446866446) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522833) (lf 7453367404769078444074) (lf 3522833) (lf 3522833)))) (node (node (node (lf 113811198697611) (lf 3457353) (lf 8707809067571555745862) (lf 113811198697611)) (node (lf 7583703057) (lf 9150566932148176764958) (lf 7583703057) (lf 7583703057)) (node (lf 131405532717199) (lf 17248239642) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057873069) (lf 111060607123476) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 50029859676187) (lf 3539327) (lf 50029859676187) (lf 50029859676187)) (node (lf 11585104751533025091626) (lf 8855337970971087274030) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 48934106587207) (lf 1157533969039278148) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507192074417) (lf 9224317875248083648534) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1319065) (lf 9297933711458680799248) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 9372026963314640552008) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 17249026170) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513899808129212) (lf 1044925281288912932) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 837765199746654346) (lf 8043600157037493141532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027399367) (lf 1157536164438687758) (lf 14027399367) (lf 14027399367)) (node (lf 1892581) (lf 9224281842053018107918) (lf 1892581) (lf 1892581)) (node (lf 3293467) (lf 8560199070791429079082) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 17314136068) (lf 3490077) (lf 9224281857446180896810) (lf 17314136068)) (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 1157555955648282638) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925315) (lf 8707908115977032499214) (lf 1925315) (lf 1925315))) (node (node (lf 927837191354318991) (lf 3244363) (lf 8707908146763358076998) (lf 927837191354318991)) (node (lf 11879686313) (lf 9372080983420424912926) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 765702107411333156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 945837293393559572) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1270064576834273307) (lf 954870333587488792) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 103916399583387) (lf 9371864819434403758126) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441748119) (lf 1157552660737228868) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818464107210014928) (lf 1062931983217033238) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1315079681447624741) (lf 7822230214356251344912) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548473) (lf 9371900864724097204300) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 7748299121773691174926) (lf 8389369941) (lf 8389369941)) (node (lf 14093889002893577273406) (lf 1071946879053185060) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 11275534480) (lf 3408169) (lf 1071950177588068394) (lf 11275534480)) (node (lf 15906250925) (lf 9372026939125384740892) (lf 15906250925) (lf 15906250925)) (node (lf 8634004080183119200394) (lf 945844442366623764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 7305586274501646270484) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3408225) (lf 115462277578826) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 8855364989270316662824) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448521) (lf 17248321572) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574799) (lf 8781388851895389683734) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 85837127663781805736280084) (lf 981891932828155950) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107765) (lf 9372080992216517935150) (lf 8389107765) (lf 8389107765)) (node (lf 5973385289) (lf 13288874054) (lf 5973385289) (lf 5973385289)) (node (lf 13872528070709319761976) (lf 8560036932408750424090) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1324087979945549830) (lf 9372026932528314974224) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 46734412161093) (lf 9298239990318203011150) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 84671925010446) (lf 6376087631) (lf 6376087631)) (node (lf 2105585) (lf 882796794214907942) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11611021451) (lf 3391797) (lf 8781560013969997512772) (lf 11611021451)) (node (lf 131403519221931) (lf 7600878300367170224158) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323589) (lf 945838393777602582) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 7305676346494193844244) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 30238650343447) (lf 3441009) (lf 1044950570056351826) (lf 30238650343447)) (node (lf 12819292327) (lf 9371765739143089799212) (lf 12819292327) (lf 12819292327)) (node (lf 119860996235458) (lf 1071947981584711718) (lf 119860996235458) (lf 119860996235458)) (node (lf 140203773485263) (lf 765694407810039830) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 52231030431771) (lf 981897981551394894) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341815) (lf 9372026953419035902006) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 1071972170840522834) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 127553684439066) (lf 8255135803) (lf 8255135803))) (node (node (lf 10920724719606218145828) (lf 9372026936926361485336) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 47834058006599) (lf 9372063014101892137072) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 7305676343195658960910) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 1044926380800540710) (lf 3514795) (lf 3514795)))) (node (node (node (lf 25840603766799) (lf 3227973) (lf 130855037943876) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 9298077834343338311710) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 1157536165243994138) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224444023324234301610) (lf 7748524305053594992660) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573028833030774806) (lf 3391869) (lf 137454523727976) (lf 10330573028833030774806)) (node (lf 12416622761) (lf 9298140892434703007788) (lf 12416622761) (lf 12416622761)) (node (lf 121510330785941) (lf 1157552658992398378) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856913457) (lf 7748542320551616135190) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8191075032088930599054) (lf 7600761199080276983824) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 9372026955618059157562) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356811) (lf 141303082811500) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727329366077) (lf 8707628904894762926116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15637749925) (lf 9371657643955939688476) (lf 15637749925) (lf 15637749925)) (node (lf 57729259987013) (lf 738678859104550926) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826977) (lf 8560181040999756775438) (lf 1826977) (lf 1826977)) (node (lf 3293463) (lf 107763548586026) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 4630683653) (lf 3490079) (lf 945849388021465130) (lf 4630683653)) (node (lf 59927477723179) (lf 9297996768450533867548) (lf 59927477723179) (lf 59927477723179)) (node (lf 15638143177) (lf 17248141326) (lf 15638143177) (lf 15638143177)) (node (lf 15638241445) (lf 9224416950041839468558) (lf 15638241445) (lf 15638241445))) (node (node (lf 1225023081257508878) (lf 3391821) (lf 8781713137456840015942) (lf 1225023081257508878)) (node (lf 16174686377) (lf 9150368779262130241576) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092016033906830) (lf 891802896977936420) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057627309) (lf 9224416953340374351892) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 102814874558603) (lf 954870333855924252) (lf 102814874558603) (lf 102814874558603)) (node (lf 16845889723) (lf 8855364992568851546158) (lf 16845889723) (lf 16845889723)) (node (lf 118211661586583) (lf 1157555959272161348) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445818463007429755056) (lf 9224443976037650251798) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 99517413531813) (lf 7822257235954015617040) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515697) (lf 9371927886321861476428) (lf 1515697) (lf 1515697)) (node (lf 8389369885) (lf 9224038647673139658766) (lf 8389369885) (lf 8389369885)) (node (lf 1153061709118554334) (lf 7231889380094826070054) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 109962438312080) (lf 3522857) (lf 137450362978346) (lf 109962438312080)) (node (lf 15906349229) (lf 6862963501421172195358) (lf 15906349229) (lf 15906349229)) (node (lf 44535388921925) (lf 88520619098132) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 7305604288900155785236) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801155093) (lf 3514795) (lf 1044946172009840714) (lf 46732801155093)) (node (lf 12685058197) (lf 9371927866530652176424) (lf 12685058197) (lf 12685058197)) (node (lf 16174948557) (lf 1157518573862993958) (lf 16174948557) (lf 16174948557)) (node (lf 1648386740367253582) (lf 6272640665065582018582) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 12684861595) (lf 1144021519950659638) (lf 12684861595) (lf 12684861595)) (node (lf 12685107381) (lf 8855355988668131672116) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 1157540566511796298) (lf 5973286937) (lf 5973286937)) (node (lf 1153058409375531192) (lf 7231889373497756303386) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 127005875364007) (lf 8043483061248158040088) (lf 127005875364007) (lf 127005875364007)) (node (lf 1459212463588810756) (lf 9372081009808703979598) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604055) (lf 8560027918612425900046) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 7748524314949199642662) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13758734475) (lf 3473723) (lf 8560235113882099269700) (lf 13758734475)) (node (lf 105015105904807) (lf 9371765731446508404766) (lf 105015105904807) (lf 105015105904807)) (node (lf 15906480325) (lf 10805755926) (lf 15906480325) (lf 15906480325)) (node (lf 9150666052579047833768) (lf 765693308298412052) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10256777044238889312262) (lf 3539313) (lf 129756465823826) (lf 10256777044238889312262)) (node (lf 1515577) (lf 9150485875051465343020) (lf 1515577) (lf 1515577)) (node (lf 64327135158341) (lf 11141390374) (lf 64327135158341) (lf 64327135158341)) (node (lf 140203773452463) (lf 7453367393773962166294) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86441664369572614550798358) (lf 981902379597906006) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309039) (lf 8043699252721969889338) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694859) (lf 14094180434) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067163835) (lf 130852219371546) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 101716168335525) (lf 6420178592157042720796) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762757849094) (lf 141302814277665) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 778333) (lf 8781415869095107444750) (lf 778333) (lf 778333)) (node (lf 3244303) (lf 129753513033766) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9961448981879765196806) (lf 3211591) (lf 137452107808836) (lf 9961448981879765196806)) (node (lf 3288719377) (lf 8855364983772758523934) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967755) (lf 1071945232335880218) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722466349) (lf 891794097865015316) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14563877015) (lf 3506557) (lf 15972860014) (lf 14563877015)) (node (lf 16711622825) (lf 9372080991117006307372) (lf 16711622825) (lf 16711622825)) (node (lf 990910679573217476) (lf 93469293838378) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 111225898279995991998988336) (lf 909809595886157846) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1318945) (lf 6862900443329807499280) (lf 1318945) (lf 1318945)) (node (lf 516157) (lf 9150503904843137646664) (lf 516157) (lf 516157)) (node (lf 138003407855771) (lf 141303217029230) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 9224137738959569895460) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 32438747504683) (lf 8043555121041219354652) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101532535098593321030) (lf 765700456868823054) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1810593) (lf 108861181181966) (lf 1810593) (lf 1810593)) (node (lf 3424537) (lf 8560181056392919564330) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 4764852231) (lf 3309861) (lf 8781695107665167712298) (lf 4764852231)) (node (lf 11879686315) (lf 9371864809538799108124) (lf 11879686315) (lf 11879686315)) (node (lf 1486237360290627659) (lf 1157509776561881108) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1062977070777794724) (lf 1071934784425279502) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1187983) (lf 3277139) (lf 1071965570750857286) (lf 1187983)) (node (lf 12483739828) (lf 8043618178033072422952) (lf 12483739828) (lf 12483739828)) (node (lf 5436465169) (lf 945846092506480676) (lf 5436465169) (lf 5436465169)) (node (lf 139104127393965) (lf 9933062164) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 837756402579759242) (lf 963877533244899358) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16845856939) (lf 8855392014166615818286) (lf 16845856939) (lf 16845856939)) (node (lf 999917878962176150) (lf 1157562556342026308) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8389599349) (lf 6272631660065350516762) (lf 8389599349) (lf 8389599349))) (node (node (lf 98967590600869) (lf 8043699229632225706000) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105521) (lf 9298276018015710412876) (lf 2105521) (lf 2105521)) (node (lf 14832853149) (lf 7305586271203111387150) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 8707628905994274553894) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1663115) (lf 3260715) (lf 8707755023276515573828) (lf 1663115)) (node (lf 61026184060971) (lf 7822203200455068467230) (lf 61026184060971) (lf 61026184060971)) (node (lf 59929625469003) (lf 747686058896179222) (lf 59929625469003) (lf 59929625469003)) (node (lf 128108608430249) (lf 6272631656766815633428) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117110136316053) (lf 3244397) (lf 129755928952906) (lf 117110136316053)) (node (lf 846777897163456660) (lf 9372062974519473537064) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728595) (lf 1157533967026012198) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 8781397859094644441110) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14832345237) (lf 927851487487967304) (lf 14832345237) (lf 14832345237)) (node (lf 12685058221) (lf 9372026952319524274228) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 1157555959674814538) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979483) (lf 882790197145141274) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 126456052383911) (lf 8043492068447412797464) (lf 126456052383911) (lf 126456052383911)) (node (lf 125908377215173) (lf 9372081014206750490710) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523603999) (lf 6272640660667535507470) (lf 8523603999) (lf 8523603999)) (node (lf 3285391) (lf 7748542329347709157414) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13758734493) (lf 3408193) (lf 9224317900536851087428) (lf 13758734493)) (node (lf 131403384971407) (lf 7822257243650597011486) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139655) (lf 1157516374034399258) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 7453367392674450538516) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782210711) (lf 3424633) (lf 9224444009022999085138) (lf 118209782210711)) (node (lf 8120639541) (lf 9150503889449974857772) (lf 8120639541) (lf 8120639541)) (node (lf 48933972254741) (lf 1157562554328760358) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762366017710) (lf 882787998121885718) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 122606218076311) (lf 5756068777307456864272) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341855) (lf 8043708259921224646714) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961242) (lf 1062977066213671016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1144052860663447770) (lf 7748380198661611896868) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 128104984289447) (lf 7526983236581629083676) (lf 128104984289447) (lf 128104984289447)) (node (lf 127008023109831) (lf 2105377) (lf 127008023109831) (lf 127008023109831)) (node (lf 729169) (lf 7453367389375915655182) (lf 729169) (lf 729169)) (node (lf 3440913) (lf 11141021734) (lf 3440913) (lf 3440913)))) (node (node (node (lf 87420906365067) (lf 3342663) (lf 8781560015069509140550) (lf 87420906365067)) (node (lf 7583703085) (lf 9150548917749667250206) (lf 7583703085) (lf 7583703085)) (node (lf 131405532717255) (lf 10335035418) (lf 131405532717255) (lf 131405532717255)) (node (lf 1639371844329504812) (lf 8707773011286746021908) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7969822190145161576596) (lf 3441023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 67624193450027) (lf 7600896323561772761134) (lf 67624193450027) (lf 67624193450027)) (node (lf 990909030104334484) (lf 1125993376136511530) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192107217) (lf 8781596017478249103382) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 270353) (lf 6862963493724590800912) (lf 270353) (lf 270353)) (node (lf 499761) (lf 9150512912042392404040) (lf 499761) (lf 499761)) (node (lf 9224362949183415074970) (lf 1157562559160598638) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153060609606910172) (lf 111061680865316) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 163831125213227) (lf 8043564128240474112028) (lf 163831125213227) (lf 163831125213227)) (node (lf 128106595147973) (lf 891801246435426318) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105553) (lf 8781559984283183562766) (lf 2105553) (lf 2105553)) (node (lf 3195163) (lf 108863060230186) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 11342651537) (lf 3227943) (lf 8781713122063677227050) (lf 11342651537)) (node (lf 130304812884139) (lf 8855419025868775440412) (lf 130304812884139) (lf 130304812884139)) (node (lf 181425459019851) (lf 882794047583322132) (lf 181425459019851) (lf 181425459019851)) (node (lf 16040911047) (lf 1125977980356427790) (lf 16040911047) (lf 16040911047))) (node (node (lf 1450129) (lf 3359067) (lf 8560235117180634153034) (lf 1450129)) (node (lf 1482805) (lf 7600959370658021179432) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 1157555957124677668) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368015970476) (lf 84672461881366) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 981886983952621706) (lf 963877534184423468) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094124077) (lf 9150666020136072118318) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 1157554859894734918) (lf 1777753) (lf 1777753)) (node (lf 68727597867093) (lf 7231871359099246788634) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368103) (lf 8043708236831480463376) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9298122896727891165262) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 675618017215954958) (lf 16980353229) (lf 16980353229)) (node (lf 1056881) (lf 7453367402570055188518) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11476885643) (lf 3457325) (lf 9224263857341322543172) (lf 11476885643)) (node (lf 61026049810447) (lf 9371729702649489375262) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793849541) (lf 1157532866440626198) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803273) (lf 7748380189865518874644) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 116560313385109) (lf 3285391) (lf 1126010965705261130) (lf 116560313385109)) (node (lf 1396149973103861782) (lf 8855220876281263800364) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 6107619411) (lf 1157540564095877158) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058031) (lf 7231889371298733047830) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 34636696870935) (lf 963882483530252364) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091053) (lf 9371864823832450269238) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 17248632906) (lf 14564368537) (lf 14564368537)) (node (lf 68727731871803) (lf 9224263834251578359834) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 31338833174565) (lf 9371765728147973521432) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878649893058) (lf 9298276025712291807322) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967070879) (lf 8781397854696597929998) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 945847188998209574) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112161730035850) (lf 3522881) (lf 8781713136357328388164) (lf 112161730035850)) (node (lf 7010555477762724118670) (lf 9297996769550045495326) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 43435743043599) (lf 1157532866709061658) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943787) (lf 8781532965983954173972) (lf 16040943787) (lf 16040943787))) (node (node (lf 117659959230615) (lf 3539321) (lf 1062977063193772136) (lf 117659959230615)) (node (lf 12416639157) (lf 9150512896649229615148) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400518164) (lf 1157533967294447658) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9372022478413690945710) (lf 7748524306153106620438) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122606218043535) (lf 5829873768000938803216) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 9150566947541339553850) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139035) (lf 17248878696) (lf 138003542139035) (lf 138003542139035)) (node (lf 1144052309766652090) (lf 7231889378995314442276) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 11879653541) (lf 8043492070646436053020) (lf 11879653541) (lf 11879653541)) (node (lf 1035945575462789314) (lf 725162012908371982) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1827037) (lf 8781532962685419290638) (lf 1827037) (lf 1827037)) (node (lf 3293461) (lf 7748515309948968140842) (lf 3293461) (lf 3293461)))) (node (node (node (lf 113811198828687) (lf 3490121) (lf 8781596043866528170054) (lf 113811198828687)) (node (lf 11879702701) (lf 9298140884738121613342) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491847) (lf 1125988427864424474) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104127639757) (lf 9224281845351552991252) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 50031738724379) (lf 927848735286345744) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751533025091610) (lf 9371846805035894243374) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 48934106488855) (lf 909834887673495620) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507191877809) (lf 8707908120375079010326) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1319057) (lf 7600842263873569800208) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 9372081006510169096264) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 6051198666989325418510) (lf 6241869901) (lf 6241869901)) (node (lf 1153060608667254972) (lf 127554355527716) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1053944579064430763) (lf 9371765730346996776988) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128107668906183) (lf 945844441963970574) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925349) (lf 8781596013080202592270) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 8707773023381373927466) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 1597579) (lf 3359007) (lf 8560235099588448108586) (lf 1597579)) (node (lf 59926672416811) (lf 8043618171436002656284) (lf 59926672416811) (lf 59926672416811)) (node (lf 14564270277) (lf 88520216444942) (lf 14564270277) (lf 14564270277)) (node (lf 128658297356482) (lf 8781695092272004923406) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 927837191354310794) (lf 3260747) (lf 8781695123058330501190) (lf 927837191354310794)) (node (lf 11879686289) (lf 6420241649148895789096) (lf 11879686289) (lf 11879686289)) (node (lf 8781587041621250719886) (lf 1157518573728776228) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057823917) (lf 115458653700116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1270064576834289691) (lf 963877532842246168) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 138001394393243) (lf 7822347324439237607470) (lf 138001394393243) (lf 138001394393243)) (node (lf 119311441649815) (lf 1157554859760517188) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445818464107210014896) (lf 129752439291926) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1315075283132653572) (lf 9371765723749927010320) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1548465) (lf 9298122895628379537484) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 8781316789903305113614) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186097745982) (lf 130852890460196) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13423018128) (lf 3424553) (lf 130853293113386) (lf 13423018128)) (node (lf 12684992677) (lf 9372080982320913285148) (lf 12684992677) (lf 12684992677)) (node (lf 8634058123378647646346) (lf 1157552657516003348) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642313) (lf 7453160227091591118868) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 15944596496389) (lf 3440993) (lf 9224317903835385970762) (lf 15944596496389)) (node (lf 12416622757) (lf 9150512894450206359592) (lf 12416622757) (lf 12416622757)) (node (lf 16174948559) (lf 1125990077601628196) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574767) (lf 738672810045767702) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478164998020239958042) (lf 927848737836482614) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4094009373) (lf 9371765743541136310324) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 17248600134) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 8707610884998695272474) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1324087980348203014) (lf 9372080975723843518480) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 46734412128261) (lf 9372026966613175435342) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604059) (lf 6125057700878335901710) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 107763280150566) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13758505099) (lf 3359031) (lf 909834884653596740) (lf 13758505099)) (node (lf 97318524477583) (lf 7896026205547059920926) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432133) (lf 1157552657650221078) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052579048063144) (lf 7453250299084138692628) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 47830836387863) (lf 3457393) (lf 127557442535506) (lf 47830836387863)) (node (lf 12819292311) (lf 7527109346167288709164) (lf 12819292311) (lf 12819292311)) (node (lf 119861130453186) (lf 1157555957258895398) (lf 119861130453186) (lf 119861130453186)) (node (lf 140203773485231) (lf 93468555034646) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 34636696838159) (lf 963886881576763476) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341807) (lf 9372062982216054931510) (lf 4228341807) (lf 4228341807)) (node (lf 51133398212635) (lf 1071972168693039186) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204713140459) (lf 9224416956638909235226) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 10920940896786848227366) (lf 9372080980121890029592) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1468220762757857351) (lf 9372081028500401651824) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14966972575) (lf 7453250295785603809294) (lf 14966972575) (lf 14966972575)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43432789811215) (lf 3293509) (lf 9224444001326417690692) (lf 43432789811215)) (node (lf 8781505959233624260750) (lf 9371864810638310735902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61029271330831) (lf 1157552657918656538) (lf 61029271330831) (lf 61029271330831)) (node (lf 1941613) (lf 8560181044298291658772) (lf 1941613) (lf 1941613))) (node (node (lf 10330573028833030774804) (lf 3416479) (lf 130857722298476) (lf 10330573028833030774804)) (node (lf 12416622745) (lf 9150666019036560490540) (lf 12416622745) (lf 12416622745)) (node (lf 117112149942421) (lf 1157554858015686698) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722695729) (lf 8560199059796312801302) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8191210140627843104918) (lf 7895909104260166680592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 9298276008120105762874) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356763) (lf 17248911468) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672658419804) (lf 8781415881189735350308) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15637815465) (lf 6862945485923151052828) (lf 15637815465) (lf 15637815465)) (node (lf 57729796874311) (lf 1157515273717448718) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810649) (lf 8707754993589701623822) (lf 1810649) (lf 1810649)) (node (lf 3326231) (lf 9224254835848416624682) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 4630814725) (lf 3178789) (lf 115460130095146) (lf 4630814725)) (node (lf 11068532865974057410602) (lf 9371783744745506291740) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8560262142083443769540) (lf 1125988427059118094) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 8781713106670514438158) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090458612408334) (lf 3457357) (lf 1062958371496099910) (lf 10035389090458612408334)) (node (lf 16174686353) (lf 9297942731852075089960) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 1157533966891794468) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590605) (lf 129752305074196) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 102815008776331) (lf 981891931620196380) (lf 102815008776331) (lf 102815008776331)) (node (lf 138001528610987) (lf 9150512897748741242926) (lf 138001528610987) (lf 138001528610987)) (node (lf 122609976533143) (lf 141300398456900) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007733) (lf 10067279894) (lf 1007733) (lf 1007733))) (node (node (lf 125905692598437) (lf 8043618164838932889616) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515681) (lf 9150666036628746534988) (lf 1515681) (lf 1515681)) (node (lf 14832853205) (lf 6051207674188580175886) (lf 14832853205) (lf 14832853205)) (node (lf 1153061709118423230) (lf 7305676356389798494246) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1171595) (lf 3162411) (lf 7453376426261984362564) (lf 1171595)) (node (lf 8707709976289488486564) (lf 8043555122140730982430) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162635) (lf 17248190484) (lf 59928820162635) (lf 59928820162635)) (node (lf 1621357445551554600) (lf 693635714260353044) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 10182981059645284720644) (lf 3539297) (lf 127556905664586) (lf 10182981059645284720644)) (node (lf 12148056213) (lf 9150666016837537234984) (lf 12148056213) (lf 12148056213)) (node (lf 16174948553) (lf 882796797234806822) (lf 16174948553) (lf 16174948553)) (node (lf 1648379043718479918) (lf 7231871356900223533078) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14832345243) (lf 954870335869190202) (lf 14832345243) (lf 14832345243)) (node (lf 12685107373) (lf 9371864822732938641460) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 1157552661139882058) (lf 8120901657) (lf 8120901657)) (node (lf 1153058409375531192) (lf 93468823470106) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 100067236446375) (lf 6862900447727854010392) (lf 100067236446375) (lf 100067236446375)) (node (lf 1459212463857246212) (lf 9150666041026793046100) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376054815) (lf 8707601871202370748430) (lf 6376054815) (lf 6376054815)) (node (lf 3227907) (lf 8781541983078813581350) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11611119761) (lf 3506491) (lf 8781596042767016542276) (lf 11611119761)) (node (lf 96218744414351) (lf 7379535385880762466334) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611405) (lf 17248206870) (lf 15906611405) (lf 15906611405)) (node (lf 9150666052578913616040) (lf 93468420816916) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10256777044239291965446) (lf 3252619) (lf 9224435001823744327762) (lf 10256777044239291965446)) (node (lf 3825655833) (lf 7600977387255553949740) (lf 3825655833) (lf 3825655833)) (node (lf 46734814781461) (lf 11141128230) (lf 46734814781461) (lf 46734814781461)) (node (lf 131407143362735) (lf 7748515298953851863062) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 86441664369572614550765582) (lf 1080981571400237142) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228309023) (lf 8855355991966666555450) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 17248698450) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067032763) (lf 10335715354) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 11342766245) (lf 6641539521041959993372) (lf 11342766245) (lf 11342766245)) (node (lf 118211393167559) (lf 141303082745889) (lf 118211393167559) (lf 118211393167559)) (node (lf 778321) (lf 93468018163726) (lf 778321) (lf 778321)) (node (lf 3293455) (lf 9224434977634488516646) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9961593097067841052678) (lf 3227975) (lf 7748542346939895201862) (lf 9961593097067841052678)) (node (lf 7583703087) (lf 9298086841542593069086) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 1157555956453589018) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792233005) (lf 108861583835156) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12416393365) (lf 3539325) (lf 137454926381166) (lf 12416393365)) (node (lf 16711622809) (lf 7600869301964008489006) (lf 16711622809) (lf 16711622809)) (node (lf 8117540287063797563540) (lf 141298653626410) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111225898279995991730552880) (lf 111060741341206) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 270367) (lf 7822131135164449013776) (lf 270367) (lf 270367)) (node (lf 516153) (lf 9298077857433082495048) (lf 516153) (lf 516153)) (node (lf 9224371956933029675210) (lf 15973228654) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 107763145932836) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1342104577880981547) (lf 9297933718055750565916) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12101532535098593321028) (lf 1157518572252381198) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1777873) (lf 9224263827654508593166) (lf 1777873) (lf 1777873)) (node (lf 3473689) (lf 8707755008982864412714) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 2617434119) (lf 3326245) (lf 1044928579823796266) (lf 2617434119)) (node (lf 130304007577771) (lf 8043708243428550230044) (lf 130304007577771) (lf 130304007577771)) (node (lf 1486237360290627659) (lf 738678859507204116) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040927463) (lf 130851414065166) (lf 16040927463) (lf 16040927463))) (node (node (lf 11879456911) (lf 3342675) (lf 130855172161606) (lf 11879456911)) (node (lf 1491124) (lf 9297996775047603634216) (lf 1491124) (lf 1491124)) (node (lf 5436448841) (lf 1157552658589745188) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368016167116) (lf 1125981278891311124) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 981871590655615114) (lf 981891931754414110) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16845856923) (lf 9371900848231422787630) (lf 16845856923) (lf 16845856923)) (node (lf 972895731106496662) (lf 909835987185123398) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389566549) (lf 7305649328194964455450) (lf 8389566549) (lf 8389566549))) (node (node (lf 125355869667493) (lf 9298077826646756917264) (lf 125355869667493) (lf 125355869667493)) (node (lf 2105505) (lf 9372062994310682837068) (lf 2105505) (lf 2105505)) (node (lf 14832804045) (lf 7453160223793056235534) (lf 14832804045) (lf 14832804045)) (node (lf 1056895) (lf 8781415882289246978086) (lf 1056895) (lf 1056895)))) (node (node (node (lf 10403045515) (lf 3309867) (lf 8781541999571487998020) (lf 10403045515)) (node (lf 25841409253391) (lf 8043564129339985739806) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124504285802504266) (lf 765700457405693974) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132506789388489) (lf 90169885884436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136348821) (lf 3162479) (lf 1071967769774112842) (lf 117110136348821)) (node (lf 1499191) (lf 9372080988917983051816) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 909818394999078950) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192090831) (lf 747680009300525078) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 8117414157133615939732) (lf 963880284506996808) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058205) (lf 9372080995515052818484) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 141300801110090) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979451) (lf 107762474844186) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 126456052433063) (lf 9297870665461944008728) (lf 126456052433063) (lf 126456052433063)) (node (lf 125908377247941) (lf 9150666044325327929434) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070935) (lf 7231871352502177021966) (lf 14967070935) (lf 14967070935)) (node (lf 3293443) (lf 8781559997477323096102) (lf 3293443) (lf 3293443)))) (node (node (node (lf 94568470151306) (lf 3440961) (lf 8781695121958818873412) (lf 94568470151306)) (node (lf 131404458746023) (lf 8043618172535514284062) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523139599) (lf 765700457674129434) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906726059) (lf 7748515297854340235284) (lf 15906726059) (lf 15906726059))) (node (node (lf 100066162573463) (lf 3449251) (lf 14093811794) (lf 100066162573463)) (node (lf 3825541145) (lf 9298077842039919706156) (lf 3825541145) (lf 3825541145)) (node (lf 64327672045637) (lf 882798996258062378) (lf 64327672045637) (lf 64327672045637)) (node (lf 8855513644349823500462) (lf 107762206408726) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 105014032031887) (lf 6346364587667236257808) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325111) (lf 8855364999165921312826) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439179) (lf 1157554862176436328) (lf 121510733439179) (lf 121510733439179)) (node (lf 1144052860663447738) (lf 8781397866791225835556) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 12416524455) (lf 7600770212876601507868) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489772093634) (lf 141304022384673) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1056857) (lf 7748515294555805351950) (lf 1056857) (lf 1056857)) (node (lf 3457297) (lf 137450094542886) (lf 3457297) (lf 3457297)))) (node (node (node (lf 96217938927759) (lf 3375433) (lf 909835984165224518) (lf 96217938927759)) (node (lf 3288670225) (lf 9298122870339612098590) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 10805788698) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639378441399271468) (lf 8781559987581718446100) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (node (lf 67624193450011) (lf 8043618181331607306286) (lf 67624193450011) (lf 67624193450011)) (node (lf 990910679573102740) (lf 1157562554597195818) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507192107185) (lf 945838392905187350) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1319071) (lf 7895981161854204739600) (lf 1319071) (lf 1319071)) (node (lf 466993) (lf 9371873840927309676616) (lf 466993) (lf 466993)) (node (lf 9224371956382669815962) (lf 2105460) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910140) (lf 8781596025174830497828) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 163831125229611) (lf 6862999529118679597084) (lf 163831125229611) (lf 163831125229611)) (node (lf 13490512069) (lf 1157533965415399438) (lf 13490512069) (lf 13490512069)) (node (lf 1712289) (lf 909805197839646734) (lf 1712289) (lf 1712289)) (node (lf 3244315) (lf 9224263843047671382058) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 13490135185) (lf 3260711) (lf 1062942978333311018) (lf 13490135185)) (node (lf 15906218155) (lf 9150566931048665137180) (lf 15906218155) (lf 15906218155)) (node (lf 120410416455883) (lf 891801246838079508) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 137448483930126) (lf 16040911015) (lf 16040911015))) (node (node (lf 1712273) (lf 3490139) (lf 8707809069770579001418) (lf 1712273)) (node (lf 64325524299813) (lf 8855355982071061905448) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436416017) (lf 90170758955044) (lf 5436416017) (lf 5436416017)) (node (lf 9298226494919463764140) (lf 6125057705276382412822) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1286173) (lf 927848737299611694) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 9298239972726016966702) (lf 4094124061) (lf 4094124061)) (node (lf 5973401685) (lf 1071965573770756166) (lf 5973401685) (lf 5973401685)) (node (lf 68727597867061) (lf 7305658335394219212826) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10846928735012546469894) (lf 8855364976076177129488) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1663171) (lf 9371909873022863589454) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 82472901722126) (lf 14832738461) (lf 14832738461)) (node (lf 2105599) (lf 7748515307749944885286) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13624369291) (lf 3506477) (lf 7748542345840383574084) (lf 13624369291)) (node (lf 61026049777679) (lf 7822230222052832739358) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 891801246972297238) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803241) (lf 747678909788897300) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 116560313417877) (lf 3309935) (lf 137452510462026) (lf 116560313417877)) (node (lf 11437260579666835849238) (lf 9297942734051098345516) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1522266157846528083) (lf 1157552658723962918) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140203907735759) (lf 7453250300183650320406) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 52228882915351) (lf 1144026468625399884) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091037) (lf 9371873831031705026614) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 1126010968322555978) (lf 16711885001) (lf 16711885001)) (node (lf 8523833435) (lf 111061009776666) (lf 8523833435) (lf 8523833435))) (node (node (lf 57727112241189) (lf 8043618169236979400728) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276696404162) (lf 9372063002007264231514) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14967038159) (lf 91268994875406) (lf 14967038159) (lf 14967038159)) (node (lf 3416479) (lf 115459861659686) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112161730035856) (lf 3547567) (lf 1062957271984472132) (lf 112161730035856)) (node (lf 8781505959783715651750) (lf 9371783745845017919518) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104534031) (lf 891801247240732698) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846250187) (lf 882786898610257940) (lf 16846250187) (lf 16846250187))) (node (node (lf 117659959279767) (lf 3187075) (lf 129757942218856) (lf 117659959279767)) (node (lf 12416639145) (lf 9298086849239174463532) (lf 12416639145) (lf 12416639145)) (node (lf 119311307530437) (lf 909820594022334506) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974385) (lf 8707754997987748134934) (lf 1974385) (lf 1974385))) (node (node (lf 122608365592727) (lf 6346382602065745772560) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819292335) (lf 9298140900131284402234) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 1126027460996972648) (lf 122610245066955) (lf 122610245066955)) (node (lf 2072701) (lf 7305676355290286866468) (lf 2072701) (lf 2072701))) (node (node (lf 128104984289445) (lf 8855148809891132719132) (lf 128104984289445) (lf 128104984289445)) (node (lf 1035945575865442498) (lf 1157507577135939598) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1827033) (lf 882783600075374606) (lf 1827033) (lf 1827033)) (node (lf 3211543) (lf 8560172049193664806954) (lf 3211543) (lf 3211543)))) (node (node (node (lf 783713206245908618) (lf 3539273) (lf 945864781184254022) (lf 783713206245908618)) (node (lf 11879702697) (lf 9371927861033094037534) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 1157562553523453978) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639725) (lf 8560235087493820203028) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 50031738740763) (lf 963877532305375248) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107371) (lf 7600977388355065577518) (lf 12685107371) (lf 12685107371)) (node (lf 47834326425623) (lf 1157536168062566468) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507057856721) (lf 1044917584707518486) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1351717) (lf 8043564121643404345360) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 8855365009061525962828) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 6272559595874242691086) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 8781713118765142343716) (lf 2089087) (lf 2089087))) (node (node (lf 1053937981860438154) (lf 7379535384781250838556) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15638012103) (lf 1157552657113350158) (lf 15638012103) (lf 15638012103)) (node (lf 1876163) (lf 945833994858676238) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 8781559999676346351658) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1589386) (lf 3408159) (lf 8707809052178392956970) (lf 1589386)) (node (lf 33538124898341) (lf 8855274910680699322396) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638012101) (lf 141296774578190) (lf 15638012101) (lf 15638012101)) (node (lf 15906709733) (lf 1044913186661007374) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187857) (lf 3293515) (lf 1044943972986585158) (lf 1187857)) (node (lf 16174686381) (lf 7600842277067709333544) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297806) (lf 882795697723179044) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091597) (lf 9224317874148572020756) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 87421711769739) (lf 878288799225069596) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819325099) (lf 7896134300734210031662) (lf 12819325099) (lf 12819325099)) (node (lf 122609976631495) (lf 1071964474259128388) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445818464107209818288) (lf 9224434968838395494422) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1315079681179164676) (lf 7527109330774125920272) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1548449) (lf 8855419052257054507084) (lf 1548449) (lf 1548449)) (node (lf 8389369933) (lf 666610817961197582) (lf 8389369933) (lf 8389369933)) (node (lf 140204578824415) (lf 11006804004) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13423149200) (lf 3457321) (lf 9224443987032766529578) (lf 13423149200)) (node (lf 130304812884133) (lf 6862945487022662680606) (lf 130304812884133) (lf 130304812884133)) (node (lf 8634058124478159274122) (lf 1157554856539291668) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642281) (lf 675621315750838292) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 29139004497941) (lf 3473761) (lf 8707908148962381332554) (lf 29139004497941)) (node (lf 12416622741) (lf 9371873823335123632168) (lf 12416622741) (lf 12416622741)) (node (lf 14027448465) (lf 1157562554194542628) (lf 14027448465) (lf 14027448465)) (node (lf 62129856700463) (lf 90170020102166) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10478164998020239958036) (lf 954870335600754742) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8389107757) (lf 8043618184630142189620) (lf 8389107757) (lf 8389107757)) (node (lf 5973385241) (lf 1157562556476244038) (lf 5973385241) (lf 5973385241)) (node (lf 140754200363192) (lf 91269800181786) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 100617059377319) (lf 5829873772398985314328) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463857270853) (lf 9298276019115222040654) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 7231862345302922264590) (lf 6376087583) (lf 6376087583)) (node (lf 3187075) (lf 9224254833649393369126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11611119755) (lf 3359035) (lf 111063828348996) (lf 11611119755)) (node (lf 131403519221927) (lf 8043600158137004769310) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906513101) (lf 1157555956185153558) (lf 15906513101) (lf 15906513101)) (node (lf 8855486620552901755048) (lf 7748398204264028389396) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 47832447000599) (lf 3482023) (lf 8781713144053909782610) (lf 47832447000599)) (node (lf 12282290327) (lf 8043618180232095678508) (lf 12282290327) (lf 12282290327)) (node (lf 1744981) (lf 91270270582822) (lf 1744981) (lf 1744981)) (node (lf 131407411798191) (lf 9224137731262988501014) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 52228882882575) (lf 981901280086278228) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 9372080996614564446262) (lf 4228341791) (lf 4228341791)) (node (lf 52232909840411) (lf 1157555960211685458) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204713140443) (lf 1062934182240288794) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10920940896786848227364) (lf 6198817663272125448220) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1468216364308684806) (lf 9372081032898448162936) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 17114587295) (lf 8560054940210190172174) (lf 17114587295) (lf 17114587295)) (node (lf 3383707) (lf 8781713119864653971494) (lf 3383707) (lf 3383707)))) (node (node (node (lf 43433863553039) (lf 3342661) (lf 13154287684) (lf 43433863553039)) (node (lf 3288719405) (lf 7896134291938117009438) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465358) (lf 1062938033081122842) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 8707754996888236507156) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268893333) (lf 3441021) (lf 15838642284) (lf 10268893333)) (node (lf 16711622837) (lf 9298239971626505338924) (lf 16711622837) (lf 16711622837)) (node (lf 119311307415701) (lf 1071950180607967274) (lf 119311307415701) (lf 119311307415701)) (node (lf 111225898279995991999184976) (lf 8707773012386257649686) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 8191210140627843104910) (lf 8043483056850111528976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 9372062984415078187066) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855819) (lf 1126029660020228204) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 765702104391434276) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8560118009301034123428) (lf 8043537106642709839900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57730333745223) (lf 747686058359308302) (lf 57730333745223) (lf 57730333745223)) (node (lf 1810641) (lf 8781541969884674048014) (lf 1810641) (lf 1810641)) (node (lf 3375385) (lf 7453376411968333201450) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1543626759) (lf 3195173) (lf 9224317886243199926314) (lf 1543626759)) (node (lf 11068532865974057410596) (lf 8043681221830785957916) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1663051) (lf 1157562552718147598) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 1062927585170522126) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090458612408334) (lf 3490125) (lf 129755660517446) (lf 10035389090458612408334)) (node (lf 8855234388183685070992) (lf 9371729708147047514152) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465225) (lf 909817295487451172) (lf 5436465225) (lf 5436465225)) (node (lf 139104127590573) (lf 9224434967738883866644) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 120409073901723) (lf 878304192522305566) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610971) (lf 9298086850338686091310) (lf 138001528610971) (lf 138001528610971)) (node (lf 999917878962176198) (lf 13154656324) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 958547) (lf 137449020801046) (lf 958547) (lf 958547))) (node (node (lf 125906229469349) (lf 9297996761853464100880) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105529) (lf 9298239989218691383372) (lf 2105529) (lf 2105529)) (node (lf 14832853197) (lf 6272568603073497448462) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099197104318) (lf 7453250308979743342630) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1269899) (lf 3195179) (lf 7748524331441874059332) (lf 1269899)) (node (lf 1433647) (lf 6862972508620426952734) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 1157562553120800788) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789404873) (lf 84672327663636) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516339658901) (lf 3211625) (lf 8781713139655863271498) (lf 99516339658901)) (node (lf 101716973625493) (lf 9298239969427482083368) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027399313) (lf 1157532867514368038) (lf 14027399313) (lf 14027399313)) (node (lf 13503584177088541343790) (lf 7305658333195195957270) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 121508719730843) (lf 963877535123947578) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685107357) (lf 8043744285419708792884) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 1157554860163170378) (lf 14564384981) (lf 14564384981)) (node (lf 2056315) (lf 7305793443383040573466) (lf 2056315) (lf 2056315))) (node (node (lf 1035927981531660455) (lf 7600770210677578252312) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117111747322053) (lf 9372026969911710318676) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 90169483231246) (lf 8523604047) (lf 8523604047)) (node (lf 3252619) (lf 891803993469665318) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13758603409) (lf 3350935) (lf 945863681672626244) (lf 13758603409)) (node (lf 131403384971431) (lf 7527109338470707314718) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 738678859909857306) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 9224137730163476873236) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171548823) (lf 3375481) (lf 1071972167820623954) (lf 118208171548823)) (node (lf 8120639543) (lf 8043699245025388494892) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158293) (lf 17248337958) (lf 64327135158293) (lf 64327135158293)) (node (lf 140203773255855) (lf 8560172038198548529174) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 87421577519247) (lf 1144046259834699888) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 9298077849736501100602) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 1126015366369067090) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578660539) (lf 137449289236506) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128104447402149) (lf 6862900449926877265948) (lf 128104447402149) (lf 128104447402149)) (node (lf 127007486189767) (lf 17247928353) (lf 127007486189767) (lf 127007486189767)) (node (lf 761945) (lf 9224137726864941989902) (lf 761945) (lf 761945)) (node (lf 3375377) (lf 130853024677926) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9961593105863934074886) (lf 3260743) (lf 8560199086184591867974) (lf 9961593105863934074886)) (node (lf 3288703017) (lf 9371873817837565493278) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967695) (lf 88521021751322) (lf 131405666967695) (lf 131405666967695)) (node (lf 1639378441600868428) (lf 9224263830953043476500) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 14563877013) (lf 3359103) (lf 16778215540) (lf 14563877013)) (node (lf 1531963) (lf 7600878309163263246382) (lf 1531963) (lf 1531963)) (node (lf 990910679573217428) (lf 11409825834) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 111225898279994892218925104) (lf 8560235088593331830806) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 270365) (lf 8043492064049366286352) (lf 270365) (lf 270365)) (node (lf 516145) (lf 9371864833728054919240) (lf 516145) (lf 516145)) (node (lf 8191345281055680184474) (lf 17248927854) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 7748524313849688014884) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1342104577880981547) (lf 6862972507520915324956) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912455614661) (lf 882794047180668942) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105561) (lf 8560199055398266290190) (lf 2105561) (lf 2105561)) (node (lf 3490073) (lf 8781541985277836836906) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 4764917767) (lf 3162407) (lf 127554758180906) (lf 4764917767)) (node (lf 11611234469) (lf 8043735265026314502172) (lf 11611234469) (lf 11611234469)) (node (lf 181424653697099) (lf 765700457271476244) (lf 181424653697099) (lf 181424653697099)) (node (lf 15638257863) (lf 9224443971639603740686) (lf 15638257863) (lf 15638257863))) (node (node (lf 11879456911) (lf 3391829) (lf 13288505414) (lf 11879456911)) (node (lf 1523892) (lf 9371783751342576058408) (lf 1523892) (lf 1523892)) (node (lf 7583965261) (lf 1157554857613033508) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167084) (lf 137448886583316) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 981886983952629915) (lf 954870334661230632) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150619963546) (lf 8855419035764380090414) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 999917878962077846) (lf 1157536168196784198) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8389566517) (lf 8781388854094412939290) (lf 8389566517) (lf 8389566517))) (node (node (lf 125356406538405) (lf 9371864802941729341456) (lf 125356406538405) (lf 125356406538405)) (node (lf 9445588753034933305504) (lf 9372081008709192351820) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353237) (lf 8559964868217642598414) (lf 16980353237) (lf 16980353237)) (node (lf 1056893) (lf 93469628776486) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11476787339) (lf 3326251) (lf 891820486144081988) (lf 11476787339)) (node (lf 61026049810471) (lf 8855220868584682405918) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285802504260) (lf 1157518572789252118) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132506789388457) (lf 6272640663966070390804) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 98966516727957) (lf 3211631) (lf 130855440597066) (lf 98966516727957)) (node (lf 31339772698647) (lf 7527055302971760164908) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 1157536166049300518) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 91269531746326) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302559) (lf 927853686511222860) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 8043618185729653817398) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 13557309514) (lf 14564368585) (lf 14564368585)) (node (lf 8389615707) (lf 891797396399898650) (lf 8389615707) (lf 8389615707))) (node (node (lf 1384489) (lf 8855211858086892765208) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 9298239996915272777818) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070927) (lf 7453232281387094294542) (lf 14967070927) (lf 14967070927)) (node (lf 3318163) (lf 111061815083046) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112160656195722) (lf 3473729) (lf 1044942873474957380) (lf 112160656195722)) (node (lf 131403384938639) (lf 8855274911780210950174) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104534087) (lf 1157518573057687578) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846282987) (lf 8560172037099036901396) (lf 16846282987) (lf 16846282987))) (node (node (lf 117658348617879) (lf 3473785) (lf 137453047332946) (lf 117658348617879)) (node (lf 8120639529) (lf 9371864818334892130348) (lf 8120639529) (lf 8120639529)) (node (lf 51132995510293) (lf 1157532867782803498) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372026984762365821102) (lf 9224254824853300346902) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 122606218076303) (lf 6862873421732043227152) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 8043735281518988918842) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139091) (lf 1157555961688080488) (lf 138003542139091) (lf 138003542139091)) (node (lf 1144052860663316666) (lf 91270471270436) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 128105521160359) (lf 7822131141761518780444) (lf 128105521160359) (lf 128105521160359)) (node (lf 963883583378350274) (lf 725160913396727822) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1056849) (lf 8560172033800502018062) (lf 1056849) (lf 1056849)) (node (lf 3490065) (lf 7305793452179133595690) (lf 3490065) (lf 3490065)))) (node (node (node (lf 113811198713999) (lf 3424585) (lf 111063962566726) (lf 113811198713999)) (node (lf 7583703081) (lf 8855419026968287068190) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491851) (lf 10335821850) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507057873101) (lf 909808496374530068) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 32437673631771) (lf 3506559) (lf 32437673631771) (lf 32437673631771)) (node (lf 67623924883483) (lf 7600959373956556062766) (lf 67623924883483) (lf 67623924883483)) (node (lf 1761367) (lf 891820489163980868) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 115458787917846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1319069) (lf 8043555114444149587984) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 9298239987019668127816) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810525) (lf 141304022384756) (lf 1810525) (lf 1810525)) (node (lf 1153060609606779068) (lf 115459727441956) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 102816082649227) (lf 6863008536317934354460) (lf 102816082649227) (lf 102816082649227)) (node (lf 128107132035271) (lf 909815644944941070) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445732885817342951584) (lf 111060204470286) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277083) (lf 7748542331546732412970) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 13490266257) (lf 3309863) (lf 129753781469226) (lf 13490266257)) (node (lf 11879686309) (lf 9298140883638609985564) (lf 11879686309) (lf 11879686309)) (node (lf 8634058124478226456770) (lf 909808493555621908) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15503777959) (lf 6272568606372032331796) (lf 15503777959) (lf 15503777959))) (node (node (lf 14027202705) (lf 3318163) (lf 8781596046065551425610) (lf 14027202705)) (node (lf 64324987297813) (lf 9298077839840896450600) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965201) (lf 141298250973220) (lf 7583965201) (lf 7583965201)) (node (lf 9298240007367613317292) (lf 6272631657866327261206) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 33537051025429) (lf 954870335063883822) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107771) (lf 9372026949020989390894) (lf 8389107771) (lf 8389107771)) (node (lf 5973401673) (lf 1157555959406379078) (lf 5973401673) (lf 5973401673)) (node (lf 66528305913909) (lf 7453232287984164061210) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1324087980348211239) (lf 9371873810140984098832) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1728707) (lf 8855419053356566134862) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 6051225688587089690638) (lf 16980353181) (lf 16980353181)) (node (lf 2105597) (lf 8707745999584586399782) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13624500363) (lf 3522861) (lf 8560199085085080240196) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 8043591150937750011934) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980293) (lf 945838390623084566) (lf 13758980293) (lf 13758980293)) (node (lf 132506789159081) (lf 91269397528596) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1237015) (lf 3342703) (lf 8707908153360427843666) (lf 1237015)) (node (lf 12416639143) (lf 9371729710346070769708) (lf 12416639143) (lf 12416639143)) (node (lf 120410953392339) (lf 1062940782329954342) (lf 120410953392339) (lf 120410953392339)) (node (lf 140203907735727) (lf 7748398205363540017174) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 34636696870927) (lf 954876383787122766) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298010295745849426076) (lf 9371900852629469298742) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564270233) (lf 1157562556744679498) (lf 14564270233) (lf 14564270233)) (node (lf 8523833403) (lf 115459056353306) (lf 8523833403) (lf 8523833403))) (node (node (lf 57727649128485) (lf 9371864807339775852568) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026937276964839618) (lf 9372081016405773746266) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114587351) (lf 9224119712466432475150) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 9224317884044176670758) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1171471) (lf 3178821) (lf 129755526299716) (lf 1171471)) (node (lf 8781442908838841073806) (lf 8043681222930297585694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197556239) (lf 1157533966220705818) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250155) (lf 107762072190996) (lf 16846250155) (lf 16846250155))) (node (node (lf 1253401) (lf 3219847) (lf 15570206824) (lf 1253401)) (node (lf 12416639129) (lf 9371873825534146887724) (lf 12416639129) (lf 12416639129)) (node (lf 119311307530389) (lf 1157536166317735978) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946281) (lf 891795197376643094) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 122608365592719) (lf 6862891436130552741904) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819292319) (lf 9371927876426256826426) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 1157562558757945448) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732084845) (lf 7453250307880231714852) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416524453) (lf 9150296715071022415900) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 725164211931660302) (lf 1646665) (lf 1646665)) (node (lf 1827025) (lf 107761669537806) (lf 1827025) (lf 1827025)) (node (lf 3227927) (lf 8781532978078582079530) (lf 3227927) (lf 3227927)))) (node (node (node (lf 927828394321764490) (lf 3162443) (lf 115462009143366) (lf 927828394321764490)) (node (lf 11879702673) (lf 9298239963929923944478) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491791) (lf 747687708901818404) (lf 131406606491791) (lf 131406606491791)) (node (lf 130307900154029) (lf 8707809040083765051412) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1270046982769180699) (lf 981891930814890000) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685107355) (lf 9150503890549486485550) (lf 12685107355) (lf 12685107355)) (node (lf 12617996333166656897046) (lf 945863684692525124) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 132507057856689) (lf 127553416003606) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 29140078370853) (lf 8855220860888101011472) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564833) (lf 9298086866831360507980) (lf 1564833) (lf 1564833)) (node (lf 6241869853) (lf 7231790287708884205582) (lf 6241869853) (lf 6241869853)) (node (lf 69827243663423) (lf 1062939679798427684) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1053944578930204810) (lf 7527109337371195686940) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 128107132035269) (lf 1157554856136638478) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925351) (lf 115458251046926) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 909820591002435626) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p36112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x469e30d8604a32b0ca48ca51a580e2206c8d1c8cd0f95468614c829706c2467e16d82c88f5721ac3d58881082d467632f919c908f23c4423518b873e462a8cec3130401466e32b8604a333186c81247af8f961ebc40d81a087ab0e6c1ea5197856a45aa8cac7970b160ddc0938853232723943fe51918f361bb48c7c377118a231c42b518d845206628c5c4e509851ece08287f70f66221420d518991ca23028c3c5d9113623c4450518587320fcc1ea48dd8062085c02a48b191ba22c28c1ca89105d460641781f0a2ff0ab40cc517d8f4e22c4337516b85de0a6240ec81d0fc322ec3f04a858f461e7c3ce8bab0d4a2e8a3dbc237047a2fb223cc19b0f461e7c3ce85e90bc20e4c1c08a850cae1d4c3aa83130f6e1b44369825b00f211e455e856ea2a7454c1e34871913e21c28b4d0f70835328e8b781f48f5b1eb40014837846a07d23dbcc7922d62a1430a85f922d2195c3cf879d0eaa0c4c17787530a8617a42f088370ade33c469d8d5b19461edc0fa8235181645ee0168abc8f6f1e8c3ce882f106a1eac3db8819110e068420d822f08a21b5a651cca3040607cc41988350f661edc3fb88870836114422d8105181604dc016809300fd45e689a8816a2ef34bc3fa517581ce145a8b9c601223120de8b58a850c2a18042fc91690cae1e7c3ce875506261d4c8b982ef03361e8c3ce8393070233c46ad88370dae096c01c8006906f114420e9151078e21cc0fa87bb8f7620da8b9c7a30f3a08bc36b847919e208d460551718ea6159c6a6516ba2d62a128b7c83522db000c3dac7b70f6945a6542801922d245ae30d8d24a2d3006454286570f3e1e743aa831305de1d4c2a1819b0f460e4c1c086d10da61144117825b08f211f468b8cdb22cf106c8b2cb2b03e9458e89683c6a2c31eec410515f90420f2c8aec7bb10e51fce09c810500e21fcc8adc8df0f9145662f985e10ace120c8abc50b01b9328e0db81bd032a328a8aac0190f461e84321864507be06dc1e381a122a721c444f881ea2a30f7c1f183bb1a212af61cf8006910723344414a858f3e1e7455e8a850ea5453e00681889063003441881850f5e20428a2d1451a8d20563dd8814950b2a148a1d1431a9945361ce843f077d452e019843f00b545260c49147a26a20b28a2c70f1ad5450e3878d74a23b000c88e8188a28300640d1513f846e07c289ec011047a0692542cabd0f3e1e742b3875506262a1289dcd6f08b2349289cc3e3078d217e42f8418a26f004400c8bf4a26b2374406510b883243de00188831a5f23343d64a85950a35ba55bc093005a0202544d0ff03412a1654285f905de150c3d1879f15121a541778cf10a8610a487c88350f6e221c20c8d3a956700340c24a9d8e262e8a544c19b07020e4c12e8a9d0c2e2a246784a9d9a4a33c487c8d3b106a1164545cb1908352a161c0819b07260974177839f0a861e8c3d085f30bd218146b78a8b150a182c304844f156e2a7455990f719ca321467683df086200343258419036e217e43f87a7101a217c0c3871907592a761c48393045a1e8c3cf8cdf1a5e2a7464850f7956633946428431001a1064644d12907512ace87c8ab3165720d458cc89f110d2ade1c48393045a1e8c3cf8cd71a0a322454ec237156d2a16545819b07020e4c12e8543150a2a7454490f6956710642188d64953b18445448a9c955b10c420c4a9d8bd217cc22787a30f421e7c66f8ce519c633b466b86df08622a3e5c78a8d8e262e32542ca8b03360e041c9825d073e1e8c3d0879f0be617a45428611089e2a2466f8ce519c633b466b86df08622e3c5c68a9d0e3a063c5954a89846e442a542c19b07020e4c12e87a30f3e1e741c78389045a079c556823721f22a245468a8f150a20d435186690f6e34bc443841a955b0e3c1c9819b03ce0e0412e87a319ca338c36f8a89047a44645f64a8b83360e041c9825d0c1a183c3038a8b194606f46ad4a8b9a220e3c1c9819b03ce2a2c3d1879f19e2328c6ba8d5b046e43e40068a89151a20b4312871b0f4e217c1d54a8b8f461e843ce8ab3155a1a945454abd8f3e1e74328865d0cbe2c643ab8d65157a33c2899c4592263106c897c3cb225b444c440512b88320eb4894c87f224f237442f4abd9a76066c1c0839304ba2af46b7512580160eb2890c2b505312af62f485e10ade150c14c8237157a1eac45b88190bfe17ec0cd87a30f420e3c1c082b5034a067c0088019036e191416486030bfe448428583dd08a21ab4891c6df1ab5448688d8bf4957b20bc44081f108321e8c3cf866b0cda2c7255bc209156e2af43338aba9633197c32e86510ea234ec2fd82ef070217fc3d08c7903360e4c12e87a319e235bc11b8b19036e1914885c7a30f421e7c6b28d751ab61b7c58d871316392c660cd83810726097411b90f9105e20d43d587b71032221c0d0801500322c648878d252216313258cc7a30f3a2c5c58c86a30835447e0c38003223b203446e87a4a237180c88cc02d000d445e21883aca22b00240c4511391be21aa888c8cd1061443e2a68d4ca21b00b4042510b8c06441e28584c49a57441c69551098cd619b45db51078e1e34d2882d0f922070694880c82f21ff237c40c50fd88b20f2a87dc7a30f3a093c36950f9846e07d287bcce3037a321287ac019034943ce24d82770c521bb2878c3cd0819) (ReplayFast.packedGroup 6 0x1e8c5a1879f168e199c3d08b450dd22ce43128d550b0e24ac4dd82d9167e14a424d879307260e0444586ef0dce09b413b82790d422bc4548898503b2024c131488b82e217bc2f488c111861ef43df888b0fd610dc07283a124992cf63ce87a1168a24ac4dd82d902e21ba459c85290f462d0c24d805300a227ec4c28279167a1f443e987d50f7a1efc3e087fd0fd6215c453814901c524ae3ce87a316861e7c5a3812324aa358c3338b3b24a624ac91d5255a4a62cfc374879d0f422d143cf8b47125617bc2f4838f07121c7459280b309ea0acc308800700960eea929cb3f0f3a1e8c5a187a1168a1ba459c862502461e7c5a385ef0bd20e3c1c48ac30cd235546b1871d164a02cc27a82b30c1248fe0f18194967f1e743d18b430f422d143748b390c4a1e7c5a3892b167e1c6c91f9251a3ba356291fc79f0f3a2d1c59f87a316861ba459c8123125617cc2f4923f1676113c927c033000d48fe33383a31a09292e38d8d6291a71ef444584368dd31e743d18b4302461e7c5a386e91676199c6b246e98f3a1e8c5a187a1168a1ba43138a91003e261401089bb24aa494c3ce87a31686127c3d08b450a5a05c449580910fa21f4c3ea87bd0f7e1f043fe87eb10ae229c071814913f601240034149817e1e7c3ce8b470f2617841ca83810b160ca42ec812506ee052407a816514951ba63ce87a316861e7c5a386e90cd2199c5618b3b247e234c928805100a626144fd817304f2162c1948b3d0fa21ef43fe924f024d48fe3ce87a124aa2d12469c79d0f422d1459f85250f3e2d1c38d87930e4a234c3df87d30f462d0c3748667167619a45619253167b01444c28173247d1ba6091879d0f422d143d18b430f3e2d1c3c98d5507fa494c37488c30f7e234c92a8b3d167e1c6c2928724967b1e743d08b45024649546aa83fd080e1e8c5a192530dd2230c3df88251a0a346c1ef84c7167a148429689bb00422a440e281c7003200341e492578756449c434525585ae0b64548802113752cf60918d5507fa1e743d18b4324a61ba446187bf11a61e845a287930e451ba63ce87a316861e4c2f985e10dde1ba4248849f0d422cf44c280930911494e13b82791522007c4c2525182461e743d18b430f3e2d1c1d78b3b0cce101c6aa524f8bde17a4926c0a309e948fe24f8090824748fc09186071ab5492e13c849f0ddd4926191876ca48f0ca42c587250eda2344922c8e511c5490e00683ad10ce20540c45179a2f2068a920c81310cb227c432523d82e203943f487bd0ffa049a091c79d1256048c91e523f8f3a1e8c5a187a1168a189459c86271522188c091866512561e4c1c9838f07120e0414c8295247a17e430781e70566007c01081b50146261400389bb02e609e424f81f705b214b407287eb0f7e1f4c461808f0dd6017c3508260a47b1e8c3cf86970d2a48ee0258006a46f1f143f852358316079a091d2370ca6193c32a81231ad6446c91a41238ca219543ce87a1168a1e7c5a3838907021c6c38e8b3f164a02cc05a829913760c5c3ce87a1168a14b416c80a302e21e7c5a389fb0b160ca407a812324731ff43de87e901c945fe114917ea46f17ec332879d0f422d143d18b430f3e2d1c3c985ef0bd248dc0be822915861a7c1398327041e112c41d84f50f822cfc474871b0b061db291bc38f07121b6615982948daf1b642ff86d6a46b1e743d18b430be617841c983810d4209842438af10d4e2cf2919c31105310a4e1888292a46300ec003522f862a0a62672cce51ac208dc660522d9a4e11646b9522b806a046a914c7a30f3e193c34a48938006224c45d87b0a44f0c5408952258c360f728aec79f0f3a1d4c2b58478904320848ae83c8a447142c1ee5221806a001a88ac29f222904361ac810d02cd1cb631e872c93db488418f831b13d948864f4832714150f761cd83dca3d747ac09351f38bc21e748f9521f870217840b3410b8216001a90ec2e505291a363468604a43700bc02c489782520aca26dc5d9112e136a907c177241d48660d382c8a42f0e7c288520f8b26483a8e9c7a123a548560bb832f06aa0e5a909c2e505be0a52908c60b032d483e2db85f6a41b08d40d09101106d482e36386048e171e8c256870aa41318cc31c8604a40f1e8c38552058b1a163c1df441d883a120a901c85306ed48061ab91ff86ba0a628fec6df0d5947ee1cc83bca3bf477c1bb51f986be0d6414c51f790060bec3e1884ca3eb0e6c00351f38906122432c86d2a3e300bc02a51ef8f8a22b28f6c7bf11a547ae2ec87fd11ca228a8f4c8e51071479e17191e585ba0a528f1c6590c09225e45188e5112d22a63e188a90bb11ece2a887b2a3c31774241488f9156223a8efc85111df23c447747dd91be1f723fac8cd0fe9477630483bca3b7092c10051d98c3e18128ebc30b05860a628eac2a90331474e320872ca3a3194434c51cf865a0a5a8e6c65d089d32966528ca7072d472e1d784eaa393197c30251c78c0e18128e2c33305060e5a8e1c60f0c22113a0b0c17502c147063288604a37f116c1e351bd995232ac1cb51bb8cae469a2cdc79f0b361dea419c7f7117620ca8dcc429083146de2148416a36b0ab405b4c19982e30641cb4b2b882e2cac0f951b386ae0c5a8d8c45b205d46be0ba835902c11f263e488df110146b603891aba34621b28d4d0ff1101)) (q (ReplayFast.packedGroup 6 0x2e063cf879d0f462f142c58583144602d45d74b6f805e001a42ac37701c621545a8c8d50fd52d163d1879d129e26fc0034b439446162c0538b2d111603824dfc395005a26fa58fc6090c852ac63d1879d0be647cc36b4a4b85b214b4470c17101ca0244429c7eb11aa1f4a137c60b0c85022e04587a30f3a253c0038853005a00bc019826f14460ae43cf879d0f462f143d08bc30e361c745d780b31665214e04587a30f3a253c003802d005e00cc1378a2310460ae2422c23b19891f1e478884485731e7c3ce87a3178a0ca42c58395243e2a0405f87a117861e4c2f485e118e2301c07c813f177215c439784790ed2332447082c70f8e048c42282cf0571208e3ce87a3072a487c540879f178a253c3d08bc30bde17a42f0871b0e3a2ebc59984ef1046037426282c7052215c45b1847901ee314a411c79d0f460e5490f8a810be6178425f850b1772120c07c8ba517c2318c22d8c5e84df1e7c3ce87a3178a1e845e185e9072a0e240178049008e04d4085869b15d202c43368a4b175d022e3d1879d129e001c1ca838f0bde03cc051879f0f3a1e8c5e287a1178617841c0802d02d22a040458a23016201240238baf02161a6c574871b02ff19b46b1408b82da00b4018879f0f3a1e8c5e287a117861e4c1c983810b160ca459687fd0f7a208c429808b15d22d0c55882d704de0ddc1a7834d068e2c7c0918b6304b6066c14881c302fe2cca5a1c79d0f46008400d8b79134609c45a1408b8f3e1e743d18bc50b1605b459687fd0f7a1f44194802f0f422f0c3c980430096268c08584990122022c13a8ab100422de429491eb028231e25a1c49d02de1f440484b3f91561fba59eccb319b608dc68f4b3b8f461e7430e82570da52ce668c8d2d08b2355a596c329024d2c961cc844b10192c0e38e924895e30b4c3924ad78f461e843cf86070c8617fc34b4aa18bb21fac46a88a48f831f043ea480591e22012532c03f000d203630683be8f4f1e7c3ce87a1178e2ec42928951092e358c5e680a30f2617cc2f785e11a0a0e8c26583a516f6350420686230f4e18e42608ab504ee0b5c37788c30f7e1fac53247a78c461e7c3ce8d630f422f1c5d8871f166a14944a88d1b179a028c3c985ef0bc220e46608019055a325c4cb8aeb098209cc27b86ef0792230c43487bf0f4e1fac406818705ae299607291751389284e0208024937f00bc90f49978c96001a49ec0e701b51f16021800685471e8c3cf879d05461f145e2492b9a2210c469d47c58cd62baa151c7a30f3a199c3368ae8828b030c626410b828a042c3ce87a317221e7c5cb87c50cd22b5c32582a28f8b042c0a287c491c7101c1dd48d1875a210e920818690731e8c3d0861903b219123e2c92b1ac50c9e01b800686471f143ec42a182722ff20a2c10b0f3a1e845ca879f172e1e8c5c881451542189c1508ad7032a19a43058d5485431e843ce8b950f3e2e5c38982a10322085c3d0879d172a1e8c5c881451542189c6ac89bb0c8a185447142a18f421e745ca87a31722051455086270f3e2e5c59681970e3a182c6ac414582fa1e743d08b950f3e2e5c3d18b910f2605145b78529093618941938ad703162cb438e832305a61c9415088d0864f09cc3348327041e1bbc8c48838828b05f43ce879f172e1e8c5c8801f132e05cc13c849f01221f443de8839028a2cb40c58ad70cd20c9c10741458f3a00844df801f132e1e845ca879f172e1c743ce85e9072a0e240a280a3014e284c09a802f12790a863de8843054124f63ce82a3927a001a0a2c7a10f3a2e5429682d30f3e2e5c19187a31722127c13c817302fa1e4c2f0839507020a8c42187bd0fa21fa4429808d01c20ddc02f80bf028a05a45324ac38a5a0392548c65b21f527ee46b87249377182c3d187a10c32073c32249858e263562471cd6b19da1e741c9838104ba332411b8b028dd30ea4179d2410309042e3cf87a30d3619943ce893d0f422e545cb8b910f2617a41ca83890452087449586e9130a2cb419182d319da35645e786250c4e2dbc550801f0042265c4df8279093e14b404887d10fa61f543de87bf0f82238c3f588570eda1d9c07283770b16028c1798a13026a042c5a849858f3e1e8c34d822912561ba43ce893d0f422e545cb8b91072a0e3c1c48d59179e0acc312862701462dbc550801f0042001c4cb89bf005e00b4023827905b2487c6388c071426465409f8a6492571e843ce8b950f3e2e5c1c783890e3a1c6c5968b830566028c05a80b3142626fc0b7858b0652049c29682d92471222e3fe88e50fd11f0e3138d588dd31e7c3d1869b043a19943ce8b910f2617cc2f083930702188c30386952452194432986e9142601344cb817304f2127c37788c90f861f5c046805f04c2121c581806717011ba63ce879f172e1e4c2f485e107120e040b7858b06521db447587c31006049407a83170ae22d4407d8b8a8d3f1f04462469b8d3e17ec34d46e7800e192c0c5864d8086009a325c393071200c4116426d8f461e846ac8c9f03c6052632685f90c95048e3ce87a316861ba459c849b0f422d14312879f168e09b456186690f2609cc37788c50f82229c42b88c30f7e1fac46087bd10721ff40918d630e3a2c94193892b13760b640b88b3f0a520e3c1c4820f02fa0acc05180b501c205244fd426d8f3a2cf459d81230f3a) (q (ReplayFast.packedGroup 6 0x1e9c00383d707b600cc30d848689af011c3cf879d0f422f1c31285ef0bd2340c27584d717611e9e020826f008e1e7c3ce87a1178e2dec31289510a16149600382a11889135e3cf879d12a20e8c2e98b9684df1e8c3d0826e84db05f4020879f0f3a1e845e38951008e135c4d2852516f6189413687c30f4d09be30b826e8f8718442e983ba8a4b1e7c3ce87a1178e011c1fa83fd003e1e9c3e18ab489af011c24f827902e601041e0879f0f3a1e845e380910fb21f5442e88c7115a21f43f684d716f6189429483ea89af01043cf879d0f422f1c0238793072a17bc2f485e107020fd41fe84f51762149461687a7180e3564686862709ae2ad42ec8021138a288416c8a9701c51e9e6168ad71a2116b630a8644892310fc0e2c03300ad01063cf879d0f422f1c4a88047072a17cc2f785e90712010431186250c4e2dec55a8277081a008400f89c5134a0b64296849f11c2028c0e28b6f02690716051879f0f3a0e3c1c48a250152029c5d88b35075e0acc0c5805c808316b413b8491080e013c3ce879f008226940b981c511561f5c04841c58f3a1e7c02089a50b5a1244203804f04ee1e845e380470f2620a446486ed0d421fc40cd81d9156a0b5c0e240418b5a1244203879f0f3a1e845e38951003e007455a89c505ae235c02087a70f8a2baa3d3c79d0f3e2e5c02387a3040619ac34d8d631a0a1e9c56b8c2680831e743cf88d7172e1e845e3852d12a217bc2f484f50146001c0208043144a2bac2c483252479235e3cf879d12a2174e0228006892f02a42c2923c809f1e7c3ce87a1178e011c2f785e90ba6174424f8497134a2e5c00f801d00a2013c55a89c515d6289416b8325247a02a45b144918b5a09dc023879f0f3a1e4c2f985ef0bc22ff42068d191646235c3768491092e2eac5cb843f0905235e2d68d5904ee1e7c3ce87a1178e0e3c1c488c51196231c42e882b11ae27140108ab505ae071c0be8b4301ce27ee61282b3053e2cd246bc8d70f3e1e743d08bc70f260b64296872284ef011c3cf879d04ee09e455a801f134916b63cf879d0f422f1c023879316f6126c2948a230b5a271407389fb1ab22ff468c8c2515ae0fb443d88ab11922c8c37690f304f22ad400d89a496471e7c3ce85f30bc21a84231848917552b5e3cf879d0bde17a41d084d916bd27ee511879d0f3e16b44e280e70f422f1c5bd8529008e126c3d18793071e0e240a481d903c6006c15989a5166a09e416987f10d4218543768643118a1824463871f13f51fc62f985e107260e0459945ad8f3e1e743d089510f46037c56b85ac8e3f1e7c3ce87a1178e17bc2f4838f07120acc27a8b350e3e2ec22d6c79f0f3a1e845e3879305b22dec2948a23017e05c4071804709361fc442e887d07d622b44a883950be617841c08bfd164617642d6846115062eac0b38483007a001a2d6cbfd0f3e1e742f985ef0bc216c42d685a702822eac5d98bbf18ca120c2b4850e9647011c3cf879d16f6126c3d08bc70a5202fc0b882d901c61fc442e887d07da037c4a88025000e01140198b97085e34b2511c79f0f3a0e542f0838102d22a0c5b389c51646288c6224b238f3a1e7c5b389510f461e8456bc14903b2009400385f307261e8c3cf879d0bc20e040228043006600c45cb8ad70906096c1518b230dae33925b3c79f0f3a17841c0839502d22a0c0b6804716f6126c4a887a30f421e4c5a1814903b2078c00d89a504f2001c5b3808f0fae22ac4648b810cca492a5c0cbe50f3e1e744a88007132e2bac5ff820900622fb25b3c79f0f3a17cc2f08393070201940318bab1646120c01f825a96871e7c3ce85e107020e540b48a8312a217cc5fe8d19188a04e46328007007a2d0a511c79f0f3a17bc2f08a2296c7028c5afc4f517612cce244826316652d161318b22968734b4241845b17552cce3cf879d1756011c59186a70f3e1e745d587a316461b5c0338c02965b2324574c8ab0fad023613c849f01192a5e0b481471505288e0628517176528863ce879f138a25441ca85ef0bd20e245b78135144a02a45d884ed0a16001c4df80d685431e7c3ce89bf005e00b454182a118c928361048c9493c7142c06b49c387360fd41dd48039156200a4d1c7a30f42185c322494f87ea00a2411c6610c090ef61de8a21141a03f44f143bd877a297407c8b5e8ffb0e6c88347eb81fa31f23dfd18f0ddd1ef602387a10f3a2d9c3138a96877b03ec07b8a7c85730bdc0f941458c361b42091c4bf0a25022e30883bc808f1e7c3ce87a3178a1e845e1808b138605c429682d902462ccc0a28b430f3a1e8c4a78047000d05fe0b8858b014e2cb2023c79f0f3a1e8c5e287a11786048c599871d008d05163d1879d0116270c5a28a810f3e2f143d08bc302462ccc38e894f000e00b401781451446011e023804915d21a6c0bf810a828b047405380b7182604e45ec41238f7a1e743d1894f0246001c3ce87a3168a2a042f48395071200b40178033180e04d4638813914460ae462441238f7a1e743d18b451502022c4e1894f0bd20e541c48007223200bc01981351446208c63c80f716c60a440a281228f7b1e743d087a31786022c4e182d90a5a05c43cf8bc5129e028c5c0800701ca1fa43f587bd0f7e1ff43e98b2d1446011c020804915d2268c0858271093202425c5c1c317071fb4413c8c7104d) (ReplayFast.packedGroup 6 0x18a63d187a1174218a45b94bc38f3e1e742b38752954f1e8c3d08a87161a189c5854a3b808e2ea43138aa68fd71fac3008006930326040328a3a95371e8c3d08a9a974b2ecc5d28d1e977f1e8c3cf8b0b0cd22c3a422c845046a08f46744845908a32aa5dec3cb1773444c4174bb388be118c68b4bb1852206625d7c79f0f3a2a5a5d5c75f1a412e9622d8d3295571e843ce8047177a189c5554b9d8f461e7c0238bb70e6a2d625cdc3cb0d5a2e6645c886c972f1e8c3ce88d6972b1e7c3ce8b9b173a1ccc5cc4b918032454c87a48b9919a22e25c3c55108351ed600187b5103d2cd600c8b3496ef2ddc6924b8397522c343528ba0970334b459c916696fb13f400b8b5e96f70c5423c8cce955f1e8c3d0879f155d2dde6a684fd18992d9e0a780dc96c744840d24b5f879621ae001886b11be1ea25a3c7111a992a963cf879d16222c3c551c7350e66459a54dcaa3154a189454d4af78f461e845868b0b0c4a2bda443c887113e20d439c81f4968b220435888b791be22da5a1c45108352cd68af81a496672c8c6bc4aaf97822abc3158b7696471c346ba4b1f8e821cec02047398e7e1ce40204ad78e622d72561c79f02162d3c3998b4a957310c462d497f8d4625fc0328a36956b2aec3518ab88fd700cc3f58d3a90fb00cc2b847eb805e2b5c02f8031081e21f458f8cf10bfe1e7c3ce839508f21d543a982ef0a861fac20d8887113e20d40fa823b1add1fae22f845b198a187c68f43958726017c1c08261081e17a42f08389062e15c43f5839515e62d4c11d8ac2872b103c2f485e10ae20e5402f921f08be2b0c52a806915e91fae20785e90bc215c41ca805f243e1e7c3ce8ab50476117c5128b11161e2c2439a87ea963f00c4207802d0be6178443e84869033237c14c8819056a0692578c1cd03292bae36f845917412b5e0168c0a959b1aa43538046958731b42a88d72956b31b417b8d72933b1a944ce4a9786261d524beca4b12de01a44be4a4b80ca019c51a4a258f461e745378a6b0d4a28c2511ccf50e1a33b2510c2ad017927ee5c48b870cd22b3a4e2c10b0f461e7c5be89bf8d462b343348b7e92a326fc3d1879f161629ac5d18063133a01140218b7d0cda2b62471c44b0d2921f62ff85f30bc221f430d848291af2bdc5ba86a516e1231609c800f0f9701c40018d2f0f9521f63d1879d07260e0436b86d10c3a096a43dc6ad082e21e658c88bc905716e43c847f18b7e143a3f7d10103dd1fb607680ba8fb30b1414c835901a91076250841c8faf12a42c785f68ddb1e6c37647d58b2e1dda3e1c3290ed51e9e30488e28e3f034416f82ce8b0b18341dd45258a6216f425185f689af193c36d449b8746125421b43eb82e6162409342f382de0c9409342d3800645dc07f42cf8a6a03ca151cd57046e32f2020c041005a1e7c3ce8951000d0a8641081a284ef09341004273858e0a52137c7a30f42185c027c3f3163d01060208c0a80930bcc1d54041808201241fe804e84db00c40034147858e0372027c04904da01043cf879d0f422f1c02385ef0bd20e3c1c4804f056609bc59a8627156a0fd40108c2d09ea27140558bb0809f01243cf879d0f422f1c02381470c4e2ad402083f50f3a1e7c00f89a5014609dc02787a10f4e2f1a0a3c0a30f3e1e740a382731389051e3cf879d0f422f1c296814684e701040738c45054247d20a3c79f0f3a1e845e382d917961e4c07287ef11562364391404984da01041e0879f0f3a1e845e3804716f6126c312852907d621e446387ed00922f2c13780a3028e271416c80e4828f1e743cf8273166a09b402387a1178e2dec312804904de2f2c24d852900820f041f5887711aa22943c983950bc20e0407380b3015e05a46228bb1144a2a0c0a385850bb109ce023879f0f3a1e845e38b7b0c4a0124136826f01462f2c24d852900820f041f58879118e1fb44a882d301ca2714073852484df356464a879f0f3a0e3c1c489fa8093011c3cf879d16f6126c3d08bc70a5201041e0862507d621ec45588d904da1e8c3c9838f0712185c321860900920acc38f8af1166901263d087a30082185c32186070f3e1e740a4804716f6126c5e38529078218941f5887b1156232442c826f0f3e1e742f08381072a05a4541816d04da1e845e38951008e1e4c1c781d9000e265c1648aeb168e09cc167834d0dde0ddc1518325172e0124512426f8f421e8c02086170c8618243cf879d12a20f6c2f785e90a1613ac07380b91426001a136c26d014605f43cf879d0f422f1c023826f04ee135c00f801d156a271431382d7038e05c42968b8301c9135e137804107ea013c13b826d01461e7c3ce87a1178e011c4d284d70c4e2ad43d3c0211496271226bc79d0f3e26940b9826f00820fd4027827704da028c0be87a1178e011c3c984d70d421bb446288cb118e21743f6882b038e2ad401089c505b22b0a0e3c2d7038d135e020826f07fa2ff4136879f0f3a25441ca85e107260e0426b81cd0c3e06c4011826101ce05a46228a83027248c463244d79aae2ff43cf879d07260e043d38cbc84df01041e0879f0f3a1e845e380470f260e4c1c08b7b0936189429483eb10f622ac464826f17fa135c4d2802704f207343768cbd0d421e9e11e8b4489af0104137879f0f3a2dec4a887a70f86135a3d3c0410f3e1e744a885f30bc2)))) (q (q (ReplayFast.packedGroup 6 0x4b7e8b781f0a5bb12ac9034e3d899638f296dc2a9061d4b660019127222d4b5e1438706839f18640e75187a30e154a8c7c013231d4b5625283d8839f073c0d851dfa3be1e12969c88308314b461578196a59f002c26c9116a50b4a1444452cd882e19ac35652cb8bf20f62964c7bb117d4b1e2039106a58b142c91183db09460f6c26283fb25394b0e3d6929311064692960c4c30982140494e52bf88da4a0295ec7590eaa0d8441552bb8eb61d4c198877aa573069c0a452b7866e1dea95ac2e10e514ace23683f707b14a7e26184c10772157c94f518f88b6463a958d11103e54abe21483b8a31f463c1e351b98a8646e2956c0fd00e14aae30483f3077549a693483aca553138c26151a587be4692953c4e509820ee426185b5080a145a952c543254713dc26252a185d61ca294fc5310a2d4a762ab855f0bed4a6e0048e38a5331d643bd83790f214a5e7ce82351ba94a5604a8054a52749a41d452918256044a629c31518a54a3e2528706a51b1864123928b83a606c2944c11502ee04b42fb52878f9a20d2644cc89082d4a163dd81f0a5070fd48fd528187de0f6293fc61707e60f6293ec23b03e149ce30b9272878b11641e2480b90160dda93dc543083549e611a8011034949de88181f0a4eb00641e448919122228a939c3f307b5235617788d4a4e3191c32182eb24df14cc3945147a28e07c2936c3990c121812935c0e7005149a68938002a4cf150c20c5265846a07c22cdc3370b35498e0db8194a4c307340c9512f8026116c8978416a4bf039c011430f86020a5a182c305061d49763088198861f0c3c1cb525b8f0e1b4292cc61d048e07240d8525788920efa92ac35f02d1494e00b83c8a4a3129492851a5a34a0f62928c28b240d449621884cd2249492e0db8184a49306dc0c1524789ee11441ee52418f5a000c888913512ff07cc0c482ef12fd48ee12b81b086770cec3bd5239845e07c2915c2c7036948a61638298a43f0b1c917520583e247ce0db822f036147be01786e58732001a102c6e5040a19ca8f5c0e70171477645488f6a38b18441df51a588a2105a8cac315052d463e20b918987be10a41dd51558f52444c1e448f1802623c2629c02f025204625b8c39b16dd2cf61fa80249607026c011497f85360a5a478c45b0795239637588df8d3e228a46ac5430eb523360b791ea918f1aa44bf439583d20e5245dc797248d149e3508c52892f149c24b48b387324942457c16f232922b63f5915491572d1c5b8449b8b02126a3e1c7970f85227e3cc8b02913b2d1c59e472d8f421cb242ec2e323891c963cc87248e471e64391412582de0492093c16f024d1e0e3ca87828f0b1e543c247818f2a1e02044c17301111d9e3cb8766812305cc04846ef8f361bba072c17101c903860b880e081c705c407147698f2e1da23b6c7970ed91d963cb87648ed71e5c3b546eb8f361baa41fc85d107d213e455889c901722ac40547b9909e1ee23f2c84f0fc91fe644f87f88fc7227c3f147db913e1f6a448c8c711212236463888c9077231c41d489991aa226243bc8d510ed21264728848913723c444d47f791761fda453c8cd1165229646f88ae8bb322b42ec48a3914e1762450c8a50bb1216645185d890af22842ec437790b20dda3d2c85706ed000e3d280028f731ee400147a98f52000a8bbc7a30fd61e743685175873244620a5c16d0295023e0b9808e829b05b40a6441d8b6e1072415c79d10551f563cf87d4859f05e4167458587321612406c399101902360b9808ca2a71e6c9254ab18fd62ac2898c399240904360ba810ca20f0e648ee4a85959a2a1209ac17702690eee1cc83ba88470e74211416982ea05a20b2c17502c91c263d187088e0f1e8c38347058f461c12381c7a30e050ee61cc83b8877f0e641df44c1873e13021dbc399076d0f6e1cd83da87af0e6c1eb43d987360f62261c39f098513161cf84c4883f0e7420f4427873a109a079c17901e510861ce8420884b0e74212477b8f3e1dea3c8c79d0f211cae3d0872a8e531e8439447278f421c9a0b1c17502c5059e0ba81668f1f1e743c7478d8f3a1e323c5c79d0f151de63cf87788eef1e7c3bb47758f3e1dd23b9c79f0ee5316e0188c5a8f4f0e643d3471f82f21c7a66dcb4719b52a4630e8a90904b235441250fb8eba1d62879c6dd08a21b5242dc3770bb247bc42d485186ee0bec42388509ac721441bb4d5986ee217442d4d2f829e01fa686c61b08fa0f72682c02d01260162672c14f2455122e0008184890b08f411d8f8c84cb122c2ef848484bf097c1be8264933b018c4ce4cbd83b206c25d5c6071756346a655cb6f0ae12d1e5a38c97873e09b2420c8f110812d1e5d48b4698e310c467c42a180320a825a3cb471af109de01b8276975f00ec18882009753197c5d74b758f421e740238ba90c4a2dd2632c0132261316e32a821d03fd314e5d2845917f13136896841a8f631ec40014a65873a2992624c1bd0305309e38987171661309659185fb175e35e2609d257078d2f962fe800697b300341d54bcf83462f3615a829490470e744114b55808e1e8c3cf8b550e6a2e8a5e5c3e3074d2f1e8d281a48f9b227c3e64bc587c621a489383a696e717cc2f783b308192dc666d8ce307c6335a54dca6f00c6267a315cd1f0dbe346a314c7a3153618a4315862716e1) (ReplayFast.packedGroup 6 0x87401881fc81571e743cf8b330ca21d4c2f485e1015615bc5b88110815702ac599865122ba333a055c79d0f3e2ccc32887530eaa20c4088839b26221fac3d185f30bd217841c081b503622dbc2b782c70522001c0b2802d090e0f641ee8c0b0042007c25f80bb1302231c6168a25133a26e455280ab15d920c65918af302220e6c98887eb0f3e1e746998ce91ae6342c32887550ea60bbc2a18831262a326a418d3111346217c101883103e5217e00687a30f3e1a6c214885f1ad5268e0889311036e2afc4d14a9b963210624c0c79d153626045884a9b8f3a2b3454d4859a48a2162590d119090d2c568a98b13965a023257bca8b106922ae45587a30f421e745c14af39aea04441cd860d0fd618143288ab58e1a35e2553c6a316392a963d1879d162a2c4c3518b04947733b411d8c069347268c6ab47b7863e2caa371c7b5034504463db9311263604443038d1f147633144cf8c030be61784371499f968e2e944cf498588be11645fa489d968e0e4c1c78389070222744c28bed237a267e42288ac930b238c55288ad19a5238e11d823717d1227666d889d154a349a3dbc99f0f421e8c3f581110c0e19140db864307be4c6c2f993110bc212045a3879f03c62adc2038aa70f6e44dc0d088e3103e336c67c8bf5191a21940068bb3075626145528b0f161a1c6c6bb4aa78222181c51d85f32622178498d8481156e267c5a38393071e0e241c08cb3237a11645f4823b154a26146694a3b8222181c41c439599ea0e54607499f8be64c442f0931b09022d1c66f899f04762adc5fc499fa636044468b86070be64c442f0848111c620e465b497b977207c2471c8ad156e149a469c7a30f3a2ad238cc1e30c89044698d8d3b262204445a38ce90e320e642f985e1263612044698c0316de18343d1879f11c60e52469d1750e311f4634f88f48dc7120455b41118e320e64088845f159a11645fa800719b64c6c5a393110bd217841c48381006a317c371922d0ae20c5c2a882f715e91b8e66d860d1309044638c860d07321fac8e08110846707340d841118dc61c642f993110bc24c6c2408af707322d1c3d0879d0466338c67a87d1022228ea3e8ccf5172e1fac3ce85e10702007c08887d100be211454d81b5058e05a23e8cab717d9044654287a307120e04352873316aa04445cf42338dc608dc2f993110bc24c6c2408a8515ee2e5c38c87eb0f421e7411981b10546334c3988a3a846708ec11985f32622178498d8481150a0e845a386650f3a007c5f88731008e267c24f844b011e042c3e8858711a51b8e38c85f32622178498d848115ee2e5c1cc8b470cca1e8c3d0879f0f3a1e4c5888b0b161e2c345ba8aa70dc6007c010897b137205cc16c8b2118523464579831f0692356447687130ecd34661cc838907022dbc18b4c298f3e2c3c3ce8b1107120e0439a873315e62c24088c3170222001a471c65111c52dd62f993110bc24c6c24087190c1a2d1c6144af78e32183498d85f3262217842408b4707be349422c8b7515ee30a66718aa5130a357a5bacd5b0be64c442f0931b09022a14692845907be1c645a38b7516421cc45f8ccf504762adc6074b218c1a0e643f591c0930b1e8c3cf86510d2a1a5c214820317e207c2455cacd0f461e843ce8b1b0d462c8238cc5f32622178498d84810bde103438c8b97115634b468b83e319f922ae38c85f32622178498d84810f421e7c61484591a322adc4558b0f130a2c3268cc5ef0be6103498885e12636120457b8ab7115530a62f785f3081a4c442f0931b09021c6468c8d4718522bda5f8c79f0f3a20d458c84190a861d4a455c5ef0be6103498885e12636120438c8b97115617a411d8d4717e20f8c5fe517f9a4e344c1f18d5e9853117c6144d478bde17cc20693110bc24c6c2408719172e22ac11d8c29956e2fd238cd31b2622342c6998d1f1aae0f8c38c8c9b0c1e351c98f83a9001645fc614531f8f3e1e7443188830832150c39b8d730ca21d4a39bc7370e7a01026a3c7a30f3e10a4114869a8e334c446858d1f07c62d1c674931b1a661c646a38d6a957f1fac55f4d478fd61c3c3868d471ae60e7c8e04719801a1e8c3cf85fb0bfa35ac98f84290d36080c99083ab098e132c6a384c109ee1c6443888f12232300a38cc8130e320622990c79f0f3a218c88881f30e1a0bbc3aa8d72a63f1e7c3ce83a910c6220c20c870d0a861d4c6b9531ba6364c7255fc1bd036e06c46624ab595be2ad455f4adf959a1e8c3ce8ad90d4a2b7a98ec653006611042114b978f461e745cb8acd15f21a8c57d531b8bc217cc9888489263300e498bc39d000d4c563078604a627024c01353118fd61e8c3ce864f0da54c3e32786d0a61b194c21149a38c0e268a3bfc279093e0ca42c5816f11d623243b5876d0dd61bbc390877f06ed0b86170872aa61716342b8530984be098413e81b2a60f0d8c0b34bf197de2fc42fb53058ad6130a981c86b078d441614b829505de0ad4882530188b2105a958d2b110d94bfe22c8b5ea5fb0d8c03f52fba48a480a97cc431075a4bde20c84c70a86130a97ad16f03e54bce1568296a5e313dc427c4c70981213617d8553109e2132977c6150c094bb62b584c4a4c7080c93152eb873e2dba974c39f24414b9e3d887f702014b96199827b072d4b8e30d83d8a5c31d6c3aa8591256d)) (q (ReplayFast.packedGroup 6 0xf7c1d54b61852206ca546c0ab1aca182c6b78d5b151a1844495cb1b12552a3636f85f3163617a48e18b611aea1e8c3d08a8c96c31e8c3d0879f171e2a7c3138b92969f00bc094805a966310a402e4a0d815628346aa4aa780821e8c3cf8aa7161d2ca6023866700812c6e8a185fb17862cca575c6df17651fce00787f295cb4a1c0384a5d8e66297256dc03f03fd2b2601f8200958300cc21f8422951f19ac3348b4e90f708b402a462b8dbe1a842f985e9081e2a3c43d84591576470c3088c710c552aee66d8b4701561e8c3d0879f07260e241168c8d04122b9c55ac71315c921ee350840f0be6178424086df10f52ac62f985e1090e02ac5ff86df10f6301a422c5f3085217842438417110222dc42286df23fa28ee43d8a3a908b17cc2f480ab089e0e4c1c082610bc2121c1c488450c1218446718c95045a082446948458be617a4055844f08520e4c1c082610bc2121c3f587a30f4221145df823b19c609bc3218cdb07be2aaa422c5f30bd202ac227842907260e0413085e1090e0e3c1c488d3045a211454a8ce304de26ec66d899f23792116422823b1376338a54ecd6b0f461e7c6b786df08be2a7445549978dce35e23dbcd75151e1edc4cb4aab88b6004c54cd163082d265e3ce87eb0f461b4432b8ab48f6f1edc2f985e1132d2a3e2f985e1090235d43db8d3b15322fc2315c0ab0f461e843cf862b151d2a660558a990c56347c43d845f22ea2fd243dc7a30f4221ea54ccd6f0f461e8436f845910f721ec5d04997a2ea120a3dbcbf101a235d42f985e90156113c2f78623081a2d1c49580ab0f461e843cf839307122da45b68b6b132e1c743138ac90f6e2ca24cbc7a30f3e2da43348b6c8f6f2e7454c45298cda07c2068caab0be614a42f087b70fd6265c1cf86050cae12045a380d107260e0455d8d32955714a42f985e10f6e1fac4cb839f0c0a195c24080d10f461e84555913b17412aae2f985290bc21edc3f58997073e181432b8481168e03441ef80ab07260e0431583e315562ac455dcb6111552ac63cf87a1174e02ac6b08d0b0cd20eec003804b15b52aae5d28459180645d468549978f6e14a406889b70cae17cc2f08481132e34ea4dbc79f0f3a17a42f08aaa932f02ac6b28d250f461e8457591448f6f14a40688b2307be188c8bf87b707322d1c67a8d271a7e02ac6b487eb0f461e843cf85f30bc2181488d866309062ac4607822f08b62a545d08669174d14a659185291af11ede0558d6908520eec5dd45298dce14a238ac217032914a629491450a5235341ef80d117e214a41cd871507ca265c3f583db0dbe1e8c3d085ef0bd21784289921f0ade1edc63c49978dbe1e8c3d083930702097458d8997046e33c24cbccbb0e1e33223dbc54d17691c562948d2a8dcf1fac1cd919a8a532fc41cd80d107be1fac3d187a10f3e1e746ba86050cae35bc36f8b9f17821c5c38a8b31175a0f6c25f875705220c5423c8ccf0a5206d2363c845180514a6363800681a303445db8b231af2150c3cf879d16f61d5a216c42913862eea1f2c7eb239108c60558393071e0e241c08d69194a082467a40d187ca0f7c06885f30fd60f642f08a91090e0e6c19340d181a20f7c31283e507361fac37383d908a2011c5db85a50a522c8c05587a30f3e1e743c985f30bc20e4c1c78389070208b44cb80250126121c35086d30cae35a469f8bd5194a33d4607820915ce2aec4db857d06a208c416c878511ee23e44548d59085a1eda4cbc0d107be0f941cd87eb07b217cc2f0802500ee482c24340d187be0f941cd87eb07b203440da80070d8e1812068c3df0c4a0f941cd87eb07b61b9c1ec8bb70a862c8c068839b0fd6181405585f30bc2001c4cb8ac1005a121a560c0ab0f461e7c1c9838f07120e0432d86571ad233d46528d7704122b9c38e8ac08d8f17cc2f086c700f2121a068c0d10e3e17bc2f080b30986144a373c0ab039a0654373819690f71e8c3cf8a9c87cb2c8c6bc879f176e150c3ce87530c06195c2f985e1090218940238bb70b4a14a459187a30f3e1e4c5e98d3b1a4a35bc89d83e522a22e8c214857d10f622a41a888f70f052ede3128b230fd617cc2f08bb7168e35e469d8cf11a4a0f8c68883990c0a454432b84291ade120489d887b045e08ec55b8c0a976f18945f883df17f235d43f587a30f3e1c4c3878bb71a9a12fc1ed4bf981561e8c3cf85f30bd247ec227892b1aea1c4c5c74bf1815635925ddcd3f0862344a55ccab918c52ece3988046973f1fac1ec4b9d831608b25b2c79f0f3a2d925cbd165082d2e0e0de81a096eb0b1c06a4b658ea61d542a182ef22cd2d8688d826096ab112c2c24af3853e061a374c00d0dd126062288b3481572c8c6bc80ab1301268e61b82c722b102ae32880ab045e1e7c3ce839307021d543a982ef0a862ea4678916708a2268c8bb826115db00b48fa4981930234ea55fc2b505360a52555c7550ea60c542b74aa98c9e181254ad285082d1ef654a87bd163e2aaa54ac7a30f421e7c5548b1f0e662d845b2862715292aa63cf8b9d157e189c554873515252afe3d0879f17761cd45ad4aa58caa18124d1c9811a761fac3d1879d08a24c3c89d499d8fa21baa4c0c65310bf217c6ba48c7827201c2055cd750156194c42fc79f0f3a1c3c38691711af120c611e8011034102ae05581118caa) (q (ReplayFast.packedGroup 6 0x199c585462983d2238c36345ef80421b9a16bc0351a5d08165ae80f7143d01de01d811a80430084314405b84124902010cc250bf61e8c3ce87eb00421b4c11786d108a22c6c2f985e905ae2d9402d84292386081202dc2d70bf61e743f587a300421b4422886d3045e2d9403b805b040b2a5420b88870461016e03b82d70bf61e743f587a300421b4422886d3045e2d9458d8393071e0e241c0866b194a08c410281f100b620d44168d770bde31f458c9135083644542a68c2f23163542335c79d0bf61fac3d180210da21144369822f05ae18e42fe80ab0cd618243908b6f18d11c863ce85fb0fd61e8c01086d108a21b4c11782d70c722c6c2fe8b6f157119ae3ce85fb0fd61e8c01086d108a21b4c11782d70c7202ac03b861300b631e231cc55105ee459a03bc2d70bf61e743f587a300421b4422886d3045e2d9458d80ab0c22182c2f78077040a18e433591670aa2152c63492eb1a8119ae055860b1aaa0bbc3de818f052d18e62188d10840b02ac5dd8d6880ef17ec3ce87eb0f46008436884510da608bc5b286a101561e843c98a95082e042c101887f111222c43dd81f506360d2403b8d6917aa357c6bb820503de16943c288f91ab21c843158b8c80ef0bbc58f80768bdf2c6c2fe85e90bc232aa16bc2d70a4f17f45b742d785ae288a03bc79f02162e2439a8ac280b70e241c980ab0c2208b42fd87a30f3a1fac01086d30da22c6c2f985ef0bd2178490d802f00ee016c241812907ea4bac290c4ef07710b5e3ce879f0bf61d5417787530a861e8c3f580210da608bc3688451163617a42f08393071e0e241c084790ade2ea462b91bd1676059c5f687f3134507be3d1879f13f5008629081ef0bde0b5c31c85f30c2207341c08021003e10340c7818d151a2c6c3f585e90bc20e3c1c48d0500ba486c2438135017613ac91182c90529148616b81ef0c722a3458d85fb01561fac3cf879d0be617bc2f485e107260e3c1c4838103ce007c0108b47045a19ac240840d16e61484682805d2436098409a81b501760a441638755254e14445bb8d250ae208c46b785271729148616b8b1b07120e4c0558b47045a2a3468285211add19ae05582d703de18e4335471788621ba2335c3f50c2514862f985e107260e04243826111a50b5e58d8d3b03de06dc58d80ab0be617a429086090c16113c5f88b4705ae0e241c980ab045a1e843cf8d6b1936342c674843104122b5438b8ad285af14843058389072602ac5a3822d17e217cc58d85e90c12113c3f582d7086219ac1ec85f316361784243866d805a2f92335c10b0f461e7c2f985e1090227144df866b150a19b216bc2d70a411c5e006871d0e362342315c7a10f3e2e4c3348ad28a43356c6ba8d6f01562c6c2fe85f30bc235943158b21173d104e0048af283df2fc439881ef1ade1b7c3148d5b08620b5e3048d1083df35bc20980410e621a945f886df0e2e07bc58d87a10f3e17cc2f0892b151a2dfc5808a9f1726121c1e6807b05ae2e1453185210b560d4c39188cf11de2c8c3c14a8d963602ac2f985e90762113a495c7a30f4205246b78bf122461cc62f98b1b0bc21e7c3d184130e2e2e8c2438bf100be1e8c3cf8731171e45d44954731963602ac2f985e9089e0ec43048aaf1569104e38b8bf1151a35bc58d80ab0f461e842f985e91576113c31486130292104c4958b8d0e2635d2209c3df0cd2199c2f98b1b0bd202ac227810b0d4a2a543988d790bf61e7c3ce87530a86104c43f91271752335c4598c8495772c6c69d8abb008e1c5c5f88a8d0bf61e7c3ce8ad1193e1cc46bb87530eaa150c1778ba919da082457b81f295a32fc455d875f1af217ec3cf879d0eaa0c543ce879f0bf61d543f5847915a22d846674ad18f461e846134abb8c122fc48918d6e8e2f1c5c22881ef07ea2e7a55ad17517f91c5e0558a8d0e2e184a542c20915a122ce00683a88e2f07bc3d187a107fa0522314cb1b1a7507be5f88a8d01562c6c6b785fb0f3e1e741c98389168e08b445987530eaa150c1778629159a19ac3368209150a07bc41a882d163244d455d8ab519fa00340c487171a692ad63ce879f0bf622cc3aa82ef1ade18a456680ab163619b45f88a8d0cd608240f787530a8620d458c8abb07120e4c5a3822d150a1e8c3d08609167234d436f8ab495770e241c980ab168e08b458d866b0cda082454284590832199c55d8d208cdb2d1c66f845919b519ae6488459191918a65468389072602ac5a3822d163617cc2f0848117e235bc3d1879f0bd218a456e8ba30dbe19ac5bf844f0c122b7a314ca8d07120e4c0558b47045a2c6c2f985e109022fc46b785e915b219b44e2844f076218243148adf941a338a56cc79d0f3e17ec459875505de1d4c2a18a8d07120e4c0558b47045a2c6c2f985e109022fc46b787a30bd22b7c56c86df0cce271422786091702338a459cb1b116634ea542c7a30f3e2b9a459ca8d07120e4c0558b47045a2fc46b787a30f3e22cc22c922d19b632341048a8515cf01043518ae6950b2c6c5f88d6f17562bac59c48b3951a0e241c980ab168e08b458d85f30bc212045f88d6f0bd22dac56f8a85046219b43af89c5089e0ec41da862911652dae5468389072602ac5a3822d163617cc2f0848117e21e8c3cf8b6b046233d456e8ad90cce2a525b5cb470e6e1ce48b38cf096d3) (ReplayFast.packedGroup 6 0x261619b86870faa47124a8c4a50d820a04384492b8c3e0f62471c5ff0bf21a7434b84ab0e11234e30684e5077e47ec26084c3080a16d421648d1895a1c0a3f2c0cd07961f9443948cf8a5e22b62de838891571b4c36d9251036122762b38424911710c420b4049801a0122443c02d0126341402b885f867204d2091c52f0245217619991ce908b0bac8e948438b1649148c991e90ed6049417b820c907316fc3f547f3810602042e080d306be00d40b247eb86c21e323ebc43d26191ef633c86b70e0d1ede3428635240d1e8e09880b68f43222c070410d8b8204323cfc6010bfa19123cec56709851ce637886150e320d9436847198c2a1bc436a46e78b1e165426146a58de21a622fbc00f22b61f740389247019917ce32891c68043008497245e980424b122f0c0212511149601092c088f3008494e430580420c12216c0210fad0f960108524872f00849074395804221721c9c02124290e2601085f6870300841cb42a38e121c0c140826f842a07f2010c0211666197442f423180260f1a0f7c66b0249042e1028a7a81a303e450540ab801a011e42183aa808310fc3d3402196660a8c1cd8007005a0a8c01086e705460e6c00383e5008e01045f887eb0be617841c98381090e09840688479015608c408586a50d462bf43338aa681a32dc415140ab8fd601041c9838107ca098402380ab071211e4068822d03de08c69158cc483df0e042f0839304c217cc2438bf1021622ac3ce89510f6d03462f482a30fd601042f985e1090e488c2b783e517e2011c69d81ef221e1ce2023c2a3073609b41ca871918160a8c2f985e90156113c1378d3b17e217841c98381090e09841188a9d1aad01060208bf11a76011c1f28395188e10b4068871904622f72216c04107ca0e546238bf1054634ec1c98381086230ec016826f0fe62f741308c4508be1b7c4a840d18082011c1f28395188e30dc69d85f30bc20e4c1c0802d17ba121c130845f04762bf2020c42d1a762fc4068843108520a8c1cd80210fd61b9c30289c31a16446c020442d81a22fc459182a3004210b2315c3530f09034659980d1054600843738d6e81a317cc2f480ab01a2113c599917500831a8402082a3073600843f585f30bc20e4c1c0848711564724130423188be2112068cd3b17e2042c02087a30f422e343cf8b930cd2034459983e500420a8c37382311ade1a8c3528a9484631e8c3d08b8d02160e4c1c08ce90dbe1a946718aff13760972068c04116460a8c01080ab0f4217cc2f48393071218ac227826f0f7a08b441c8d5f046203441fa8aca907317cc2f480ab0c56113c15187eb10720f643f9c5f30bc21fca41cc2a30be617a4055862b07ea113a3f9d175072a121a3dec2a30f270e6c136462b80822fc459182a3004202ac3f587a30f421e7c1c98389171a2e4c3158669045a0f9465387930c8a190c13781b707be1ba4689479396460e241c980ab17e201043d187a1171a18ac11683e5194e1e7c5c98669054600844e18d131abe034436f86e91ae606f45488cd28083010402347219422298407b8b4a8d8f2a3c5a643e585460e6c01083e4808301041ca8b328bdf272451680fb14550e562f782a2808300c4016802f072a01046b743958be617842438b23072a34ea020c02f08f20102325c4bf0add01060168393070200c413085f30bc2121c017872100822fc469d80ab0f26080c325879d144a1edc09c895118ae1a9436347b795622fa44dd8bfc8f3b34ec3d1879f159a117c3518b1d0e26301a3c9c393070209842f985e1090e34ec469879308be302a3c9c393070209842f985e1090e2fc45df86a514751ce61c9838104c217cc2f0848717e234ec5f08c5718da117c11d8bbf11a51cde032806315291cc604980248e4302fc2f0838102d2059401a80468e3317cc2f480ab22ea113a38bc125011a19ae3e08800808f47d4151404180821c4c15185f30bd202ac5f8810b089e09bc0238b230042356c4cb86df1ad5042e594810a83df1e8c3cf81ef159e2b8c3338ae083df080c3d1879f221207ba151c0210f6e0a8c6ad462985ee07d2151c2a30e2e00843d187eb0f421c621c7c55118990a8e335838f03362d1c69d80210f461e742f985e107260e04241825b0dae0a8c3988629113a33a238bcb4707120e4c055822d00421fac3d187a10be617a438b8721168e00843db87a30f3a338c506873708a21b5c59c473780421edc3358d5f168e338c69d87390f262caa390cb47045e19ac01087b71a761c846718a0d1abe1e4c0f888350e6e2a6a390cb4707120e4c055822d00421fac3d187a10be617a438bc643080e113c682466b8e2e0e3c0cd8b471a7600842f985e109061c8415187310c52336c4cf8bec8c532d1c0cd83930702096c01080ab0f461e7c31488ad16162c3c68d86690cd51cc669d8985174a300a151cb47071e066c1c9838104b617cc2f0848300421edc69d80ab19c6355459c82a3177e1cc238bc38f08f200d400392e90c0626da1c7c0210f461fac3d087bd0c8a2d1c69d8393071e0e241c087168f7b00843db8d5a8f2702ac6aa8d3b086245d468147319aae02ac6aa8ce307260e045fe826104761b1a390c65722ed1c5e39091bd03c602ac66080210f461fac3d0864307be19140db8c810412101c38b8cae8e43008441c46c78f461e7c587866b952a))))) (q (q (q (ReplayFast.packedGroup 6 0x160c07b876102f605d44b7880b02d605dc1c385f50bd60e4417c827104d609e42f78a3514ee1ef43838a170d421b0435f8a5f14d20ef43ad849d0b5e1de43c28c2f23b90be62c180f70ec205ec0ba896f063a17c40b5837715d2283c52f82f9108a29e217cc58301ee05d40bd896f02d61d8418e837715d2283c52f8a1714ee358c4238d5911da0e1c2f5877b0b060c7407b880b02ea05dc1c38391185e29ec3e187690e3a19a451f85ef031608b40f482f8942f17d41c8863f240d283e24e80908ec305d43cd879914ee30b453c458382ee0e1c2f585830ef6287a2c1c17502ee276c1a3817b12ce26cc2fa875d063e311c50e82d90a5a1d843ab85830c46283c138826b04f227ac4f98a1b0d7e4b5a507c52d05b21e5c0b58d5911b61c4c39245838eba0b6429687610eae1e5c0bb817b12ce178c0b585f507220dfc9038a1b04f2127c6ac858323221d9e35087908b0723b40bb83910bea481c50d875d0eae202c0ba85eb0c4a283c2c187670ed61c6c2c38a170e420ebc8e687588b0705dc1c885f5240e286c3128a0f11da05d440586670e42160c38987688b0717c42f181770bea17ac1bf8583142e0ebc3c8844f081a00cc2398bb28ec31e5c0bb817b12ce05d44ed880b0bc605ac2fa839106fe359c3c683bd0b661d843119207143609e436f91de8ec305d40bb89db0b661e5c0bd896702d6315c50d8279093e356442d88db0ec21c9262bc17502ee276c2d9879702f6259c0b585f507221c1c350878511e623dc47c91ed1ab21c94135876113e622a436084931429311e2f8838d0e5619060bd81791746190401148998cae1d6215dc7c70575202e2f1837f0e5e1e3440544ff9142226427f4c4582ea05dc07e80fb0e76278261dc17b02ea25ac13c8a56941305d40bb8a5901f22822068c17502ee03424d6c17b02ea25ac24f849314ae1af452849a982ea05dc0bc89a901f226b261bca1d01ee29e2617c0f70b1629ea4d9c17502ee05e44d980f7135530b62fa83910c7a481a405c17502ee202c1de4ad7811e1f043d2480b8bd60e1c3978779185a30a456b414d81860b34405814c985b05d40bb87410e6a042a614c17502ee1ccc068c0d114b5309e2f185f5006e00fc24347ab97e2006443983c6878b11648fd83bf07be10a43d583c490f70e441c3817702f621ea1b2c3650d961e42612c5930269217e2c9885e981f0bfc14b4c0b85fa0a5a603c24d0361300e32d86d497ff08ec3564bfd801a10da5fcc2e70e552fd69128a3b25c52fc600c87b88f93117c11e87c897db0f6c25183dc97d345240f94be18ca21d6a572cae503e92f7621284a1084d2f561548296930b08a4307918d08961a644c2869c97a70fd41ed4bc39112106a5e0c5c70f192efe14b8bbb85b60a62210c43f08412ede32e92ba871f11641c790fc919f128437384c5119e130a5dac4dd220d2ece32c8426975b1f5c2db84249757185c1f986090c8d2ea62fa85eb089e2e925d3c25d00f92e960bd817700ad2e8e0bd8179004926be0ba8179135e031c5334ba182f605d403f4b9f82f605e4011447582f605d423a807e973b06846284b9587be00925c9cc7b0e1a31ba3afc75f18dd278e0ba817913c52e3e679870d19d51e861b5836d0f42049a5c6c429040601725c4c5f10bc6187c28b46d9871a0e1c36c40478152029c0234b8586021d525c0c2e305b606ca5bfc2ad2421192e2c685b50c952dee17f838096ef0ff41ec4b75852a0cac14c4b738c0e4bba5b6c01308b62d7a5b5c46322712d96002828904fa02023cfc27d05021e7a429c279093e1bb228cc2d90a5a038c429808e8a2b14642ee851496c30e7c1cd839d0b7a120c2f6850e969b14c42874b4787360e74251848296770e641cd85df0bba103259cc5c702d12cce5998299165346bc1ac81670a122ca2599c35f01a6059c594c5bb09892c8e29b852f07b52c8630f85730ae216dc28383dc844f176c2f384868443089c1108380843f087c1128380963f0d842df87908fab0cdc3ea4b1d87ba1b5436b865710712c6e38592d5240d2c2e1408951157624aa580c61d2475073e0e6860b0c32073c0cb8af103660d7416d802095ff21b41e34afd92560f74298851295e71dd43bd85db0b221e443ad4aeb86ce171c0b34ae795ce06c2455c61d11552b9e2fc819495ab085c56a4ae38b721d3c3c6408b8a7a14e40454ae18cc20d741aa8ac88fd7170c3f54adf8da21b6c56ec281240d28ee2da8a3a95a717049834715842e1c545668ad303312b560ff81fd032a0664568832b15a92b4e1958ad295b7196c0fe4ad98cc2288c0fe8ad586ae2b4e13e838095a3077c0ca4acf83be065a566c2170e2a0b8c0cc4acb898a130c2978516958717040b34abb895a1c22558c1cd15612ae630e825703692ad62ca83888f470ac43d14ab1832a0ccc0cb4aaf86560662553caf1039a17e40d94a9f8942121a54ec1d503592a6e30f81b4952316dc2de84c4951f159c2624a8d84020cb40fe4a8584820a2c0d84a638cb6187436d4a3b8a6210b2516c45f083528ae1008a0d03f9034e1af80d30b8205a2512c45f0f93106c3e480709447198456d4a0d85060cb41c049fb879a120a4ddc17b02f226ea4e2c17502f22dd24dfc17502ee0c4408949bb839a008a4dbc17b02ea267a4d1c17702f246d24cfc24d00f9265e0bb81790171) (ReplayFast.packedGroup 6 0x190662389de8b6308140bb81750bc60dfc2d283bd0f2205dc10282f901f603f40ba83870bd616c418f877b13c116c617c820501fa03ec0ba81770b4a0ef42d189d50d9e272c1a28179134e311c4ef82d902f6256c0e389dd093e09e43cd816b1791071e10282f901f603f40ba81770bea0e4438381c70b4a168c1de86bd13a9071e10282f901fa03ec32085b102ea05dc2fa8391240e211c4f0831f0afa1e5c311880b0be20e340b588a90bb222844758829246e21dc3b481c713a20fb41d087230e52277a391c17502f205dc4d385f10bd60b6438d80e5249a275a0e3c64102ea05dc2fa8391240e211c4f0862302f6256c0bc89a7071a0e1c3b18a1713be271c16c871d04ea071c4e680e502fa028c159464182ea05e40bb89a70a5614b44e8876313bd16c617c8175040a03f407d81770bea0e44383884713c20c7c3cb86a102f6256c0bc89a7101605ac2e68493093a27544e888250d821d8c1de89cb13be0d2413582d923bd0be6102880b02f605d40b58177070e17d42f5839113520be44e7896b0b62311c50482d90c82173424f849314ae294438388250d821dec35083bd145e03441a8826b0652477a320c2051352311c504852d0b6205d40bb82f9139e15fc0bd896b101605ac2fa83910c820ef42d288a90bb223dc39187070d421e141b78c2c8e4708144d48c47141214b40b5817502ee0be44e7857f0b6219041de85a51152236447b82d910161c8c3bf86a10f011dfe0ba817b05f225ac10289a902ee273c6238a090a5a16c42bf816b0c820ef42d28a571152202c1c385eb0ef605d40bb83bd01a21d5c3bf86df1ae119062d882051352311c504852d02ea05dc17c89cf0afe05ac32085d9064605ec4b58c6314a2317c2d78a2f04d6019c0474c5f82ea0be42d882051352311c504852d02ee273c2bf816b0c8217640bd8c5f12d5318e2d882051352311c504852d02ea05dc17c89cf0afe05ac32085d902f625ac4128c5f987630b619180908c8308146238a0902ea05dc17c890f10160e1c2f583910a8e168c528882514ae190450586c30d9e1b2453c87791ace34f46ae80d10cd22b2431385ef0c0a289c0c6822c94f30e1c2f58a788c830be40ba82050b46294441285e306fe19043c84a798ef61d62320c62305f230ec0ba8a5702f625ac350885311922ba432048258bea0e4435e87068b6305d417c83870bd61e5c2d847638bea0e4431d92068c8305d40bd809112d516c63bd8a5a85f30e1c2f5877b14f205ec0bb820501f2257c4128a07093e09e40ba85b1077a1e5417c85a71352202c0b580d10eae15f46b38d710dbe35743208a0905b214b442d88a90ec623643924a7982f605dc10280f912be2094503849f04f205d42d883bd0f2a0be42d389a9101617c41c6816b070e17ac350878511ea23dc34f86ed0c4623cc3bc80d10afa22a4296872b141123ce32b875a904b05d40bb85b1077a1e5417c817b040a03e42d389a9101617d41c881790e0e481c3508623108e1e14068875711e623dc47c857d1ace47b44128a09185a287631d802a904b05ec0bb895f02d60b64296872511521d8c2498d59140209ac36089ee8b6305ec0bb820501f2257c0ba85f5072216c450387070b5e1af44f7808300c630222d8c2050be20e342d888250e522822412c17b02ee03e44af89ef00c6127c13c879b0b4e26a40b5852d104a0d32505c5e306fe1e422d8c2050bc60dfc3c8817b02ee03e44af85a713521b3c5008065104a16c46238a088b6314b42d8482582ee0e1c2f5857d0ef6282a2d8c17b02ee257c24f82790f3605ac1a6c5d90646023a17cc17b02ee081407c895f135205d41b78353027e04ec1a7834d077a27bc4fb85af0d8a281c504849f0a3108160ba817705f229544128b59040a0d4c1a783bd0b5e2bd2102c17705f228140ba8a550bea0e444128b590e0e211c10283290b161a840bc89bd188e2d6c29682d9143a05ec4c6880b02d616c41de85b30f0a23dc47c88a91ab2124c1358b530d822bd22d8c5f507221c1c0bd898d02ea29540b585af0d7a2bd45a9826b0b62124c42d462b8b6618aa412c17905f226f46238b5b143a05dc502817b131a05d452a816b070e17ac50f8824947f28fc24f827910b60ddc0908ae9167e023409c80e0947f09e451f4a1f84f20b641948a1f147f050c0a0837715d2023250fc3290b16127c13c852d05b2216c2ec813f0646023250ec2f902ea29540bb83870bd61e5c4124a0f82ea29541a686c5166d20963bd82048b072ba450742f982ea26cc2c180f705f214b46238a78868705d41a186c5148d0be60ba858301ee05ec4b7831d1366202c1c6816b02ee0e1c17c8a2904ea0b5450e83bd143e29dc3cd849f18ae0d0c52386c514f2189c47080910146029c3e98a3f104a071c0be82b298af0b5413a8bc986ee2ece5748090943f05ec0ba896f02d617d41c887070d7a16bc5348083146a124c525834517922b5a50ec9b305aa05ec0ba80f712de09d418e816b0bea0e443ca83491ab20ddc47c8ae90122173424f878514ee1a8438342f982ea160c07b89b305f20b3416c8a4714f21b162f892b485f3160c07b817502ee0be41a28343069228d452383bd034e211c3de86c50bc60dfc3ac878c8f7b178c1c8837f0f79211e1c385eb0ef51ef63c7825d0ec3197c3ac45af8bea0e4435f870685f3)) (q (ReplayFast.packedGroup 6 0x270c62e4433870e07bc2f1817b0bd60dfc219872f0ef21e3438b4433838e05d40bb811705f210a45d2803318c21044633843303de01e40bd8c7b0cd6258c2a989888cd708141c3839108ea08b40e3817502ee045c17c8c6708522e940198c6108623164308802d000a178c2fa85af890e195c33888f28aa70d1c2d742f983de071c0ba8177022e05ec2a9898713260be44b0866b18f5154e1c381ef038e05d40bb811702f617ac2a986758ef231ec33486750e2f1c5c39d873313211c5e4c78741134919d62f1837f0f1919be2fa85eb073a0e642274669838e05d40bb811718f617ac1c3877903de319c0bd875f1341154e2a9865d14f1154e2a98475009608140ba8177022e071c62a8c61083222243dd81f10cd219bc63546718d921812337c65714f119a6117817b02ea1abc03e8bde8aa711d41028387072208b40f7817502ee045c0e38c5500f219a40bd817712be1cbc63381f3105a22c42a983290ce9154e0bd817712be15fc0bc89570b4e17c42f581250ff6226c2a984b31346304405484ef131519a603c872f03de071c0bb817b02f20d1c337866912a519be1c381ef02ee05ec2f5866b0e2e19bc2be86708e2f05ec0bb83870bd60c7c338c77b12d119be3358079068e169c39781c7109a01e41a3872f038e12cc337880710920bea337c1ef038e05dc03c85f10bc605ec0a580bf018a144c4b2466b80f20d1c39781c70cd315fc2d7c31d23ee049223ac1ef038e05d40bb811700f217c42f1817b02f225544b9897712ba0d1c2d384750afe0c74092872f0ff6201444d814b0aa602fc06284b30a2625d223ac17b070e17ac3bc8c7b0e7625e20f7c1c702ea05dc08b820500f207bc2148c5502f605dc1c3839100ba080c1168057005a2f7c031806103e220bc87f817b02f2008c0db847483df05d40bb8117038e319c1028c5500f205ec2fa85eb03de080c1048c4f00ba0154016803317be31848e1806300c201940ca8417036e220487f847593762e720f7c1c702ea05dc08b820518aa01e40bd81ef18c21cdc38b41ef82ea05dc08b81c718ce08141c883870cde16bc025822d18aa01e41bf89bb18a211d45ef825b00c6499441688b10cea19cc13c849f012219a44f98af5063e162c0f7466982ea05dc08b81c718ce081462a8391070e19bc11689bb18a216bc025847517be499441688b10cea01e4334866a88eb05dc0bd84910be217d40bc84750e62008c0f1840c8cd7314462a817707220dfc5ef825b00c620dc4f7882d0afe22c433a8673065209e424f81250cd60242337c17b02ee00cc02a46698e7619a432e8c7a8cd305d40bb811721f631ea2d7c1c702ea05dc08b820500f231545d2802d00662f7c39b8c6085f305ec1c385eb0e5e1cec3bc8994840b05dc2f58175022e071c1c3877b18de1d843868c7a80f317ac1c3877b040a16bc18e82f900f205d40bb8117038e319c0bd866f18d61d6432e865f18c2315433486710cce1abc38bcbdf005a2e84228878115291abe22f823b152919c62f1817b02ea17d453d89710afe1c5c02f845f090e29b2334c31d02f605d41c8837f0cd207ac53d8971147215fc38b805f04c1031e0ba8179136a29240638a748cdf226417c45b18be205ec0bb85f5006612442138473081916be1c385eb0ef60be444c820502ea29542bf817b12d616bc17c807902ee045c0e38c6718d629e432e865f0e8a318462a8a5b0652199c3348b2b08be1c5a2d7c2f9108e1d5a294c5290e761cd453e452994ba295217cc17502ee045c0e38c7b18ce1d7c0ba8177022e071c63d85eb070e1de453d874314b501e60e3817502ee045c0bd83870bea17ac1c880790ef231ec29487070b6229ec52d89710e822a0c2d786bd10160be451c45b182ea01e40e38177022e31ec3af8c668a53295c53b873b14fd01e60ba8177022e071c633878500f21df42d8822f0b5e29ac3678c6b0cde1d743578759117a22fc32e865f16321eec6308c550a52105a2d8c0790f0a05d41c385eb0ce216c443b880b82ea1af44238a6c8ce301e43c281c702ea05dc08b85e302f617d41c8870714d619bc3ae87590cba202c243466f98ce31ac0bd877d02ee1aac45a88b10cde2e3433840798f0a071c0ba8177022e178c0bd85f5072223cc3ad87570e0e19743ae8a6b090e01e4405c02d00f901e66308c6702f605dc03c880b0852015a405c41722fa21fa3c2c1c702ea05dc08b85f507220dfc228880b114223cc3ad870718d6197c54086a9146e1e1413048a188a205ec0ba88a10b5e020c5ef884712e2019c51c42f981060be2450c5eb070e05d443bc77b14fd202e22881c702ea05dc08b875d0b6231ac3ac865d18c2117c5ef8785805a2e822d8c75d113108160e3817502ee045c0bd85f50722273c4ed895b040a2774383884713c21cec63d87570b5e1af42d8420582ea05dc4ed89cf022e071c633820518d6211c4f0873b0cce19a463d89d313921d6432e865f18c23154025878508a2117c5d08bde8f0b178c0bd817502ee17d44ea8a95090e1e06117807c840b05dc0ba8205108e27822d8c9cb0106275417cc06717bd08160ba817713b6273c08b81c70eba1cec44c8c7a838f05dc10282f901fa05d407d85eb070e1dec4f0857d0b6205ec4ad81c713ba127c13c879b02d61d8c3bfc8a30ed31f04048476382ee05d40bc89a70a5a) (q (ReplayFast.packedGroup 6 0xdfc3b3820485e7127c106820b976620f2054c5e306fe02a20f7c17b02ea154c04680f700f205dc3cd87970e6e29ec343868900b905fe35f87590f1d050e0bd81750aa6023407b896f04f21cdc03c817704e217bc342867904d628d448a8c5b04161812023c553011a26cc023852d188e1a32023c1750aa6023407b89b3008e0b3416c8a470d8a1a3209ec079070e17ac070cbe10eed011e0bd81750aa6023407b896f063a26cc0b587a51ab2480c1bb883b111a1a7c4769193167e160c0708c57027a011c42d812101c9011e2a9808d01ee05d45148a5f02f625bc18e80790cca17d41c885cb02861bac39b863f0e12011c085876b0a521af435f8a4b14d1011e0ba8553011a03dc18e89b300f219940bb86890d0e17bc530820f05e610dc5fe80468287172c02f81750aa6023407b891500f219942f181770bea0dfc350846514d2121c244840f0ca60f341e78a710b560ef43c787590cd610d4530413d82d6023418e920301c205ec0ba855301ee2b5c4b740e182f605d42a9808d01ee25bc18e80790cca05dc24c849f0e421cdc343868b0216210c2f7408d82f226f409e868d0a5a1e64070832102f626340ba8a550aa605ac0468b5904f2127c51f813f02761462046c17514aa154c2f1817706fe02341a9834f077a2bd4054c6bf0f2102360bc89bd027a1a34296879901c202a4190817b131a01e4332816b02ee17d41c881430c461c240468d5902fe23b402e86870216162c3b6408d82f226f409e868d0a5a1e64054832102f626340ba8a550aa601e4332816b02ee09c41358ac715ea023434586bf02162d2c1de858b0eda12642d9885882871e6433288bb0e4a2d7446d86891ab209c4563413d81c202a4190817b131a05e403c86650be20e340b58a0f17a21cac311875f16b21cb450e40e182f226f416c81ef0d1902a60bc89bd0be202a416682d90cea4ad434640a980f20e1c2f5813d16ba1ddc328817b131a03845638271064205e44de817514aa24c42a986650be2178c1c6816b06fe0dc405181210152029c5ab8b2709ea0acc306871702fa1a34302875b041e1e6429691e90f22480c35086cb0d72050c1a781c7162d0dc60bd898d01c22b1c138832102f226f40b583710baa173c29682f30d1a200c507837686e305ec4c680e1158e09c40bc89bd06e21744470437182f226f4190923c827b05ec4c680e1158e09c40bc89bd02ea29542a9858b06e21a3429682d9027a028c457813b0f4104f61b8868d0e362d5c38e8b27027a05ec4c680e1158e09c419080790cca17c41c683870bd60acc27a817d075e083c5a4858310790dc60bd898d01c22b1c138837116b21e5c1908179137a17c41c6816b0e56283c396863b15262d2416a858306ed04f60bd80e102ee0172070c32102f626340bc89bd02ea29542a980790be20e341c3808d02161e5c2c5817f06ea09d413c8a9316b21cb4345868d16961c742968499164e062c15980a3024e23343ff813d16a203820bfc08d0216162c0bd898d02ea295403c86650bc617d41b88b590d162d2c24c817f0f822234047843500be018c032840f15ea2d4c360848682ff05ec4c68079011a042c1b88b590d162d2c1908179137a0e341c3880107d605fc0518b2704520aca1b8c797064205ec4c68179137a05d452a855300f219942f8838d02d6287c346872b141e188c8a988cb1ab207be16686c50ce90236190817b131a05e44de8079070e17ac344867d0d261ddc3478b59169609e424f8589011a200409380a301522d5c0f780a7164d07be2f585f109de05ec4c68179137a24c403c838d070e0acc10c875b0c0a1c5c09281ef0d1a468405f8518811b05ec4c6849f04f201e433285e30bea1f04446869f011a10d4375805f08be103c350848716a50c862a9807906e20dcc1928321023e0ca45638b2716ba1a245ac817b131a127c0bc89bd00f219942f8809111c22ba429688c90d1a1bbc3118bf88ebf09e424f87be8ebb05dc0bd8967140a154c03c827104f227ac34487368e8b15f43b2473b893e237c8a9473782ea05dc50d80f714ed1a362a9868d16b51c5e2f892b50531042e2a9817502ee042a366c22f03f51aee10c81fa8d1b05d40bb8c368ceb154c0ba8177166e290407c89f6807300e4244841e8ce301e432887590eb6178c1bf866b0c3a1e42335c6510d1919a63288b728b5f1854936455382ea05dc08b8c7488eb05ec0ba8a691336018c58444338c9e1bc430a86d285f3193c5b9420b8bea0e441bf86bb0e12186412e420584f21baa0f7c17514aa0e441bf805f00ca018c5a98af50d9a09820e3c279093e2392092c39f0532181426282c71711030632980330882109203cc17502ee045c0bd83870bd6071c0f786750bea17ac0bb817b05f2080c02e8175022e071c633820518aa082462780550066470c016866f0bc610cc2d7817705f2080c0bd8175022e071c633820518aa01540198c6100ba10a420b888122b600b45ef820b03de01e40bc899b1312258c4ac85a7068e07ac2bf81250ff601bc40280c1029510ce0ba8177022e071c17c820302f6319c1028c550412313c02a802d17be17d42f5805d0066470c630866f08be116c63591bb18b90be60f7820502ea05dc08b81c718ce05ec1c3839108ea08b417c8429174a00cc0168c6117be10c462c8611086619a4335899b08b6) (ReplayFast.packedGroup 6 0x1e0a068c17702f605d44ad8499093e274c34389dc811b01e42a98047021615f406880e101f205dc2bd89ff0cf60e1c2f587770af2280c0bd895f011a281c48480a91352199409d805f00c601944f78a01024a1d6a09dc17b02ee257c24f827905b214b42f885eb011e1f4c5748b51119203948a980a30c4a13d41d789fc821705ec0bb80470aa6038407c895f011a281c24f82790b4e02a44d482d90a5a1e640b5813c811b05dc023855301c203e42d380a9135214b43cc807902d60b8404689e5021617644548323246e23ac0a0813b13d10506170817713520b642968665071a0e1c34480d1113e27d40c582b30146039209dc17b02ee257c13880908217011c2a980e101f205dc04689e502f6257c05489a905b21e6403c81750932124c24e89ff140227f4345863f13d2050c13883bd06a60bd4085408d80f2154c02380f905c205ec0bb895f0b4e02a44d482d90a5a1e642f1817502d60dfc0a08499092627fc500868701a204ec3978733011904ee07c817702f6257c0b589a90b4e0b840a0849913fe1a1c068868b13da09d4332810b0ed604ec4738b5101c50b860bb857d0af6034434389fe828309d409ec13d0699042e0bd817712be19940b585d1093227fc345868713da03446ac88ed0ed503860548553008e26a416c852d00f217c40bd817502ee17ac4b589cf0afe042c0708499093e293c52b868b0bde0c9424b923d08964934529410b82ea042c513817b12d602a4023855300f2178c1bf81410932127c4d68a4f14ae1e3c33b86870eb105064d4817502f625ac13a8177139e15fc29687990cca178c0b5837f185a232c2ec85a314a2050452b86bd0f2105063139152821705d4487817b12d6154c03c81770bea0e440858c3b04e209ac2f78a2f0d16293c24c80e102821afc384410b808e05d40bb89cf0afe05ec4b580a90aa626a416c852d0f3201e4332816b02160ef42d282e1149a0bcc17a80e10932127c2498a4f14ae2944345868712a217bc0688a2f064a1dac1a892fa81c3154c023817502ee0ef417a85a5139e15fc05489a90a5a1e6403c866502d60e1c2f588a911d61f0c07080d085eb0e1c2f5872f0eee30a2179c17502f625ac0b586230c7e0bca170c49d0efd042e023817502ee273c2bf890f02f625ac0548553135214b43cc80790cca05ac08582e10c460504179c73b14ad05062f1837f02810b860ba817b12d605ac2fa839105c2295c38489ad0efd0b8633285e302d60dfc0f7c767038d042e0ba8553008e01e433285e306fe17342d18a510216050c52b879102ea05ec4b586a1040a30b446541438bea0e4435e8708821705d42e6890f0cca178c1bf862302161bbc52b81418de218c42f9878e821705d42a48177139e15fc48786650bc60e1c2f5837f118249143e180d10eee19a43c840a98aa6011c05480fb02ea03e46238a588153011c2a98c4702ea05dc50480fd13bd011e2a985f1071a05ec0bb8047140a259c054827504f2279c39b810b0e5a1a32085c047015205dc0bd896704ea279c13589f306ea05d44ed817913560e341bf852d0216038c05f80c3243227e2085c04701521d74085817702f6259c13889eb00f2154c50282790e6e1a2c508858706e619943f4924505c21daa09ec13902822a8407140a980f205dc023890d028602a402f817513b605ec4b3806313e6019450a81250279053629682d910a904962f185f507220dfc36783650f1e0984243866b0ca2309c21240f7870e17ac3bb40a98be20e3407b817702f6011c4b380a9011e2ba40a18a0502ea276c1a38179135601e42f885e3071a05ac1bf879905b214641bb80bf0186031418d89f9143227ac16485130cfa1a3c0924143815205dc023817b12ce05340478177008e2814085831f0f2e05d44ed834702f226ac2f8838d02d62ba40a18376829b05d40bb804713b605ec4b3807907220dfc02f806313e6053462d8260829b011c0bb817513b605ec4b38065142a018c4f98553029a0ef417080a9140a01e433286a10d8218ac4ce8736829b05dc0ba8553021607bc2c38721008e276c0bd8967121a178c1bf82f3142a053403189f30d9e1ef4338878e829b011c0bb810b03de05d42e58a05063e1e5c05489db068e05e44d5817b12ce05ac0a642f382ee011c08581ef02ea172c502831f0f2e02a44ed834702f226ac0bd896702d601940a6c14d13f21b1434682d915ad07be08581ef05c31cbc2f1837f02ea05dc2a9810b008e281439a878d077907be0bb8047140a0c7c3cb817513b60d1c0bc89ab00f219942f8838d02d61dac4768d5902870b6407bc7290d1902a60bb8047140a05d44ed834702f226ac0bd89670aa601e433285f102d6175c2e88499093e124c3908737142a1a2c343810b13da02a43b588ed1ab20b5416682d913ce27e4346863d05c102a62a985e302ea05dc1bf872f0e6a02361de86bd0f1d011e2a980790cca05ec0ba808d136603dc4b7814303de011c1b682f5068a0d0c346852d0152042c61787c311ce23a44768b510f82039461680e3014a124c46280888153154c04689b301ee050c0f7804706861a34296817502ee0d241de8345146a0bc40bd896f063a01e433285e302d617d40548737093e0bcc2f7869314c2162419088c915d2223c454808f086a117402f840f14d21b3c243432182f605d44b7849f0bc6)))) (q (q (ReplayFast.packedGroup 6 0x1b4434087528c8317ec2fc86f5048e1b5231ec4591b9518ee16f80f28673015c19c80588bdf13042f784c48c630d8c0b4413389c604cc05e462b88da1bcc21a462782f205dc05b45d9879a17641e68149094a1b0438345ef8b1a13d21fdc50107f60b822f4c32d00b9178611781ae8bb30a040a445d78b221dca2eac24f1519174613081b0845708ac11183808b9f153420c45cd849e06c22e5c473084e2fd421145b1846e2e0a2d5c31318b5169e1fd850507b516962c685950849161e1f192748b07140c260457d86260a5a2bcc451063d0dae2b3836b0aeb233c21345738b1a0e222a9c3fd07b515262a6910a89e70c4414b44f189e6179427845339b0613646fe4529899613346c345218426090c0fe4519846e441224bc79b0e7505360b8814c89270d545bd4489802e1f92232c6170bd1117601785e0886b186c58e4421807e2b621f5c3570e2905ae30a816a827b128409e408f84f2023a1dec43d17590ece0098b6a86ef195435d437588062ed21b8c03308410dbe3278718824716d4091436d8c9e1ce21b5c65d11390d9601b89b686a300dc4cf434f895a1eda1a6c24f14c50d1e00c81a080ef0c4403b43438c364aca07bc60f01ed0c9629c8bf88643187c1ee431f8c2e2dda17ac60f23190bce1b38bc085e30d9c59c42e18c3e0f6a0e7c9bb039d0b6601d89be857b14f4422408b8732022a13ac533256908361ad8ae2840b198456441ef8c220eea0e3c2e901e505fe1cd91d882d71bc4322414387c622ca0a0cb81052904f62f385ed0946148209dc463047a2cd2047c49f011e2cb410241258aea176c2b9410d81ce24f408680d4821708f489e86b101f722e440d40f984f6096a07bc229032903866f18e0508b237ba054c27d06ba069c12d408d81c60af43e387e680f3011c0ba817713b602a40ba817902ee269c3b18079011a27843cb857d02f6256c4ea849302d6168c2ec9237188e277c16c88a911b217d41c880e113ba1c1c90386b30d72188c93687230e4903860ba81770ec602344f0879702f6256c4ea849302d6176419180d184f20242054c17502ee276c0238079011a27842be864102ea05dc50586c30d92241c3028179134e0b64350817b12b6011c4ed8079104a277424f8279011a27843b180a90dda23244618b3f23da1c9406886090e4503460ba8177008e276c03c808d13c202a40bc89a705b21d8c50586a102f6256c41289dd093e09e437688c323da1c9438d89d711922cfc36186c9120e18146a9866713a60ed439140a982ea05dc4ed804700f202344f08a0b0d861b2448386050d4220944ee879b0ec605ec4ad816b0bea17ac311862513a202a44ec85a1038e199c4e983b10b62113a054c5f10bea0f3420687f10766130a046c3870bd61d243bc407982ea05dc0bd895b120e01e424c849f092612744e989dd13aa27443418677028618bc302407982ea05dc48380a913c219943b185e306fe282c327808d021623244608b3f248a311c4ef86c90f1a1cbc3a280790c09023650586a102ea05dc05489e10afa1e5c332876302f6256c0b589d50b4602340e389dc81531d2407b408d82ee05d432789070d7218140bb817b0d0a1a0c02e40798c1a1c8a023c5e302ea05dc1bf80790cca154c023808d01f603f407083bd01a202a42e585cd0b46275407c89e1063e1dac474869f02161e3c3288758821705dc0bd817512b61a8435e820513b903e60ba81770aa603841de8047011a03f407d807901a202a42d189d501f205ec48380f70ca219ac302868f00b903e62f1837f0d921e42068c3870bd61cbc3bb8c44815305d40bb855301c20ef40548047011a03ec0bc80fd134e14b40bd895b0f3201e433285e302d60dfc07c836b068a272c08580d113c21dac47588a90932127c4e989dd0cee05fa068c07901521e642a98047011a03ec07e817502f205dc4d3852d01f20dac07083bd068a272c08580d1107e0bc41b7817b12b619942f1816b06fe083409285ee821705d40bb8907070e17ac2be857b13c2274c50586cb0cd61dda07cc17502ee154c07083bd0152011c04680fb02f203f44d3852d02f6256c3cc80790cca178c1bf80f91196042c2f7831b04e203442e8857d0af627844e9868713ba1d9c37540d191da19940ba816b02ee17643b580d113c1042e0bb817b02ea256c0b5810b0bb2126424f89d30d162772085c17502ee04ea07cc0a90aa6011c04680fb02ea05e40bb80fd134e0b640bd895b0f3201e40b5810b0bde03e409dc57d0af6278434989d281f3154c0bb8175008e023407e816b01521e6407d817b12b605e44d382d9021617bc07083bd0a5a01e433285e306fe03e44f081258d1207bc4ee410b863609c46ac40f98152154c023808d01f605d40bc817701fa269c16c852d02f6256c3cc80790cca05ac18f876b1ab223ac13c8271115227742f784990d16274a070c0a90aa6011c04680fb02ea05e40bb80fd134e0b64296817b12b61e6403c866502d61d042d2834901c227842be831f0ed623ac47688a91ab2126424f827113a6277434585ee81c302341a480470b4a1d04054855301f605d40bc817701fa269c16c817b12b61e6403c816b01c215ec4e986870d2627742f782790636356447c878281c301e42a98047011a03ec07e80d1069216943a080a902ea05e40bb89a70a5a1e640b5885711de) (ReplayFast.packedGroup 6 0x3c842a88fb28a9f262c2a7854b1e3d262e4c58f2893ef16944fb484b857e282414a469f8d3e212a505c299233e0a5a267ca0b1f3a3e8c2678e389417282c71e8e3a941713642668fba94130b0417280d4940f1454289853107b1281636d86d70c2a481a4fcc11306be0a6242ac1c913f1020603e88550101280e2cc813494030b1c0d649ff815e04d24fec30706261e324fcc21104822b9a4dfc61b08f6496a2bac607137d10962ff8575084927de2978426837f06fc0c349f58b1a14bc2da838893e747ec1df8a3b098527be2db838893db47ec1dd852f156927ae1fb92d50c8527a67ef823d1f15279e2a7897693cb1c4470d49e1a5ae191a4efc1e316fd1fa600987e88dd714bc375449782e6125a13bc03704ed09d630f827486d719741b549dd873e472238dc61d0e35175632d85d48efb197c3be416b8c0e05aa290c0310a410ef632983bc860700ec18145a78c2e169a2a9c6170aa5276e094811293b301c42a182ef026e046a2e5c0330b95275e127861d0361090e12183809197187c46549d585162c6a4e9c8391155274600291c891d30f7c47449cf895a4b5a487c90f016d273630c81d9036509de32f861904ed272e0188ad49393078c0cb49c7806e07fa4dfc6f10c8526f68fe8b99078d0d963878ec2861b00446c9427786ca093413b8c0703fa0c340eb8a0c8d770a6c35d49b78e1e40523f7c197033206dc10187ef034126d6324828b0e0d26ce15a89729143153422c88a0935b078c07b43038caa086c18181fe93571c3c7a649a98e1e3c324d3ca890f5126962a6841a934316fc3c5499f8de2191a4cec2351bf5266e14481e6932b080c34c49938f6a44f24c8c7b524f1263e8b0913c8bef04e42fb498d827204124c5c54d1f7125864b089898e2240aa4c3c7910ea519ce339818492f31c3c7ff43a990ce22241d44973801e04e44b987b081b30ad406c4977801e04e446487b092eb1c3c7c349738fc203324b4c9bb12d125ae11b916d103e20d44b549718e221c3c74a496f846e25ae0f89263034125a65588233039a2bc40d9819704f60d745c0838092cf11f418f43a988620ea24b2cb810041258e1ad87908b9719642e543a9a34a0ea23a3c7471d0d1d163a290d292c3403c386900a92bf3be43868ef492bb429438690a092b7117c4794959a1f200548b74957a0e2181c83749558a9a10c489549538e1e366a4a8c1bd002223923ffc0110ffd05363cc814c914b00448b788368c5b22943164931847a01c2487c11d01fd243611a88c4921308bc037444d888e1132269c4d31005241e10481f09133080c44c48f7911644a488b48f384762312476d01d0c0e4052475ce0f0c0e381a269c43109a523a621488b291cf08ec0fa48e58f6a20c2269c8651632469445943e987d2134c1d548e1801e45b246fc2351705236e26584cd1ced1ffe8b687fe91b3082446748d18126015a467c00f04764b7a13ac2750aa5233600792929197343423e825715722c043f9801f07b123263fb810491870d7412d48c1801e1ee245ec70f1cb922ee2a68aac916b3ccc3068f46851b1c14468828d0516009a458c431115f002c26c9268915b116c3e18bc291531c3c85548a786b20592450cc4d0e71227e22d8c64913b1b7c07d489b89ee23c244cc4291a09224e387905c8fa71f4c304860d21b5216622d88c49083216430786071ef108fe420823e911f3c0c3038efc90ef3f243038fc290b33dfc30590da90af42ac30390b08f8f00243e348558b8a0592426d0050c123f6a424cf410c0e3d1a423d0c30c0e4322422c287240d210e29b853b0e6120fe00991ad078d20f655080e49077118c11e88c4904b00340058e309017005c231823b02722b92403c20917d120160438026900708244098835240a2aca3ffc83524c91fee2318b5e8fd308ec2318b9a8fcf082493247e5802645b23e9d05d0c0e415a3e3c29f22391f0e00987b88f7f024c02a42af83be0abc0c947bd8bf617e456f40ad81be02b23dbc1bd22811ba60db80228d67009401183df036e1ba2339c6b30ce51e8620283b88f2f1c3c735478f8e1e3b7a3c2d0870c0e42323c0c70f20e91dfe3878eea8efb0c4c0ff47798e1e3b4a3b6c54d22d11dae3878ea48ecf1c3c7b341c7838e009a340c4fd0d011d962ed85e709011d8e0d387618e32008a3afd0810e1a41f207dc6ad01f62e0a3aec70d209d1d063a090d68e8f1c3474147458e1a433a3a0c70d21a91cee13f83808e7313f400b83ca8e6f1c3c81b47338a9a4494218872da5a6218a395c54d112612f2392c4fd24a51c8e15f81b48e4306f4702471d9bba1c3c6ea471b849e06d238cc0f30a7e009a38bc05500b2167409a444d889a0e222ecc5b7261509d618f81d9036206cc13a85d88e2b04a405c46f38bf60c1c14c835d04011bbe17e833303fd1bb6199822c8dd714d42988a1301711b26104911c8d8b05dc0bd80548d87047408146bf8a5e13d235ec01722d91aee0db81868d67229c408468d85660c4c5dd468986ba0082342c5fb0bf211b437986d10e8e1a6a341c447013a0162340c01722a919f60ec809d0812009a299c5ed0a2d14a629485328cf70fe4012467986aa19e233ac5f90ce919e61ab8a9a86631d3419846758a022c8c260433186621dda213c42717ba22b2338c5db0bba13d2335c5e70bda13d2334c5fb0bf2)) (q (ReplayFast.packedGroup 6 0xa5a0f6c39106fe097415a85fb05221d2c0cb81b7147a290c6548cc3196232fc0f6834f0fd2012c3338b0e948700440d1881f103621c488888f124ca336251ecbf318022fac5f380190a3126be024864b000a18140c68b9e93030dfc505486b845e260206cd181003205d40bc911321fe0f2c87a84f701b11abe43582308c97012411486e5175107b65498bf30d5e34720cec17b02ea0e441bf819d005a192c5d3419d96e219fc0f6804904062e7c0db818d0316260c14a8ce71986300415a801124ca08d441790ff0339260e1cd91ba8dd3193c98a464b82f605d423e807e8a97152c5ed41ed8c9600b40f68c088c9707b41c8837f0d4209740bd817500fa30222a5c23703e220bc87f817b02f20054374877c88eb194498a41ed8c96012c2f185f50d42017c243839106fe0974101817502f2278c06a82b513060a5c17789af08ea28f418a81ed227a32d465c854b19a107b640d911103da2e3a51ec04b147a00440d2881b222207b466e8ce10a9a315251eccb51972153462849af8bc617ac2b783150ad9260e024817b02f225f60c580228c970dfc2f186a1009617d402f8487072209741c6817502f20b244c189b914622bbc0618c4a80970e341c3839106fe25f2024c203070e0e44116804b0c9601224c1c45f1a6d25f611d823d237920460ba89af1485192e0bd817700ae00b41cc802f0cfe1944306860516aa0f7c1c6839102f20fd4203802303ce18746b68c090c96118c1a78d148c97192c1188d228c9721b4888864b24fa3372325c86d1106444420d8543008e0bbc0f98cee88eb05ec0ba897d08e90d3e22c845f17e5060e0bc80252412008a030caf703e10126025817b02ee015c1c883870306080c1c6817b02ea05dc1bf8179005a0d3c325881119d62fac02480b918320acc14f84d900c24472024c17b02f2131c0244061947a01844c1481184060e1c0c1802d069e192c1c6817b02ee05e455684c701720acc01181b715662044563d111143e07ca556c203030600b41a7864b02f605e4024c02502f605e41ef86e900911a4600991be8c97320c6478c9d17c61a4464984cb0ffe192c4e28c7e8d2332740bb81790d2202e42618c150a861364456864b13c6322a348c5f102ea17ac0bc84c709ea189c32580d501ae0a4425f80468c9705ec0bc8c311182219c5b48024869f060c0068ca08307012c1c88387045a080c2f8817b0bd605e46438cfb19aa2e94002802f005a316433f8bef0ca2060c02382ef03e620b489a834f0a9a33fc26184f50c4e0a6c9248022869f335410181f3106a2c643fc8bef02ea0e441bf8179131a106c61c845108be116c4e280d51a0e33dc07c861b07b210d41a786048307194464386910c0e060c3ff9241195a003c4e28c388307150c67d8c870be20e340bd81770bea0e440bc8009183600940118627017210340db81e70536192c0c183211026114454546918be20e340bd85f5072205e4012802324122b1c0f3467f8bc617ac2b8845c80970e441c3822d08521acc33f86910096112c2f8817b0bea05e4556802500460764563c17f08192ab667d8cad071a05ec1c88179004a008c1ef81e707fa33dc00c8aab15322fbc2288ba094cb00440078c328d671acc5328aac9563118c1e54aad8d660e842fa85eb043a113a550ccc70022301254ac235068d1ace02586b3045219be337800688bb011c2f885e302ea0e1c2fa837f08b92a3665c8ce11a862564620445d88ba0c5a359c6b308520e1c1c8822d08822a32359c3a1040610a42f185f50bd6103c2278229043a19fc348868b00962a840bf86b31906322c5588aad17c6120c22d8a95045e187436a4ab18bc605ec0ba85f500fa01fc12b8480954317ac2fa83a1081e012c227868b0d2219fc10e82290852178c1bf8ab1154203e456384830736469a563c3a10be217d41b786d50c3610345d14aa180962e8421485f50bd60e84207844f04520874025820308a22b1c1178a951542320a563c17b02ea01f255ad0f7082d2ac60bd817507220dfc12e807d04062a84556cc8319321abc5f14aa184061aca549ca9318022f9c11b845915292a4e22d86af152a08d46614a8d8406323c359c17b02f21aca274c00124ed139e27384e90711272630589c8859f0ba41674a898b2a13ba541c2a50529144e2de8512950329a40da8363070129fe52d80f294fb14f495a4a7b8b72131253cc4c5098614bc2de85168eeb1dd43bd85570b2e130a53bc5170bdd29d629c84c094d306cc13e81b494c7194495e4a6183a209140d84a5f848e06c4145843494bb1b4c23d878c90571e4441585bf0989296e29a853b098129661fc8026942b14ec50a4285850a2b9a52bc80d0819295629890f094a7182c91f4a518a5e165c1c4487d805e21f20b1c35f01b6058a527c3370eed041e0838166949b09f40114a4b8bf217fc34a473b86ba1cea524c3550591291e3088194948315340804a3f8062085c0fc4a39802245b251bc61f12d128d614884c5098602d408b8119006a034a517c00d07c61eaa4c8c01113211df611b81a08d130b6c3be8689233928a62fd80310dde302a513c295052e0b741c94a1f85de0a5a50ec70f2175286e30b8604814302840f284090055285605980f29427197c3ad424384a2090a508c661007e0c1c8ed4a0f8d7e130a4c5c4c50a120b222a7c54f1f7e) (q (ReplayFast.packedGroup 6 0x17ac4d185f109de47ec1ef89bb032a1b1401686b3036e34dc6658001057a220488990ff078e068466c823517e50af60c1817702f612448db874a818f060c0bb817b09220124362802d0e9610a466c8d151a3a2fcc11d8b9680f3060c0bd81770922237402491f11486178c2f5856f008e0a4456b84850be218440ca86c5005a268c27791fb0d6614442fa848310220f141c3874b08961dec06382bd142e0e441bf89bb04b61b5c03c83290b1623340c68d22919b05d40bc89b1148a29cc05282cd0a5a48f21e2c18302ee05ec24888dd0c220124362802d0bd6268c2f884ef23f61acc56b834f17e62fec5fb8c0109fa0f12359c3f50307060c58d8d0e838b10a42a441838bea17c40bd85eb038a05e46878a65004a00c401786b315aa113c33f86510306103401183df005a12144ac88cd02fa470c23a89bb130613d41e8898109820bbc5468d0f001630ac387897c951b343c0e28429090a4a4c546870f154123360db8d0f038a10a456b88cd001a22cc9498867001e20545eb84131809233668781c508522b5c60a8be3001623324acc17b02f2343c0128023036e0f7c0bb89a30c4e02e414d84c7015632820e2c17b02ee07143a54819802a256411b87a905de206258ec4fd16bd2c6e0198a64962f0bbc6514b099256096a583c29b0af91d2e3a5803117492bde30c85f295eb2fdc2a88c0c93cf2b5c4f38d2915de353a4f3cad712ee279c2a68d3c95df15444bb4ae980d2328a573c23b19451d2e0bd81770e952b8e32791a695bf45249324adb801e04e49734ad9849e2b6a532ca6517492b5e2428c4a95ab00143624ac98736196c8d34aad85de2fa2549c6071549299635986c4948705dc0bd84910c22066446e8048947b17c42f591ca830705ec0c149f182f605e4203802493c7139426049c582f605d41a8838d06fe1214164885b86260a62129c5e302f605d42fa807f04a601f2090c2910c4d047e090811f10b526be21481ee890b1214337c17b02ee00c402b86c5043a19ba4becc931346308a410d0f500322082452c45f1349094e1298480890b27146658485008e05d40bc80d50522189c4be88a5135e320c0048c16935f25f44d78485008e05d40bc80d50522189c01688a51372000415a82ef046a440c41b49b997c600245eb48a5935e00b4242804705de33bc4528c08935f21ac4ccc0490d8925f64358049090a011c0bd817502ee17d42f5817901aa0a440cc91c300b9031630a919a8097012c0624485890a21ae1ce924e890b178c0ba81770bd612142b7856d005e489a242c9c502ea05e44f184851a2a32d44358175138a278c2428d15196a33740bc8bf712fa13dc06a82b524f2207c438927507be2e8a4bec17502f2035a242c9e30a8605d40bc848519b225f44cc8bea92fb0dfc1c68387138a0e448de89e319b205d40bc886a890b12144f18d22890b25f40ba8179090a21ae06a82b501ae13dc016817b02ea01f4435807e92fb2714665448593c605d402489c50a8605e4242897d1962266644f84f701ad25f62a1817b02ee25ec598841892f7220444490ff119f1eec43ed279232e20da3f9c00b0f7112164f18bf3138a2f9c0ba817901ae035427b82b50909117622e88368fdf00340c347af8c1a1a720fbc65f03ee093c95e474b80920172392c17702f2139405c441588b623c489684148ccf10f42c2464b8c3249b20f6c7af00dd06761f99106810706dc1ef82a0809301244dd8082831b13f46a5418b8bc617d4241817b02ea0e441bf8261069e299c4cc8063160d036630e86e88107020c024819d0c9605e40bd80230316036414b82ef031a07b461e8cd9196200543f78235005a2fca0f6c0831a960124325817902f6008c041819d0316036414b82ef004a0f7c0c682030cce00640f68c350fde08d40168bda83db13f45e681ec8ccf32a461992b10e4903662f885e302ea05e428780d681070364325819d01060ad4333802d17cd020e325817502f2035401680828ccf0e340ba837f02f20b2406b8d2309ee12160bd8179004607b60bd8179036e2e5415040d982f201240bd8667009207b40ce805f02f205d404180d709ee035415a85f9040605ec1488197036e00941ef8ccb0542152c66c4083833a178c2fa848306fe03e40f680491346020c2ff85f10722145c50584c5041a08a45024083833a080c04140c5846a339a041c0d902ea05e404180d70e9613dc65a8ca9198632c4478804b12f5020e0bd81750bc617d4240839106fe097404180d9069e299406284850fe608d411d8cc28fe705ec0bc81f1105e444c5ca8230890b0e441bf825d02ee05e468e8485183a30f44f889b9014a233a1a7c7f31a2a0d3c68e47f388b6118c69840c587220dfc12e85e30bea12040ba817702f233746738cd9186a305c22d804b13e226e451880a5018a2d7a3a5c17502f2035406b82b509ee152c673813b19b1152e932845da20249e206cc17b02ea178c2fa848107220dfc12e808317e630045f58bf717ce0d3c11b80d90a9507b6024817b02f207b44be829483db192c4d7845d03da0e341bf817902ea035c164454b9802152c5f5445d8bc617ac32b887d08b907b6975817b0c960e441bf825d0bc617d40ce84810fe613dc15a89af000a0124101867f08ea1d2c14881ed147a337468a8cb51a6208d42318b348e9705ec0bc866792fa) (ReplayFast.packedGroup 6 0x9260ec8aba812b00b40a7809507020c149484095805a092404a807c95d31314570c4c107ba2fb42db858d16460e22137c65504dd2b5e2db84a1071114f629e872895ab16f42e546b38c12154c96389c3063e14bc2ca85bd0d660e2250dc39b14350dae019836a958b0d540cc819705ba0faa55dc399080e1e9c555c5d3004d2aa612281ac8a7729fc29d863b24392a8622587a6951b0de41c2825a95030c4c102c297040a0a62532d27324fe0fcc511c5bd14c9160e26f8582846349f42318bb904611106060931d0b6e1104333860d027a203429b91310711081616d820514462b840104a7385224af24cac1ab132929c630f81b294cb0eec8fd84a109cd29160738a4494a345e40c34a458052008c257840c82d304540b48118909f13dc42783aa948710c45554a3d837a1fba2b9c5690ae6131251dc50b05b128d6776850b20ed274e12789d30e3515ce2fd8569007a15ca515d1b11ba90b6616c84c48923039c2fc849104e528662db841d0772128c2418a17898215541c84a0d898a15ce2b984c293ef0b1c54d49f5852e2efc01049f3807648bc29284f28a830d9c2a049f185160b741c049ef86161d6c4f6c3610531279e1bc838504c1272e4e183f5259527162db84869383117c00791689377138426149b9883e17ec1df485386aa0faa2f4cb1310a5171e0028d2e85d717f430086470c8609f417583808b770a2c31f8aba89b7148c1d184da8807100c88341678b76059a0b4c35902d115062e38164865f0cbc2f442ed8a820bb439449b19fd63fb436f8fee934708f411b8dce933f06d45348b810532266619583570701265e30e8722932b0d742f5449197020b1c155849101a9260626e838892fb17ec2ff927092cb116411b916692b3118c11e81ec91bb1854303899e91a7128c1c448cd8b82143a43dc5c101aa145240ec3f70711204623683888f8b00340048fe309ca39320b1c16302cd1d2e00691168e77139402347258ad648bc51a91948643187c1908bed0b6e0e2236ec0430045169e30b92230ffa142c1e785a70b6e17645f6855907111b662dd85c109891b1e00a81a5103a0332362c0e701ad07560e881d50701167e2cf833d02691ace25083ff87fe0eea357c5bd077612842e545d98982176426245f3873e17ca344c39b14a6078c3e2867f87fa009a337cf4f0e223cfa313c52f0a1d17d621886c71589011e02384c0868f457c1a345f185320a5433c832b0701011e02389f28bd7011c4b245e3808e1cea121c0470485172e02389ec89cf011c273458b808e29422b9c04713ed109e0238426884b011c2124525808e1a22249c04713e912460238a80889b011c2264485808e272a1b5c04706d511e602385ca8457011c115421f808e087a239c04709250886023822088e3011c51d4465808e234a216c04714551086023842087d7011c50643e5808e0faa010c04700410f3e0238464878b011c29243af808e11e2182c04706090e56023842c8723011c1f2438d808e0e521c4c04707110e060238380870f4b8414b437f8e1a3d9a1a8c3e306a200041d5912908350d461f18c4d078d0b6602385f907ba16dc5f684c10cea15ca129c3ef08724b2c1dd4183808e11c423983890b2e060a0c6c43d1019060e34a817b8d3a0a1c55d417791724444231823b17fe07c436e89948243004c3574049808e0fd428583d707b617e409091fb0ffa1b9c25084dd13dd011e0c1817702f61244023802f00aa0b64024417988b6106a0bac617230904862fc83cf0775029e3dc888915d2106a025c60d1551011e1c88d23075e2e4c2f185eb075e0e1c2b885f1090a0e4428b8047098a2b5c0c682ef009605d40bc89e704a6270453880a7018604845a04253870e0e442f185eb075e15c42f884850a2e011c26282ef0096279c57a867f006e094a053c37f075e178c2f583870ae2011c33f85f1090a0e4428b8ad7071a05ec0ba817702f227045388a1901862d04164829106a22cbc0538bd6875f0e1c3a58429075e302456b8391009623044448d371a460ec622d8416875f00b44e28998872305e40c1817b16790e1e0c1817702f612421a7c6170be50af630b926c8317005c27e92fe818f11645c34079887a194c34a404b8cde0e1c15e804705de01e4025818302ee05ec248874b08960e6456b84850be2178c0bc887b0cfe00b41c882910c4e26e459e8023004a145c0d483b1075e13048cd834f031606340634391830605dc0bd84910e9605e41c88725132e28f4012439180961b621c3c04b030605dc0bd84910e96112c01782d910f50af60c1817702f612443a584850be2178c2f581790ade2cf415e40798096060c1c6817b072205e401189f103cd012e0c1817702f6124446e80490d8a00b4604818302ee05ec24888dd00921b1401691f10bc617d41c8837f009626ec12d8079090e2b5c1c68175070e0e441bf8cb518a246f4661845f027208ec518404b830605dc0bd849111ba01240cd8611032a06dc3a58429000201e402581a1103e2c6469b8d6d0653117c20b407980f205ec0bb88dd0306124402491f10cfe18443a58399090a17c42f181790cae181430d82bd8a2e00941d784c080f3060c0bb817b0922237402491f10d8a00b43088ad70be217ac4d184ef23f61acc03c8d37057a302409c845b18b90af60c1817702f6124446e80490c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ee4444841b254a2d7a3c2cc7110ae19b447588490f0a004c22d88410fa600348b485430cda23ac4248785002631c442b845b10821f4c0068b5f09ee12ec2628846909319b44758c6f18fa21dc42087d3001a17f45b78be5109200c4476916d102631fc1178a9b17ae30540db81d1030e2acc14d81eb0cda23ac638885710821f4c0068c6d058631544478aef21c131fe3e9866d11d6210400685fd16de21243d48c7d10ee17e40a08c6d056a17dc4474c7d8cda23ac42087d3001a2f9401888ed18f708d465182ef05320ad44c84c7980262db4978926898eb021c02e4bcf801a000e00187a9226a43fc0c3829b179d31c60198be4962f004411a87e5103e43d415a8b17053131be0078011111e31b443b4bdfa2c220545ef4c6d858e3182635c5fb00761bcc5f74c69801a319e3d687b91106319643392f898c711141dc4c618bf2267a62fc535146531761cd921698b70b8c4cc4c598036035262bc2e500412aae1cc840515560ee2040c37d01011a9632786070d4929a60ea81b093b700bc4ed49a7846a269a4fec5fb13fa288e0fd838d052d17c622f823b22cd050653481410be104f630f8a23027931561878295057e0e02628c2990eb20a5c19b82db0701313e5d18381054e0b0414a4c4d802e0f8c9814c4b83ca0e02623c0df0e610f6e1f8850107b531163878f8288ef11dc1c44c418e1e408a040c289010130f611a8c3b920e4a1c463c00f118d30e600a80111b2930de864870d219930d66fe870d1c01112622483b8986704e47744c3190f247f2617c00912a130b67ce870f1f4530ae388906a9853308c81e4c278e6e40ba611c70f20891ae610486b8983b117c35c4c1b8e1e419a1acc35900f9301e387905697271c3c83049b58e1e3f82321c9b50c8527a64f48c071b6927a64f4823504763e824fdc555071116b637c85ac8b1b16f44fd43218b1a2c8c1904ad597260a5a09ec61f17a60fd409e8ad507b104f609e928083db00440f6408d859a02324c9c0111325295e5508a56937b004c4de42558c3a09525a0c2dd16812bd622f8af492b300644ac4c19850648d2511c3f5144527e618489f894bf187452f47c980221f2234ec6110d392eee2d98bba966f1c3c59b4a658c12299203cc60d00f1305e30d92be937f195c4df4a55894629522bac6150ae92f5617e8bd487d3002c1f4485385ba214a23ec47d25c52b5e2c78ad6866316441984c158c3232f2290c65b0a411a765aa844b045203dc17a85bb23a21a72137c24104dd2c2e5858bd68d3b291c308880d03de1f5434d869d0c9e16ea4c3c381043e07745234851852a02cc06a42d193de261a14ec00d0412204c41a8ab3031207cc0f882d104d20a741a28850982319845604c0d8e223a2a605c5bd0b7e1b6a604c5bd0b7e1b42603cc071bb527fe19a89fe940f14d406a8a06980f08dc6e0434780320d1a237c07f08fe11ba602ceb71f6213f47de4c01875e1312237c46f0711258e2df896297fb1d642dc875497f70d5c010435b850e1c22029c38d000a0d6c1b38053022528ce2c785b50711019e032806714652fde7708eed08b636725facb9f0ac20e224bfc8890f7621fc89a820912fd17962da85170bca15c2377c65b05b60a44377824304012fce42d85258a4a15f25f7c03b06222ebc4fa81fe909f1ee48aa8867109d2fb632e8567083d1f5e22f92ad14590ef6306843d0fae0ef41df83bb0946139a52bcb5508960bd411480f70802101452b801f00ba0cd405a8a0297d73ae45f4c70d1d6928561728a1497cf0e0410f8be383b6064a1f2c60f18b60f940884825904a4a6c7a8453986220812201c53908052f86016809301012186433881510c243fc5efd141157e1fba5eec23524ca00448c14bdb84fa0d740d3825c97af187c0d84bd1825247c257fc61707e618243218539033905de23180130ca6199c21e83df02ee2bfa4d7c3df135d2f2641788b717871cf43584bc181ce009235cc23b24fa4b248fe45818516079a26dc4950b02136a291c6b90f21126e2c085231146223424d4bbb86a61e0a5dcc2c7133d2ed6431888326012ece1c883ba975b197420f4ba988720e225cacb9525e52e9e0de8a508927107c24983dc933f267c14a425388d2094a0daca69036a2e044cc4ba58c121cea5d1c2ab061d2b163058ac4974304a405b4b9f898a130c5cec507173713841c44b998c222e561568b93958a0a5242fc05710be01625c7c0090f712e3641587529713128c257807e96ff15344564b7b802a1ee2318c3e3109e161a289c3db0a260f6203dc5c500f618c22e5c4ab0b952dde42783c896e700cc55e4b6b8a0603ac06d4b6981ce03525aec53109812d6e8a6843f0066108e2fd8422948305bc0b68a40892324f4073849110f62d348fd481188f62042511cbd314460f625acc335061d2d5e2ca838896a705c40b6801709fa1ea43ee80c896a30f8c340445d852e0a5417782b508b91ece09c87b284ab09544558361036926f623189bc8b3f017434e921b0b3d2d2e016929496930e0410f81dd03292d161cf80c496830b240e483809673435459bc71121dd2cd659a90690e22413a59ac70d0e1e414a597d03b0e1a40da596c70f21692cae7f0870f1fb523ce23188f2964f2f541c04b1b9fd22c4e3878ff095070afc5414af5968a28b255dc5ed23c10c164388b19231d) (ReplayFast.packedGroup 6 0x1abc1ec4ccb9e3214ac6658ccf93563cfa665c609073217cc39d919b13ba3d247178f4b1e5a08dc1048907105a44d488a8f4c8efb08dc3be9101120d32a665483c497930e6430691c08a5714ac6634879873e21e47a582f9075a3d2243cc23708b22f2439f87430d6221e420d4bc988b208dc4b28bc903e9331e7a7870d1e992e9e10188e991ba23a43524b0788620ec2531c20303f52746101914e90470a6c5d3452b8a563cd2128c25113b914ae4d589d10a560ad479e8f191e4e3cfc7a1800d10463cb44ee8a63160e2e9a411cf27073e0ad41d68f490ca218144118a638032005479c8a3b1d35208e0068ba705361174347d1191b450946189865f104609445058a6306ba1a3c0fd43ad841210c400683ac84a30c4c4ee865f15c219d4505825113de18ac1d749d19356331a292c9d10a49331e295872f1e7a31cc63b8f191e6a3cfc2f98f491e9a332c6638f2c9997003414e886516324be2664c019002a3cbc1e78e98998f00c429243ad92fe4bdc1d64bb193ba0c4c5488a0a8a573cf45d88f391e323c9c79a852b1e8606f40068019052a331614d911e8a5726ac78c8f3f0be63d24218885b052a14ac7964aad852a0a6414d8aac976326ac5d88f191e4e3cd479f8f43037a003414a8ae105362f7c74d452b853608242954bb193563cf478c8f271e6a3cfc0068c9f079e3d2474d801518cd2b4e5d88376930b035456980da8c9f1a74327898494fb07641fe88dc82d7237453e816a97332e64979450d87ea1432661c04517813306231823d068d32fe04d81e5004532f65e08cbb24d514365e0926b0a1a32ee14482dd03cd14368fa893d16d214340394bfb839a2a9c5fd81ac8143140c6468c4f01ce028265cc03717e532de96d838095c3142c57087fc996b19c49854cb3852a0a5c1aa82c905ba0b7c0144cb180520bb43244caf875e2e7a656c38910220fe49714ba987c6290a202c40517511cb67c98f2513e63f3225cc4b924ea12dc25d872d074d12e6434886d224e220c1d384b90831071e0e3802496af12845ab41d38702074c1644bb38136074401140e181c22ecc854845b21092ece231845f20dd055e0ab807e93c7053c03e49c78032457c8a049bb894a1b4a3d7cda308b63cf23b9c16301ad194e72380091ec1175e63086048abb08644e344af9ec23a7c3fe8f5c88ef1dcc2eb89ba88d7194c3d7417b82f6292a20fc659083e11ac23b4427895a199a211c9e309ca0e441dc4371806613845d984e506e2157442f84af094e108c1dd437189ba1384262842706e20e442fd83ba976715a42b984c517660dc22d2c3b9077e128c2d24bf589ca0fd41dc4b5d8a6e2d72277c5db0bba13ba2aac55513751e8626e87a087e30fc44e183b90bf22c8a1eac4e1173a30045fa85d907a92e6e26e83f1077126062ca89808abb13742ae49b99c4604e471544038806190a234c4a9081906be12781ae887714bc5cd44218a02141c21d8469084217ec4dc44698a0211a45ce855d098526e62838501087626e41f783ba9373141c280843b173a15744dc442184a6157420f41ef87de07ba1f5c20523ce0bf418383eb08410b3e280850b0a0e0fd4584838918c6027427282cf167932ae22281ee961313842244add89c2495a52fd20715ba0a2c5eb46fb84122f721a1c46d152211f414c82971416297c16d8381182e0d0c96d861288fb11b430d86570e9e0c4c0a286db095a1bec23e8b0899530fbc8fd4ca785ce49ba5f6c3ef25060ee42fc84a125011b7e95d896325311b0e86590d10dbe4312321c61707e6182432140bd8d8602f25d4c4010711234e21d84e117da234c1dd443b88762ea2652c58b0eb1328617b8629106720cc4c64c9f8c2e17ca079c63b243a03ca64ec6070c2e1bf49384c9b8b6a16f420f4c9982723b2264ac9bb0711324e22184010b0932461ef8b54991f13842ab84c2991b0e241d785090989322e346885b190f0cdc5394c6591123192190c61f09820c842624c8589fa227a467d161119d109601e85690849320e3888f0e93cb1c3c4f249fb8e1e386a4eac63f13a915762ae89fa8ebb1d7482948bd917a3952563c70f21cd218e3878e9281f317ac07c483d8e1e40a20e5c1c903960e023b1c2bf0ec5132e76f84cb1db50eb61d6924310c60a6c563452ba29e490c40984c71632499c26141718a5605c424e883c8b371a1c2cd4a89a3f62a241dd46c7827208d43634c038bf64b82548c5fb06160a6414b836125c1208e51d850b2446277441185d8942f2e4c82645a58bf62a4424085a5142e130a2d2c5a50a6e0e223c6c5fb0bf21b4c60185c30f192f8e1088be2990325cc95289769897479c6254a238bf60bf45114c7f848231f617e838098e308248a3818898df17e41fc83d9094e009a5efc015223d2ef6429869a95670a5c14c8a0b05b62aa61bc82b2953715742aa8981098121861c08c550ee229ca083c5fb0eea1d4a039c0e7178200a4144807303ce0dec1718107016d18c60de800d17be2184439863094bb0a643ac87570cae2c7a522c379070a0c0462887570cae20aa3bac775066e0c3a41cc1d115510f7641c83dc8fd717ec2fc838114be091c0d889f114b90f763f583dc91db0aac60748eb8026118c5de88e6911f13dc2a1889e8f0b1c3c3c24877827213f406648498b062912423c21503f5210638687848fa7)) (q (ReplayFast.packedGroup 6 0x195c42b490d921a3b9a589c0110f7222248b68b13073218245cd88a519a618241cc801122da20d4062908b0fce3fba589cb1300221ee44448ceb19a63fb445d8fd6962700448b6883520e21f9c6698fe68eb32c4c008916d106a207c2d58759157f06f455f4b13869e16ac6758b1299e71c3c70c4abf957e068a5cdc0c520e6264c5c682b5173533c612181fa94c7298c88e434f87360d3a677c70f2161215e3878857143642aa676c1bd179d2e6e42d8fe6827704ec8cb88ea8f97004411a87ca91df00f498b487580661b92410d16d103e1bce11b86f3194512760398b9b07be0ad441043ed846a00642318cdd10e21f341e583c700de01c427c849d07da21d44778bbb0d62233c45f4ceb802231ea674c40b01de1cc2673c23519ba118c671c7cd118d33861ef820324964c4a25ac0091c8102f626384b50179337e185829899bb20d440f823721f2465c87a4cdb8ace462a5e6c1bd00322f321dac60d0ace2a440838a8f0f3a20ac29783b490470ad44114abf957e447a21cc4390b2a10f466d49638cba159c63c896299b7159c547843b19b316fc5db4cd7801a49025c6c835103e21f24b1c77513de2e323acc87d202d141628280eb0ee51d4e3a989630eb133567eb8dd1206240cc668c1bd0df5333e30a9094969b2d340154ccb9b863fac664c011000706f40014cc78e1e425a657c1bd134f00444d34c9b801a254264ac01124d131e62b384c5098614bc32e843d1936234a5f6c2090ffd0ed61da84e1083d2f363d4911f21fe2ed614d8bcd0f6d2a9622c84bb96be12ec8b449ab935628a479f4a2f9e5e186c798499b80924a0c1fa84dd0a76071c4a791e7133528a62d18cc689ab13542d18a2e93a70cdc15945a3952e168c300826c8d1f45848a045a38b463c6426a8a970c0217e479e89d31e863cb45148f351e4e1cec30e8f4b0d1e11640098e2f00121f4a514c601037a1a3c22d8a29046a150c951834693a7168c78c84d5152e180479e800d1e86274c793861d1e96116451e80130d1d274e0068601003228f422d868e8b473ce454b861f1e4e2a5c2d18f350bf24a0c4e184dd088a32ba2d1ca9709aa3c6430d8f2d1e963d0c0de8aed1b461174418829b0b46205a43ccbed07890086010820089ab331c66984d48cdf322c2be44d5999e3cf454b84d50bf21cec30a86170c323c6479c8f271e9638bc0048c9489ab3cf454b89d30cde3c6479a861909aa3c9c79688791e9d135630b84d493a7333c79e8a97176a2a9430a86170c323c6c7988f2f1e56368466489d2954b31e430a8aa51e96003430c8f27192b116400c87d298f3185430b86191e223c4c78a8f171b3e00644e9c8cf145221cc4e94bb5a2e62a5a555c4c1176a130a552c6171e712a1649585130b7a17b4243478d950a1e3254bc277198d14ae39492b505ce0a5213bcaab0a5609dc5528a97199d2a662148a9898ef1394260918b176b13dc2a191329557331c4d582770a562ed463b8f3f17922ee478c8f2d1e923a6c7a68209002e1f1c71791d709ca462c5d184c10abe0754555851698ef3ce45dac52b04ee2ee479f8ae7933e0c841ed85c107ea18ec167802894c309149454277935609da511c203247127565da814293a74a9487e48d588b21f4a465c45910c343f43f5d2a5083509de79f8277198d17363f5865b0b9a1c6c12782e113aa0f7436947eb8cb6274a3d7c2c3057e093c2e68a230fd519ee04e867a8c570aac0998cac84ef09dc2958f191e6a3cf43158f49075a2a5c796462b97723a6c79a800d1e860e7c79e862b1e72005c51e91190f5d18ae79a88610ca20e7c0a086050c562ee474d8da3001e3cf40fb8f2d0ca2475c0068f4b10562b9c46a89c090c319440a082bf23ae232c53088609703155c9544685801e319a0fbc65117e60c4c2be885b23ae2e040fb81b104830e340fd41f7848207dc3b883808c570afc8eb83210a0e19d4115844d0c56091c62a838105221dc452e8685075d18ae1908507089a0afc8eb822b17ae18ac1e283af0b1629144f8869a98e731bc1c4427784ee331a14ec4a7090d09de79f8ccb0e5e3c642958f3d0be631cc63b8f351e923d3479c829d001a10c4796827718f2368a54bc9dd0cbe1dd45f9831310b6475c5b18a9703ee2ff464a4ccb8a563cfc2f98274997b277432f877517e6216c8eb8b63152e07dc64ac9fd0b992d8e32f87750afa29cc42d4a3d87c60f1c609886d098e220c93d84c2941328241594a2f9e8a1c347a04a2988b622ce4bd841a89170824245482d888a0eea3a5d2a511e11bce1778b628a4300c42908a290de60e022d1d1351479135679d870d1e6d122e0de8237227e20bc41690ff226a122c5c144d1896e4552247c459145d0a76218829d10ca2c643a588b31116106426884d5091e168c8c34bab89ee43f257fca5d09892a5e3ba8a968a4b149442d452b9e4e14ac66346778cee2bfa5cdc00716d224f40398531119901ce65e8072946710a43d345c197ea13943578bd317da19d42838a33192901ce5b4893d0b8201ca57fc4e5231613042f285090ae2164c8f5467797ea13948c586e70982141c2b843b7a4da0fcc30486770dfa2e6c1ea83b6809f2eac0278aff25412a961cc860d1549012e1cc804a8a5714ac78c8ccb1e862f241cc8f4919a23cb4669c03117e533460de820917ba1a3a357cbd307ea) (q (ReplayFast.packedGroup 6 0x40e427284650e76462c26089b51522150c2af8405077210a420e851f037a160c50585170c4b1d3c2f687bc8b071064440897b21fe20c47f7451f89ca2e048c5855f080a0ee421485431fd625ec20c450d802239947218e51137206f411a8b8d17ba2c4c3e682030ca21834225806b010e167a25bc39f0336001c7368b8100e6160c64684012071127607a8b33093a12dc5d29038896f390c7288e611c4608d43048aa1168a399c734845f187512760508e5108c31e9c20383751612111464641a58afa197c51d84491306322a0b6c16d002215f442d83130cbe1ea487f82b5053621340d2416d82da00440018460892b44f48d48a2c88c300448b68b8d202d058e3fe850b01ce11242af8162864b0c944c144498a161b12192c67505b2141c656416d827e05b45d28609168a0c9420bc65f0cdd0c96359832482db04fc4358cd300221ee40b68325193e0c7c22883ed203e31947f143ed80221f2a1e5cc03052d0c96008916d171a3fca0f8c3890cfe2a7c04e81e5004a2e8c659822d015e017207ecca301fa45a20e2cb810b063234204809d178102865c080a082db334c0b640a181ce1f6405086c482db00441cf87ad222205b42d38c9f063e114480087e7121905b631180111fce08d43d6916d22222e6c4838956827f04fc0b68dfe82e311646648cdc82db33cc09fccd310d6071409f817100120004851900d046a01842a385451d0a05b440f883503e22a520b6c45b10e21f3458c88f10d22231c03883b109ee125428f813702da13fc3628c4283e306040f84171827e07140b3817100123a1483f83f523ea186c60b83d917a611ec375838909ce11220b8c86b038a04fc0b3819b064a0fb40b8907b20121acc53190c119a2431a0b8c171000208f422f83cb118e468c8ad881b105e22044188b83082e0604214927d0f4e40121f6c399000e0fb4286907e87973b6c75f86b314c63bbc2458ef0864b002400086531cc61acc5318e7d037a1df20b8d06d213e3fdc3598a632136122c84e4167801a414209fccd3038a04fc0b3854d00c232144358c2300120c940b8836480c3116c11a806082e3116c1cc83c10336001c0b882b507da01cc1ef8691172221cc11a91610f6e405a192c45b116639320b3ccd302cd0ade46391ab0e7105c61cc8007127a2da437588cc82cf21ac0e2813f18460c940049001046a059c32b85af1cf20f2c082c2350012000469c8eed215a04e436382b7037a2e0c15a8347103e0a6423088710f9a1f8c3fc82ef079201ac06480ff020a15fc0b843cb8cae16bc1e54167801213dc27e8e791dda1e1432b800101ea1b1449e80e7215a04dc575835f02ce2e0c3ad881f05de0a443fc890e87db1e9c2038cc287970e641e0819b093a001a192c1c5027e21ac1e082650336097c8008325165a00042318cc107960604436911124f90c9643590b70e5e118c11a800d00022e3428c83ed10e2188c07d83c70c4a12dc58683251609308e6698c2280c3018420d8181110243fc54a4c23801a2fb422d854d11663f8a5f6c00d18452ed63aa85910ef52c4e7328cd11ccd1cde0068736936b41bc7f38cd120e10aee3d39034827f334c0e2813f16262ed415d89b517da32fc30d83f507b211445c68cc99632269265fd08f19a242225f6c9b5001a33543098982936b2e9c5e4861b198d0aee35081c5001200340cd89b51fe639348cc82ba976b195c2d78ba7801a306a589ccd310d60034004813f1626066c5d38bb5215a33448594bb59fce3f64722861b05770fd48fa850d05762f4a5d3c00d10d62e9c5e4861b20ed2e9e43590469627195c30a85af205a394c3c291f50aa60ff415dc6eb0a2504fe55f813f0e1e43aa0ddd05b0d66422a0dcc34f154240d209fc54d0002229411e845f0f92220409c813f22b643fc45b806f106244f4356849f037606e404882bb0f9d2afe43589ca94c70fd45aa49cb8e1e42e24bcc34f154240b22d5cfe70d663f620e2c5ab038a37fa472c073000d1f2e11a91690f9603f46514857837a204c40f8bb5030d07160e285ab10ad15d632b85ae88670be4219836f0f0e2aec5a3852b0ae9215e00c87a922da43fc42b8b8d2019237e0db8ba68b5716ac67948bb9be2016c6e245ab90d607143f2881f003216ac42bc65f0626216c14b82b5053643d4426c22f14c516ae3f28b8d0f8622242d589788eb312dc5ec45ab88b626920e2c1c51bfe21ac0e285ab0eb2334c008916d199220d485f87e720091d666698759109a215a3bece7f0efa3a0233fc31f0aa619fc2de829c909b00448b68b8d00221ee430b8623200e22ec80489830752213245dc0110f52456c11e845f11ca01bc0db80870cfd215e84e8bed1fed1d6683c8bed1fd116ae0e287590b5633ac66490048eb319443038a1b0b561d623c2c0e70fb232fc627475999d63fa20e2ccf30eb2071442b8cd310d6237c3c2854d00221ee44448419083610a422889ca8f0b21ac46f80110f722224452916d106a207c55f878511761f9c7ee4785a1b21e144c148df802245b441a881f11be1f9c55f8ff891bf00447fd88df214d215e669801122da20d440f8abf19961f9c84141c5802221ac5898857038a334c67a41c5838a4aaa67ac0110f7222248b6883519ea22ec3f389b499eb00448b68b8d203d215e4358cd30c4600448b68835103e25e43f386f3215e) (ReplayFast.packedGroup 6 0xe6430480c5095618245c68b19060a06ec5198328830308d491782b5001200340cd84ab232a48bc16d8e59005e1e1409489f90591042e4358073135648bc15a800900021cbc20e810b0c120e6406289f303023922085c45f047a44f40858bc7103e206c1a985b30f9a2c6445c806f06521ab424c82790f06024419188f883031e9c9638c53088a159427340a990d601cc4d58413069205b491782b513e60034000819b0ca20d3c30383a9046a02a45e485af119e097c1328b8d24ee222418281810372117c1948a87085218cc1dd40a9a45e27cc0548235069e199415a800d00021cbc93c8b8d03e2206c3e6904d05f640ba0f8c235001a000493c8b8d10361f3488888b90e1e41840f89036875321ac03989ab069227cc1d4900c883b0c5491789f3001200342308e4082db48bc15a89f3001200340008433083a05b411a849d09570824274449da3de41020b6c00d0e5e3f642d5816d073218240628ffc886747bc81f441d93e6107411a86510cca48bc15a83150e5e25e487a881f10361f3488888b903e210cc2d78e5308c3314c3c289db0aca4952219caa1208510767fc8aa11fb110566798dfe8827104c435807313560d246ff8cf3082701cc43589ab245e0ad44c8834913e6403443589ab245e0ad44c883a993e620f20c4c45f047a44f440f881710362c6489a88b9259a0622054c34f015210ca1a4d2ed0ad6465491783150e4a297416d82b30ee21dd2054c0a902d50bee88888b903e3118c473927d17fe01bc3588349040e454c34f82fa82db0064231823d227a207c40d87cd222222e480087e717fe01bc5e386b122a61f445dd413f856a264a050c4591349020e8d588c680e707c4041813f00e605b4050800d075221ac6fb80190782066c6ef84e523161cec63b8e150c1a2a442af84c1253e145c505841d0c490ea6050800d010604fc0b68ba51bbd0286435813f010607c40b680a100320ea2050cba51bbe028400c839f11aa319c70a82f91c2105b60418461010607c400c83a910d604fc04181f100e6028400c839f22da2354409816d082a18243d38407258e2d1429d8d851c260a7c20981b7154200ac70680450d922fcc6e544159afe376c6ee82f9053e37643648cd31b8105b609f81f10032319c46a80830939028600c839f19a61052039c13f02da03d45998b8103e201cc07a8b33014105b6041816d08c300246c4416d810607c400c83a903e20064041813f02da12ac006800908c235fa255c8d5095612dc32b85af1bbd12de2308dda8957319c24ece11073e0be470a416d90d6020c6c0800903e2006409f839f02da10568b6881f1b8a22ec37982f91be507c60f88009001a020c09f8deb1b120b3e28f8dde83e30b3c09f808301ea07c420a8163093910560418dea87ab005400141f181ea04fc5998b81010621ac0cd80a11bd60c941fe831f0aa6327c30b85070a022ec40f842cf827e020c16783d510d6066c6f5804907ea266c2fc82d90cea0f6428381c71612204414e43d590d618245a28417038a18245a28de708c210546e142cf810604fc07a886b059e37442558dd7000600541ea8d908957066c64f86170b4e37646c88bb1002a016c6e042cf810604fc16780f51bd60f5424ecd9d002a0ea60018e08859f0b3c041813f10d6127466983a8893b0eb46f58c9f1c21105640c8d928753370c64f86170b4e37241d48b7b1b1d0b3e041813f10d6378416786b3009237bc61c8002859f21ac041813f073e09b407a82cf1bde000c61c83d58ffa142c2ab855f0982141427a42cf993e169c61c88ba838b185c30483f31952137402783d509564aaa041ccd3010505b642d82b50afa0a6c189865f0f52447487f82030d9a43d2082c4e52316223c260408382da04fc1678b8101060034082866f1fc613948c584c10a86157c27b8415080a4aba082c083001a04fc5c080f5166621ac0e280732002411c27284c109ee04120e2cba5208d020e09f8653010501ce1cf819b0d8a01cc47285090809020e09f886b038a00442c1407387820e7c0cd86c5000e2da442484f700e60ad404141c5838a400424e80110f5a4444286449d873e0be425b42cf82da04fc43582cf001a002424e867f0cde393233fc0111ca6391473882351706207c40d887122221f9c7398c9316aa0f7c5ae867f07911276004800d093a19bc72087a706ea10a4222912f0cff13dc600466f80c22e342a188711136131224ece531c8a18242308b451c4a339c73a42cf827e05b4008849d059e00444358583800642b2167c16d027e0b3c2c1865388b600443e9458380220e7c43587ad222212dc17c90010a1b1f9c85944b7802245b45c68ebd10763ff2167c13f02da0044167849d88b61f4a167c0f510d604fc59980110f5243fc8009279056a0a545ba8a0882db334c0b6849d10d604fc25b82cf0a1a147e27288788a1b2e0419280f502c612dc0068011033627a4286851f1706207c40d87cd163244442c181f50fae418a2c1cebb1fbe117c463451f9fba4154767845f19c62e32286c00d208d0b3e0cd850d0092266c33a82d901e60b3c4a7450d8012003472f44b783361acc2d38c9f07fa0c7c2a9861708a2140428384b717022e8c65983250712329c33f89eb1522312a25bc009001a39047108c3d1cb112760b68009001a04fc07a886b0336127425b850d1702)))) (q (q (ReplayFast.packedGroup 6 0x32c0dc8097179a03bc006877881df032c0dc809700c203bc5e680090032397c1b7c093223200b407387310fb2008c1ef8c4f05062d9402c8451153103be00c886b001a05b41b74097812a025c0069058812f006404a806110d6025c767816d135646549178315177e0a6c15a8a512232024c0db87612626008c1918c53167603bc1ca4097812a301c435806102da26ac00c83c1006a46549178315177e053c14d82b5058a33949138a510aca0cd40db838116de025c0b593130b8e2e24240436f93564654411922e8373032c00c886b03720dbc765800d07c6215c43888650eb20f221b7c1bd00320254030886b179a00340048e532232024c07387310fb2008c1ef8c4f16ca114452a83c7127a21cc15a868e8373006404a806110d640fc772800d01262f3c0dc81b724be39c21b6c09510d622a21a3c0350dc90c162fc9282819706ec66340bd801a00247294095817a27cc05e8349012902b611b8459068d025603080bd006a1b9403080bd015a0254030830501790256004800d00023954204922f012a0db415a8e21036e450427e881f05421f8c1ef8c4701950c8e01a812911a102b603080bd060a018405e8323017a01840568305a32a00d4629812919d2024c2ad856513f247c402b8389071a0dba056c0ad00c202f404a919505362dbc5768305072e3b6a056c061017a02548ca829b015a2dbc5768305072e3b22204caed1ca102b603080bd232a0a6c20484cd16de0c140db87ef0156204c1ef87db015a1cc2204c061017a02548ca829b16de2bb41828e23072f06dc5ef4095a45e465416d8035029e0b1404a8b6f01260c145ed807c86df12a4989436d96de0c16049922f232a0b6c18a803506090c8e00c922f056a465416d829b062a00d452881b716de024c182d3130ec2102c204814f19ca171c1cb922682d748bc8ca82db058a025205ec16b00c202f48bd917502cd0bee8ba806082d701848ba816a85d7006422c8cdd10e22c64430416b82d606061cf911900c105ae0308cb9017a414405e8181003205ac80682bb80b6432a0b5c01922da207c0b5801922da403466e90d082d7079414d8295056a45040db816a83cb1ee4433911d11be447a0c0c18103772bb40304181817a01848bd907e82e301545ac8716817b060403080bd22ea0bac0dd800d10d626ac0308bed02e22e4c43589ab02e215341e08ba303d212cc311805f03ca33a488c8093057614543bc84fd129623f42f4894d0df21bdc1168d050b1e113a15dc657057613f476a42bb8c02188c33286f10576302462e42eb80c22bb48ba8736857723f458a894c8377002400684b310d626ac03081bb15da0aec0b882eb0cae16bc45e42eba2ea396a15dd1751ca106ee8ba8e52817b060443589ab00c206ec05e82eb05760c1432b85af0646006400a896705f50c8e32b85af08390c161828019002a07943c78a650ef10c168b6805b0a92207c21486f308c10aee4358061135606040dd80bd05d619441a782bb086616bc00c801505f7079476442bb90d601844d58181037602f417582fb00320aec0f2806085f7181c1a7854d014645b43d691690a92207c3fa84290de6290484a845703ca0bec1dd8f0907be1a0217dcd091da21a0427e870f09b61caa175c3230cae16bc17582fb002a079476542eb8646195c2d78ba30de20be4182801903ca3b2c3408b1d07be11441b7836d05d50c8e1918305003245b466e8b2c860b079418240bd90d626ac03080bd02da119c209849900b61c3c33689832119104e0b6834f082610ce2a6916d22d2152441a8451085210ca233c86b1356018405e816d08ce123424cc01503ca2bb40b684b31dba132c4aa448da2da016c40f86f315da422a0b6c54d02d9119e1a78467082707942094467a2da207c38786f3212502f6233801917e22f3c8b6805b10ce06dc66e8b2d19de1eb43fa88e911ba080c1ef911d22aa0eac14d8a1f0179119e233832303ca123400a89671db1123602d8cee86470c8c00a81e50efd119e1a7907683cb039c3ec8c4f03ca025c01144618f4e416a219c36f14461a9220ec05b1125104e00a878e85770d3c3c7801510320aec667804b207106ee0dd8061075345d460d42bba2da152440f84290de60aea17dc05b05f60c8e8b6805b103e1bcc85743058ca20d3c8168ed90b5e206483942fb8cae16bc82041bb90d626ac0c080610376153417d816d803205b42a483a309a10bee2a682fb099a44ac214802d01264464443885f00ae16644a342fb95da1e5a0f8d241113215220ddc1bb003245b466e8bcf036e018443581b917e2219c00c805f1842307c98983df0f56455494983ab0b52123423384f9099222420ddc06115da21ac3c041b9899a1fcc8b6926910ce204c2148bd919c234120c0c061197220f20b6c01917e245a444a8867097a0f0c5ec410b89fa2db2054c8d51b9501ce6338dc880c3104c006886b00e626ac1a4806123de1c72030c86b00e626ac8ca922f056a0a6c1a48413001200340008061037a068c40b91351892080c8f7922f056a068c40f8b19015222f462991b9169d02a68ca922f05b6394c0178ba302522f444fc809b0701018643580731356104c006816d0152042c8f78009001a395c01791f518a640c42a18060821727cc8f78fdc815321ac03989ab082605b491782b5001a02a408582350302) (ReplayFast.packedGroup 6 0x48c204bc6b3012d032e2a889c0812f059c06580ad012e103c0b584d51b7a0e7c17c840f0b4e05a45f5800f18ce05147e6416b82da36cc0b5816d8cb631ac50d416b873e0be420785a702d33aac3428f9282cf032c0568097081e169c7c58ead1f4e36d432d8a1b18d613540a2caef05de0a5c14c80310ddd045e18884f3246602d492a8112819702b404b840f0b4e185c1cf811709aa032c6df8eb91f4e3e644608a9318ca3f32065c551025e36f42a880cb145a22244608be881970e7c7ca8eb31526003c065412f9f423ab44e08db4822f36f407a840f0b4e185c1cf81171d723e9c7cc800f1526319c3964117881e169c30b8fa5073e2fa40078f971526319c7e540cb98ce3f1a04bc40f0b4e185c190899f09ee0ad41ee812f0196045c04b84d51b5e25cc75340978c2e267c1ee812f012e050e1bf8f6a812f185c4cf82c30642141c1fd85a700762fbc04b881d02cd04be30b899f07f6069c1904117881e045c26a812f0c2e0e7c6e68a9304e904be30b899f056a0c8427b840f0b4e0e7c4b983fd125611441138b210986131c0a18ec7025e3b5c5498f070862445c894832882872e1c43f91271daa445c7828a931d89045e30b899f05860c84069850707f6103c08b814307120fdc0b38bef1b99050e2ac80771b99045e0a28617133e0b0c15f83210a0e0fec20785a7001e045c4958487094a050c0a481b703a6331460741458642141c20785a7028a045c0b3c92b090e12944be414582fe31ac76241178642141c1fd8116815b02b47e280ad1eae103c05692eb09aa103c2d3839f02d20be40a283ad0d66059a0b4c40f0b4e2fac0b4895b1b79059e7568fa7027e36d20a2c1671d61045e20785a702e102b6207861f17720c844cf84f7056a02b426a8117028a3a844b98daa828b187c5dc832109ee267c15a81f107ba05142288639045e05b419083cd08a2141c20780cb090e089c59084c3098e32740b541458c3e267c16182bf07ba0c84283850107b249fc1fb83890dce06e40dd852b028906ee30f81e9073e075c0dd41f19b6225cc75441bb83763db20ebc1d70c7e1bfc2e841d784561a6a0ddc2f70aa2187c0f4840f0cc6286c9048635036208bc4f3826104f618a418b88350bea2c647be8a2d1b59045e20780ad09aa187c4cf82b50642140427b8bb9073e045c0dd82fb03ae11441e68811170e25fc584833d03e1075e056840f09aa06ec30f8bb9064213dc4cf82b5022e0bec1cf83d907ea075c0f884d3067b210457142fb9e0225cc70541f18c3e075c2698e03027e3bea0ebcdd7027e3b3a0ddc40f022e0c8428381e9037624ac2438227153e129c252861f133e0b0c15f8bb915ce0604115869b0eee0cf402e41bb822e06ec30f899f05860afc19085070a0207a420783f507f206041c4822b0dce06e434d41bb8b762c2a0dcc5910b16130a08bc61f133e0f741908501022e069e2958145079a05b436092b882db0f3430f8bd702da18dc35a817e82db25f436941458c3e0f640a286350c7e05fc35b81b0828b187c21a8145034e17ec32241178642141c207831f079a045c243412f9e1625cc70b40ad815a3dec18f861f133e0b0c15f832101a6141c280840f079a04bc08bcc9d04e902b630f8bb902da045c57383210c3e14045dc81e9081e06e4056881083730c8430f899f0a0e089c2438a9f094a0b0c30f818103720a5c527869b0bd60e345eb41178c3e0f6430f899f05860afc19080d30a0e14045dc83f90712156495484c30b32045c17f847314d209fc3b141b9857e0bfc23987770d360a0c13d81b08303184c331817e82db187c19085070a022ee40b683d902e30fdc056838882db187c4cf82c3057e0c8406985070a022ee420783cd025e4ad40b6412f890e0e24946855908e60e04097811682db11442528149036e074c17f8c0f05360cd40c381171026150c545416b9eda23dc7c041699fa204fc6dd41679f9a04fc6dc40cb8c3e032a0a1c729256a075c538413f85ee2bba07dca7d04e9032e939927f0a0e121c252804e815b00bc2ed8097825a15640b4409580063dda042c13f10b5000e001818100c200b404a86e5010a059a04ac095010a0f5486240038302025c042809500c221ac0018ee31dde00b405686e51d9902b66218c3f003200341f1885710e221942c383c702862f6422b8453085e147427f4003812e00640428061019602b407d816b000600248ba836f1ca905ae05680fb003233b207dc0610032021404a90c102d645d4825800d005a32e4802809306de05c41019240815b0064042845902da06f40dc82370b6202b407d881f0f361b844388b19078e4c0420d83e70af616846a484fe837305b42478061197202148ba8fda82db021404a80611972401400c91752096003441040cb810a0254435909b00c2025c00c917519da40f204bc181010a06ec83f408580c232e417d8097002a02145d38002810b0254042800d180d02160b684fd06da005404a806110d6032c4d58035245e0ad48b687a916be207c3ee845121ea033411781370109032e27e801501962dec395868116be2d4c7ee8d011112115c229805b0936173a0b6c36d002a02fc04a806110d606e40b689ab232a0c545df829b0126447c88e81b704062f443b041b9801a2bb4818416d802a07c44db40ef87362b8a04bc2fb012d032e006816c812f)) (q (ReplayFast.packedGroup 6 0x1c342a88a2d21d50fa605f819b086605b432a817482d705b42ff8ae1086605aa1cac6130cc61812097c50b01ae296c22485ee815b060404b804f0c362b840978395015a0ede38690e3195e40aa056c40f08ae28a400880ad056a0a5414c829b05de447c57781bd21c504be30d8ae1081e43bc78690df195e40a422b80ad14520ad48b58aee815b186c22b8a2912e613dc574404f881e02b4027812e83033e1c0b3c70d1f11013e0b383b7009d05d600883e9030205d21f4d06718ce439a1cac70d1e1d04be056840f012e0e540978553063e141c1fb8486823f43bc81490eb046a117c459811f0e861eec41b4395872a0676835870d20cd05d638690e8815b025c056817503390e560088c66838b3a943868ea8833b02b47b6839b05f200446338f8082eb025c0ba839b05f2004482f805b0f263f8a0bac0970022319c1cd82f9025d05c67f0870d1fc905a6815870d2051051611e87b9023d013e027816707f605d42528170815b059c0ce80ad0dee0e52056c1670dee02b208fc45f111222fc5e18a2c812f047c30f899f057e0b0c5708145012e4b6c0e581b10bc628dc0e28762812f05140b4811f0642141c280861f133e025c328817f0472074463783af071206e41684239857e0b0c1c68c870701071630f899f05860c84283850117462e040ea8c72812f05141cd811f0c3e071420789ab02d20c842838ae1197a025c11c83e9079e2b9c6ef8dcd075a36ba1f4cd9d1d4e3c2476282091839025e08f81450c3e0e6c0e2840f13562b8404b8e09079e3bfa0a2c11f0c3e267c161814507d203dc17a82a903950ff614181b087d3047c30f8ae1081e4bac1f48a28848f1c3474b4145823e187c5708321133e05a497582c3057e051412383250a0203cc1198bb304c10c9615692f324c20cb418b424790aa2f541c041818e1a41ac4588e96828b103c08f861f15c2051451483c5023e187c1e78330828b047c0b4840f012e05148f7818082d3047c30f899f057e0b0c04b839b02d2195c8cd842f07e6184c1fe8247070a0c041f385570649091e30f899f057e0b0c190850107020acc32086f5048e0a5c2368811036206e43738bbc87fb187c1cd919b133e0afc16183210a022e8c5c08381102219021f9d259196d05a608f861f081e0e6c0b486e925d628a408f861f15c20fa619883cf078b3c3c3868f0c866338743868e1882d3047c30f899f057e0b0c1e2811f081e187c9758a2902d22b841988ae71da90cc608f861f15c20f3c5738dde82d30e6c08f861f133e05a497582bf05860cc41e2d25907020aa442e92608663103c08f861f15c228a411c8331079e3b141fe8ea6866337341fe8dae853f0e041238a688473187c5708e11079e3c120e0c2bf058649642398b26837f319c097d0e90e1a439a08fc11f025e01247d2412f837e04bc0e084531d6e194414f41bf8382114c13a812f037e3ada097c4530cbe0c4c42d8a0b06ba07ec4f785430afa07045398337023e2d8c1bb86930d1a2fd409741c188a6186c08f81c117923e920e0ceb71b7a114c30d839b2336048c5488a0b05de07140078f971e4e320415a829505363f2c364840b0c223d5a091c1231761047e08f8453038217fc1288b330472455c28587fd058a17fc1288b3301ae296c2ab855f071213042638543074217bc62780b30afa0a5c1778331078a1c042268a4a878b44ac2188f931b7217c47e34239838217fc08f8453078a08e475b829f84a206fe0df8f2684a315ac9768315245e2c7c3ad42398afa216c189829b141627bc1ae854303f60ddc1018dbd1d6e003c4e0911d1ea907061cd8453038a2b8408f8f271d6e0fcc09181bf9b7a3e5c4ad8fce82470e6c0e2825110b5047e235839b08a6186c0e2846715c2195c5748343024627bc7938a0b05de0c4c23b8475199a36f475b8fd31eae38fc7cb800f027223844bb88c1115e0a7c65182d31026151c433842b223e06fc11c83e90382047a23bc61b07e72b841e2c3a108163ada1a1c61b15c20e6c8cd84c3078a0fcc1a18475156511ae04b8fc4838b0d2497684750389119e209845288c308ec51244578cb605b20b5c31109e648cc5058bbf06ba28fc0b544539faa1c347e944338622282c8fc89da885f0cf460b82d9072a0f1220ec60f0432093c569871a88272e041924275a5da07162b583150eea297204bc6890c46025c0e28c9f04e90f3e190899f09ee26ca0c2c209102620d40c291f3120d07163118097193e103c0e283cf0c2e104c7568eb11d3a2ec41d68eaa8827103c3118097038a327c205cfa51f961a146de44098c3e17321dbc617076d100e26e88d287fb187c26941d385ba074a1fbc3f719390fee2f6840287e70c2c23e43e793de3142040c27d010106e62ed81b887ab183463c43c98eea11da1cbc24b18fd0e5626e8b9c871b475c62a437f9906257a1b7c6550ab90db621e846a867b0e7c8cd42fb85c630620f8c4a30b19075e13e8c5a800705f400141bb8bba281a0c1c4a30305047e0b7811e834f0b1c24841778c1a05da027c617009e141c1f986090b964aaa0b8c617009e190c947838b0e51059e30b804e815b05d4955847b1302067204bc0ad012e059c7e2416da4662fbc1ae8bae82d72b845548a0a82d3187c32d87af0c09059e30f899f056a0c845dc840f09ee405c0a284d51dfe25cc7044145873e) (q (ReplayFast.packedGroup 6 0x71a027d2eb166604bc0588067009e4bac1cd826d01ae037c0798ed5001638a2079c0f302d6377c0058d8881e703cc79a416b8312002c71f8e9702d639320c4cfa520d63f8c0b5c551031104062628cb5098103ce0058e2e81bf187c190899f1506073411982c30e3e087c0c980230552178a06bc04f00ce0f92058c06725d60e6c8fa80df01e64b6c06b80b10c36260c3748343152214ec08082a5031e2c0c1c04101852a2d0436e819281634bac1cd826d00ce037c07980d725b61a2412f80b10986131435f866b0ce206e41688a5d0bf619441858ad50e060a941c0821f03b6026c14740f387ca013a076c25107b502c620780b10bda14045ae89c507ad02c607980b081bf187c190899f1772475c28082bf0c762ecc1c68381066e2914058c67b075d019e975839b04da0b3c033816b25e619e41924067809e4bac20782cf1666112451480b100ce186c57485010a0e32b495484e30b2604cc2a180b9054e037c0768100838b3b540068ea681db013c0768330824f36bc0068dde81db186c57485010a0e32b42f384f7000204e406487df23461fd4441898d05de0a6450583dd06fa0d740768b43063d03b600081e701da11441e6880500d903b630d843509ae481a033c0b1059e4bac5998449073609b403381270986131495484df01da141c1e88389013a0092093c40f1452013c2a181010662013c09c84530f92049c0068f84824f27a48328ca11fbd03b60768a1501470a54524829680cf02c49758b3308922ba4280850700ce130c95482fb0711019e574850709ee0e6c13680b104be0b3c207804f25d628a459984490146150c98585710aee164c11380b9063e0f6406f801d072a1994198806702033b5400681c480cf000409c80c90fbe1fd4441898d0202106420d831d08aa049c400888d086e0e94033896c8163187c190899f0a02141c16182bf016218ac14f40b18c3e267c15f82c30642141c280840f059e0e6c13683d309864aa41c483f90cfa02744958395004a2d5c11580b100b90f4e30f899f05860c8428392eb081e2c8498586e70b2604cc11380b9055624ac00e8a69132a0172167d2eb166611245d18b8107da0f4c280850707120fe465982ad25d62ccc2248ba317020fb41e985070a020e241fc8cb3013a009450a84c3059e3adc0018ea687a7130426f8c0105f70fe404e8cb301660092167c2fb0c2e150c02792eb081e26ac5d18b8107da2ccc224850107a60f441d78cb3013a0a9c013858103ce12c41be842914160bbc20c88850fee2634167800d1b5d0bee2af8ba317020fb420992eb166611241cd826d081e2ba428083af07f2027465983d9004a009c4ff8a9f00ba0a0c17d8c9f04590fb630f8321133e475c2808507057e29a40ea83890bc629621f4c77b0ead0f961f2800d001638d21f2cf6d0012397a1edc4b51eb50ede1948da7001235fa194c00d001635ea182c4510c710946006800b1c65062611a8ca0815b139418285c0812f186c1fa83db07b22c24408404f809e062404b850b25da035a04bc097015a36720f7c6110e75025e0278189017e02b404b819b03de0ca40b382508653025c0c481ef16c602b4128cdcd103238520f7c04f0312025c00a80ad0736186c19e86e90c2238446338dde831302b4198411f903e20d44b740ad8312047c0278097033602b41db865102c6059c1288329002207ba1dbc097023e0624056804f04ea035c7848b6306533a6c22f83ed1d89035e599850b147601243fe80d709822e542ab8a5b09e907be63d8ec0815b062408f804f012e066c05f80ad0ca209440b381ef08be08f446288191e5907be0088c7b2049059e2be885b06260a94164835d06ed02b605f8189023e025c0278b6302ce07bc00880ac83df18440dfc0470a7605d20b3cb9502ce4bca056c0ad103200448b68b8d2036319c7ef41638a161ff4976855f0ee6296c0b180490bdd058e28592ed02c5062608f804f012e066c1cd861b067a1ba45708a911762282c0b3c2ef0c2200448b68835106e02b208fc097009e059c08f8049078a0044308804709ba1ee4444818913820ca42a1842903de2e7a0c4d0ed0e1a43aa0bac39b1386174c59e411f812e013c0b3819b02d605d41f2811e82d72e5415692f3147605aa0b3c04f012e059c008916d171a0624308819c83132b240b44167809e059c04b416b852a0d54164838323ce484c0c9821717420c5a0b3c39b0c361ba400881be810b1ffc93189a6809f025c02780031b5e059c04b804f06922ccc0b5818902d6013c1a48b33081e025c2d1800309660f0422f83ed010a3a7c25791570a860ad424a41a5a35244f20c4c40f0692168c0018ea30a16035c52d8c01034a0fe47b283d708a20fb20b5c097081e013c1a485a3027200443d691a302d645b40b38003171a334c7b2416b8022117c4984167809e025c0018daf009e025c0cd861b15c2048c008800322da2e347b441178ac2045a0a2c29b13a1013e0278330823f33ac008902b028a4092056cfe318ce407a027c04f012e066c0568167031205ac08f4189881e0124514818107ee3c244a88efe82cf02b404b804f0312047e08f83b702cd06260568097009e0fa40c0809703122ccc09783c4831305b427992330bfe195414d82b515c23c140c48f0887d3060420783e914520fde5bd888907ee43b44a890e287ef) (ReplayFast.packedGroup 6 0xa24145891b11fa2534104808e87db0e343768291123607ac497415b885e2c040db93190cae095c2ba870f21ce42e41fe906680eb0b1c41c81d5070206b4172884b01b6056c03a8b4c806b00d441e418b84e61aec5004035885e062c98c8467006a26ac38790b91e1a22848754035806a0fb2233d1731771062e4ba9319031600341d4418b88d6119c0c5446b84121c3c87590b908b22ab45be82c71e19119e139829b24520bbc4038ac688af18642108239133d062e87290b303163c12224c44907c9115621889d4889300d45f043fd801a1874104836d086243cc339436d91162c64401435b86da0d6c03c42458c3a012a01ac03516de04a430089f9133e23b415f8381048a0ff45a540a181423dba222caa5083911063888a1c886f024c01144358e1a2ce2219c75f0e224262217cb370e81108630c8a60816302c4323441d8e2243b2209c41315f22bec35188d6882708bc46b86a90d4e2de2205c11b072604521ffca0309850fee0248f7087f30f6c7b843d192ea0f421fbc5f7001e1ea21f9c31124510fbe30f82c713ee480498443ed8ca248bc18a9195057e274c95e43db81420e7c136802883a30b1c425829916ea0c1c1ed81d107010f6e500884b072d06960d28676874b31b439d8273058e0a649198b7516520e921cac3e316ed0d0e01f8abc85b311141ff41a589ca462c50c8c1081430b647bb82a7005232e442d89f315020e5415a89ab0142005c27e8343091204e46d440a1950227cc4d5885b056a32e41ed8f7301423d5c0d28dae87b70c4c914876a87a302547a9439588b2118c6d443438a9a44ca014c0291f090ca622d80130fa50c9646788b310e61d2a014c0291ed1043630c8bb880530b4412a83db021a0c94194823b08b2103c1a48a2916660d0c55583c104ca3a9c405813905de20fc5188299052e0f7c5ed8a1500510ca61cf83d0864b0f6c12a82d11b5e08ec22c840f1f120bee31c82eba5d628a2086c25507b60b4408682eb1eae0d2459983b51b5d08ce00988d4827718642f9410d8782095420783db04ca1164168810d04be0c94555816b027636bc11d8b11072a3d5a09dcf5902764a9417d410d87b60954168823317720b1c30c8f6d1ef604340098dae821b0f8c14c82ef08b20e7c51e83c710da001c888810d11ce0ca21edd17b05a10f6619a811287a70b1c139884b16ea2da415943b5858e051c14c84f707690f4688c8dae827704ec7ac43cf80261fea1e6c30923fd08ce1198f84877b153464242339ed20b441de823305d63d5a119c2d1079608cc00b8ea684670b441e583bd08b208cc8f78a2907822aac63b853b22ea09945998bb31d4e36bc11d880b0272091c51891d704c10f2e13982c718da2dd439d82b306f60e2c54e917504c10ef61198f72876b0bbc47543a590960aca17dc4590836220487f8965232e0bea1cac45d15461f5458741a7858e039c0d3893d10f6189a09bc13709ee051a09dc13b1b6106fe01781be856f118c11d82b68687004c00b8d8c864b004c00c8da486432ad48c49302806700cc1de844085f708dc87a42d9988a3dd2090c463024108ce11982d192ea3dda167c46317fd0a9e7c487111eed08ce1198f89053b0ed44b142278066089a033c06705310a3e26e8c008177296c26f82a7017509564358f7284a3002c42742479f120bdc78c423d88a20482119c70d1f0d089e21f83710b4a2d6a0f3c3e3109d06fe516845f0476276447340ff88521eb43fa91a3027225dc07f8411023a31d403641899ec6000c8104175986226920b1c02d0b1e164c46840d180221534452845f047a1f2457a88811776456c45b88f500de1ab43e0849f01a102b61238e9280932bb4024406183b60652027c00b22d90126435804f1bee0184056861100922b540238a1502e902b603086890159048e824870d208902b60df816303ce06240cd80bf015a186c09140ad83ce02fc0c4819b015a01820f3c1e702c7013c0b18eec83cf0624008819b00c2013c1cd80bf208e400411a82270c360cf43748a9114160bbc22e81e71945089e80090b708ba20640f3c2ad046506260278fb703ce062430d8061009e411c1138ae1133e3bb40e082c31e7a0c941e78233801639e2113c41d0811079e0c4861b00c2013c1cd865708ea3edc12a81b8831306240dfc04f02cd06260278fb70c3e2b840c441b995060fca0c4c06125b60e6c30f8a830642267c8eb847507022c7c5a08bd704f606540c982910795018603081b9031201840dc81bf009e000c0b341bf80c206e402780491f6e187c57341b984a6108454d84c48313013c7b9416b934229ec3c540bd8ad200f4506406190d6013c7b9804f1bee013c03080bd02cd03ce079900282cf42f438690b881bf016c85940bd80063edc1a48a290e5e02f430d83cf0c362b847764061809e3dcc02790b701be142c190804f00c2037c28583210b4e013c7db9047193642b2079c70d1ffd037e5b8804f1ee628a402780df01e60186030812f9bf21c346fa40f3a08e28a4776800d216e3edc11e8951118a15e485640df809e0f0430f83211bee28d4823800d079d035e4ee81f706260f2a05ec479001a02f42099048816314f432240619b6e01846d440ad82ce2d8a04bc3ef1955019e14a8b7505660dec18b404f809e01241fa80ad012e06fc20785f905b219d41ec8507053a))))) (q (q (q (ReplayFast.packedGroup 6 0x5820bbc61f20fd0586163820504e606140b082e3035905861f982c7007e28440c2842d035904f630f8031977226a2000c00100624142090c61d011e0f9203cc24f0cb62eba018cc1b0003000403c886b006237fc000807910d600c400481210e8218740478e84824300c43a083c104ca00c4124800907323a140d391d70a2a2dbc13689ab02c204843068c93179219445aa844b164a0f7c0bd84e72146116c348886d1106106c2a185c90e920a5c1f38a1517650486146826f080604e422d86c314d500c66798009027a04843068009027a1c3c1248399006220f4875813716de26a415b89aa827b1c3c59b861d011e3a4a090c70f049200241cc83c1030604840d38b6f1e1a20f47a682b721d504867468e791d123934748845b0d7101e6000813d1bfe09dc122818300f209dc09080130c1a05dc09b909f08b60c820bbc60d04350486648812080f3092413b818300f210f4333880d07be165c202823d024205dc3a241218242402211ec43d0ac608f45d642779bfe09dc43587410c3a0e6432b91d70bae0afc14f838506020f9c2a1829285772dbc4d54293915a428a13bcdff0026060c124886b0806116c13b826f18da0c8213bd0d1201a2364865426f9d7e3bc477983fd1ddd086e77b88c110e622248c790a283ef0a6414d82ef100d04de11d8463002648a41778ae5026e23aa0c6c61917720dfa0c2c2c7072e0b944c2413d800204f4679886b031a061413b418d90d618741cc86570bae2ee48eb82b5057e0a7c1c28301061e0ccc19b833507ce0a6c5fe91ef00260f044d5856f0f52447c2c7915b0fba06dc02e818d0362021c5fb8908827b0004679886b0e1e04f485c418596fe110209ec01308b62dfc5be89ab154a111490f8f0881f72db41e78ffc8003119c07d800120a1023e8eb8ba3133e0afc14f4001811e03ec00080091856187c8eb899f057e0a7c5d18e5e80031e4c1f780fb011e049c828839b000221ac0e290631fc6411c5b789ab0272153423040fb827a31b407d408f811e105207dc61f07ea04f45e98be50a260fc429a80451679023e04780fb04361d7a07dc1f701f6086c047875d086a1874807818517723be20c2c61d001e45b40c282452199086e0478b3681f707dc30e808f049e196c4eb871b05860f7436989f105fa07ec10d80fb081107de0fb808f086507de0478b35011e07dc3a0424b8caa187c188803b06062ebc0ff826f049617ac1c082bf052507de0fb886b011e320c38890ed001e42f422f876d04ef47bc4d541f798da04f20c3c3970531023e047835b08ce18745dc8657028207dc2ba834f251a0e3414d829125c20f9c3c3854315fa11443678bd7036e061c4098b19083630a20fbc27703ed09068eb8657049e0c4c4eb82410af909de30e8bb9048a305c52f89bf15fa11441b282771dee003c15d4277977226a4007805b216645a42a6827686cb305c1228a5f137e195c8eb898306ca403432b91d71306091460b8a5f137e20f41b2c24f13ae27f4455435b811e0d6c0fbcc1b20a105fe30f81f702fd0d6e233835b0c3e2f245dc83651dee09dc007916d07ee061486343f791b2256c84e4365935209dc38790b912b643aa1adc61f179205fc806861f179205fc5dc835b04ef47bc13b435b86ca310446088890e1e22947ff417f8626197c42d92bd05862bcc19b8296811f023c23c8466811f19741ce808f15ee18643258bb9150205fc8198fd7206a2364764417f8cba192c5408fe302fe4142047c35b011e309c1ad808f20a2109c1ad808f02ff1c3c0bf408f811e41fc0478cc682ff187c5dc865d02fe23bc1fb8f31116a236474c43f78c3e050415a8bb9142e08ec1fb8ed488cf331c83f442786b6109c5408b2a884f023c5408b1a86b7197443a861302fe309a03cc079084e0d6a22bc45b002612ea1cac86710e60e5222ac13908b608ec23088c70a86468c262886d175500c664980308893157c375851688073fdc84e909f21360ff623186b887db1af46cb43a99c1a366400b88d4867b371c6e584551b910a8e2348026843b13842b38a8f19b2100a018c44b0062087432a82a30d310af60db85e0851715cc144c39d0c3a478a141c5fb0e75094e22d8b86849b37d446a8e1283a71f0c43988f1079e42da0c6c01310ed028601880a0814f1ec405388c883070e64136415b803e167a050c65b049e275c38d8ad910a60802047c6510c3e094c050860d087a06342c28b23011d02ae004916c8143197415e408f8306124a03ac00911a9012e30e833c806f45b4401403595da00d41268037233a10ba01ac075011e00d483f842f02b618740258ab916020b0c12b8f77036e265c82890c521aa0f8c14f8ba3061e3a1414d84d9015501d601a907f085e023c3288457263200d4050917500ea414486890a3218a003422c8c4c811f00d4806808f006a3ddc8ba90cb04ae2c042179319036e195c85183fd20a1023e01a900d006a41fc01a80a12196082403a801722ea335c8284075806a3bdc21791d7245209cc1808074806b331c41e842f006a18745dc825723ae023c025815b08921c3c786906716a2437a0adc61d1772195c5808ab923ae1084378860703a60e343b883330d2d023e2178975006a18745dc85150cae2c0455c82570d42017c0ad808f07420ea2047cbb90c26181404784fd1351023e49083ed0506) (ReplayFast.packedGroup 6 0x58478440ff801a0dac0888869226a0d0c76282c703160a645ba91b28193020c064817102c23b52064c00101820f2c76240c182c20f12041c00125d6020c006886b01fe00fc009800113561ee44798889018213dc26290b70a8605e2060c00d00261ea43ee87b910ce04e41d080bf009225cc06482b5059a0a5414c829b05de44744bb82d3040e150c2bf84c509862b2c263852f0bb60eac1f0924d2479020e00092eb10d603fc01f80011356020c27b84c1098a150c06090b720c622b427280091d21030609c801308c608ec2308c3b107e42cc6489046810700fc43589ab01fe004c0008083027e074c00490b7018205de22d82f70f6505ae82190650aa2227a09fc03f01fe21ac4d5808302720004599804904ca02fc1cf90b720c6116c53381d300123a448c58449000d020e231823b010604460098ab081ff00049758001009221ac132803f00262ccc4d58111001a1f9440980ff0142409446a900081ff074c27b84c1098a150c07f40a1a3ae20ac05041118026325c81290011fc631dc03a8e4c81ff05ac09c88c112ee222417782970faa03fc12990b708c629bc39a8a6c81ff42f44e090ec818342f4876906b18ee3a5a03bd23300ee227a048c049044d00fe00080910c3a2ee40248ee10002024407f803f001a1874060840f01960baa060c00f009241dc0bb828b1e720bdc4bb805b0a860304847403f81fe003c0008091007e01247f98c69049e044484740ff800202440c380ff081e003c0249039048a423c0c6813f05d506360248245211e082430e90970f8e023c7364177809205dc83b4187809218741cf8ff3049e196c39181858a42181201fc1850e5e00fc0249076807f00fc0634185835a01240bbc36b213105ce2ef8516828b07dc14a413f8412103c00780f500b6002409f855105720bdc419413f809240ec33b8e6e807f18741f5803f035d032e007916d248220d406582b5052a0a6414d82ef223e0af40fa40cb8406003c3d691a31182222409c8973190213dc0f584c500d6150c0438adb0832047459840918002012484a80010122031c0b98145027e103c22f823b05f502460b98091027e000402480cb030a05dc22f9094830b01241f98ee082ef00040a2840f00922ccc5148b8710fe44d477080d3801a0b1c42581870315032e0b98091001a04fc20780010092003c0698a2901964252069c00d009205b432a8c67211d032e22f800f00921ee406588c518ca08bc088909080ef150c26280d300ed05ce0488001027e103c1a48b33145205cc0bb804907a63b820bbd1d7001e04e402481771fe505fe26180a70ea505ce8eb882b001a012442d83130cbe028406b8a130472204c40a81ab0a862c6463281fb145a08548454091827e0004024809102e605ec0bf80c7028a4254207845f047618e48f78a2882ff01241d28ee082e704fc20780010122325c0b982ea82f7012481c41738092425409c800f009205142a884611fe5051602490988123000409f817319a60124048903881fb08ec22f80fd028905ce20783491452475c007813902e605de0249095105605120b9c04902823fca0a2c45f04761184572854305de1d5c3ad86510ee905068eb882b10b615f406b83130cbe08e40d581fb042a4b8209fc00101ff01244359076818f01247f940a78b2e0b1c42886be8143216c2be80d70626197c0d580a681230f2c770406d9fea00c63868ff0800300c46ff803100da03fc4358031012201b405080012146434486b8ef7018e26ac5dc813d8c022dba063c0c71102444c0c683b3218902460368031012203fe30e81be812301b4050803121a23bdc09b82c710b64032036c0310e820284009803110d60004006806d0c3a05ec851845b012226ac8ca829b01fe432c0068c4d03ca431207fc45b06d9024622d801310b22ad492081eb040603fa036c0bf014200c44358001001a428c09e806d1356465491791d721a2403414d82bf047631c48658651045608e40c282b301362f42036c45b00260034460813910b21eb48b48889117e468c2a28547160e0ec4036842b04d605cc6268b5f09f6024424b87c111461e543558d44827b02844358001001a0c4c4f9865f135621643f2822f102615f4053c14503f50286018907f014e00c40bb886b000204f40df90a30736003486b80a1201a04fc15d413d80620814053803110d6000409e90a307360034806817f057504f6000886b0062029c8518177001a02fc86890d708be032c4d5824b219610c464483df150a0b82053c03120fe00c443580a7040a04f40a090a2840b05dc0dfcbb91ded04f60008031014e21ac00690a3027a256c86840a7814e40320bfc13f12b6434a0a0c61d10d600041cd8141056a05fc15d4185805e46540958337244e0bc45c2417f801e003492087a92586080c2fb81eb01fd04f65b889aa806300c467940a7848205fa018c001001a00c422b8abe80632cdc000886b157e0614053813d0c3a00c209ec0a7027a3b8484a9229243e0bbc4d5854d0be104f609e80a7998e003400781bf0c3a49041cd8141056a0aec00787a90a9a17dc0f580a6837f003c3d4915b11c220d446088890e1e43ac007895b037e26aa0c2c185166e090441e41ada17a069e1209000830b20f4663817f166d05ee120900c807f093c01f85d51422187415f83810f1a0a220b0c6610a72)) (q (ReplayFast.packedGroup 6 0xb4201dcbc907d100de6f6870d1bd100060008037013e00dc198803f006e00ec30e8bb91b3900ee00080370076475c01f8b3300ea00f46ef8df7075a38443288d9d058e31b49148147109603245ba85030e9a0e041d78701088e1a5203ac001006e00fc01d8b33018201d406580a90106029c1e98d8e8107020c066885b01420b1c40a8c651b31029e32891d71056029a066cd8f021a0cf203acd9500ea3712065cd9100ea3702060c567150203246c740838092370c6c98075858e216a01fc037066200040608083007600dc01f861d00ea023c1db4075802e1ee46ef839500ea04ec7044075802e01d201fc001006e00fc06080830076049c00b80bf0f72016c065813b019a0e546f788d51c0903366e988d51bb5032e1d48df08183000401b8c971b9902a601b8001073e00341368dc0814f216c18980d7047206ac423407580b6384201fc037066200f61b58000807700ec01b833080770004022803d03d200dc01d80010796367201dc001007e183439d8037007601dc00b8df71c2a01d46c4403f806e0cc40008037007a02fc01d8077002e00fc0538e111c2a082463b87c71b11029e709824d18ee00246c3403f80920e7c6f8805b00123604272918b000e1124260403d806e000401f80a70c3a2ee401e8d8e814f00fc01b8001014e00dc00083a51b39029e1e58d8e807f00dc01f8dcd000200dc198860d0e76091420b403f807e00dc0008045066101c61208070813f0d24198403f807e00dc0008083002e027c00480a71b9631dc6be40a7806e00045b18330813f00dc041800106622d8c0544083800200dc03bc0491bd500fe01b8df7007700dc000829d066100de00092eb0076000401b861d177200fc1cf80770106027c05382f9038a004c0248bf71dda3bfc51e8ed4814f18745dc809f1dda3c141d68ed4813f18745dc836b0789020e03b8001006e18745dc8045078901de000803b006e187401f839f00ee21ac4d580a701060be406580c08107004c04f84f7098a150c0658082813f027c065c00d20d605dc823409f8c3a027a053c61d073e029c17c81210183004c06590ad03ce411a053c61d0026048402d80cb2165027e4b982b5133d020e4bb805b05ee43a203bc03b006e187401f8001048a21ac4d5804500ee13dc26084c509ca150c04180091cf205dc74b4083802622b406f40778272004c33b899f056a25cc06680090fc221bc4788e78808b09143ba865723ae18745dc839f011e001c4cf82bf053e29fc1808a4517fa155c2028025008a02743d083ae807700ec975800080e318745dc8049049e196c03885e50982176498585b9069901c602484c518162b2a01dc03b006e00fc000886b135601c427b84c1098a17642a1930b0b720d3480087c5115901c601e807101e62db444f800d0aa23f92038c0f316da227c00485430aa2462c727403d8c3a093c391839f0cb6061201dc001006e00fc1b58241002600ec27b84c1098a40042a1845b0f8a45a201dc04b0c3a2ee401d8049113e150c5658a790f0e19a4083403b86d6069a01bc03f0002020c01b80f5007600f45dc82c7013e109414c84f7061201c4163829905de2dd485b88f110da44440fa822f03aa280201ec03b000200dc1a48083007e03d401e8f0900e213dc262854304763bb42f88af50e7e3c3a038c23b08c6004c3f4811110da468c45c806f00e21ac424f82790b660d4c0a58769101100f60248569007a131456584f70db2046c17788eb1e1100ee000803700760fcc04f84f700ee409204fc2c705321314087814680ef00fc088886d117221a489a8463000200dc1a48083013e00ec1f9810d002601dc0b8800d031608bc35880f3113e28f439e901880ef47bc01b403b810600fc0008037013e01dc27b8ec5098a1584260803b022e0c4491984f300762efc92a83d9056501de76280771dd9027e05e84250cc22ee4762403780022ccc041803f014e21ac4d580370182034a01bc03f10d626ac05381e900022ccc04191d7006e3c240868bb9058e31b41399229028e212c06a85030bfe2dd427b83cb070203242a185570e9a0ebc4ff809f01f6003407f8145031609ec140805d0d2e10a489790ae81f7227c82140c9977217fc0bf8146806f475c415801308c604dc064800d01fa0f3c27b84c1098e304c1f18ee50c3204ec01b8ee68193032400480fb09ee130476a84e51c5103ee004823b002623ac088886d2346444444187d7120e3b2c71284651dcd032600980fd1dd903061da83c4814f00045998083007e03044d580a70192034e784814709ee03ec0b5800d028e13dc1638b750532043406980ff8026203c40a9113072a23c485440fb874a0f2a064c001007e020c59980c1014e032400680fb058e051c14c8b7509ee0444434913501a7034c8d9818a81f70f3c27b84c50a8622b477640c9800200fc0418b33018226ac053801301923b141e581471fca3f6427b838e8193000401f80831666030405381d10789029e00980a701f600340648ffd1d82116c0868a3d202503ee05381411d820f2c7ef40a78026029c00680c901fe051c27b80fa81ff235475e40c9801a02843f28812814f004c0a080c91772051c2ff83cb1fb22aac05384bf0ea5032675e8ebb18ee01d470f40c18106000459980c909ee051c1b580c11d890326000803f01060dac06480ff204a) (q (ReplayFast.packedGroup 6 0x446401d8049016e066c01580f705ea08a40db81e303b6077c1548381022e01143288475061627bc31082990abe1a843c482b5058a0d74088875515761b5c2cd805d010e013c6f58011046a49e440f87cd00d6023c736800b134d023e64c8a2e809f0a641628b3300920064060881f22c21f340278235007a01ac0f68f3d02722fda027c0191bbe3624005839507d901161cf91191666040406b85090a060b1462c844d00b900ae1cf9119009202dc056802b1bd600445c6804f1cd900ae05b803b008a031496d81170336037c047812708ba0a9414880e1070203d408f818f01361b9c2278a7f095200aa047c0df007a3cf411a8019016e011496d811700760c2c5488299052e0ad4162836124f2023c970881f0aae157c32b87cd0222152c2f68203089e01740ca8087036e01ac4ac8c3281bf006401d80b7008a4b6c08b839f223207a4024819b01be049c07f84f7098213142f7866b0aae1d441068abb089e03d41c582a504b6281428c8e14824f0a6414b8a0b058203841c080f5031e026c373844f0952009a07fc0df016e00ec02280c525b6045c07f811f02430b041488be6823f4b6c024829516d60a94070838101ea063c04d82a281ff037c0f4839f223202dc01d8045015a4b6c08b80490336023c2a185570abe1d4410681110bda2aec22780f50716096c50280fe81eb087c1c0809b00b9037e0f4839f223202dc01d8045018a02b4024819b06fa0c2c5488299052e230c1628361011e4b842af8657022209943828b5d1c2a037c07a841281ff006470a91331042002c6c040c58eea4b6c1cf860b03c6294c062811d06160a6495e82c50bfe023c2af81110bda2d744f040ad873e446401d8120808b0e7c88c803b009202dc05680ff006e01145c640ad8092377c08f8b2e808b011405640f587c603d2090cddf02f6047e01e9046823b182c56a82a51691045e61283fe8223012453b408f898619c4047410d941e131206bc1010092035c2f284c281af19c4086403b8c22011c56e8ad509ba0aa415280d701c20c2c14c8361021e27bc2ff803a821f2b742af83af080a20b206bc39f223203fc06b410da616023a07fc331007a059a070c381043e018206bc049018f425c386909881770f5410e879c816f4bcc156829506aa02dc5f180d718f902de06392f3055a0a541aa82b5172a182c30785fb0bf20bbc05b839f012a066c88c80bb02660c5c1c287a3044a04c45468193144206dc00d84c710d60cbc214844f25ba177c25085710daa131427b80e113d2067c40d911103ea05c2070c295056a0124070806d08ba00da070c9c701fe0382083c45b08be40d2081c211032a09f40fc40d7842e0aba063c0b7085d02ee1568295052e0d544768ba124262f9a05bc0bb06d602da05dc0d701762e542fe80b700920ab4063845d223237aa05bc095055a2e8c979830b17ce0abc90981df0fda02dc2cc804d09d614dc01540bb81ae00645ca860f012a066c083810d021e04441f182ad25e62e8c3928a9105de02ec01e81171b462f9c15792130fda080c05b84c703e60474417883522261fe443283c71796104408141178cda2e5205dc2ad052a0f04305860f0bfa17ec2fc911917ce0e2c8f382af242602ec3f682c104b602dc263804d00561c2c20685df0946023c36a854306a2116c31e4111821e041c5ca860b022200f42fe91191c1104463059016821f2e542fe82ad2002117488c8df6821b043c0838b95021a17f404a803d2232377a087c0951fc5043604a9046820f2e543078107021a043c08890e707c617f42188ba9097244646fe4111972a182c86f410fa17204360838b950c16183c2fe870f021a432c8628ba9223237fa086c70f2145041e04a8c1b012a414207fcbc50b0d03f632e8bb70b7e1b7a07dc789019503d688c8dee81bf006408f88711632232a06bc31325e5034e10f8194819b08840ca40cb976a1d6a05cc645139e192204ac0b90006025439d861122ea00fa064c2371339025605c8003173225d404a40b58c22006422c811f10e22c641e389af2601007e05a801f00b9030600c914103420ad41178368817310bc0f78399223210bc27284c30982032405c85b509ca0ee46318b0918be1c542b840b9807e10bc39d860d0182032427284c109ee18242fc84c30b6a150c141804907be10040f88471080a15642c9813301720a6c155801d00ba080c116884506fa09ec18b86d505320ad4065854b025e03346f28de30916379a066c4e5098213dc39d860900320a8463b8720819703cc06581bd18920a8440789b10c59032e6e3889f1fd503262178555050610fc2118ac081830e64193842f0e7631ac02481a48153006400a830c814f1924176802a814311044ae409f93f63802047c0491595020e01688d080f310fc1b84075809229e201ac035000100fe01f8dae80e30c541c34045801628e201fc045007e00041e84045854e00fe0c0803f19a63da201fc00100923dc412a8f57007b116c1924001807a000402483f9007e00040228180807f00046d7803d007e00041fd403f80023db4000803f07b618745dc8ea6807f00041ed803d007e01d403c886b00e23d7a03cc03f00ea0f6c20780711ed101d61ed834900f2050a01fc25525d60f6c30e840f08b62a5c01f83e5011e3e2412387b2807f116c4628c4d045e30547bd403d8002) (ReplayFast.packedGroup 6 0xc050839f22322c5c097403d806e0104006808f00e6000c01e8330811f000c8bd842e80e7000c00c8ceb018230d2020c08f00560e7c88c803e806f025c019802b00e600fa019c037012e02dc04f802b007e2e340208033012a02aa020c02b007e117414d8095008202d2055c011000602ac74787111cfd02d600182090df62b7c0de8009181a39f204fc02b007e027c32c8090813f117404a800303d200ac05e8067056a0b6c2a582b304060cd48a540998006027c015803f00061c4461a4037812e00dc04c802b007e000c0914099805600fc6ef809900062cba04cc03d013100de04b80b5006e004404a802b007e000c5c680c5015639ba062c70d015639aa01bc02b007e000c01b40b5812e02d4015803f0006031404f8b8d019602544b88e86818b00ac01f80030e2203145c680c9019700243f240c9812a1d1a062c70d0e2237f205ac0b5003245b45c680b7805600fc0018330816b0254015803f0006002405a870d1b1600f473d40b59cee00f46c340a7824a058c017856c8133000c59a4097a2f6025c001842e812f45ec047c02b12ea00ac7bb407987120264237407380060672038c45b10e622243f588f0805f00bc049847f02ad018630880ba808b184407b82290c9e112c5aa865102b500b601687be8057066c03980710c1e00ac1898bd504320dbc1bb8299032a0d7416e827d0486098a015c86b01ea01c44d6806100e601c430780ad05ea0aa4022805d00f2023c053830b01ee076c0db82290ca200ac1f382990a860ad41ae8a730ede15bc2ef85b50b6e1c2455b91d1012e10a41eb83df183602d405b81a3103e219458c83a70832236a053c07300e2183c05682f50552011407b81db036e08a4047802b061619441f382990a860ad41ae8a730ede15bc2ef85b70e122adc8e880c90852067c062881e811f01c430780ad00e6194405b80ef05ea03dc11482a9036e0114047830b00ba1e243ad85432242025e054802b016e025c60d86e30e1e002c7168e6b1b0e39dc1de8e26812f068c40f8b19012e1b8c0058e84812f40f4515841a80c301c430780ad00e61944030922f008a0ad41ae837d00ba27bc2a18565014e025c07b8229005e06dc8fa86830e1212048e88ab7085202a40d1881f163210644e540b5802200544a940a780e601c4328860f015a018402289ef0a8601741be922f056a00ac07d809701ee08a401781b70d06068c384881f01be474204bc07300e2194430780ad00c201144f78565245e0d841ae80b701de08a4017808f0d06120c09e86da80f301c4015803300e21a740398071005602dc03c40858c1e02b4022822106020aa43b8833e80f3183c05680ef0ca24b6c022830b0f1227bc14b82990eaa44c41ae80790ade13bc2db83bf0b361b5a03cd13119260d1c2b28483080a1b5c34383ba80e321ac03980710cbe2f5418980cb010a01e43c88af317f901e632f8bd5062601e42928297054a0644678408586c2216a03cc65f06262f5406586cb0afa07ec1528211010a0e02038c0710c1602b403989c9055201e404b85ff01c20c2c4f692e0812f294c0f1860b01624b5c4e7809d014d01e604392db012e01e41c040978c2a182c0ee85ad0df214f432340718056034401580b500e202dc04b80ff0a4e1c3c4318f4d0e66439a07fc071012e184460d409780e218442fe802b016e4144742800b012e33ac88c8528812f432c005843125b2325404b40fb8032005407f40f58056034641e900c816b272c851407180e22b5203cc30b010901c603c89cb00e60aa415280e1061602140388079107a01cc397870f1e9a437c87390eb01a208dc6798175005a024c22892fd156d021632b80fa80e301cc15282a901c20df403c922f005e0b141af836123ea102c03885432236272c66389a9190a33ca03cc02b201a040401590a3005602dc742802b00f2002c07a8085012f006483f8aed1bfd01e605b80b520a2025c03c40b5a1a241fc05a905082030a9415480730cae038418580fa81ff2dc476d40f592d6434206fc429018b2c6420c90a281831c443d490ff0f5a444443e89fa8117022c5fc408f805a024c12c808e815b0a94567408f80fa055438b40878c160a940f0819680f31abc1fa92830c362a2427788430a5e121c1eb4073805610ba022c60f008901b6295926f14e901861548c0e808b0e04110806080570114017806d005618440238add15aa137415482a501c247e4184811b0ac21014416838880db00bc635831117aa2b349198a3f02060d741c0402b816e01140158275062a4c142b592ed0ca219ac3388ca4808b01140c180450c222b5415282a9008e13740248a5701c20f24015810f00d70c2c57f402b805605a2022c86b073e09b405b807300d6183c07b82f50452077c15480e1022e0174022406b873e01cc0038049005602dc0cd8fe300f201b401580b7003201aa03cd2db018a017408b811f0242049a035c06b001609441ef83e300f240446338ff880f3078c3268a5280e70e7c88c8b330056012405b819b00e603dc17a81b703c6076c0ef82a90702035c23a830b0c421e247f18ff300323934060800b0f6901ce1cf91190056012405b8ff31fc60064726800b20021f4c03983c3109d01ce5b6807280d7393c3868e4a80bb0b1466f402b90d600aa027c35701c100ee3088079008d00ae1cf8b6f073e)))) (q (q (ReplayFast.packedGroup 6 0x84015839f002a00b46de85fd0c0612141cc839b073a180416280dd18b203545b481bb032a007428780510bb613b414c804f0db600bc01a8933126e0e8c49f4089805a2d8416280dc804b0084015839f002a00b46de839b000a180c1ce8601004a03741ae836106aa022413286d3094a120c2db80971246245403188fe81130e6c301839d0c021b6c04d4025811203ac298802481132d84010802b073e00546de839b000a180c1ce86010fe2143c2da8089012e013c605809b806a247447d80631221025e3ad811b0a9d02264a1891500ca23fa016c09302b2010406e802d0a6a035203dc0210bfa087c070807b0331020e01085fd043e2abc070404f8bfa180c0108485073e0054546804e81030d8404080dd01d61fc2040c36706c2035203fc39b000a0e7424187730bce129c25080570672039c09a4079873e0e6c28a8c0511fa24a41358089069608fc3e7405387360e7413280930eca001403e85c5090217b425084a3110e278c0e3403d81260e7c00a839b000a180c1ce8ab700fa1d942e284810a2212841918541114e15bc602875b0a9e252a01ac0351f52117c7d6403588c6116c7da402f84be0e6c1ce82651b7a0e647cd89e9020e2472016c39f0736001403f80dd0b7a143a010c39f002a014c010803d005a00bc0498041059100be01b839f000a180c06582c906aa0d741008960805b00f40108053005e01e401a829916ea0a54002808301020df421b8be118ae00b203cc29916ea0a540028603060e0e0404d82130e2e01540fe80af149900f6029809700f200f204bc38b00a60a5414b80a7007b032c1cf842e804300bc01080ab058201e414a4021800a180c0788299052e0b1401e802103fd00f60298037007a014c01b839f012d03c60298037005e0e7c07880f5012f3d84001809681eb00bc0788053006e00f63b38053006e00f2078c0050c060c1c17e83810136084c38b81fd01ce2932016c093005a02bc38b408381060a54053c0a705be0b7421b40a786aa0e4c1c0832d0059020e0498005065601e44cc8359070101e617282e3086d014e029807880f70cd40164079873e00547de4041800a0102029c39f002a0252020c35d06be01f2017c053005e0e7c00a839d1f6d00be1cf801500a60e64616839f002a014c1cd8041005e0e7c00a80531b7a00fc00684571f7900d601b80cb0069014e01780370196180c0b68035873e2582017c02f0c060e6c002839d0c02024c55b807d0b8a014c03c83150212020c5a584a1050e00d4240407980a60e2c1c2802f000a024c03e8155156e0a5c44b838b073200141ce811901062d2c2c784a10456113a029c02f000a024c03e815500a60a5c5df838102560ccc0164053805e0014049807d156e1714301816d07360e74300831505fe0424041802d094208b4240868b006b0bcc369402f8c0605b41cf8015000a0e7430083cd006a0e2c1c18bbf04b6097418a802f014e03d4116807901060454226868b029e01ec07886d1086e014c8f24079879a0e7c00a860302da0e2c12d825d005e2efc002812d00f103d61e6839f002a180c0b6838b04b609740178093177e001402c91f10b3a01e6084807901e210dc0eb8a26806b0f34301816d073e005401a825b07020bfc09589f5005900d6301816d073e00541cc839b000a180413e8281013609ec011802700b22f448f887190a7e12a4234859d0f3e0e240a9803504be302495a80dc812f0e7c01b8960806b10a41ef822f0c0605b41cf801507360e7416b845107222b5c5b38ce5056a0bbc01a80971f2e2e5c7db409787362e4401b8711012d00d67de8b91006e3fa200ac5fd0c0225a401a400f801e00546de40e585aa48f40728373171503be54182c30bc60a141c040e995060a5493082c3043d037e0e78000803f011417a80f716aa112c114801f164901de03b833081a3002c63340cd8ace1e7454785550872137420f80fc80ef01dc00080cc80ef033406880d900ee005c6ce40d180ee0dac066800101be03446fb40dfa5b62a0c8eb80db855a2f9a068c0d11c2a033400091d725b62a0c6c488d50016377c30880e081b32a0c1399229058e2fea068c0cd0002012c1cf80d9152206e2066cdbd019700ac001803e819307340cb40c5a6320002050c60f15062bdc05080cc8183183c5ca40bd812e3e3205bcc8d0a06027a020c0411f5502d617282e9032d02ae1bd82c101d2036c56180d48143072411081cb0ee2238a04fc28f0981026619d92b724b9025e0158f5d00063fd204ac70f1fa5023e00991191b7901ce2b38049098a1e7429785170bb63362033c013001e3aba020c70f1f5d00f60018988806f00f4020800d006e019c67580490131019e5768036808300f401b804100e6000c0f4809522ea1acc033861b00061c444b889e5083a30bc8714073800601ca020c037007a000c0248041011e000c0248b3500920fd45aa8003186e122c3a2408f8c3611e40018049073607a4015819b16de26ac576808f00ce414c81e904b252e0c1418f40678d66019a047caed005611e41cd8b6f1356186c001804903d2188c0de806720a6375417b80112419019e1cd8b6f0056066c04a8bd300ce1c7c59e8cbb129d01ce0248b3480832cd402486b3218900f601b802b00920b4201bc037007a000c063403d806e00ac7b8403790d600dc020803d001a) (ReplayFast.packedGroup 6 0x9e00c8017004e00a401b80851f9d00a600b9062804f418c308802b1f9e43ac386802721d9006664b8019005200c40158c971f2e184464b8169004f2a0c56a82a923ae009a018c017192e3f8a00ccc97002e3f8c00b8033003205f404240198032325c8144019992e012c00780191f1636f42298013192e00c471b800906d60162018ccdb020a3eda00cc70d0196006464b8dcf00aa00c4231889c80973e54001804a802f017400b8033992e405a00bc05d006e3f1402e803301020f6c006806f1dfe003400b805a8103023406c8080811b0ab40744081a5d60e8403a886b01ad01d6541801d23ae1dd496d821f0396034c0c985fb14e63182037c2c70289008e1cf911901b2008a02ec033001e0f8c64b886b00ba01dc85b89bd0476400202ec3e3148601da011cc97039a008c2fc81b103660d744f3826104fe0e2c06d8760806700cc02e839f00de446403b406f82fa007464b807500de407a03ac01d21c901be00983e30766118c118823b10da468c88888b900de239c16782710636127c105820e80bb007486e403390d600ca027c36b08a500ce1ed801d192e00cc808863100fe3e4a019c07f006e0f6c006801d1f6e3f1c7e08459001e00cc51e404b8e1a409a018c02b003a325c0c4401d8096183c00e8031006e114c1148af080970074018803700fe114a020c0750bb100ce009807680630074017cc9702d1007e64b8049006202f200ec01f010600743068bc90e76007c017808d009e00cc1c5838d00820202019c01f010600cc02e801d0c1a02ec040800f009500ce02e8033003a18345e4873b003e00bc046804f05ce479c0248621080e052202ec01d003e0212019c01d003e0214019801d0c1a2f2464786510092188437e862f016e027c02e855f0ea6166c1dd4033803a2f2430e83a10e5e325c0248093017a00cc7d84093803a2f2430e8041873e4464020408d8ca20c3c180877106662ff43aa85230d2d013e00e801f009e02168ba800080bb012402e843b008d01762ef8532809f0074306873b003e0acc0178381191e028c05b8651003a1834221870104461a62017c37906f6475c02e82b30145007e00f801d803a00bc96d80c1022e00ac04291d71c7e19441cf802f262a007496d80c1022e02148eb8049005602344d686210016013c7d8408d81261944017839f011a4c548eb80a0812700bc0158fa4811b00bc0158651073e4c5430e8fa48113325c7cb4079802e115400d402f80f2000c03f802f1f4901e6017807f192e01e2017c02f0107003c01f402f80fe0e7c001800d0102023c0178fcf05f2079c7e24081800601a203fc00f000101f664b8453006e05a2013c1cb01a5008e0e6839f000e073c02480c915e2010c0138023016a29fc52d80b303de10340b984c0802301241cf9119002101ee01b8ead075a3ac2008c011015236f203ccf51006e3d6a03ac0490bca01d2035c6d902c901a60248fb080cf03b401b882480cb003c03b4063895a1c1a02fc01318cd016646a8fb680af277c71f404187aa010202ac0cb134500460088066802b0e7c00a4053801e037a028c02b00060f6a025c04b0081013e1cf82f91f8a0f8c047884e8083032c0208fb6809b00ac04a4025808201146de845b00261f4c0048025007d01166de81051c7d01062328e3f08ca36f422d8013008a2d5401f83df00124c0a01ecb4508a500d62b38452805f2dcc0078fb7046636f2016d1751b7900961e48611008e137496d80ad021e01ac0704005800a09b2010c3d5019900760028b6e803736f4007d119000b18041ce86030bfa0e6c1cc839f002a00840be802b090a00141bd82cb03be02d49688ad1159e10dc0118203009a014427884cf05b60b9c07c8dbd1216247c49389031272245c4a4816f0b120d2c13487990a5a070c0728829104e029459f87a501c60c7400792f5005d0016010802b073e00541cd8603073a1804012802d0a2a301401e8dbd000a0bc41b1801b04ca171402a401b8736180c1ce860112821b6c01a4005804200ac1cf8015007a36f41cd8025180a14540168eb7073217f40028913027201044a0806900ca248447e804f06ba24a40618905003a006c49a8197032a28540268051128a044c49d83a31e3501061cf8015004200ac0128eb7007a36f41cd8515180a244c09c8399000a0e7455d804109062d1c04e84a1004e071c02c805703c608a40948f231e4a3c6c79e8ba91e3901061cd839d007a09941cf80250a2a0054010802b180a244c6de802d06fa3adc2fe80050c0618042ef85b70b86252c04b804f06aa2484369892900c6030c47e8905003a006c07b8cb1240d00f6049802d008200f41ab8298807b024c016804100be0e6c012839f002a00840158c050a2a00141ce8ab700fa24840af80790d42014c01e85ed090101564dd8482805f3e447c68f8f1f1638dc005810a805b17f4010821f23aa0382012c5fd0c060084242802b073e00541cc8005017e0094069821f01c2020c03d81e303320c641588a8d066a1c9c27884cf00aa247c49689191292006c1a28267029a240a012c5fd0c060084242802b073e00541cd839d0c020d040168dbd004a05440ae836306be0d9c017807f0db600d448e8f9704763f3a017cdbd017e0e7c1cd8603073a18045b080cf119a1b6c28d8035124a02344804025873e0e6c0408089004a)) (q (ReplayFast.packedGroup 5 0x36f402492f3055a0a545628fa51f622ea47e240198056005e000804e80230004015804480172c1c89492ce8013114c000c0030012002c0e0800b073e4884000400b80120b0c001861d177201ac00580c50002095c008804122190046005808500060e7c30e919b00160004580801d03b2184a005c0e900120b0c00182bf055249641c04009800618744cf4003802e000c14c8295001218640da400990d6006403e80511f6e004400b800b0c121cec001829906162dd41cf8e3f011e047446a800907b5004600c807d00a23f3a005c86b003201f40288fb700060a5400e800b055a0f6c044801b00223f1a00dc01d10d6006403e80511f6e005c001829500160ab41ed922f135601e43c2807a8017006403e8051003a000c005801b003e0f6c0a28fca803f01f4001829906162dd408e8016803701f4001829906162dd400b8c97023a019a005c01900fa01444358fb7192e3e2c71b800b003500461d68fa0800700440118c97003e00dc00c83db00060ad40b89025001a003c4c98076803f009c00f804e804f006400883db192e00a401b800301e6006400883db0052000c01b8023192e05c400c801107b600a401b8c97056a007400680272036017c0324027804e0192014c01f00463e9400f8fb7003200441ed800f001a0ca403b401b803a325c7c98f8b00be006a013c98f00e1008e00c801107b6325c0118037000605a2011c01900220f6c00f80170c121cec22980bb1f6e38fc00483290059004600b860b0056007c0088ad505520a440438375003a0f244c382d906c2114c1d787568023005c305802b003e008c7db8ad50552047416280111f4a007401580171f96034402b4023803e00ac01a8029003e00ac00b860b172a009c160806d004617fc16280490986262c0868a0d0cd6165401c4029802e07748f3801f0056009c162838125b6114a013c01d00e6114a011c0170c16007405c8a52803f014c00b4019803e005c4e68018803f005c00c8619003a012415f8023000210840ec806d003e17ec11c80c6803f02c403186488033009c00f40178092006400b800f000201d406340198032005c013c03700d1006664b80491fe6005e00b800f005201d400040178052003c00080270032005c00e8c97073e06743088031081e198c302807700e21eec473927d05de080c14c81a9148d00c604881668053003c0198029002e00c401380191b7a08ec2318fa508a6325c12f801d00921844030804704ca138404c8ad5161e022c3898b0c808b00747e54033802e00640138029001e0f6c6de823b08a60dac6de8013003a3edc03887bb120e3e7c5c7804480633f4c014c0370031) (q (ReplayFast.packedGroup 3 0x4032004c09500023ef2001c7610552010c0778aa68003000c0078001019600ba001c037000300040228001002e002c7db800900060eb47d2400980020222001c00300120004304803c8013002400680011f4a006c000800f004a00847db400d80160034000800f1b7a006c00980110f860e52008c01b00160034000800f1b7a00747e0805f0021002e007803f005600040058011809e3eda005c01900220004007803f005636f400e8fd3003e3e947e5800b1c7d007e007803f0056006e00080688033003c01f802b0002012400c8fb708a600947d84019801e00ec01f4011801e00fc0f7802b000200647db8011001e) (ReplayFast.packedGroup 1 0xa002403f817d0106000404680d91506073400a80e90006001a000c083009a00040158fbc800b00dc002883d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36112 : (runProg 6 (evenMask 217) (s36112,get4 s36112 0) p36112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h59 h67 h68 h70 h73 h89 h122 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,(R (R Z7665 u59 59) u123 123),(R u1 Z3 1)⟩,⟨(R Z1094 u81 81),Z5140,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u68 Z1857 68),Z6154,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2513 113),Z7157,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3663,Z7781,(R Z349 u67 67)⟩,⟨(R u96 Z1236 96),Z5309,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2024,Z6352,Z2024,Z2024⟩,⟨Z2771,Z7274,Z2771,Z2771⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4092,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u89 Z1499 89),Z5557,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2217,Z6547,Z2217,Z2217⟩,⟨Z2882,Z7387,Z2882,Z2882⟩⟩,⟨⟨Z895,Z4825,Z895,Z895⟩,⟨(R u96 Z1647 96),Z5795,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2359 48),Z7045,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3232 u59 59),(R (R Z7559 u59 59) u123 123),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3506,Z7681,(R u68 Z187 68)⟩,⟨Z1134,Z5186,Z1134,Z1134⟩,⟨Z1919,Z6203,Z1919,Z1919⟩,⟨(R Z2626 u123 123),Z7178,(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R u68 Z398 68),Z3758,(R Z7800 u122 122),(R u68 Z398 68)⟩,⟨(R Z1329 u25 25),Z5389,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2058 112),(R (R Z6394 u59 59) u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2787,Z7314,Z2787,Z2787⟩⟩,⟨⟨Z678,Z4400,Z678,Z678⟩,⟨(R u32 Z1531 32),Z5585,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),(R Z6592 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3067,Z7416,Z3067,Z3067⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4896,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1712,Z5832,Z1712,Z1712⟩,⟨(R u48 Z2402 48),Z7072,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7593,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3536,Z7743,(R u70 Z275 70)⟩,⟨Z1175,Z5247,Z1175,Z1175⟩,⟨(R u70 Z1960 70),Z6266,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2674,Z7228,Z2674,Z2674⟩⟩,⟨⟨Z517,Z3827,Z7819,Z517⟩,⟨(R u89 Z1389 89),Z5439,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6432,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2823,Z7339,Z2823,Z2823⟩⟩,⟨⟨Z739,Z4628,Z739,Z739⟩,⟨Z1572,Z5693,Z1572,Z1572⟩,⟨(R u112 Z2287 112),Z6636,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3121,(R Z7476 u122 122),Z3121,Z3121⟩⟩,⟨⟨Z1004,Z5042,Z1004,Z1004⟩,⟨Z1765,Z5869,Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z7108,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3335,Z7618,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z305,Z3633,(R Z7763 u122 122),Z305⟩,⟨Z1198,Z5280,Z1198,Z1198⟩,⟨Z1995,Z6318,Z1995,Z1995⟩,⟨(R u113 Z2726 113),Z7257,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z588,Z3873,(R Z7841 u122 122),Z588⟩,⟨(R u96 Z1446 96),Z5499,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2167,Z6466,Z2167,Z2167⟩,⟨Z2846,(R (R Z7368 u59 59) u123 123),Z2846,Z2846⟩⟩,⟨⟨Z771,Z4759,Z771,Z771⟩,⟨(R u96 Z1605 96),Z5748,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2334,Z6676,Z2334,Z2334⟩,⟨Z3175,Z7505,Z3175,Z3175⟩⟩,⟨⟨Z1030,Z5071,Z1030,Z1030⟩,⟨Z1820,Z6112,Z1820,Z1820⟩,⟨(R u112 Z2475 112),Z7137,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3427,(R Z7649 u122 122),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3464,Z7669,(R u1 Z43 1)⟩,⟨Z1102,Z5145,Z1102,Z1102⟩,⟨(R u68 Z1863 68),(R (R Z6162 u59 59) u123 123),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2551 113),(R (R Z7161 u59 59) u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u6 6),Z3670,(R (R Z7785 u59 59) u123 123),(R (R Z374 u4 4) u6 6)⟩,⟨(R u96 Z1244 96),Z5336,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2028,Z6364,Z2028,Z2028⟩,⟨Z2775,(R (R Z7281 u59 59) u123 123),Z2775,Z2775⟩⟩,⟨⟨Z647,Z4148,Z647,Z647⟩,⟨(R u89 Z1504 89),Z5561,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2228,Z6555,Z2228,Z2228⟩,⟨Z2891,(R (R Z7393 u59 59) u123 123),Z2891,Z2891⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4851,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5809,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2363 48),(R (R Z7051 u59 59) u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3252,(R (R Z7566 u59 59) u123 123),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3514,(R (R (R Z7685 u59 59) u122 122) u123 123),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u70 Z1140 70),Z5203,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1924,Z6220,Z1924,Z1924⟩,⟨Z2647,(R (R Z7186 u59 59) u123 123),Z2647,Z2647⟩⟩,⟨⟨Z472,Z3762,Z7804,Z472⟩,⟨(R u89 Z1338 89),Z5410,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2067 112),Z6402,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2807,Z7319,Z2807,Z2807⟩⟩,⟨⟨(R u70 Z702 70),Z4492,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u32 Z1535 32),Z5608,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2259 48),Z6602,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3101 u122 122) u123 123),Z7422,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z971,Z4910,Z971,Z971⟩,⟨(R (R Z1735 u33 33) u50 50),Z5836,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z7087,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3319,Z7597,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3591,Z7747,(R u70 Z282 70)⟩,⟨Z1184,Z5256,Z1184,Z1184⟩,⟨(R u70 Z1968 70),(R Z6284 u122 122),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2678,Z7234,Z2678,Z2678⟩⟩,⟨⟨(R Z534 u9 9),Z3831,(R Z7824 u122 122),(R Z534 u9 9)⟩,⟨(R Z1411 u123 123),Z5464,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2141,(R Z6440 u122 122),Z2141,Z2141⟩,⟨Z2830,Z7353,Z2830,Z2830⟩⟩,⟨⟨Z743,Z4664,Z743,Z743⟩,⟨(R u32 Z1576 32),Z5712,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2311,(R (R Z6645 u59 59) u123 123),Z2311,Z2311⟩,⟨Z3135,(R (R Z7481 u59 59) u123 123),Z3135,Z3135⟩⟩,⟨⟨Z1016,Z5058,Z1016,Z1016⟩,⟨(R (R Z1789 u33 33) u51 51),Z5883,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2453,Z7113,Z2453,Z2453⟩,⟨Z3384,(R Z7624 u122 122),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z320,Z3642,(R Z7767 u122 122),Z320⟩,⟨(R u32 Z1206 32),Z5287,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2004,Z6332,Z2004,Z2004⟩,⟨Z2749,Z7261,Z2749,Z2749⟩⟩,⟨⟨(R u68 Z599 68),Z3877,(R (R Z7848 u59 59) u123 123),(R u68 Z599 68)⟩,⟨(R u96 Z1456 96),Z5505,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2180,Z6480,Z2180,Z2180⟩,⟨Z2862,Z7373,Z2862,Z2862⟩⟩,⟨⟨Z775,Z4766,Z775,Z775⟩,⟨Z1624,Z5757,Z1624,Z1624⟩,⟨Z2339,Z6688,Z2339,Z2339⟩,⟨Z3181,(R (R Z7510 u59 59) u123 123),Z3181,Z3181⟩⟩,⟨⟨Z1042,Z5091,Z1042,Z1042⟩,⟨Z1832,Z6120,Z1832,Z1832⟩,⟨(R u112 Z2479 112),(R Z7142 u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3433,Z7653,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3491,Z7673,(R u1 Z100 1)⟩,⟨Z1122,Z5160,Z1122,Z1122⟩,⟨Z1873,Z6174,Z1873,Z1873⟩,⟨(R u113 Z2558 113),(R (R Z7165 u59 59) u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z3684,Z7790,(R (R Z379 u4 4) u6 6)⟩,⟨(R u89 Z1281 89),Z5362,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2038 48),Z6372,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2779,(R (R Z7288 u59 59) u123 123),Z2779,Z2779⟩⟩,⟨⟨Z664,Z4224,Z664,Z664⟩,⟨(R u89 Z1509 89),Z5565,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2237,(R (R Z6564 u59 59) u123 123),Z2237,Z2237⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7398,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z927,Z4858,Z927,Z927⟩,⟨(R u96 Z1655 96),Z5813,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2377 112),Z7058,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3262 u123 123),Z7571,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3521,Z7735,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1151,Z5227,Z1151,Z1151⟩,⟨Z1930,Z6238,Z1930,Z1930⟩,⟨Z2661,Z7202,Z2661,Z2661⟩⟩,⟨⟨Z498,Z3810,(R Z7809 u122 122),Z498⟩,⟨Z1350,Z5414,Z1350,Z1350⟩,⟨Z2079,Z6414,Z2079,Z2079⟩,⟨(R (R Z2813 u51 51) u53 53),Z7327,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u70 Z714 70),Z4536,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u96 Z1549 96),Z5647,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),Z6614,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3106 57),Z7449,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4931,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1750,Z5852,Z1750,Z1750⟩,⟨(R u48 Z2410 48),Z7094,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3323,(R (R Z7603 u59 59) u123 123),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3614,(R (R Z7752 u59 59) u123 123),(R u70 Z289 70)⟩,⟨Z1189,Z5260,Z1189,Z1189⟩,⟨Z1977,Z6298,Z1977,Z1977⟩,⟨(R u113 Z2712 113),Z7248,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z548,Z3859,(R (R Z7828 u59 59) u123 123),Z548⟩,⟨(R u32 Z1424 32),Z5477,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2150,Z6446,Z2150,Z2150⟩,⟨Z2834,Z7358,Z2834,Z2834⟩⟩,⟨⟨Z762,Z4732,Z762,Z762⟩,⟨(R u32 Z1581 32),Z5724,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,Z6652,Z2315,Z2315⟩,⟨Z3151,Z7491,Z3151,Z3151⟩⟩,⟨⟨(R u68 Z1021 68),Z5063,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1799,(R Z5943 u122 122),Z1799,Z1799⟩,⟨(R u48 Z2462 48),Z7128,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3393,Z7629,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3649,Z7771,(R Z326 u5 5)⟩,⟨(R u32 Z1215 32),Z5298,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,(R Z6340 u122 122),Z2014,Z2014⟩,⟨(R (R Z2756 u50 50) u53 53),Z7266,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u68 Z611 68),Z3881,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨Z1480,Z5531,Z1480,Z1480⟩,⟨(R Z2186 u122 122),(R (R Z6488 u59 59) u123 123),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2867,Z7378,Z2867,Z2867⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4782,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1632 32),Z5764,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2345,Z6698,Z2345,Z2345⟩,⟨Z3193,(R (R Z7537 u59 59) u123 123),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5107,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1846,Z6132,Z1846,Z1846⟩,⟨(R u112 Z2483 112),Z7147,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3439,(R Z7657 u122 122),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3500,Z7677,(R u1 Z104 1)⟩,⟨Z1128,Z5178,Z1128,Z1128⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6188,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2605 113),(R (R (R Z7170 u59 59) u122 122) u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u68 Z386 68),Z3719,(R (R Z7796 u59 59) u123 123),(R u68 Z386 68)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5373,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2045 48),Z6386,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2783,Z7297,Z2783,Z2783⟩⟩,⟨⟨(R Z669 u73 73),Z4344,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1519,Z5580,Z1519,Z1519⟩,⟨(R Z2241 u123 123),Z6580,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z2956 57),(R (R Z7409 u59 59) u123 123),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4877,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5823,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2387 112),Z7063,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7577,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3528,(R (R Z7739 u59 59) u123 123),(R u65 Z233 65)⟩,⟨Z1162,Z5233,Z1162,Z1162⟩,⟨Z1951,Z6254,Z1951,Z1951⟩,⟨Z2670,Z7217,Z2670,Z2670⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3821,(R (R (R Z7815 u59 59) u122 122) u123 123),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1381 u25 25),Z5423,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u57 Z2089 57),Z6422,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2818,Z7331,Z2818,Z2818⟩⟩,⟨⟨Z735,Z4596,Z735,Z735⟩,⟨(R u96 Z1559 96),Z5671,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),(R (R Z6623 u59 59) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u57 Z3112 57),(R (R Z7459 u59 59) u123 123),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z990,Z4971,Z990,Z990⟩,⟨(R Z1760 u66 66),Z5865,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2430 112),Z7102,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3327,Z7611,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3618,(R (R Z7757 u59 59) u123 123),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1194,Z5265,Z1194,Z1194⟩,⟨Z1989,Z6310,Z1989,Z1989⟩,⟨(R u113 Z2719 113),Z7252,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z561 u73 73),Z3863,Z7833,(R Z561 u73 73)⟩,⟨(R u32 Z1432 32),Z5484,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2156,Z6458,Z2156,Z2156⟩,⟨Z2838,Z7362,Z2838,Z2838⟩⟩,⟨⟨Z767,Z4743,Z767,Z767⟩,⟨(R u96 Z1601 96),Z5743,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2328,(R Z6664 u122 122),Z2328,Z2328⟩,⟨(R Z3156 u121 121),Z7500,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u68 Z1025 68),Z5067,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z1814 u67 67),Z6104,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u48 Z2471 48),Z7132,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3399,Z7644,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z342,Z3656,Z7777,Z342⟩,⟨(R u32 Z1221 32),Z5304,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2019,(R (R Z6344 u59 59) u123 123),Z2019,Z2019⟩,⟨Z2764,(R (R Z7270 u59 59) u123 123),Z2764,Z2764⟩⟩,⟨⟨Z622,Z3886,Z622,Z622⟩,⟨(R Z1488 u25 25),Z5547,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2191,Z6536,Z2191,Z2191⟩,⟨Z2873,Z7382,Z2873,Z2873⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4811,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z5785,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),(R (R Z6712 u59 59) u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3208,(R Z7554 u122 122),Z3208,Z3208⟩⟩,⟨⟨(R Z1089 u81 81),Z5133,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u68 Z1851 68),Z6140,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2506 113),Z7151,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3447,Z7661,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3456,Z7666,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1095,Z5141,Z1095,Z1095⟩,⟨Z1858,Z6156,Z1858,Z1858⟩,⟨(R u113 Z2516 113),Z7158,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3665,Z7782,(R Z351 u67 67)⟩,⟨(R u96 Z1238 96),Z5312,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,Z6354,Z2025,Z2025⟩,⟨Z2772,(R Z7275 u122 122),Z2772,Z2772⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4096,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1500,Z5558,Z1500,Z1500⟩,⟨Z2219,Z6548,Z2219,Z2219⟩,⟨Z2887,(R Z7389 u122 122),Z2887,Z2887⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4831,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5801,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),Z7046,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3234 u59 59),(R Z7561 u122 122),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3509,(R Z7682 u122 122),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u70 Z1137 70),Z5189,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1920,Z6206,Z1920,Z1920⟩,⟨Z2628,Z7179,Z2628,Z2628⟩⟩,⟨⟨Z459,Z3759,(R (R Z7801 u59 59) u123 123),Z459⟩,⟨Z1333,Z5393,Z1333,Z1333⟩,⟨(R u112 Z2061 112),(R (R Z6396 u59 59) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2795,Z7316,Z2795,Z2795⟩⟩,⟨⟨Z694,Z4404,Z694,Z694⟩,⟨(R u32 Z1532 32),Z5586,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2253 48),(R (R Z6594 u59 59) u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3077 u59 59),Z7417,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4900,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1723,Z5833,Z1723,Z1723⟩,⟨(R u48 Z2403 48),(R (R Z7080 u59 59) u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7594 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3564,Z7744,(R u70 Z276 70)⟩,⟨Z1178,Z5250,Z1178,Z1178⟩,⟨Z1962,Z6267,Z1962,Z1962⟩,⟨Z2675,Z7229,Z2675,Z2675⟩⟩,⟨⟨Z518,Z3828,(R Z7820 u122 122),Z518⟩,⟨(R u89 Z1397 89),Z5453,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6434,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2827,(R Z7340 u122 122),Z2827,Z2827⟩⟩,⟨⟨Z740,Z4632,Z740,Z740⟩,⟨(R u32 Z1573 32),Z5704,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,Z6638,Z2295,Z2295⟩,⟨(R u57 Z3124 57),(R (R Z7477 u59 59) u123 123),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z1010 u4 4),Z5053,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1770,Z5870,Z1770,Z1770⟩,⟨(R u112 Z2435 112),Z7109,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3337,(R Z7620 u122 122),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z308,Z3635,(R (R Z7764 u59 59) u123 123),Z308⟩,⟨Z1199,Z5283,Z1199,Z1199⟩,⟨Z1996,Z6320,Z1996,Z1996⟩,⟨Z2731,Z7258,Z2731,Z2731⟩⟩,⟨⟨(R Z590 u4 4),Z3874,(R (R Z7842 u59 59) u123 123),(R Z590 u4 4)⟩,⟨(R u96 Z1450 96),Z5501,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2169,Z6472,Z2169,Z2169⟩,⟨Z2847,Z7370,Z2847,Z2847⟩⟩,⟨⟨Z772,Z4760,Z772,Z772⟩,⟨(R u96 Z1606 96),Z5749,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2335,(R Z6680 u122 122),Z2335,Z2335⟩,⟨Z3176,Z7507,Z3176,Z3176⟩⟩,⟨⟨(R u68 Z1031 68),Z5072,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1821,Z6114,Z1821,Z1821⟩,⟨(R u112 Z2476 112),Z7139,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3428,(R (R Z7650 u59 59) u123 123),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3465,(R Z7670 u122 122),(R u1 Z44 1)⟩,⟨Z1104,Z5146,Z1104,Z1104⟩,⟨(R u68 Z1864 68),(R (R Z6164 u59 59) u123 123),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2552 113),Z7162,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z375 u4 4) u6 6),Z3672,Z7787,(R (R Z375 u4 4) u6 6)⟩,⟨(R u96 Z1245 96),Z5337,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2029,Z6366,Z2029,Z2029⟩,⟨Z2776,Z7282,Z2776,Z2776⟩⟩,⟨⟨Z652,Z4164,Z652,Z652⟩,⟨(R u89 Z1505 89),Z5562,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2230,Z6556,Z2230,Z2230⟩,⟨Z2892,Z7394,Z2892,Z2892⟩⟩,⟨⟨Z920,Z4852,Z920,Z920⟩,⟨(R u96 Z1652 96),Z5810,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2364 48),Z7052,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3258 u123 123),Z7568,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3515,(R (R Z7687 u59 59) u123 123),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u70 Z1141 70),Z5211,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1925,(R Z6222 u122 122),Z1925,Z1925⟩,⟨Z2648,Z7193,Z2648,Z2648⟩⟩,⟨⟨Z475,Z3763,(R Z7805 u122 122),Z475⟩,⟨(R u89 Z1339 89),Z5411,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2070 112),Z6404,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2808 u51 51) u53 53),Z7320,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u70 Z705 70),Z4512,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u96 Z1546 96),Z5621,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),Z6604,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3103 u123 123),Z7424,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z980,Z4916,Z980,Z980⟩,⟨(R (R Z1736 u33 33) u50 50),Z5837,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z7089,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3320,Z7598,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3594,Z7748,(R u70 Z283 70)⟩,⟨Z1185,Z5257,Z1185,Z1185⟩,⟨(R u70 Z1969 70),(R (R Z6286 u59 59) u123 123),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2679,(R Z7235 u122 122),Z2679,Z2679⟩⟩,⟨⟨(R Z536 u9 9),Z3832,(R (R Z7825 u59 59) u123 123),(R Z536 u9 9)⟩,⟨Z1413,Z5470,Z1413,Z1413⟩,⟨Z2144,(R (R Z6442 u59 59) u123 123),Z2144,Z2144⟩,⟨Z2831,Z7354,Z2831,Z2831⟩⟩,⟨⟨Z747,Z4676,Z747,Z747⟩,⟨(R u32 Z1577 32),Z5720,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2312,(R (R Z6646 u59 59) u123 123),Z2312,Z2312⟩,⟨Z3140,(R (R Z7484 u59 59) u123 123),Z3140,Z3140⟩⟩,⟨⟨Z1017,Z5059,Z1017,Z1017⟩,⟨(R (R Z1791 u33 33) u51 51),Z5930,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2456 48),Z7114,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3385,(R (R Z7625 u59 59) u123 123),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z321 u5 5),Z3644,(R (R Z7768 u59 59) u123 123),(R Z321 u5 5)⟩,⟨(R u32 Z1209 32),Z5288,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2006,Z6334,Z2006,Z2006⟩,⟨Z2750,(R Z7262 u122 122),Z2750,Z2750⟩⟩,⟨⟨(R u68 Z600 68),Z3878,(R (R (R Z7849 u59 59) u122 122) u123 123),(R u68 Z600 68)⟩,⟨(R u96 Z1457 96),Z5508,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2183 u122 122),(R Z6482 u122 122),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2864,(R Z7374 u122 122),Z2864,Z2864⟩⟩,⟨⟨Z777,Z4773,Z777,Z777⟩,⟨(R u32 Z1627 32),Z5758,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2340,(R Z6692 u122 122),Z2340,Z2340⟩,⟨Z3182,Z7511,Z3182,Z3182⟩⟩,⟨⟨Z1044,Z5097,Z1044,Z1044⟩,⟨(R Z1843 u4 4),Z6122,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2480 112),(R (R Z7143 u59 59) u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3434,Z7654,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3495,Z7674,(R u1 Z101 1)⟩,⟨(R u70 Z1124 70),Z5164,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6176,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2574 u122 122),(R Z7167 u122 122),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨(R u70 (R u68 Z380 68) 70),Z3703,(R Z7791 u122 122),(R u70 (R u68 Z380 68) 70)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5368,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2039 48),Z6374,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2780,(R (R (R Z7290 u59 59) u122 122) u123 123),Z2780,Z2780⟩⟩,⟨⟨(R Z665 u73 73),Z4232,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u89 Z1510 89),Z5568,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R Z2238 u123 123),Z6568,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z2947 57),Z7399,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4871,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1656 96),Z5814,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2378 112),Z7059,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3264,Z7573,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3522,Z7736,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1152,Z5228,Z1152,Z1152⟩,⟨Z1932,Z6242,Z1932,Z1932⟩,⟨Z2664,Z7203,Z2664,Z2664⟩⟩,⟨⟨Z501,Z3813,(R (R Z7810 u59 59) u123 123),Z501⟩,⟨(R Z1359 u122 122),Z5416,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨Z2815,Z7328,Z2815,Z2815⟩⟩,⟨⟨(R u70 Z715 70),Z4560,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u96 Z1556 96),Z5649,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),Z6616,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3108,(R Z7450 u122 122),Z3108,Z3108⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4932,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1752,Z5862,Z1752,Z1752⟩,⟨(R u48 Z2411 48),Z7095,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3324,Z7605,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3615,Z7753,(R u70 Z293 70)⟩,⟨Z1190,Z5261,Z1190,Z1190⟩,⟨Z1978,Z6300,Z1978,Z1978⟩,⟨(R u113 Z2713 113),Z7249,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z557,Z3860,Z7829,Z557⟩,⟨(R u32 Z1426 32),Z5478,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2151,Z6448,Z2151,Z2151⟩,⟨Z2835,(R Z7359 u122 122),Z2835,Z2835⟩⟩,⟨⟨Z763,Z4733,Z763,Z763⟩,⟨(R u32 Z1582 32),Z5727,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2318,Z6654,Z2318,Z2318⟩,⟨(R Z3152 u121 121),Z7494,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z1022,Z5064,Z1022,Z1022⟩,⟨Z1808,(R (R Z5946 u59 59) u123 123),Z1808,Z1808⟩,⟨(R u48 Z2465 48),Z7129,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3394,(R (R (R Z7630 u59 59) u122 122) u123 123),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z328,Z3651,Z7772,Z328⟩,⟨(R u32 Z1216 32),Z5300,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2015,(R (R Z6341 u59 59) u123 123),Z2015,Z2015⟩,⟨(R (R Z2757 u50 50) u53 53),Z7267,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z614,Z3883,Z614,Z614⟩,⟨Z1481,Z5534,Z1481,Z1481⟩,⟨(R Z2187 u122 122),Z6490,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2869,Z7379,Z2869,Z2869⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4802,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),Z5765,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2346,Z6700,Z2346,Z2346⟩,⟨(R Z3205 u122 122),(R (R Z7544 u59 59) u123 123),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5110,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1847,Z6134,Z1847,Z1847⟩,⟨(R u112 Z2484 112),Z7148,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3443,(R (R Z7658 u59 59) u123 123),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3501,Z7678,(R u68 Z184 68)⟩,⟨Z1130,Z5183,Z1130,Z1130⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6194,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2613 113),(R Z7171 u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u70 (R u68 Z391 68) 70),Z3733,Z7797,(R u70 (R u68 Z391 68) 70)⟩,⟨Z1307,Z5374,Z1307,Z1307⟩,⟨(R u48 Z2047 48),Z6388,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2784,(R (R Z7305 u59 59) u123 123),Z2784,Z2784⟩⟩,⟨⟨(R Z670 u73 73),Z4348,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1521 32),Z5581,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2242,Z6584,Z2242,Z2242⟩,⟨Z2958,Z7413,Z2958,Z2958⟩⟩,⟨⟨Z936,Z4878,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5826,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2388 112),(R Z7065 u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7589,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3531,Z7740,(R u65 Z237 65)⟩,⟨Z1164,Z5234,Z1164,Z1164⟩,⟨Z1955,Z6256,Z1955,Z1955⟩,⟨Z2671,Z7220,Z2671,Z2671⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3823,(R Z7816 u122 122),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z1383 u25 25) u59 59),Z5427,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u57 Z2095 57),Z6424,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2820,Z7333,Z2820,Z2820⟩⟩,⟨⟨Z736,Z4600,Z736,Z736⟩,⟨(R u96 Z1560 96),Z5679,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),(R (R Z6624 u59 59) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3115,Z7460,Z3115,Z3115⟩⟩,⟨⟨Z991,Z5001,Z991,Z991⟩,⟨(R Z1761 u66 66),Z5866,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2431 112),Z7103,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3328,(R Z7615 u122 122),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3619,Z7759,(R u70 (R Z298 u66 66) 70)⟩,⟨Z1195,Z5266,Z1195,Z1195⟩,⟨Z1990,Z6312,Z1990,Z1990⟩,⟨(R u113 Z2720 113),Z7253,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3864,(R Z7834 u122 122),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z5485,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2162,Z6460,Z2162,Z2162⟩,⟨Z2839,Z7363,Z2839,Z2839⟩⟩,⟨⟨Z768,Z4751,Z768,Z768⟩,⟨(R u96 Z1602 96),Z5744,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2331,(R (R Z6668 u59 59) u123 123),Z2331,Z2331⟩,⟨(R Z3157 u121 121),Z7502,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u68 Z1027 68),Z5068,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R Z1815 u67 67),Z6106,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2472 112),Z7133,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3418,Z7645,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z346,Z3658,Z7778,Z346⟩,⟨(R u96 Z1229 96),Z5305,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2020,Z6346,Z2020,Z2020⟩,⟨Z2768,Z7271,Z2768,Z2768⟩⟩,⟨⟨Z628,Z4020,Z628,Z628⟩,⟨(R Z1489 u25 25),Z5550,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2198,Z6538,Z2198,Z2198⟩,⟨Z2876,Z7383,Z2876,Z2876⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4818,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z5788,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),Z7039,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3210 u122 122),(R (R Z7555 u59 59) u123 123),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R Z1090 u81 81),Z5137,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1852,Z6142,Z1852,Z1852⟩,⟨(R u113 Z2507 113),Z7154,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,Z7662,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3460,Z7667,(R u65 Z30 65)⟩,⟨Z1099,Z5143,Z1099,Z1099⟩,⟨(R u68 Z1859 68),(R Z6158 u122 122),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7159,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R Z352 u67 67),Z3666,Z7783,(R Z352 u67 67)⟩,⟨(R u96 Z1241 96),Z5313,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2026,Z6356,Z2026,Z2026⟩,⟨Z2773,(R (R Z7276 u59 59) u123 123),Z2773,Z2773⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4100,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1502,Z5559,Z1502,Z1502⟩,⟨Z2224,Z6552,Z2224,Z2224⟩,⟨Z2888,(R (R Z7390 u59 59) u123 123),Z2888,Z2888⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4848,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5805,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),Z7049,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3235,(R (R Z7562 u59 59) u123 123),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3510,(R (R Z7683 u59 59) u123 123),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u70 Z1138 70),Z5192,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1922,Z6212,Z1922,Z1922⟩,⟨Z2645,Z7180,Z2645,Z2645⟩⟩,⟨⟨Z470,Z3760,Z7802,Z470⟩,⟨(R u89 Z1335 89),Z5394,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2064 112),Z6398,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2796,(R Z7317 u122 122),Z2796,Z2796⟩⟩,⟨⟨(R Z695 u6 6),Z4484,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1533 32),Z5597,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),(R (R Z6596 u59 59) u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3078,Z7418,Z3078,Z3078⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4903,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1730,Z5834,Z1730,Z1730⟩,⟨(R u48 Z2404 48),Z7082,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3317,(R (R Z7595 u59 59) u123 123),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3572,(R Z7745 u122 122),(R u70 Z277 70)⟩,⟨Z1180,Z5252,Z1180,Z1180⟩,⟨(R u70 Z1963 70),Z6272,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2676,Z7230,Z2676,Z2676⟩⟩,⟨⟨Z519,Z3829,(R (R Z7821 u59 59) u123 123),Z519⟩,⟨(R u89 Z1398 89),Z5455,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6436,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2828,(R (R Z7341 u59 59) u123 123),Z2828,Z2828⟩⟩,⟨⟨Z741,Z4652,Z741,Z741⟩,⟨(R u32 Z1574 32),Z5706,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2304,Z6639,Z2304,Z2304⟩,⟨Z3133,Z7478,Z3133,Z3133⟩⟩,⟨⟨(R Z1014 u4 4),Z5056,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5871,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z7110,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3339,(R (R Z7621 u59 59) u123 123),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z309,Z3639,Z7765,Z309⟩,⟨Z1200,Z5284,Z1200,Z1200⟩,⟨Z1997,Z6328,Z1997,Z1997⟩,⟨Z2734,Z7259,Z2734,Z2734⟩⟩,⟨⟨(R Z591 u4 4),Z3875,(R (R Z7844 u59 59) u123 123),(R Z591 u4 4)⟩,⟨(R u96 Z1451 96),Z5503,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2171,Z6476,Z2171,Z2171⟩,⟨Z2853,Z7371,Z2853,Z2853⟩⟩,⟨⟨Z773,Z4762,Z773,Z773⟩,⟨(R u96 Z1607 96),Z5750,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2337,(R (R Z6684 u59 59) u123 123),Z2337,Z2337⟩,⟨Z3179,Z7508,Z3179,Z3179⟩⟩,⟨⟨(R u68 Z1034 68),Z5077,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1824,Z6116,Z1824,Z1824⟩,⟨(R u112 Z2477 112),Z7140,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3430,Z7651,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3488,(R (R Z7671 u59 59) u123 123),(R u1 Z45 1)⟩,⟨(R Z1119 u6 6),Z5147,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1865,Z6166,Z1865,Z1865⟩,⟨(R u113 Z2554 113),Z7163,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z377 u6 6),Z3675,(R Z7788 u122 122),(R Z377 u6 6)⟩,⟨(R u96 Z1247 96),Z5338,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z6368,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2777,(R (R Z7285 u59 59) u123 123),Z2777,Z2777⟩⟩,⟨⟨Z658,Z4172,Z658,Z658⟩,⟨Z1507,Z5563,Z1507,Z1507⟩,⟨Z2233,(R Z6560 u122 122),Z2233,Z2233⟩,⟨(R u57 (R u49 Z2898 49) 57),(R (R (R Z7395 u59 59) u122 122) u123 123),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z922,Z4854,Z922,Z922⟩,⟨(R u96 Z1653 96),Z5811,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2375 112),Z7054,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3260 u123 123),Z7569,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3517,Z7733,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1143,Z5217,Z1143,Z1143⟩,⟨Z1927,(R (R Z6228 u59 59) u123 123),Z1927,Z1927⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7199 u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z483 u9 9),Z3764,(R (R Z7806 u59 59) u123 123),(R Z483 u9 9)⟩,⟨(R u89 Z1341 89),Z5412,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2073 112),Z6410,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7322,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u70 Z706 70),Z4528,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1547 96),Z5624,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),Z6608,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3104 u122 122),(R (R Z7432 u59 59) u123 123),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4926,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5847,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z7090,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3321,Z7601,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3595,Z7750,(R u70 Z287 70)⟩,⟨Z1186,Z5258,Z1186,Z1186⟩,⟨(R u70 Z1970 70),(R (R Z6288 u59 59) u123 123),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2680,(R (R Z7236 u59 59) u123 123),Z2680,Z2680⟩⟩,⟨⟨(R Z538 u9 9),Z3854,Z7826,(R Z538 u9 9)⟩,⟨(R u32 Z1419 32),Z5473,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2145,(R (R Z6443 u59 59) u123 123),Z2145,Z2145⟩,⟨Z2832,Z7355,Z2832,Z2832⟩⟩,⟨⟨Z749,Z4680,Z749,Z749⟩,⟨(R u32 Z1578 32),Z5721,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,(R (R Z6648 u59 59) u123 123),Z2313,Z2313⟩,⟨Z3141,(R (R (R Z7486 u59 59) u122 122) u123 123),Z3141,Z3141⟩⟩,⟨⟨(R u68 Z1018 68),Z5060,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1796,Z5934,Z1796,Z1796⟩,⟨(R u48 Z2458 48),(R (R Z7116 u59 59) u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3388,Z7626,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z322 u5 5),Z3645,Z7769,(R Z322 u5 5)⟩,⟨(R u32 Z1210 32),Z5290,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2009,Z6336,Z2009,Z2009⟩,⟨Z2754,(R (R Z7263 u59 59) u123 123),Z2754,Z2754⟩⟩,⟨⟨(R u68 Z605 68),Z3879,(R (R Z7851 u59 59) u123 123),(R u68 Z605 68)⟩,⟨(R u96 Z1458 96),Z5513,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2184,(R Z6484 u122 122),Z2184,Z2184⟩,⟨Z2865,(R (R Z7375 u59 59) u123 123),Z2865,Z2865⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4777,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z5759,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2342,(R (R Z6694 u59 59) u123 123),Z2342,Z2342⟩,⟨Z3184,(R (R Z7529 u59 59) u123 123),Z3184,Z3184⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5100,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1844 u4 4),Z6124,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2481 112),Z7144,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3436,Z7655,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3496,(R Z7675 u122 122),(R u1 Z102 1)⟩,⟨Z1125,Z5167,Z1125,Z1125⟩,⟨(R (R Z1893 u5 5) u33 33),Z6178,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2602 113),(R (R Z7168 u59 59) u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3706,(R (R Z7792 u59 59) u123 123),(R u70 Z382 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5371,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2041 48),Z6380,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2781,(R Z7291 u122 122),Z2781,Z2781⟩⟩,⟨⟨(R Z666 u73 73),Z4236,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u89 Z1511 89),Z5571,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R Z2239 u123 123),Z6570,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2952 57),Z7402,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4874,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1657 96),Z5815,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2385 112),Z7060,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7574,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3524,Z7737,(R u65 Z231 65)⟩,⟨Z1160,Z5230,Z1160,Z1160⟩,⟨(R Z1948 u6 6),Z6246,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2666,(R (R Z7213 u59 59) u123 123),Z2666,Z2666⟩⟩,⟨⟨Z504,Z3818,(R Z7812 u122 122),Z504⟩,⟨Z1360,Z5417,Z1360,Z1360⟩,⟨Z2084,Z6418,Z2084,Z2084⟩,⟨Z2816,(R Z7329 u122 122),Z2816,Z2816⟩⟩,⟨⟨Z720,Z4568,Z720,Z720⟩,⟨(R u96 Z1557 96),Z5652,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),(R Z6620 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3109,(R (R Z7451 u59 59) u123 123),Z3109,Z3109⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4935,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1755,Z5863,Z1755,Z1755⟩,⟨(R u112 Z2428 112),Z7097,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3325,Z7608,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3616,Z7755,(R u70 (R Z294 u66 66) 70)⟩,⟨Z1192,Z5263,Z1192,Z1192⟩,⟨Z1981,Z6302,Z1981,Z1981⟩,⟨(R u113 Z2714 113),Z7250,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3861,(R (R (R Z7830 u59 59) u122 122) u123 123),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z5479,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2153,Z6454,Z2153,Z2153⟩,⟨Z2836,(R (R Z7360 u59 59) u123 123),Z2836,Z2836⟩⟩,⟨⟨Z764,Z4736,Z764,Z764⟩,⟨(R u96 Z1599 96),Z5728,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2326,Z6656,Z2326,Z2326⟩,⟨(R Z3153 u121 121),Z7497,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u68 Z1023 68),Z5065,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1812,Z5950,Z1812,Z1812⟩,⟨(R u48 Z2466 48),Z7130,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3395,(R (R Z7632 u59 59) u123 123),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z334,Z3652,(R Z7773 u122 122),Z334⟩,⟨(R u32 Z1218 32),Z5301,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,(R (R Z6342 u59 59) u123 123),Z2016,Z2016⟩,⟨(R (R Z2759 u50 50) u53 53),Z7268,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z618,Z3884,Z618,Z618⟩,⟨Z1482,Z5537,Z1482,Z1482⟩,⟨(R Z2188 u122 122),Z6492,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2870,(R Z7380 u122 122),Z2870,Z2870⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4807,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z5767,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2347,(R (R (R Z6704 u59 59) u122 122) u123 123),Z2347,Z2347⟩,⟨(R Z3206 u122 122),Z7548,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5116,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u68 Z1848 68),Z6136,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2485 112),(R Z7149 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3445,Z7659,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3503,(R Z7679 u122 122),(R u68 Z185 68)⟩,⟨(R u70 Z1131 70),Z5184,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1899,Z6198,Z1899,Z1899⟩,⟨(R u113 Z2614 113),(R (R Z7172 u59 59) u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 (R u68 Z392 68) 70),Z3739,Z7798,(R u70 (R u68 Z392 68) 70)⟩,⟨Z1325,Z5386,Z1325,Z1325⟩,⟨(R u48 Z2048 48),(R Z6390 u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2785,Z7307,Z2785,Z2785⟩⟩,⟨⟨Z671,Z4392,Z671,Z671⟩,⟨(R u32 Z1522 32),Z5582,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2243 48),Z6586,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2959,Z7414,Z2959,Z2959⟩⟩,⟨⟨(R Z957 u17 17),Z4879,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5827,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2389 112),(R (R Z7066 u59 59) u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7590,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3533,Z7741,(R u65 Z238 65)⟩,⟨Z1167,Z5240,Z1167,Z1167⟩,⟨Z1956,Z6258,Z1956,Z1956⟩,⟨Z2672,(R Z7224 u122 122),Z2672,Z2672⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3824,(R (R Z7817 u59 59) u123 123),(R (R Z510 u66 66) u73 73)⟩,⟨(R Z1385 u59 59),Z5429,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6428,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2821,Z7335,Z2821,Z2821⟩⟩,⟨⟨Z737,Z4620,Z737,Z737⟩,⟨(R u96 Z1561 96),Z5686,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),Z6626,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 Z3117 57),(R (R Z7466 u59 59) u123 123),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z993,Z5007,Z993,Z993⟩,⟨(R Z1762 u66 66),Z5867,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2432 112),(R (R Z7105 u59 59) u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3331,(R (R Z7616 u59 59) u123 123),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3620,(R Z7760 u122 122),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1196,Z5267,Z1196,Z1196⟩,⟨Z1992,Z6314,Z1992,Z1992⟩,⟨(R u113 Z2724 113),(R Z7254 u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3866,(R (R Z7835 u59 59) u123 123),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z5486,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2164,Z6462,Z2164,Z2164⟩,⟨Z2840,Z7365,Z2840,Z2840⟩⟩,⟨⟨Z769,Z4753,Z769,Z769⟩,⟨(R u96 Z1603 96),Z5745,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,Z6670,Z2332,Z2332⟩,⟨Z3158,Z7503,Z3158,Z3158⟩⟩,⟨⟨Z1028,Z5069,Z1028,Z1028⟩,⟨(R Z1817 u67 67),Z6108,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2473 112),(R Z7134 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3424,Z7646,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3660,(R Z7779 u122 122),(R Z347 u67 67)⟩,⟨(R u96 Z1232 96),Z5306,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2022,Z6348,Z2022,Z2022⟩,⟨Z2769,Z7272,Z2769,Z2769⟩⟩,⟨⟨Z634,Z4028,Z634,Z634⟩,⟨(R u89 Z1497 89),Z5551,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2204,Z6540,Z2204,Z2204⟩,⟨Z2878,(R Z7385 u122 122),Z2878,Z2878⟩⟩,⟨⟨Z883,Z4821,Z883,Z883⟩,⟨(R u96 Z1645 96),Z5792,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),Z7041,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3211,Z7557,Z3211,Z3211⟩⟩,⟨⟨(R Z1091 u81 81),Z5138,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u68 Z1854 68),Z6148,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2509 113),(R Z7155 u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,Z7663,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3462,Z7668,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1100,Z5144,Z1100,Z1100⟩,⟨(R u68 Z1860 68),(R Z6160 u122 122),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2549 113),(R Z7160 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z353,Z3668,(R Z7784 u122 122),Z353⟩,⟨(R u96 Z1242 96),Z5332,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2027,Z6362,Z2027,Z2027⟩,⟨Z2774,Z7277,Z2774,Z2774⟩⟩,⟨⟨Z646,Z4124,Z646,Z646⟩,⟨(R u89 Z1503 89),Z5560,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2226,Z6554,Z2226,Z2226⟩,⟨Z2890,Z7391,Z2890,Z2890⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4850,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5807,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2362 48),(R Z7050 u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3251,(R (R (R Z7564 u59 59) u122 122) u123 123),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3512,Z7684,(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1139,Z5197,Z1139,Z1139⟩,⟨Z1923,Z6216,Z1923,Z1923⟩,⟨Z2646,(R Z7185 u122 122),Z2646,Z2646⟩⟩,⟨⟨Z471,Z3761,Z7803,Z471⟩,⟨(R u89 Z1336 89),Z5396,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2065 112),Z6400,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2797,(R (R Z7318 u59 59) u123 123),Z2797,Z2797⟩⟩,⟨⟨(R Z697 u6 6),Z4488,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1534 32),Z5603,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2255 48),Z6600,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3100 u122 122) u123 123),(R (R Z7421 u59 59) u123 123),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z967,Z4904,Z967,Z967⟩,⟨(R (R Z1733 u33 33) u50 50),Z5835,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z7085,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3318,Z7596,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3589,(R (R Z7746 u59 59) u123 123),(R u70 Z281 70)⟩,⟨Z1181,Z5253,Z1181,Z1181⟩,⟨(R u70 Z1966 70),Z6280,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2677,Z7231,Z2677,Z2677⟩⟩,⟨⟨Z522,Z3830,Z7823,Z522⟩,⟨(R u89 Z1400 89),Z5459,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2136,(R Z6438 u122 122),Z2136,Z2136⟩,⟨Z2829,Z7342,Z2829,Z2829⟩⟩,⟨⟨Z742,Z4656,Z742,Z742⟩,⟨(R u32 Z1575 32),Z5707,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2310,Z6640,Z2310,Z2310⟩,⟨Z3134,(R Z7480 u122 122),Z3134,Z3134⟩⟩,⟨⟨(R Z1015 u4 4),Z5057,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5872,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z7112,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3341,Z7623,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z310,Z3641,(R (R (R Z7766 u59 59) u122 122) u123 123),Z310⟩,⟨(R u32 Z1203 32),Z5286,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2001,Z6330,Z2001,Z2001⟩,⟨Z2748,Z7260,Z2748,Z2748⟩⟩,⟨⟨(R u68 Z593 68),Z3876,(R (R (R Z7846 u59 59) u122 122) u123 123),(R u68 Z593 68)⟩,⟨(R u96 Z1452 96),Z5504,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2177,Z6478,Z2177,Z2177⟩,⟨Z2861,Z7372,Z2861,Z2861⟩⟩,⟨⟨Z774,Z4763,Z774,Z774⟩,⟨(R u96 Z1608 96),Z5751,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2338,Z6686,Z2338,Z2338⟩,⟨Z3180,(R Z7509 u122 122),Z3180,Z3180⟩⟩,⟨⟨Z1037,Z5083,Z1037,Z1037⟩,⟨Z1826,Z6118,Z1826,Z1826⟩,⟨(R u112 Z2478 112),Z7141,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3432,Z7652,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3489,Z7672,(R u1 Z99 1)⟩,⟨(R Z1121 u6 6),Z5152,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1871,Z6168,Z1871,Z1871⟩,⟨(R u113 Z2555 113),(R Z7164 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z378 u4 4),Z3677,(R (R Z7789 u59 59) u123 123),(R Z378 u4 4)⟩,⟨Z1250,Z5339,Z1250,Z1250⟩,⟨(R u48 Z2035 48),Z6370,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2778,Z7286,Z2778,Z2778⟩⟩,⟨⟨Z660,Z4212,Z660,Z660⟩,⟨Z1508,Z5564,Z1508,Z1508⟩,⟨(R Z2236 u123 123),(R (R Z6562 u59 59) u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R (R Z7397 u59 59) u123 123),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z924,Z4857,Z924,Z924⟩,⟨(R u96 Z1654 96),Z5812,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2376 112),Z7056,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3261,Z7570,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3519,Z7734,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1148,Z5224,Z1148,Z1148⟩,⟨Z1929,Z6232,Z1929,Z1929⟩,⟨Z2660,(R (R Z7200 u59 59) u123 123),Z2660,Z2660⟩⟩,⟨⟨Z497,Z3794,Z7808,Z497⟩,⟨Z1347,Z5413,Z1347,Z1347⟩,⟨(R u112 Z2074 112),Z6412,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2811 u53 53),Z7323,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z707,Z4532,Z707,Z707⟩,⟨(R u96 Z1548 96),Z5638,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),Z6612,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3105,Z7444,Z3105,Z3105⟩⟩,⟨⟨(R Z984 u81 81),Z4929,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1749,Z5849,Z1749,Z1749⟩,⟨(R u48 Z2409 48),(R (R Z7093 u59 59) u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3322,(R Z7602 u122 122),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3613,(R Z7751 u122 122),(R u70 Z288 70)⟩,⟨Z1187,Z5259,Z1187,Z1187⟩,⟨Z1971,Z6294,Z1971,Z1971⟩,⟨(R u113 Z2708 113),Z7237,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z545,Z3858,(R Z7827 u122 122),Z545⟩,⟨(R u32 Z1420 32),Z5476,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2146,(R (R Z6444 u59 59) u123 123),Z2146,Z2146⟩,⟨Z2833,Z7356,Z2833,Z2833⟩⟩,⟨⟨Z761,Z4720,Z761,Z761⟩,⟨(R u32 Z1580 32),Z5723,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,Z6650,Z2314,Z2314⟩,⟨Z3147,(R (R Z7488 u59 59) u123 123),Z3147,Z3147⟩⟩,⟨⟨Z1019,Z5062,Z1019,Z1019⟩,⟨Z1797,(R Z5942 u122 122),Z1797,Z1797⟩,⟨(R u48 Z2461 48),Z7117,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3392,(R (R Z7628 u59 59) u123 123),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3647,Z7770,(R Z323 u5 5)⟩,⟨(R u32 Z1212 32),Z5291,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2013,(R Z6338 u122 122),Z2013,Z2013⟩,⟨(R (R Z2755 u50 50) u53 53),Z7264,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u68 Z606 68),Z3880,(R (R (R Z7852 u59 59) u122 122) u123 123),(R u68 Z606 68)⟩,⟨Z1466,Z5524,Z1466,Z1466⟩,⟨(R Z2185 u122 122),(R (R Z6486 u59 59) u123 123),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2866,Z7377,Z2866,Z2866⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4779,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),Z5760,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2343,(R (R Z6696 u59 59) u123 123),Z2343,Z2343⟩,⟨Z3192,Z7532,Z3192,Z3192⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5104,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1845,Z6130,Z1845,Z1845⟩,⟨(R u112 Z2482 112),Z7146,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3437,Z7656,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3498,(R (R Z7676 u59 59) u123 123),(R u1 Z103 1)⟩,⟨(R u70 Z1127 70),Z5173,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6186,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2604 113),Z7169,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u68 Z385 68),Z3708,(R (R (R Z7794 u59 59) u122 122) u123 123),(R u68 Z385 68)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5372,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2044 48),Z6384,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2782,(R (R Z7292 u59 59) u123 123),Z2782,Z2782⟩⟩,⟨⟨(R Z667 u73 73),Z4288,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1516,Z5577,Z1516,Z1516⟩,⟨(R Z2240 u123 123),Z6572,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z2953 57),Z7407,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4875,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),Z5816,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2386 112),Z7062,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7576 u59 59) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3525,(R Z7738 u122 122),(R u65 Z232 65)⟩,⟨Z1161,Z5231,Z1161,Z1161⟩,⟨(R Z1950 u6 6),Z6248,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2667,Z7215,Z2667,Z2667⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3820,(R (R Z7813 u59 59) u123 123),(R (R Z506 u66 66) u73 73)⟩,⟨Z1368,Z5422,Z1368,Z1368⟩,⟨(R u57 Z2086 57),Z6420,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2817,(R (R Z7330 u59 59) u123 123),Z2817,Z2817⟩⟩,⟨⟨Z724,Z4592,Z724,Z724⟩,⟨(R u96 Z1558 96),Z5658,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),(R (R Z6622 u59 59) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u57 Z3111 57),(R Z7458 u122 122),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z989,Z4962,Z989,Z989⟩,⟨Z1759,Z5864,Z1759,Z1759⟩,⟨(R u112 Z2429 112),Z7099,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3326,(R (R Z7610 u59 59) u123 123),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3617,(R Z7756 u122 122),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1193,Z5264,Z1193,Z1193⟩,⟨Z1988,Z6304,Z1988,Z1988⟩,⟨(R u113 Z2718 113),Z7251,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3862,(R (R Z7832 u59 59) u123 123),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5480,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2154,Z6456,Z2154,Z2154⟩,⟨Z2837,Z7361,Z2837,Z2837⟩⟩,⟨⟨Z765,Z4740,Z765,Z765⟩,⟨(R u96 Z1600 96),Z5733,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2327,Z6660,Z2327,Z2327⟩,⟨(R Z3154 u121 121),(R (R Z7499 u59 59) u123 123),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z1024,Z5066,Z1024,Z1024⟩,⟨(R Z1813 u67 67),Z6102,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2468 48),Z7131,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3397,Z7643,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z336,Z3654,(R (R Z7774 u59 59) u123 123),Z336⟩,⟨(R u32 Z1219 32),Z5303,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2017,(R (R Z6343 u59 59) u123 123),Z2017,Z2017⟩,⟨Z2763,(R Z7269 u122 122),Z2763,Z2763⟩⟩,⟨⟨Z621,Z3885,Z621,Z621⟩,⟨Z1486,Z5543,Z1486,Z1486⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,⟨Z2872,(R (R Z7381 u59 59) u123 123),Z2872,Z2872⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4808,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z5784,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2348,(R Z6708 u122 122),Z2348,Z2348⟩,⟨(R Z3207 u122 122),(R (R Z7550 u59 59) u123 123),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z1082,Z5127,Z1082,Z1082⟩,⟨Z1850,Z6138,Z1850,Z1850⟩,⟨(R u112 Z2487 112),(R (R Z7150 u59 59) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3446,Z7660,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3505,(R (R Z7680 u59 59) u123 123),(R u68 Z186 68)⟩,⟨(R u70 Z1133 70),Z5185,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1918,Z6201,Z1918,Z1918⟩,⟨(R u113 Z2617 113),Z7176,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3756,Z7799,(R u70 Z395 70)⟩,⟨Z1327,Z5388,Z1327,Z1327⟩,⟨(R u48 Z2050 48),(R Z6392 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2786,Z7308,Z2786,Z2786⟩⟩,⟨⟨Z677,Z4396,Z677,Z677⟩,⟨(R u32 Z1523 32),Z5583,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2247 48),Z6588,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z2962,Z7415,Z2962,Z2962⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4882,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5828,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2390 112),Z7068,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7592,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3534,Z7742,(R u65 Z239 65)⟩,⟨Z1173,Z5242,Z1173,Z1173⟩,⟨(R u70 Z1957 70),Z6265,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2673,(R (R Z7225 u59 59) u123 123),Z2673,Z2673⟩⟩,⟨⟨Z512,Z3825,Z7818,Z512⟩,⟨(R u89 Z1388 89),Z5430,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2110,Z6430,Z2110,Z2110⟩,⟨Z2822,Z7336,Z2822,Z2822⟩⟩,⟨⟨Z738,Z4624,Z738,Z738⟩,⟨Z1570,Z5692,Z1570,Z1570⟩,⟨(R u112 Z2286 112),Z6628,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u57 Z3118 57),(R (R Z7472 u59 59) u123 123),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z1002,Z5028,Z1002,Z1002⟩,⟨(R Z1763 u66 66),Z5868,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2433 112),Z7106,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3333,Z7617,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z300,Z3632,(R (R Z7761 u59 59) u123 123),Z300⟩,⟨Z1197,Z5272,Z1197,Z1197⟩,⟨Z1993,Z6316,Z1993,Z1993⟩,⟨(R u113 Z2725 113),(R (R Z7255 u59 59) u123 123),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z565,Z3868,(R (R (R Z7840 u59 59) u122 122) u123 123),Z565⟩,⟨(R u96 Z1445 96),Z5487,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2166,Z6464,Z2166,Z2166⟩,⟨Z2841,(R Z7367 u122 122),Z2841,Z2841⟩⟩,⟨⟨Z770,Z4757,Z770,Z770⟩,⟨(R u96 Z1604 96),Z5746,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,Z6672,Z2333,Z2333⟩,⟨Z3163,Z7504,Z3163,Z3163⟩⟩,⟨⟨(R u68 Z1029 68),Z5070,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1818,Z6110,Z1818,Z1818⟩,⟨(R u112 Z2474 112),(R (R Z7135 u59 59) u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3425,Z7648,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3661,(R (R Z7780 u59 59) u123 123),(R Z348 u67 67)⟩,⟨(R u96 Z1235 96),Z5308,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2023,Z6350,Z2023,Z2023⟩,⟨Z2770,Z7273,Z2770,Z2770⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4032,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u89 Z1498 89),Z5556,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R Z2212 u59 59),Z6542,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z2879,(R (R Z7386 u59 59) u123 123),Z2879,Z2879⟩⟩,⟨⟨Z894,Z4822,Z894,Z894⟩,⟨(R u96 Z1646 96),Z5794,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2352 48),Z7043,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3226,(R Z7558 u122 122),Z3226,Z3226⟩⟩,⟨⟨(R Z1093 u81 81),Z5139,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1856,Z6152,Z1856,Z1856⟩,⟨(R u113 Z2511 113),(R (R Z7156 u59 59) u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,(R Z7664 u122 122),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36112 ok36112)
